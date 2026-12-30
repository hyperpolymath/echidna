// SPDX-License-Identifier: MPL-2.0

//! One limit on how deeply parsed text may nest.
//!
//! The parsers are recursive, and so is everything that walks a term after
//! them: printing, hashing, serialising, dropping. Text nested deeply enough
//! overflows the stack, which no caller can catch: it ends the process, and
//! with it an API server and every other request it was serving. A parser
//! therefore refuses text that would build a tree taller than [`MAX_NESTING`].
//!
//! A tree grows tall in two ways, and both count. A parser that calls itself
//! wraps its body in [`nested`]. A loop that wraps what it has built so far
//! in another node (`a + b + c` becomes `(a + b) + c`) recurses nowhere, and
//! calls [`deepen`] once for each node. Only the tallest branch counts, so a
//! function with such a loop runs in [`operand`].

use anyhow::{bail, Result};
use std::cell::Cell;

/// The tallest tree a parser builds. The shipped corpora nest brackets some
/// fifty deep. What bounds it from above is the code that walks a term later
/// on a thread's default 2 MiB stack: in an unoptimised build, serialising
/// one level takes over 4 KiB.
pub const MAX_NESTING: usize = 256;

/// The text would build a tree taller than [`MAX_NESTING`].
#[derive(Debug, thiserror::Error)]
#[error("nested more than {MAX_NESTING} levels deep")]
pub struct TooDeep;

/// Stack kept free below a recursive call. One level of the largest parser
/// (PVS, eleven functions) takes about 20 KiB in an unoptimised build.
const RED_ZONE: usize = 128 * 1024;
/// Stack added when less than [`RED_ZONE`] is left.
const GROWTH: usize = 4 * 1024 * 1024;

thread_local! {
    /// Calls to [`nested`] that have not returned.
    static DEPTH: Cell<usize> = const { Cell::new(0) };
    /// Height of the tallest tree the innermost part has built.
    static HEIGHT: Cell<usize> = const { Cell::new(0) };
}

/// A part of the tree under construction, from when its parser starts until
/// it returns.
struct Part {
    /// Height of the parts built beside it so far.
    beside: usize,
    /// Levels it adds around what it builds: 1 for a nested step, 0 for an
    /// operand.
    levels: usize,
}

impl Part {
    fn enter(levels: usize) -> Self {
        DEPTH.set(DEPTH.get() + levels);
        Part {
            beside: HEIGHT.replace(0),
            levels,
        }
    }
}

impl Drop for Part {
    fn drop(&mut self) {
        let depth = DEPTH.get() - self.levels;
        DEPTH.set(depth);
        HEIGHT.set(if depth == 0 {
            0
        } else {
            self.beside.max(HEIGHT.get() + self.levels)
        });
    }
}

fn check() -> Result<()> {
    if DEPTH.get() + HEIGHT.get() > MAX_NESTING {
        bail!(TooDeep);
    }
    Ok(())
}

/// Run one recursive step of a parser, or refuse it at [`MAX_NESTING`].
pub fn nested<T>(step: impl FnOnce() -> Result<T>) -> Result<T> {
    let _part = Part::enter(1);
    check()?;
    with_room(step)
}

/// Run the parser of an operand, whose height is not that of its siblings:
/// `a * b + c * d` is three levels tall, not four.
pub fn operand<T>(step: impl FnOnce() -> Result<T>) -> Result<T> {
    let _part = Part::enter(0);
    step()
}

/// Run one recursive step of a walk over a parsed tree whose stack frames are
/// too large for [`MAX_NESTING`] of them to fit a default stack.
pub fn with_room<T>(step: impl FnOnce() -> T) -> T {
    stacker::maybe_grow(RED_ZONE, GROWTH, step)
}

/// Count one more node around everything the current [`nested`] step has
/// built, or refuse it at [`MAX_NESTING`].
pub fn deepen() -> Result<()> {
    debug_assert!(DEPTH.get() > 0, "counted outside `nested`");
    HEIGHT.set(HEIGHT.get() + 1);
    check()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `n` groups, each a chain of `links` nodes around the group inside it.
    fn groups(n: usize, links: usize) -> Result<usize> {
        nested(|| {
            let mut height = if n == 0 { 0 } else { groups(n - 1, links)? };
            for _ in 0..links {
                deepen()?;
                height += 1;
            }
            Ok(height + 1)
        })
    }

    #[test]
    fn the_limit_is_exact_and_leaves_nothing_behind() {
        for _ in 0..3 {
            assert_eq!(groups(MAX_NESTING - 1, 0).unwrap(), MAX_NESTING);
            let error = groups(MAX_NESTING, 0).unwrap_err();
            assert_eq!(error.to_string(), "nested more than 256 levels deep");
        }
    }

    #[test]
    fn a_chain_counts_like_the_tree_it_builds() {
        assert_eq!(groups(0, MAX_NESTING - 1).unwrap(), MAX_NESTING);
        assert!(groups(0, MAX_NESTING).is_err());
        // Ten nodes for each group: 25 groups make a tree of 250,
        // although no more than 34 are ever open at once.
        assert_eq!(groups(24, 9).unwrap(), 250);
        assert!(groups(25, 9).is_err());
    }

    #[test]
    fn siblings_do_not_add_up() {
        nested(|| {
            for _ in 0..10 {
                groups(MAX_NESTING - 2, 0)?;
            }
            Ok(())
        })
        .unwrap();
    }

    #[test]
    fn the_operands_of_a_chain_do_not_add_up() {
        let product = || operand(|| (0..100).try_for_each(|_| deepen()));
        nested(|| {
            for _ in 0..100 {
                product()?;
                deepen()?;
            }
            assert_eq!(HEIGHT.get(), 200);
            Ok(())
        })
        .unwrap();
        assert_eq!((DEPTH.get(), HEIGHT.get()), (0, 0));
    }

    #[test]
    fn a_panic_leaves_nothing_behind() {
        let step = || nested(|| -> Result<()> { nested(|| panic!("stop")) });
        assert!(std::panic::catch_unwind(step).is_err());
        assert_eq!((DEPTH.get(), HEIGHT.get()), (0, 0));
    }
}
