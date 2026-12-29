// SPDX-License-Identifier: MPL-2.0
//!
//! Fuzz target: the readers of the exchange formats.
//!
//! Each reads the text or refuses it, and what it read is written and read
//! back as the same problem.

#![no_main]

use echidna::exchange::{
    lambdapi::{LambdapiExchange, LambdapiModule},
    smtcoq::SmtCoqExchange,
    smtlib::SmtLibExchange,
    tptp::TptpExchange,
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|text: &str| {
    if let Ok(script) = SmtLibExchange::parse(text) {
        if let Ok(written) = SmtLibExchange::emit(&script) {
            assert_eq!(
                SmtLibExchange::parse(&written).as_ref(),
                Ok(&script),
                "{written}"
            );
        }
    }
    if let Ok(problem) = TptpExchange::import_problem(text) {
        if let Ok(written) = TptpExchange::export_problem(&problem) {
            assert_eq!(
                TptpExchange::import_problem(&written).as_ref(),
                Ok(&problem),
                "{written}"
            );
        }
    }
    if let Ok(module) = LambdapiExchange::import(text) {
        let read =
            LambdapiExchange::export(&module).and_then(|text| LambdapiExchange::import(&text));
        let parts = |module: LambdapiModule| (module.symbols, module.rules);
        assert_eq!(read.map(parts), Ok(parts(module)));
    }
    let _ = SmtCoqExchange::parse_alethe_proof(text);
    let _ = SmtCoqExchange::parse_lfsc_proof(text);
    let _ = SmtCoqExchange::parse_drat_unsat(text);
});
