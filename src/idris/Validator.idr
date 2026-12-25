-- SPDX-License-Identifier: MPL-2.0
-- Validator.idr - Type checker for proof terms with soundness guarantees

module Validator

import ProofTerm

-- Validation result
public export
data ValidationResult : Type where
  Valid   : ProofTerm -> ValidationResult
  Invalid : String -> ValidationResult

export
Show ValidationResult where
  show (Valid pterm) = "Valid proof: " ++ show pterm
  show (Invalid reason) = "Invalid: " ++ reason

-- Type inference with totality guarantee
export
total
infer : Context -> ProofTerm -> Maybe ProofTerm
infer ctx (Var name) = lookup ctx name
infer ctx TyNat = Just TyProp
infer ctx TyBool = Just TyProp
infer ctx TyProp = Just TyProp
infer ctx Zero = Just TyNat
infer ctx (Succ n) = do
  nTy <- infer ctx n
  case nTy of
    TyNat => Just TyNat
    _ => Nothing
infer ctx True = Just TyBool
infer ctx False = Just TyBool
infer ctx (Forall name ty body) = do
  -- Check that ty is a type
  tyTy <- infer ctx ty
  -- Infer type of body in extended context
  bodyTy <- infer (Extend ctx name ty) body
  Just TyProp
infer ctx (Exists name ty body) = do
  tyTy <- infer ctx ty
  bodyTy <- infer (Extend ctx name ty) body
  Just TyProp
infer ctx (Implies p q) = do
  pTy <- infer ctx p
  qTy <- infer ctx q
  case (pTy, qTy) of
    (TyProp, TyProp) => Just TyProp
    _ => Nothing
infer ctx (And p q) = do
  pTy <- infer ctx p
  qTy <- infer ctx q
  case (pTy, qTy) of
    (TyProp, TyProp) => Just TyProp
    _ => Nothing
infer ctx (Or p q) = do
  pTy <- infer ctx p
  qTy <- infer ctx q
  case (pTy, qTy) of
    (TyProp, TyProp) => Just TyProp
    _ => Nothing
infer ctx (Not p) = do
  pTy <- infer ctx p
  case pTy of
    TyProp => Just TyProp
    _ => Nothing
infer ctx (Eq lhs rhs) = do
  lhsTy <- infer ctx lhs
  rhsTy <- infer ctx rhs
  -- Both sides must have same type
  if lhsTy == rhsTy
    then Just TyProp
    else Nothing
infer ctx (App f arg) = do
  fTy <- infer ctx f
  argTy <- infer ctx arg
  case fTy of
    Implies expected result =>
      if expected == argTy
        then Just result
        else Nothing
    _ => Nothing
infer ctx (Lambda name argTy body) = do
  -- Check that argTy is a valid type
  _ <- infer ctx argTy
  -- Infer type of body in extended context
  resTy <- infer (Extend ctx name argTy) body
  Just (Implies argTy resTy)
infer ctx (Axiom name) = Just TyProp
infer ctx Refl = Just TyProp
infer ctx (Intro name body) = do
  -- Intro adds variable to context
  bodyTy <- infer (Extend ctx name TyNat) body
  Just bodyTy
infer ctx (Apply lemma goal) = do
  lemmaTy <- infer ctx lemma
  goalTy <- infer ctx goal
  case lemmaTy of
    Implies premise conclusion =>
      if premise == goalTy
        then Just conclusion
        else Nothing
    _ => Nothing

-- Check if a proof term has a given type
export
total
check : Context -> ProofTerm -> ProofTerm -> Bool
check ctx term ty =
  case infer ctx term of
    Just inferredTy => inferredTy == ty
    Nothing => False

-- Does a name occur anywhere in a term?
total
mentions : String -> ProofTerm -> Bool
mentions x (Var n) = x == n
mentions x (Succ n) = mentions x n
mentions x (Forall n ty b) = x == n || mentions x ty || mentions x b
mentions x (Exists n ty b) = x == n || mentions x ty || mentions x b
mentions x (Implies p q) = mentions x p || mentions x q
mentions x (And p q) = mentions x p || mentions x q
mentions x (Or p q) = mentions x p || mentions x q
mentions x (Not p) = mentions x p
mentions x (Eq l r) = mentions x l || mentions x r
mentions x (App f a) = mentions x f || mentions x a
mentions x (Lambda n ty b) = x == n || mentions x ty || mentions x b
mentions x (Axiom n) = x == n
mentions x (Intro n b) = x == n || mentions x b
mentions x (Apply l g) = mentions x l || mentions x g
mentions _ _ = False

-- A name may be generalised only if no hypothesis in scope is about it.
total
fresh : String -> Context -> Bool
fresh _ Empty = True
fresh x (Extend ctx n ty) = x /= n && not (mentions x ty) && fresh x ctx

-- Does a proof term establish a goal?
--
-- `infer` gives every proposition, and also `Refl` and `Axiom`, the type
-- TyProp. That says a term is a proposition, not that it holds, so it is no
-- evidence for a goal. Refl needs two identical sides, binders are introduced
-- against the goal, a bare `Axiom` establishes nothing, and any other term
-- must have exactly the goal as its inferred type.
export
total
proves : Context -> ProofTerm -> ProofTerm -> Bool
proves ctx Refl (Eq lhs rhs) = lhs == rhs
proves ctx (Intro n body) (Forall m ty goal) =
  n == m && fresh n ctx && proves (Extend ctx n ty) body goal
proves ctx (Intro h body) (Implies p q) = proves (Extend ctx h p) body q
proves ctx (Lambda n argTy body) (Forall m ty goal) =
  n == m && argTy == ty && fresh n ctx && proves (Extend ctx n ty) body goal
proves ctx (Lambda h argTy body) (Implies p q) =
  argTy == p && proves (Extend ctx h p) body q
proves ctx pterm goal = check ctx pterm goal

-- Validate proof against goal
export
total
validateProof : ProofTerm -> ProofTerm -> ValidationResult
validateProof pterm goal =
  if proves Empty pterm goal
    then Valid pterm
    else Invalid ("Proof " ++ show pterm ++
                  " does not establish goal " ++ show goal)

-- Validate that proof is well-formed (no type errors)
export
validateWellFormed : ProofTerm -> ValidationResult
validateWellFormed pterm =
  case infer Empty pterm of
    Just ty => Valid pterm
    Nothing => Invalid "Proof is not well-formed"

-- Check for circular reasoning (proof uses goal in premises)
export
checkCircular : ProofTerm -> ProofTerm -> Bool
checkCircular pterm goal = containsTerm pterm goal
  where
    containsTerm : ProofTerm -> ProofTerm -> Bool
    containsTerm (Var n1) (Var n2) = n1 == n2
    containsTerm (App f arg) target =
      containsTerm f target || containsTerm arg target
    containsTerm (Lambda _ _ body) target = containsTerm body target
    containsTerm (Intro _ body) target = containsTerm body target
    containsTerm (Apply lemma g) target =
      containsTerm lemma target || containsTerm g target
    containsTerm (Forall _ _ body) target = containsTerm body target
    containsTerm (Exists _ _ body) target = containsTerm body target
    containsTerm (Implies p q) target =
      containsTerm p target || containsTerm q target
    containsTerm (And p q) target =
      containsTerm p target || containsTerm q target
    containsTerm (Or p q) target =
      containsTerm p target || containsTerm q target
    containsTerm (Not p) target = containsTerm p target
    containsTerm (Eq lhs rhs) target =
      containsTerm lhs target || containsTerm rhs target
    containsTerm _ _ = False

-- Comprehensive validation (well-formedness + type-checking + circular check)
export
validateComprehensive : ProofTerm -> ProofTerm -> ValidationResult
validateComprehensive pterm goal =
  case validateWellFormed pterm of
    Invalid reason => Invalid reason
    Valid _ =>
      if checkCircular pterm goal
        then Invalid "Circular reasoning detected"
        else validateProof pterm goal

-- Compile-time checks: --typecheck fails if any verdict changes.

total
accepts : ProofTerm -> ProofTerm -> Bool
accepts pterm goal = case validateProof pterm goal of
  Valid _ => True
  Invalid _ => False

-- Accepted: x = x, forall n. n = n, and P -> P.
acceptsRefl : accepts Refl (Eq (Var "x") (Var "x")) = Prelude.True
acceptsRefl = Refl

acceptsForall : accepts (Intro "n" Refl) (Forall "n" TyNat (Eq (Var "n") (Var "n"))) = Prelude.True
acceptsForall = Refl

acceptsIdentity : accepts (Intro "h" (Var "h")) (Implies (Eq Zero (Var "x")) (Eq Zero (Var "x"))) = Prelude.True
acceptsIdentity = Refl

-- Refused: 0 = S(0) by Refl, by an axiom, and by restating the goal.
rejectsFalseRefl : accepts Refl (Eq Zero (Succ Zero)) = Prelude.False
rejectsFalseRefl = Refl

rejectsAxiom : accepts (Axiom "a") (Eq Zero (Succ Zero)) = Prelude.False
rejectsAxiom = Refl

rejectsGoalAsProof : accepts (Eq Zero (Succ Zero)) (Eq Zero (Succ Zero)) = Prelude.False
rejectsGoalAsProof = Refl

-- Refused: a hypothesis about an outer n cannot prove a claim about a new n.
rejectsCapture : accepts (Intro "n" (Intro "h" (Intro "n" (Var "h"))))
  (Forall "n" TyNat (Implies (Eq (Var "n") Zero) (Forall "n" TyNat (Eq (Var "n") Zero)))) = Prelude.False
rejectsCapture = Refl

-- Refused: commutativity of plus does not hold by Refl alone.
rejectsExample : accepts ProofTerm.exampleProof ProofTerm.exampleGoal = Prelude.False
rejectsExample = Refl

-- Example usage
export
testValidation : IO ()
testValidation = do
  putStrLn "Testing proof validator..."

  -- Test 1: Simple reflexivity
  let goal1 = Eq (Var "x") (Var "x")
  let proof1 = Refl
  putStrLn $ show (validateProof proof1 goal1)

  -- Test 2: Forall introduction
  putStrLn $ show (validateProof (Intro "n" Refl) (Forall "n" TyNat (Eq (Var "n") (Var "n"))))

  -- Test 3: Invalid proof (type mismatch)
  let goal3 = Eq Zero (Succ Zero)
  let proof3 = Refl  -- Can't prove 0 = S(0) with reflexivity
  putStrLn $ show (validateProof proof3 goal3)

  putStrLn "Validation tests complete."

-- Executable entry point (declared in echidna-validator.ipkg: `main = Validator`).
main : IO ()
main = testValidation
