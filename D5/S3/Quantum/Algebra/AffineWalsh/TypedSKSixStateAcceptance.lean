/- GID: D5/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/TypedSKSixStateAcceptance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.PartrecCode]
   utility: none
   digest: A fixed six-state program checks and normalizes one typed SK proof request. -/

import D5.S0.Rewriting.TypedSKExecutableAcceptance
import D5.S0.Rewriting.TypedSKRunCode
import D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal

/-! A canonical request loads both source budgets and both claims. The fixed numerical program
controls the order of the two runs and writes a complete acceptance result to the six-state tape. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance

open Nat.Partrec (Code)
open D5.S0.Rewriting.TypedSK (Ty Term)
open D5.S0.Rewriting.TypedSKExecutableAcceptance (checkingTarget normalizingTarget accept)
open D5.S0.Rewriting.TypedSKProofAcceptance (Target ReadError Failure Evidence readRun)
open D5.S0.Rewriting.TypedSKValueCodec (RunResult bitCode bitDecode bitDecode_exact
  packInput unpackInput unpackInput_exact packRun unpackRun_exact packRunFrame runFields)
open D5.S0.Rewriting.TypedSKCodec (Bits encodeInput decodeInput decodeInput_exact
  encodeResult decodeResult decodeResult_exact)
open D5.S0.Rewriting.TypedSKRunCode (compile compile_eval)

structure Request where
  context : List Ty
  subject : Term
  declared : Ty
  evidence : Evidence

def pack (r : Request) : Nat :=
  Nat.pair (packInput (encodeInput r.context r.subject, r.evidence.checkingFuel))
    (Nat.pair r.evidence.evaluationFuel
      (Nat.pair (bitCode (encodeResult (.accepted r.declared)))
        (bitCode (encodeInput r.context r.evidence.normal))))

def unpack (n : Nat) : Option Request := do
  let (wc, fields) := n.unpair
  let (e, claims) := fields.unpair
  let (aCode, uCode) := claims.unpair
  let (w,c) ← unpackInput wc
  let (Γ,t) ← decodeInput w
  let ab ← bitDecode aCode
  let .accepted a ← decodeResult ab | none
  let ub ← bitDecode uCode
  let (Γ',u) ← decodeInput ub
  if Γ' = Γ then some ⟨Γ,t,a,⟨c,e,u⟩⟩ else none

private theorem unpack_pack (r : Request) : unpack (pack r) = some r := by
  rcases r with ⟨Γ,t,a,⟨c,e,u⟩⟩
  have wc : unpackInput (packInput (encodeInput Γ t,c)) = some (encodeInput Γ t,c) :=
    (unpackInput_exact _ _).mpr rfl
  have wt : decodeInput (encodeInput Γ t) = some (Γ,t) := (decodeInput_exact _ _ _).mpr rfl
  have wu : decodeInput (encodeInput Γ u) = some (Γ,u) := (decodeInput_exact _ _ _).mpr rfl
  have wa : decodeResult (encodeResult (.accepted a)) = some (.accepted a) :=
    (decodeResult_exact _ _).mpr rfl
  have ba (w : Bits) : bitDecode (bitCode w) = some w := (bitDecode_exact _ _).mpr rfl
  simp only [pack, unpack, Nat.unpair_pair, wc, wt, wu, wa, ba, bind, Option.bind, ite_true]

private theorem unpack_sound (n : Nat) (r : Request) (h : unpack n = some r) : n = pack r := by
  rcases hc : n.unpair with ⟨wc,fields⟩
  rcases hf : fields.unpair with ⟨e,claims⟩
  rcases hp : claims.unpair with ⟨ac,uc⟩
  simp only [unpack, hc,hf,hp, bind, Option.bind] at h
  cases un : unpackInput wc with
  | none => simp [un] at h
  | some pair =>
    obtain ⟨w,c⟩ := pair
    simp only [un] at h
    cases input : decodeInput w with
    | none => simp [input] at h
    | some pair =>
      obtain ⟨Γ,t⟩ := pair
      simp only [input] at h
      cases atype : bitDecode ac with
      | none => simp [atype] at h
      | some ab =>
        simp only [atype] at h
        cases ty : decodeResult ab with
        | none => simp [ty] at h
        | some result =>
          cases result with
          | malformed => simp [ty] at h
          | rejected => simp [ty] at h
          | accepted a =>
            simp only [ty] at h
            cases ubits : bitDecode uc with
            | none => simp [ubits] at h
            | some ub =>
              simp only [ubits] at h
              cases normal : decodeInput ub with
              | none => simp [normal] at h
              | some pair =>
                obtain ⟨Γ',u⟩ := pair
                simp only [normal] at h
                by_cases same : Γ'=Γ
                · subst Γ'
                  simp only [ite_true] at h
                  have sameR := Option.some.inj h
                  subst r
                  rw [unpackInput_exact] at un
                  rw [decodeInput_exact] at input normal
                  rw [bitDecode_exact] at atype ubits
                  rw [decodeResult_exact] at ty
                  have base : n = Nat.pair wc fields := by
                    rw [← Nat.pair_unpair n, hc]
                  have mid : fields = Nat.pair e claims := by
                    rw [← Nat.pair_unpair fields, hf]
                  have end' : claims = Nat.pair ac uc := by
                    rw [← Nat.pair_unpair claims, hp]
                  rw [base,mid,end',un,input,atype,ty,ubits,normal]
                  rfl
                · simp [same] at h

theorem request_exact (n : Nat) (r : Request) : unpack n = some r ↔ n = pack r :=
  ⟨unpack_sound n r, fun h => h.symm ▸ unpack_pack r⟩

private def gate (fallback evaluation : Code) : Code :=
  .prec fallback (.comp evaluation .left)

private theorem gate_zero (fallback evaluation : Code) (x : Nat) :
    (gate fallback evaluation).eval (Nat.pair x 0) = fallback.eval x :=
  Code.eval_prec_zero _ _ _

private theorem gate_one (fallback evaluation : Code) (x z : Nat)
    (total : fallback.eval x = Part.some z) :
    (gate fallback evaluation).eval (Nat.pair x 1) = evaluation.eval x := by
  unfold gate
  rw [Code.eval_prec_succ, Code.eval_prec_zero, total]
  change (Part.some z).bind
    (fun i => ((Part.some (Nat.pair x (Nat.pair 0 i)).unpair.1).bind
      (fun y => evaluation.eval y))) = _
  rw [Part.bind_some, Nat.unpair_pair, Part.bind_some]
private theorem pack_injective {a b : RunResult} (h : packRun a = packRun b) : a = b := by
  apply Option.some.inj
  have A := (unpackRun_exact (packRun a) a).mpr rfl
  have B := (unpackRun_exact (packRun b) b).mpr rfl
  rw [h] at A
  exact A.symm.trans B

private theorem full_expected (r : RunResult) (expected : Bits) :
    packRun r = packRun (.ok (true, expected)) ↔ r = .ok (true, expected) :=
  ⟨pack_injective, fun h => congrArg packRun h⟩

private def readErrorTag : ReadError → Nat
  | .fuel => 0
  | .fault .state => 1
  | .fault .symbol => 2
  | .unreadableTape => 3

private def failureCode : Except Failure Unit → Nat
  | .ok () => 0
  | .error (.checkRun why) => 1 + readErrorTag why
  | .error .checkRejected => 5
  | .error .typeResultMismatch => 6
  | .error (.evaluationRun why) => 7 + readErrorTag why
  | .error .evaluationRejected => 11
  | .error .normalFormMismatch => 12

private def known (bits : Bits) := packRun (.ok (true, bits))

private def checkFallback (z : Nat) : Nat :=
  if z.unpair.1 < 4 then 1 + z.unpair.1 else if z.unpair.1 = 4 then 5 else 6

private def evalResult (z : Nat) (expected : Bits) : Nat :=
  if z.unpair.1 < 4 then 7 + z.unpair.1
  else if z.unpair.1 = 4 then 11
  else if z = known expected then 0 else 12

private def result (check : Nat) (claimedType claimedNormal : Bits)
    (eval : Unit → Nat) : Nat :=
  if check = known claimedType then evalResult (eval ()) claimedNormal else checkFallback check

private theorem numeric_branches (c e : RunResult) (type normal : Bits) :
    result (packRun c) type normal (fun _ => packRun e) = failureCode
      (match c with
      | .error why => .error (.checkRun why)
      | .ok (false, _) => .error .checkRejected
      | .ok (true, bits) =>
        if bits = type then
          match e with
          | .error why => .error (.evaluationRun why)
          | .ok (false, _) => .error .evaluationRejected
          | .ok (true, bits') => if bits' = normal then .ok () else .error .normalFormMismatch
        else .error .typeResultMismatch) := by
  simp only [result, known, full_expected]
  cases c with
  | error why =>
    cases why with
    | fuel =>
      simp [checkFallback, failureCode, readErrorTag, packRun,
        D5.S0.Rewriting.TypedSKValueCodec.packRunFrame,
        D5.S0.Rewriting.TypedSKValueCodec.runFields]
    | fault cause =>
      cases cause <;>
        simp [checkFallback, failureCode, readErrorTag, packRun,
          D5.S0.Rewriting.TypedSKValueCodec.packRunFrame,
          D5.S0.Rewriting.TypedSKValueCodec.runFields]
    | unreadableTape =>
      simp [checkFallback, failureCode, readErrorTag, packRun,
        D5.S0.Rewriting.TypedSKValueCodec.packRunFrame,
        D5.S0.Rewriting.TypedSKValueCodec.runFields]
  | ok actual =>
    obtain ⟨yes, bits⟩ := actual
    cases yes
    · simp [checkFallback, failureCode, packRun,
        D5.S0.Rewriting.TypedSKValueCodec.packRunFrame,
        D5.S0.Rewriting.TypedSKValueCodec.runFields]
    · by_cases same : bits = type
      · simp only [same, ite_true]
        cases e with
        | error why =>
          cases why with
          | fault reason => cases reason <;> simp [evalResult, failureCode, readErrorTag,
              packRun, packRunFrame, runFields]
          | fuel | unreadableTape =>
            simp [evalResult, failureCode, readErrorTag, packRun, packRunFrame, runFields]
        | ok evaluation =>
          obtain ⟨yes', bits'⟩ := evaluation
          cases yes'
          · simp [evalResult, failureCode, packRun, D5.S0.Rewriting.TypedSKValueCodec.packRunFrame,
              D5.S0.Rewriting.TypedSKValueCodec.runFields]
          · have tag (bs : Bits) : (packRun (.ok (true, bs))).unpair.1 = 5 := by
              simp [packRun, packRunFrame, runFields]
            by_cases same' : bits' = normal <;>
              simp [evalResult, failureCode, tag, known, full_expected, same']
      · have diff : D5.S0.Rewriting.TypedSKValueCodec.bitCode bits ≠
            D5.S0.Rewriting.TypedSKValueCodec.bitCode type := by
          intro eq
          have sameCode : packRun (.ok (true,bits)) = packRun (.ok (true,type)) :=
            congrArg (Nat.pair 5) eq
          exact same (congrArg Prod.snd (Except.ok.inj (pack_injective sameCode)))
        simp [same, diff, checkFallback, failureCode, packRun, packRunFrame, runFields]
attribute [local simp] Code.eval.eq_2

private theorem pair_eval (a b : Code) (n : Nat) :
    Code.eval (.pair a b) n = (a.eval n).bind (fun x => (b.eval n).map (Nat.pair x)) := by
  simp only [Code.eval, Seq.seq, Part.map_eq_map, Part.bind_map]

@[simp] private theorem comp_eval (a b : Code) (n : Nat) :
    Code.eval (.comp a b) n = (b.eval n).bind (fun m => a.eval m) := rfl

@[simp] private theorem zero_eval (n : Nat) : Code.eval .zero n = Part.some 0 := rfl
@[simp] private theorem left_eval (n : Nat) : Code.eval .left n = Part.some n.unpair.1 := rfl
@[simp] private theorem right_eval (n : Nat) : Code.eval .right n = Part.some n.unpair.2 := rfl

/-- Each combinator emits syntax and carries its total numerical interpretation. -/
private structure Scalar where
  code : Code
  value : Nat → Nat
  correct : ∀ x, code.eval x = Part.some (value x)

namespace Scalar

private def arg : Scalar := ⟨Code.id, id, Code.eval_id⟩
private def lit (n : Nat) : Scalar := ⟨Code.const n, fun _ => n, Code.eval_const n⟩
private def fst : Scalar := ⟨.left, fun n => n.unpair.1, fun _ => rfl⟩
private def snd : Scalar := ⟨.right, fun n => n.unpair.2, fun _ => rfl⟩
private def inc : Scalar := ⟨.succ, Nat.succ, fun _ => rfl⟩

private def comp (a b : Scalar) : Scalar where
  code := .comp a.code b.code
  value n := a.value (b.value n)
  correct n := by rw [comp_eval, b.correct, Part.bind_some, a.correct]

private def pair (a b : Scalar) : Scalar where
  code := .pair a.code b.code
  value n := Nat.pair (a.value n) (b.value n)
  correct n := by rw [pair_eval, a.correct, b.correct, Part.bind_some, Part.map_some]

/-- The recursive register contains the previous result. The counter is
passed separately by the primitive recursion constructor. -/
private def repeatStep (step : Scalar) : Scalar where
  code := .prec Code.id (.comp step.code (.comp .right .right))
  value n := (step.value^[n.unpair.2]) n.unpair.1
  correct n := by
    obtain ⟨x, k, rfl⟩ : ∃ x k, Nat.pair x k = n :=
      ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
    simp only [Nat.unpair_pair]
    induction k with
    | zero => rw [Code.eval_prec_zero, Code.eval_id, Function.iterate_zero_apply]
    | succ k ih =>
      rw [Code.eval_prec_succ, ih]
      simp [Part.bind_eq_bind, step.correct, Function.iterate_succ_apply']

private def pred : Scalar where
  code := .comp (.prec .zero (.comp .left .right)) (.pair .zero Code.id)
  value n := n - 1
  correct n := by
    have h (k : Nat) : Code.eval (.prec .zero (.comp .left .right))
        (Nat.pair 0 k) = Part.some (k - 1) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Code.eval_prec_succ, ih]; simp [Part.bind_eq_bind]
    simpa [pair_eval] using h n

private def positive : Scalar where
  code := .comp .left (.comp .succ (.pair .zero Code.id))
  value n := if n = 0 then 0 else 1
  correct n := by
    have h : (Nat.unpair (Nat.pair 0 n + 1)).1 = (if n = 0 then 0 else 1) := by
      cases n with
      | zero => norm_num [Nat.pair, Nat.unpair]
      | succ n =>
        cases n with
        | zero => norm_num [Nat.pair, Nat.unpair]
        | succ n =>
          have hp : Nat.pair 0 (n + 2) + 1 = Nat.pair 1 (n + 2) := by
            simp only [Nat.pair]
            split_ifs <;> omega
          rw [hp, Nat.unpair_pair]
          simp
    simpa only [comp_eval, pair_eval, Code.eval_id, zero_eval,
      Code.eval.eq_2, left_eval, PFun.coe_val,
      Part.bind_some, Part.map_some] using congrArg Part.some h

/-- A branch runs the zero case first and uses at most one successor case. -/
private def choose (test yes no : Scalar) : Scalar where
  code := .comp (.prec yes.code (.comp no.code .left))
    (.pair Code.id (.comp positive.code test.code))
  value n := if test.value n = 0 then yes.value n else no.value n
  correct n := by
    simp only [comp_eval, pair_eval, Code.eval_id, test.correct, positive.correct,
      Part.bind_some, Part.map_some]
    change Code.eval (.prec _ _) (Nat.pair n (if test.value n = 0 then 0 else 1)) = _
    split_ifs
    · exact (Code.eval_prec_zero _ _ _).trans (yes.correct n)
    · simp [Code.eval_prec_succ, yes.correct, no.correct, Part.bind_eq_bind]

private def sub (a b : Scalar) := (repeatStep pred).comp (a.pair b)
private def add (a b : Scalar) := (repeatStep inc).comp (a.pair b)
private def below (a b yes no : Scalar) := choose (sub b a) no yes

private theorem sub_value (a b : Scalar) (n : Nat) :
    (sub a b).value n = a.value n - b.value n := by
  simp only [sub, comp, repeatStep, pair, Nat.unpair_pair, pred]
  generalize a.value n = x
  generalize b.value n = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; omega

private theorem add_value (a b : Scalar) (n : Nat) :
    (add a b).value n = a.value n + b.value n := by
  simp only [add, comp, repeatStep, pair, Nat.unpair_pair, inc]
  generalize a.value n = x
  generalize b.value n = k
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem below_value (a b yes no : Scalar) (n : Nat) :
    (below a b yes no).value n = if a.value n < b.value n then yes.value n else no.value n := by
  simp only [below, choose, sub_value]
  split_ifs <;> first | rfl | omega

end Scalar

open Scalar

private def distance (a b : Scalar) := fst.comp (inc.comp (a.pair b))

private theorem pair_succ_eq_zero (a b : Nat) :
    (Nat.pair a b + 1).unpair.1 = 0 ↔ a = b := by
  rcases lt_trichotomy a b with low | rfl | high
  · by_cases edge : a + 1 = b
    · have code : Nat.pair a b + 1 = Nat.pair b 0 := by
        simp only [Nat.pair, ite_eq_left low, Nat.not_lt_zero, ite_false]
        omega
      rw [code, Nat.unpair_pair]
      omega
    · have inside : a + 1 < b := by omega
      have code : Nat.pair a b + 1 = Nat.pair (a+1) b := by
        simp only [Nat.pair, ite_eq_left low, ite_eq_left inside]
        omega
      rw [code, Nat.unpair_pair]
      omega
  · have code : Nat.pair a a + 1 = Nat.pair 0 (a+1) := by
      simp [Nat.pair, Nat.add_mul, Nat.mul_add]
      omega
    simp [code]
  · have code : Nat.pair a b + 1 = Nat.pair a (b+1) := by
      have small : ¬ a < b+1 := by omega
      simp only [Nat.pair, ite_eq_right (Nat.not_lt_of_ge high.le), ite_eq_right small]
      omega
    rw [code, Nat.unpair_pair]
    omega

private theorem distance_zero (a b : Scalar) (n : Nat) :
    (distance a b).value n = 0 ↔ a.value n = b.value n := by
  exact pair_succ_eq_zero (a.value n) (b.value n)

-- Input state contains the source check result and the complete request.
private def claimed (pick : Scalar) := (lit 5).pair pick
private def requestClaims := snd.comp (snd.comp snd)
private def requestType := fst.comp requestClaims
private def requestNormal := snd.comp requestClaims
private def checkTag := fst.comp fst

private def checkFallbackCode : Scalar :=
  below checkTag (lit 4) (add (lit 1) checkTag)
    (choose (distance checkTag (lit 4)) (lit 5) (lit 6))

-- Input to this smaller branch is (evaluation result, complete expected frame code).
private def valueTag := fst.comp fst
private def evaluationDecision : Scalar :=
  below valueTag (lit 4) (add (lit 7) valueTag)
    (choose (distance valueTag (lit 4)) (lit 11)
      (choose (distance fst (claimed snd)) (lit 0) (lit 12)))

private def evaluationInput :=
  (fst.comp (fst.comp snd)).pair (fst.comp (snd.comp snd))

private def requestCode (w : Bits) (c e : Nat) (a u : Bits) : Nat :=
  Nat.pair (packInput (w,c)) (Nat.pair e (Nat.pair (bitCode a) (bitCode u)))

private def withEvaluator (evaluation : Code) : Code :=
  .comp evaluationDecision.code (.pair (.comp evaluation evaluationInput.code) requestNormal.code)

private def pass : Scalar := choose (distance fst (claimed requestType)) (lit 1) (lit 0)

private def verifierCode (check evaluation : Code) : Code :=
  .comp (.comp (gate checkFallbackCode.code (withEvaluator evaluation))
      (.pair Code.id pass.code)) (.pair (.comp check .left) Code.id)

private theorem verifierEval {k : Nat} (checker : Target k) (evaluation : Code)
    (w : Bits) (c e : Nat) (a u : Bits) :
    let check := packRun (readRun checker c w)
    (verifierCode (compile checker) evaluation).eval (requestCode w c e a u) =
      if check = known a then
        (evaluation.eval (packInput (w,e))).map (fun r => evalResult r u)
      else Part.some (checkFallback check) := by
  let req := requestCode w c e a u
  let check := packRun (readRun checker c w)
  let x := Nat.pair check req
  have requestFst : req.unpair.1 = packInput (w,c) := Nat.unpair_pair _ _ ▸ rfl
  have claimA : requestType.value x = bitCode a := by
    simp [requestType, requestClaims, Scalar.comp, Scalar.fst, Scalar.snd, x, req, requestCode]
  have claimU : requestNormal.value x = bitCode u := by
    simp [requestNormal, requestClaims, Scalar.comp, Scalar.snd, x, req, requestCode]
  have input : evaluationInput.value x = packInput (w,e) := by
    simp [evaluationInput, Scalar.comp, Scalar.fst, Scalar.snd, Scalar.pair, x, req,
      requestCode, packInput]
  have flag : pass.value x = if check = known a then 1 else 0 := by
    simp only [pass, Scalar.choose, distance_zero, Scalar.fst, claimed, Scalar.pair, Scalar.lit,
      claimA, x, Nat.unpair_pair]
    rfl
  have fallback : checkFallbackCode.value x = checkFallback check := by
    simp only [checkFallbackCode, below_value, checkTag, Scalar.comp, Scalar.fst, Scalar.lit,
      add_value, Scalar.choose, distance_zero, x, Nat.unpair_pair, checkFallback]
  have evaluate (r : Nat) :
      evaluationDecision.value (Nat.pair r (bitCode u)) = evalResult r u := by
    simp only [evaluationDecision, below_value, valueTag, Scalar.comp, Scalar.fst, Scalar.lit,
      add_value, Scalar.choose, distance_zero, claimed, Scalar.snd, Scalar.pair, Nat.unpair_pair,
      evalResult, known, packRun, packRunFrame, runFields]
    rfl
  change (verifierCode (compile checker) evaluation).eval req = _
  simp only [verifierCode, comp_eval, pair_eval, left_eval, Code.eval_id, requestFst, compile_eval,
    Part.bind_some, Part.map_some, pass.correct]
  change (gate checkFallbackCode.code (withEvaluator evaluation)).eval
      (Nat.pair x (pass.value x)) = _
  rw [flag]
  by_cases h : check = known a
  · change _ = if check = known a then _ else _
    rw [ite_eq_left h, ite_eq_left h, gate_one _ _ _ _ (checkFallbackCode.correct _)]
    rw [withEvaluator, comp_eval, pair_eval, comp_eval, evaluationInput.correct,
      requestNormal.correct, Part.bind_some, input, claimU]
    have go (r : Nat) : evaluationDecision.code.eval (Nat.pair r (bitCode u)) =
        Part.some (evalResult r u) := by rw [evaluationDecision.correct, evaluate]
    simp only [Part.map_some, Part.bind_map, go, Part.bind_some_eq_map]
  · change _ = if check = known a then _ else _
    rw [ite_eq_right h, ite_eq_right h, gate_zero, checkFallbackCode.correct, fallback]

/-- Fix the checker and retain the evaluator slot. The zero branch of the guard
does not evaluate this slot, even when it contains a partial program. -/
def programWithEvaluator (evaluation : Code) : Code := verifierCode (compile checkingTarget) evaluation

private def fixedProgram : Code := programWithEvaluator (compile normalizingTarget)

private theorem fixed_eval (Γ : List Ty) (t : Term) (a : Ty) (p : Evidence) :
    fixedProgram.eval (requestCode (encodeInput Γ t) p.checkingFuel p.evaluationFuel
      (encodeResult (.accepted a)) (encodeInput Γ p.normal)) = Part.some (failureCode
        (accept Γ t a p)) := by
  rw [fixedProgram, programWithEvaluator, verifierEval]
  rw [compile_eval, Part.map_some]
  have numeric := numeric_branches
    (readRun checkingTarget p.checkingFuel (encodeInput Γ t))
    (readRun normalizingTarget p.evaluationFuel (encodeInput Γ t))
    (encodeResult (.accepted a)) (encodeInput Γ p.normal)
  refine Eq.trans ?_ (congrArg Part.some numeric)
  by_cases h : packRun (readRun checkingTarget p.checkingFuel (encodeInput Γ t)) =
      known (encodeResult (.accepted a)) <;> simp [result, h]

/-- A failed check already determines the outcome, independently of the evaluator program. -/
theorem check_short_circuit (r : Request) (replacement : Code)
    (failed : readRun checkingTarget r.evidence.checkingFuel (encodeInput r.context r.subject) ≠
      .ok (true, encodeResult (.accepted r.declared))) :
    (programWithEvaluator replacement).eval (pack r) =
      (programWithEvaluator (compile normalizingTarget)).eval (pack r) := by
  rcases r with ⟨Γ, t, a, proof⟩
  let w := encodeInput Γ t
  let aBits := encodeResult (.accepted a)
  let uBits := encodeInput Γ proof.normal
  change (programWithEvaluator replacement).eval
      (requestCode w proof.checkingFuel proof.evaluationFuel aBits uBits) =
    (programWithEvaluator (compile normalizingTarget)).eval
      (requestCode w proof.checkingFuel proof.evaluationFuel aBits uBits)
  simp only [programWithEvaluator, verifierEval]
  have h : packRun (readRun checkingTarget proof.checkingFuel w) ≠ known aBits :=
    fun same => failed (pack_injective same)
  simp [h]

open _root_.D5.S0.Computability.WordNetwork (Config Program Tape run biTagReference)
open _root_.D5.S3.Quantum.Algebra.AffineWalsh
open _root_.D5.S3.Quantum.Algebra.AffineWalsh.BiTagSixStateUniversal (initialConfig word_halt_value readValue)

private def classify : Nat → Option (Except Failure Unit)
  | 0 => some (.ok ())
  | 1 => some (.error (.checkRun .fuel))
  | 2 => some (.error (.checkRun (.fault .state)))
  | 3 => some (.error (.checkRun (.fault .symbol)))
  | 4 => some (.error (.checkRun .unreadableTape))
  | 5 => some (.error .checkRejected)
  | 6 => some (.error .typeResultMismatch)
  | 7 => some (.error (.evaluationRun .fuel))
  | 8 => some (.error (.evaluationRun (.fault .state)))
  | 9 => some (.error (.evaluationRun (.fault .symbol)))
  | 10 => some (.error (.evaluationRun .unreadableTape))
  | 11 => some (.error .evaluationRejected)
  | 12 => some (.error .normalFormMismatch)
  | _ => none

private theorem decode_encode (r : Except Failure Unit) : classify (failureCode r) = some r := by
  cases r with
  | ok r => cases r; rfl
  | error f =>
    cases f with
    | checkRun e | evaluationRun e =>
      cases e with
      | fault f => cases f <;> rfl
      | fuel | unreadableTape => rfl
    | checkRejected | typeResultMismatch | evaluationRejected | normalFormMismatch => rfl

private theorem exact_result (n : Nat) (r : Except Failure Unit) :
    classify n = some r ↔ n = failureCode r := by
  constructor
  · intro obs
    have bound : n < 13 := by
      by_contra h
      have e : ∃ k, n = k+13 := ⟨n-13, by omega⟩
      obtain ⟨k,rfl⟩ := e
      cases obs
    let i : Fin 13 := ⟨n,bound⟩
    have back : ∀ j : Fin 13, (classify j.val).map failureCode = some j.val := by decide
    have matchN := back i
    change (classify n).map failureCode = some n at matchN
    rw [obs] at matchN
    exact (Option.some.inj matchN).symm
  · rintro rfl
    exact decode_encode r

/-- The fixed six-state instruction table used for every request. -/
abbrev table : Program 6 := D5.S0.Computability.WordNetwork.compile biTagReference (by decide)

/-- The six-state start configuration for this request and the fixed program. -/
def initial (r : Request) : Config := initialConfig fixedProgram (pack r)

/-- Read the complete result code from a terminal tape and classify it. -/
def observation (tape : Tape) : Option (Except Failure Unit) := (readValue tape).bind classify

private theorem computes (r : Request) :
    failureCode (accept r.context r.subject r.declared r.evidence) ∈ fixedProgram.eval (pack r) := by
  rcases r with ⟨Γ, t, a, proof⟩
  change _ ∈ fixedProgram.eval (requestCode (encodeInput Γ t) proof.checkingFuel proof.evaluationFuel
    (encodeResult (.accepted a)) (encodeInput Γ proof.normal))
  rw [fixed_eval]
  exact Part.mem_some _

/-- A computed result code determines both physical runners' observations at every halt. -/
theorem run_correct_at (p : Code) (x : Nat) (value : Except Failure Unit)
    (computed : failureCode value ∈ p.eval x) :
    (∀ n, CircuitTick.circuitRun n (initialConfig p x) = run table n (initialConfig p x)) ∧
    (∀ n d tape, run table n (initialConfig p x) = some (.inr (d, tape)) ∨
      CircuitTick.circuitRun n (initialConfig p x) = some (.inr (d, tape)) →
      d = true ∧ observation tape = some value) := by
  have semantic := word_halt_value p x
  refine ⟨semantic.2.2.2.1, ?_⟩
  intro n d tape halted
  obtain ⟨yes, value, read, fromRun, _⟩ := semantic.1 n d tape halted
  rw [Part.mem_unique fromRun computed] at read
  exact ⟨yes, by rw [observation, read, Option.bind_some]; exact (exact_result _ _).mpr rfl⟩

/-- Each computed result code has one finite budget and terminal tape for both runners. -/
theorem run_witness_at (p : Code) (x : Nat) (value : Except Failure Unit)
    (computed : failureCode value ∈ p.eval x) :
    ∃ n tape, run table n (initialConfig p x) = some (.inr (true, tape)) ∧
      CircuitTick.circuitRun n (initialConfig p x) = some (.inr (true, tape)) ∧
      observation tape = some value := by
  have semantic := word_halt_value p x
  obtain ⟨n, tape, halted, _⟩ := (semantic.2.1 _).mp computed
  have correct := run_correct_at p x value computed
  exact ⟨n, tape, halted, (correct.1 n).trans halted,
    (correct.2 n true tape (.inl halted)).2⟩

/-- Every common budget gives the same observation, and every actual stop returns the complete
original acceptance result. -/
theorem run_correct (r : Request) :
    (∀ n, CircuitTick.circuitRun n (initial r) = run table n (initial r)) ∧
    (∀ n d tape, run table n (initial r) = some (.inr (d, tape)) ∨
      CircuitTick.circuitRun n (initial r) = some (.inr (d, tape)) →
      d = true ∧ observation tape = some (accept r.context r.subject r.declared r.evidence)) :=
  run_correct_at fixedProgram (pack r) _ (computes r)

/-- The same finite outer budget and terminal tape work for the table and its circuit. -/
theorem run_witness (r : Request) :
    ∃ n tape, run table n (initial r) = some (.inr (true, tape)) ∧
      CircuitTick.circuitRun n (initial r) = some (.inr (true, tape)) ∧
      observation tape = some (accept r.context r.subject r.declared r.evidence) :=
  run_witness_at fixedProgram (pack r) _ (computes r)

end D5.S3.Quantum.Algebra.AffineWalsh.TypedSKSixStateAcceptance
