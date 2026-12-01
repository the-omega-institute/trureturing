-- The criterion is from 0fff9c3e13e19637e9ec6caaa1906cb8f567a532
-- D5/S3/Zeros/GRH/New/Endgame/OneSidedCriterion.lean
-- Upstream https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Endgame/OneSidedCriterion.lean
-- Apache-2.0 license and attribution in docs/reports/third-party/grh-lean/.
-- Original declaration SHA-256 2d8266b4f4dafe24aeb4741c03c6b1f569447abcf5bb21eec83406e8640b1df5.
-- Copy to D5/S3/Zeros/GRH/New/Endgame/CompactSelectorBaseline6b0d34b7.lean and build with the scoped make lean target.
-- COMPACT_SELECTOR_BASELINE_JSON optionally records the summary as JSON.
import D5.S3.Zeros.GRH
import D5.S3.Zeros.GRH.New.Endgame.PrimeError
import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.ZeroFreeTwist

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.mathlibStandardSet false

open Complex Filter Nat Real Set MeasureTheory Topology

lemma entireL_ne_zero_of_primeError_le_compactBaseline6b0d34b7 {M} [NeZero M] {a : ZMod M} {β} (hβ : 1 / 2 < β)
  (ha : IsUnit a) (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧ ∀ᶠ x in atTop, primeError
  d M x ≤ x ^ (β - 1)) ρ (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by
  let ⟨d, e, hZ⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha (by grind)
  use by_cases (entireL_ne_zero χ) (flip ?_ (((h d e).1.elim isPolar_primeError).landau (by bound)
    (le_total · 1 |>.rec ?_ ?_) (.mono (tendsto_exp_atTop (h d e).2) (by simp [exp_mul, mul_comm]))
    hρ)) <;> simp +contextual (maxDischargeDepth := 3) [le_of_lt, div_re,
    (tendsto_sub_mul_logDeriv_entireL _).1.2, *, normSq, entireL_ne_zero, (hβ.trans hρ).trans',
    ← cast_sum, tendsto_sub_mul_logDeriv_entireL, ne_of_apply_ne re, ne_of_gt]; bound

-- The declaration dependencies match FrozenDependencies.lean and
-- CompiledAxioms.lean: types, opaque values, literals, constructors and recursor rules.
namespace CompactSelectorBaselineMeasurement6b0d34b7
open Lean Elab Command Meta

def oldName : Name := `entireL_ne_zero_of_primeError_le
def candidateName : Name := `entireL_ne_zero_of_primeError_le_compactBaseline6b0d34b7
def rootName : Name := `riemannHypothesis

def literalTypes (expression : Expr) : Array Name := Id.run do
  let mut result := #[]
  if (expression.find? (· matches .lit (.natVal _))).isSome then
    result := result.push `Nat
  if (expression.find? (· matches .lit (.strVal _))).isSome then
    result := result.push `String
  return result

def deps (info : ConstantInfo) : Array Name :=
  let value := info.value? (allowOpaque := true)
  let direct := info.type.getUsedConstants ++
    (value.map Expr.getUsedConstants).getD #[]
  let literals := literalTypes info.type ++ (value.map literalTypes).getD #[]
  direct ++ literals ++ match info with
  | .inductInfo v => v.ctors.toArray
  | .ctorInfo v => #[v.induct]
  | .recInfo v => v.all.toArray ++ v.rules.foldl (init := #[]) fun ds rule =>
      ds.push rule.ctor ++ rule.rhs.getUsedConstants ++ literalTypes rule.rhs
  | _ => #[]

def owner (env : Environment) (modules : Array Name) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => modules[idx.toNat]!
  | none => env.mainModule

def isProject (m : Name) : Bool := m.getRoot == `D5

structure Closure where
  project : Array (Name × Name)
  boundary : Array (Name × Name)
  incoming : NameSet

-- Inspect every edge out of a reached D5 declaration. The imported module DAG
-- is checked below to ensure external modules cannot return to D5.
def walk (env : Environment) (modules : Array Name) (kernel : Lean.Kernel.Environment)
    (substitute : Bool) : IO Closure := do
  let mut pending : Array (Name × Name) := #[(Name.anonymous, rootName)]
  let mut seen : NameSet := {}
  let mut project := #[]
  let mut boundary := #[]
  let mut incoming : NameSet := {}
  while !pending.isEmpty do
    let (parent, target) := pending.back!
    pending := pending.pop
    if target == oldName then
      incoming := incoming.insert parent
    let n := if substitute && target == oldName then candidateName else target
    if seen.contains n then continue
    seen := seen.insert n
    let some info := kernel.find? n
      | throw <| IO.userError s!"Missing constant on edge {parent} -> {target} (resolved {n})"
    let m := owner env modules n
    if !isProject m then
      boundary := boundary.push (n, m)
      continue
    if info.isTheorem && (info.value? (allowOpaque := true)).isNone then
      throw <| IO.userError s!"Missing theorem value on edge {parent} -> {n}"
    project := project.push (n, m)
    for dependency in deps info do
      pending := pending.push (n, dependency)
  return ⟨project, boundary, incoming⟩

def names (ns : NameSet) : Array String :=
  (ns.toArray.map Name.toString).qsort (· < ·)

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kernel := env.checked.get
  let modules := env.allImportedModuleNames
  for root in #[rootName, oldName, candidateName] do
    let some info := kernel.find? root | throwError "Missing checked declaration {root}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing checked value of {root}"
    logInfo m!"CLOSURE_DECL {root} owner={owner env modules root} valueConstants={value.getUsedConstants.size}"
    if value.getUsedConstants.isEmpty then
      throwError "Unexpected empty value dependencies of {root}"
    if root == rootName then
      logInfo m!"RH_DIRECT_VALUE {value.getUsedConstants}"
  let original := (kernel.find? oldName).get!
  let candidate := (kernel.find? candidateName).get!
  unless original.levelParams == candidate.levelParams do
    throwError "Different universe parameter lists"
  let selectorName := `exists_entireL_quadTwist_ne_zero
  let selectorModule := `D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.ZeroFreeTwist
  unless (candidate.value? (allowOpaque := true)).any (fun value =>
      value.getUsedConstants.contains selectorName) && owner env modules selectorName == selectorModule do
    throwError "The compiled scratch proof lacks the original ZeroFreeTwist selector call"
  let sameType ← liftTermElabM <| withTransparency .all <| isDefEq original.type candidate.type
  unless sameType do
    throwError "Candidate type is not definitionally equal to original"
  logInfo m!"CLOSURE_TYPE_DEFEQ true structuralEquality={original.type == candidate.type} levels={original.levelParams}"
  let mut externalModules : Nat := 0
  for i in [:modules.size] do
    let m := modules[i]!
    if !isProject m then
      externalModules := externalModules + 1
      let data := env.header.moduleData[i]!
      for imp in data.imports do
        if isProject imp.module then
          throwError "External module {m} imports project module {imp.module}"
  logInfo m!"CLOSURE_EXTERNAL_IMPORTS_CHECKED {externalModules}"
  let actual ← liftIO <| walk env modules kernel false
  let counterfactual ← liftIO <| walk env modules kernel true
  unless actual.project.any (fun (n, _) => n == oldName) &&
      counterfactual.project.any (fun (n, _) => n == candidateName) &&
      !(counterfactual.project.any (fun (n, _) => n == oldName)) &&
      names actual.incoming == #["New.grh"] && names actual.incoming == names counterfactual.incoming do
    throwError "Substituted edge not reached as expected actual={names actual.incoming} cf={names counterfactual.incoming}"
  unless !(actual.project.any (fun (_, m) => m == env.mainModule)) do
    throwError "Actual path unexpectedly reaches scratch declarations"
  let actualNames := actual.project.foldl (init := ({} : NameSet)) fun ns (n, _) => ns.insert n
  let common := counterfactual.project.countP (fun (n, _) => actualNames.contains n)
  let result := Json.mkObj [
    ("current", toJson actual.project.size),
    ("compact_baseline", toJson counterfactual.project.size),
    ("common", toJson common),
    ("current_external_boundary", toJson actual.boundary.size),
    ("compact_external_boundary", toJson counterfactual.boundary.size),
    ("compact_scratch_declarations",
      toJson (counterfactual.project.countP (fun (_, m) => m == env.mainModule))),
    ("incoming_parents", toJson (names actual.incoming)),
    ("selector", toJson selectorName.toString),
    ("selector_module", toJson selectorModule.toString),
    ("external_modules_checked_for_project_imports", toJson externalModules),
    ("type_defeq", toJson sameType),
    ("type_structural_eq", toJson (original.type == candidate.type)),
    ("universe_parameters", toJson (original.levelParams.map Name.toString)),
    ("scratch_module", toJson env.mainModule.toString)]
  if let some output ← liftIO <| IO.getEnv "COMPACT_SELECTOR_BASELINE_JSON" then
    liftIO <| IO.FS.writeFile output (result.pretty ++ "\n")
  logInfo m!"COMPACT_SELECTOR_BASELINE {result.compress}"

end CompactSelectorBaselineMeasurement6b0d34b7

#print axioms riemannHypothesis
#print axioms entireL_ne_zero_of_primeError_le_compactBaseline6b0d34b7
