import D5.S3.HilbertOperators.Approximation.KyFanTriangle
import Mathlib.Analysis.InnerProductSpace.l2Space

open D5.S3.HilbertOperators.Approximation.MinMaxLowerBound
open D5.S3.HilbertOperators.Approximation.KyFanTriangle
open scoped InnerProductSpace
noncomputable section
universe u v

example {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (S T : E →L[ℂ] F) (k : ℕ) :
    ky_fan_gauge (S+T) k ≤ ky_fan_gauge S k + ky_fan_gauge T k := ky_fan_gauge_add_le S T k

example (S T : lp (fun _ : ULift.{u} ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ULift.{v} ℤ => ℂ) 2) (k : ℕ) :
    ky_fan_gauge (S+T) k ≤ ky_fan_gauge S k + ky_fan_gauge T k := ky_fan_gauge_add_le S T k

example {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) :
    ky_fan_gauge T 0 = 0 := by simp [ky_fan_gauge]

example (S T : EuclideanSpace ℂ (Fin 0) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    ky_fan_gauge (S+T) 7 ≤ ky_fan_gauge S 7 + ky_fan_gauge T 7 := ky_fan_gauge_add_le S T 7
example (S T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 0)) :
    ky_fan_gauge (S+T) 7 ≤ ky_fan_gauge S 7 + ky_fan_gauge T 7 := ky_fan_gauge_add_le S T 7
example (S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    ky_fan_gauge (S+T) 7 ≤ ky_fan_gauge S 7 + ky_fan_gauge T 7 := ky_fan_gauge_add_le S T 7
example (S T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    ky_fan_gauge (S+T) 7 ≤ ky_fan_gauge S 7 + ky_fan_gauge T 7 := ky_fan_gauge_add_le S T 7

example {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (T : E →L[ℂ] F) (n : ℕ) :
    approximation_number T n ≤ T.toLinearMap.singularValues n ∧
    T.toLinearMap.singularValues n ≤ approximation_number T n :=
  ⟨approximation_number_le_singular_value T n, singular_value_le_approximation_number T n⟩

example {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (n : ℕ) :
    ∃ v : Fin (n+1) → E, approximation_number T n <
      approximation_number (T ∘L (Submodule.span ℂ (Set.range v)).subtypeL) n + (1/3:ℝ) :=
  exists_finite_restriction_add_gt T n (1/3) (by norm_num)

private theorem a0_eq_norm {E : Type*} {F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) :
    approximation_number T 0 = ‖T‖ := by
  apply le_antisymm
  · simpa using approximation_number_le_error T (n := 0) (R := 0) (by simp [LinearMap.rank_zero])
  · letI : Nonempty {R : E →L[ℂ] F // R.rank ≤ (0 : Cardinal)} := ⟨⟨0, by simp [LinearMap.rank_zero]⟩⟩
    apply le_ciInf
    rintro ⟨R,hR⟩
    have h0 : R = 0 := by
      have hlinear : R.toLinearMap = 0 := by
        apply LinearMap.range_eq_bot.mp
        apply Submodule.rank_eq_zero.mp
        exact le_antisymm (by simpa using hR) (bot_le)
      ext x
      exact congrArg (fun f : E →ₗ[ℂ] F => f x) hlinear
    simp [h0]

private theorem a_rank_cutoff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (T : E →L[ℂ] F) (n : ℕ) (h : T.rank ≤ (n : Cardinal)) : approximation_number T n = 0 := by
  refine le_antisymm ?_ ?_
  · simpa using approximation_number_le_error T (R := T) h
  · letI : Nonempty {R : E →L[ℂ] F // R.rank ≤ (n : Cardinal)} := ⟨⟨0, by simp [LinearMap.rank_zero]⟩⟩
    exact le_ciInf fun _ => norm_nonneg _

private theorem rank_one_bound {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x : F) (y : E) :
    (InnerProductSpace.rankOne ℂ x y).rank ≤ (1 : Cardinal) := by
  by_cases hx : x = 0
  · simp [hx, LinearMap.rank_zero]
  by_cases hy : y = 0
  · simp [hy, LinearMap.rank_zero]
  exact (InnerProductSpace.rank_rankOne hx hy).le


-- Two complementary rank-one projections have zero second approximation number,
-- while their sum has second approximation number one.
example : ∃ S T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
    approximation_number S 1 = 0 ∧ approximation_number T 1 = 0 ∧
    approximation_number (S+T) 1 = 1 ∧ ky_fan_gauge S 2 = 1 ∧
    ky_fan_gauge T 2 = 1 ∧ ky_fan_gauge (S+T) 2 = 2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let S := InnerProductSpace.rankOne ℂ (b 0) (b 0)
  let T := InnerProductSpace.rankOne ℂ (b 1) (b 1)
  have hs : approximation_number S 1 = 0 := a_rank_cutoff S 1 (rank_one_bound _ _)
  have ht : approximation_number T 1 = 0 := a_rank_cutoff T 1 (rank_one_bound _ _)
  have hsum : S+T = ContinuousLinearMap.id ℂ _ := by
    simpa [S,T,Fin.sum_univ_two] using b.sum_rankOne_eq_id
  have hid : approximation_number (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) 1 = 1 := by
    apply le_antisymm
    · simpa using approximation_number_le_error (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)))
        (n := 1) (R := 0) (by simp [LinearMap.rank_zero])
    · apply lower_bound_of_lt_rank _ 1 ⊤
      · rw [_root_.rank_top, ← Module.finrank_eq_rank' ℂ (EuclideanSpace ℂ (Fin 2))]
        norm_num
      · intro x; simp
  refine ⟨S,T,hs,ht,by simpa [hsum] using hid,?_,?_,?_⟩
  · simp [ky_fan_gauge,Finset.sum_range_succ,a0_eq_norm,hs,S,b.orthonormal.norm_eq_one]
  · simp [ky_fan_gauge,Finset.sum_range_succ,a0_eq_norm,ht,T,b.orthonormal.norm_eq_one]
  · norm_num [ky_fan_gauge,Finset.sum_range_succ,a0_eq_norm,hsum,hid]

example : ∃ v : Fin 1 → ℂ, approximation_number (ContinuousLinearMap.id ℂ ℂ) 0 <
    approximation_number (ContinuousLinearMap.id ℂ ℂ ∘L (Submodule.span ℂ (Set.range v)).subtypeL) 0 + 1 :=
  exists_finite_restriction_add_gt _ 0 1 (by norm_num)
example : ∃ v : Fin 1 → ℂ, approximation_number (ContinuousLinearMap.id ℂ ℂ) 0 <
    approximation_number (ContinuousLinearMap.id ℂ ℂ ∘L (Submodule.span ℂ (Set.range v)).subtypeL) 0 + 2 :=
  exists_finite_restriction_add_gt _ 0 2 (by norm_num)
example : ∃ v : Fin 6 → ℂ, approximation_number (0 : ℂ →L[ℂ] ℂ) 5 <
    approximation_number ((0 : ℂ →L[ℂ] ℂ) ∘L (Submodule.span ℂ (Set.range v)).subtypeL) 5 + (1/3:ℝ) :=
  exists_finite_restriction_add_gt _ 5 (1/3) (by norm_num)

#check @ky_fan_gauge
#check @ky_fan_gauge_add_le
#print axioms ky_fan_gauge_add_le
#print axioms lower_bound_of_lt_rank
#print axioms approximation_number_eq_singular_value
#print axioms exists_finite_restriction_add_gt

open Lean in
private partial def selectedGaugePaths (e : Expr) (path : Array String) : Array (Array String) :=
  let here := if e.isAppOfArity
    `D5.S3.HilbertOperators.Approximation.KyFanTriangle.ky_fan_gauge 8 then #[path] else #[]
  here ++ match e with
  | .app f a => selectedGaugePaths f (path.push "fn") ++ selectedGaugePaths a (path.push "arg")
  | .forallE _ d b _ => selectedGaugePaths d (path.push "domain") ++ selectedGaugePaths b (path.push "body")
  | .lam _ d b _ => selectedGaugePaths d (path.push "domain") ++ selectedGaugePaths b (path.push "body")
  | .letE _ t v b _ => selectedGaugePaths t (path.push "type") ++ selectedGaugePaths v (path.push "value") ++ selectedGaugePaths b (path.push "body")
  | .mdata _ b => selectedGaugePaths b (path.push "body")
  | .proj _ _ b => selectedGaugePaths b (path.push "body")
  | _ => #[]

run_cmd do
  let env ← Lean.getEnv
  let some info := env.find? `D5.S3.HilbertOperators.Approximation.KyFanTriangle.ky_fan_gauge_add_le
    | throwError "missing native endpoint"
  Lean.logInfo m!"SOURCE_SELECTION_PATHS {Lean.toJson (selectedGaugePaths info.type #[])}"
  Lean.logInfo m!"SOURCE_UNIVERSES {info.levelParams}"

open Lean in
private partial def nativeProofClosure (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: ns =>
    if seen.contains n then nativeProofClosure env ns seen else
    let seen := seen.insert n
    let selected := n.toString.startsWith "D5." || n.toString.startsWith "_private.D5." ||
      n.toString.startsWith "ForTauCeti."
    if !selected then nativeProofClosure env ns seen else
    match env.find? n with
    | none => nativeProofClosure env ns seen
    | some ci =>
      let deps := ci.type.getUsedConstants ++
        ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
      nativeProofClosure env (deps.toList ++ ns) seen

run_cmd do
  let env ← Lean.getEnv
  let names := nativeProofClosure env
    [`D5.S3.HilbertOperators.Approximation.KyFanTriangle.ky_fan_gauge_add_le]
  let selected := names.toArray.filter fun n => n.toString.startsWith "D5." ||
    n.toString.startsWith "_private.D5." || n.toString.startsWith "ForTauCeti."
  let forbidden := names.toArray.filter fun n => ("SchurHorn".isPrefixOf n.toString || "ForTauCeti.Analysis.InnerProductSpace.SchurHorn".isPrefixOf n.toString) ||
    n.toString.startsWith "ForTauCeti.Analysis.InnerProductSpace.Singular.Subspace"
  Lean.logInfo m!"NATIVE_D5_PROOF_CLOSURE {Lean.toJson (selected.map fun n => n.toString)}"
  Lean.logInfo m!"FORBIDDEN_SUPPLIER_TRACE_CONSTANTS {Lean.toJson (forbidden.map fun n => n.toString)}"
