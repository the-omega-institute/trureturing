/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/ActualLeechJointIsingC2
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joint cyclic reduction for the actual Leech odd relative C2 quotient. -/

import D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechJointIsingC2Action
import Mathlib.Data.Finset.NoncommProd

/-! Exact reduction of joint negative-mode words on each common highest-weight vector. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechJointIsingC2

open ActualLeechIsingFrame (AxisIndex)
open scoped NormFourAxisRelativeC2

local notation "X" => fun p : AxisIndex => quotientMode p (-2) (by decide)
local notation "Y" => fun p : AxisIndex => quotientMode p (-1) (by decide)

abbrev Exponents := AxisIndex → Fin 3 × Fin 2

private def factor (e : Exponents) (p : AxisIndex) : Module.End ℂ Q :=
  (X p) ^ (e p).1.val * (Y p) ^ (e p).2.val

private theorem mode_commutes_factor (p : AxisIndex) (n : ℤ) (hn : n ≤ -1)
    (e : Exponents) (q : AxisIndex) : Commute (quotientMode p n hn) (factor e q) :=
  ((quotientModes_commute p q n (-2) hn (by decide)).pow_right _).mul_right
    ((quotientModes_commute p q n (-1) hn (by decide)).pow_right _)

private theorem factor_commute (e : Exponents) (p q : AxisIndex) :
    Commute (factor e p) (factor e q) :=
  ((mode_commutes_factor p (-2) (by decide) e q).pow_left _).mul_left
    ((mode_commutes_factor p (-1) (by decide) e q).pow_left _)

private def product (e : Exponents) (s : Finset AxisIndex) : Module.End ℂ Q :=
  s.noncommProd (factor e) fun p _ q _ _ => factor_commute e p q

/-- The quotient class obtained by independently choosing one exponent pair per axis. -/
def representative (v : LeechOdd) (e : Exponents) : Q :=
  product e Finset.univ (oddClass v)

theorem axis_count : Fintype.card AxisIndex = 48 := by decide

theorem exponent_family_count : Fintype.card Exponents = 6 ^ 48 := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, axis_count]

/-- The first letter acts outermost. The letter `(p, k)` denotes `Lₚ(-k-1)`. -/
def negativeWord (v : LeechOdd) (w : List (AxisIndex × ℕ)) : LeechOdd :=
  ((w.map fun a => oddMode a.1 (-(a.2 : ℤ) - 1)).prod) v

private def quotientWord (w : List (AxisIndex × ℕ)) : Module.End ℂ Q :=
  (w.map fun a => quotientMode a.1 (-(a.2 : ℤ) - 1) (by omega)).prod

private theorem negativeWord_class (v : LeechOdd) (w : List (AxisIndex × ℕ)) :
    oddClass (negativeWord v w) = quotientWord w (oddClass v) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [negativeWord, quotientWord, List.map_cons, List.prod_cons, Module.End.mul_apply]
    change oddClass (oddMode a.1 (-(a.2 : ℤ) - 1) (negativeWord v w)) =
      quotientMode a.1 (-(a.2 : ℤ) - 1) (by omega) (quotientWord w (oddClass v))
    rw [← ih, quotientMode_oddClass]

private theorem representative_zero_exponents (v : LeechOdd) :
    representative v (fun _ => (0, 0)) = oddClass v := by
  have hprod : product (fun _ => (0, 0)) Finset.univ = (1 : Module.End ℂ Q) := by
    calc
      product (fun _ => (0, 0)) Finset.univ =
          (1 : Module.End ℂ Q) ^ (Finset.univ : Finset AxisIndex).card :=
        Finset.noncommProd_eq_pow_card Finset.univ (factor (fun _ => (0, 0))) _ 1
          (fun p _ => by simp only [factor, Fin.val_zero, pow_zero, mul_one])
      _ = 1 := one_pow _
  rw [representative, hprod, Module.End.one_apply]

private theorem product_split (e : Exponents) (p : AxisIndex) :
    product e Finset.univ = product e (Finset.univ.erase p) * factor e p :=
  (Finset.noncommProd_erase_mul _ (Finset.mem_univ p) _ _).symm

private theorem apply_representative_update (v : LeechOdd) (e : Exponents) (p : AxisIndex)
    (n : ℤ) (hn : n ≤ -1) (ij : Fin 3 × Fin 2) (c : ℂ)
    (h : quotientMode p n hn (factor e p (oddClass v)) =
      c • factor (Function.update e p ij) p (oddClass v)) :
    quotientMode p n hn (representative v e) =
      c • representative v (Function.update e p ij) := by
  have hcomm : Commute (quotientMode p n hn) (product e (Finset.univ.erase p)) :=
    Finset.noncommProd_commute _ _ _ _ (fun q _ => mode_commutes_factor p n hn e q)
  have hprod : product e (Finset.univ.erase p) =
      product (Function.update e p ij) (Finset.univ.erase p) := by
    unfold product
    apply Finset.noncommProd_congr rfl
    intro q hq
    simp [factor, Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  unfold representative
  rw [product_split e p, product_split (Function.update e p ij) p]
  simp only [Module.End.mul_apply]
  rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, h, map_smul, hprod]

private theorem step_representative (v : LeechOdd) (c : AxisIndex → ℂ)
    (h : ∀ p, (Y p) ((Y p) (oddClass v)) = c p • (X p) (oddClass v))
    (p : AxisIndex) (k : ℕ) (e : Exponents) :
    ∃ d : ℂ, ∃ f : Exponents,
      quotientMode p (-(k : ℤ) - 1) (by omega) (representative v e) =
        d • representative v f := by
  have hc := quotientMode_cube p
  have hYX := quotientModes_commute p p (-1) (-2) (by decide) (by decide)
  let i := (e p).1
  let j := (e p).2
  by_cases hk : k = 0
  · subst k
    change ∃ d : ℂ, ∃ f : Exponents, (Y p) (representative v e) = d • representative v f
    have move (z : Q) : (Y p) (((X p) ^ i.val) z) = ((X p) ^ i.val) ((Y p) z) :=
      LinearMap.congr_fun (hYX.pow_right i.val).eq z
    by_cases hj : j.val = 0
    · refine ⟨1, Function.update e p (i, 1), apply_representative_update v e p (-1)
        (by decide) (i, 1) 1 ?_⟩
      simp only [factor, Function.update_self, Module.End.mul_apply, one_smul]
      change (Y p) (((X p) ^ i.val) (((Y p) ^ j.val) (oddClass v))) =
        ((X p) ^ i.val) (((Y p) ^ (1 : Fin 2).val) (oddClass v))
      rw [move, hj, pow_zero, Module.End.one_apply]
      simp
    · have hj' : j.val = 1 := by have := j.isLt; omega
      have hlocal : (Y p) (factor e p (oddClass v)) =
          c p • ((X p) ^ (i.val + 1)) (oddClass v) := by
        change (Y p) (((X p) ^ i.val) (((Y p) ^ j.val) (oddClass v))) = _
        rw [move, hj', pow_one, h, map_smul, pow_succ, Module.End.mul_apply]
      by_cases hi : i.val + 1 = 3
      · refine ⟨0, e, ?_⟩
        have hu := apply_representative_update v e p (-1) (by decide) (e p) 0
          (by rw [hlocal, hi, hc, LinearMap.zero_apply, smul_zero, zero_smul])
        simpa only [zero_smul] using hu
      · let i' : Fin 3 := ⟨i.val + 1, by have := i.isLt; omega⟩
        refine ⟨c p, Function.update e p (i', 0), apply_representative_update v e p (-1)
          (by decide) (i', 0) (c p) ?_⟩
        simpa only [factor, Function.update_self, Module.End.mul_apply, Fin.val_zero,
          pow_zero, Module.End.one_apply, i'] using hlocal
  · by_cases hk' : k = 1
    · subst k
      change ∃ d : ℂ, ∃ f : Exponents, (X p) (representative v e) = d • representative v f
      have hlocal : (X p) (factor e p (oddClass v)) =
          ((X p) ^ (i.val + 1)) (((Y p) ^ j.val) (oddClass v)) := by
        change (X p) (((X p) ^ i.val) (((Y p) ^ j.val) (oddClass v))) = _
        rw [pow_succ', Module.End.mul_apply]
      by_cases hi : i.val + 1 = 3
      · refine ⟨0, e, ?_⟩
        have hu := apply_representative_update v e p (-2) (by decide) (e p) 0
          (by rw [hlocal, hi, hc, LinearMap.zero_apply, zero_smul])
        simpa only [zero_smul] using hu
      · let i' : Fin 3 := ⟨i.val + 1, by have := i.isLt; omega⟩
        refine ⟨1, Function.update e p (i', j), apply_representative_update v e p (-2)
          (by decide) (i', j) 1 ?_⟩
        simpa only [factor, Function.update_self, Module.End.mul_apply, one_smul, i'] using hlocal
    · exact ⟨0, e, by rw [quotientMode_eq_zero p _ (by omega), LinearMap.zero_apply, zero_smul]⟩

/-- Every actual joint word is a scalar multiple of one of the bounded representatives.
The quadratic relations are required only on the chosen cyclic vector. -/
theorem negativeWord_reduce (v : LeechOdd) (h : AxisIndex → ℂ)
    (hlabel : ∀ p, h p = 0 ∨ h p = 1/2 ∨ h p = 1/16)
    (hweight : ∀ p, oddMode p 0 v = h p • v)
    (hpos : ∀ p n, 0 < n → oddMode p n v = 0)
    (w : List (AxisIndex × ℕ)) :
    ∃ d : ℂ, ∃ e : Exponents, oddClass (negativeWord v w) = d • representative v e := by
  let c (p : AxisIndex) : ℂ := if h p = 0 then 0 else (4 * h p + 2) / 3
  have hq (p : AxisIndex) : (Y p) ((Y p) (oddClass v)) = c p • (X p) (oddClass v) := by
    simp only [quotientMode_oddClass]
    exact (congrArg oddClass
      (odd_highest_weight_square p v (h p) (hlabel p) (hweight p) (hpos p))).trans
        (oddClass.map_smul (c p) (oddMode p (-2) v))
  rw [negativeWord_class]
  induction w with
  | nil =>
    refine ⟨1, fun _ => (0, 0), ?_⟩
    rw [representative_zero_exponents, one_smul]
    rfl
  | cons a w ih =>
    obtain ⟨d, e, he⟩ := ih
    obtain ⟨d', e', he'⟩ := step_representative v c hq a.1 a.2 e
    refine ⟨d * d', e', ?_⟩
    change quotientMode a.1 (-(a.2 : ℤ) - 1) (by omega) (quotientWord w (oddClass v)) = _
    rw [he, map_smul, he', smul_smul]

private theorem representative_is_word (v : LeechOdd) (e : Exponents) :
    ∃ w, oddClass (negativeWord v w) = representative v e := by
  have h : ∃ w, quotientWord w = product e Finset.univ := by
    unfold product
    apply Finset.noncommProd_induction _ _ _ (fun f => ∃ w, quotientWord w = f)
    · rintro _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
      exact ⟨w ++ w', by simp only [quotientWord, List.map_append, List.prod_append]⟩
    · exact ⟨[], rfl⟩
    · intro p _
      refine ⟨List.replicate (e p).1.val (p, 1) ++ List.replicate (e p).2.val (p, 0), ?_⟩
      simp only [quotientWord, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, factor]
      rfl
  obtain ⟨w, hw⟩ := h
  exact ⟨w, by rw [negativeWord_class, hw, representative]⟩

/-- The image of the actual joint negative-mode cyclic span equals the span of the
bounded representative family. This is a theorem about a single cyclic vector. -/
theorem joint_cyclic_image_span (v : LeechOdd) (h : AxisIndex → ℂ)
    (hlabel : ∀ p, h p = 0 ∨ h p = 1/2 ∨ h p = 1/16)
    (hweight : ∀ p, oddMode p 0 v = h p • v)
    (hpos : ∀ p n, 0 < n → oddMode p n v = 0) :
    (Submodule.span ℂ (Set.range (negativeWord v))).map oddClass =
      Submodule.span ℂ (Set.range (representative v)) := by
  rw [Submodule.map_span]
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    obtain ⟨d, e, he⟩ := negativeWord_reduce v h hlabel hweight hpos w
    rw [he]
    exact Submodule.smul_mem _ d (Submodule.subset_span ⟨e, rfl⟩)
  · rintro _ ⟨e, rfl⟩
    obtain ⟨w, hw⟩ := representative_is_word v e
    exact Submodule.subset_span ⟨_, ⟨w, rfl⟩, hw⟩

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechJointIsingC2


run_cmd do
  let modules := (← Lean.getEnv).allImportedModuleNames
  let forbidden := modules.filter fun name =>
    let leaf := name.toString.splitOn "." |>.getLast!
    leaf.startsWith "OriginalOrbifoldIsingNull" ||
      leaf == "OriginalOrbifoldJacobi" || leaf == "OriginalOrbifoldVertexAlgebra"
  unless forbidden.isEmpty do
    throwError "Unexpected orbifold modules: {forbidden}"
  Lean.logInfo m!"Checked {modules.size} imported modules for the joint cyclic C₂ span"

#print axioms D5.S3.VertexAlgebra.TwistedGround.Orbifold.ActualLeechJointIsingC2.joint_cyclic_image_span
