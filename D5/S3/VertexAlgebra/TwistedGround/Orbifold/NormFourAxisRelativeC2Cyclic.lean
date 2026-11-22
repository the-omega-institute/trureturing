/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Cyclic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite relative C2 spanning of a cyclic norm-four axis component. -/

import D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2Action
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.FixedSourceIsingHighestWeight

/-! Six representatives for the relative C₂ image of an actual axis cyclic span. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

open LatticeGeneratingFieldLocality (LatticeData Charge bilinear)
open HalfFock.LatticeHalfFockParityField (paritySpace)
open scoped VertexOperator

section LinearAlgebra

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A list entry `k` applies `L (-(k+1))`, with the first entry outermost. -/
def negativeWord (L : ℤ → Module.End ℂ V) (v : V) : List ℕ → V
  | [] => v
  | k :: w => L (-(k : ℤ) - 1) (negativeWord L v w)

/-- The six classes of `L(-2)^i L(-1)^j v`, for `i < 3` and `j < 2`. -/
def sixClasses (q : V →ₗ[ℂ] W) (L : ℤ → Module.End ℂ V) (v : V)
    (i : Fin 3 × Fin 2) : W :=
  q ((L (-2) ^ i.1.val) ((L (-1) ^ i.2.val) v))

private theorem negativeWord_replicate (L : ℤ → Module.End ℂ V) (v : V)
    (k n : ℕ) (w : List ℕ) :
    negativeWord L v (List.replicate n k ++ w) =
      (L (-(k : ℤ) - 1) ^ n) (negativeWord L v w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, negativeWord, ih,
      pow_succ', Module.End.mul_apply]

private theorem intertwine_pow (q : V →ₗ[ℂ] W) (A : Module.End ℂ V) (B : Module.End ℂ W)
    (h : ∀ m, B (q m) = q (A m)) (k : ℕ) (m : V) :
    (B ^ k) (q m) = q ((A ^ k) m) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, h]

private theorem cyclic_image_span_six_aux
    (q : V →ₗ[ℂ] W) (L : ℤ → Module.End ℂ V) (v : V)
    (X Y : Module.End ℂ W) (scalar : ℂ)
    (qX : ∀ m, X (q m) = q (L (-2) m)) (qY : ∀ m, Y (q m) = q (L (-1) m))
    (hzero : ∀ n : ℤ, n ≤ -3 → ∀ m, q (L n m) = 0)
    (hcube : X ^ 3 = 0) (hcomm : Commute Y X) (hnull : Y (Y (q v)) = scalar • X (q v)) :
    (Submodule.span ℂ (Set.range (negativeWord L v))).map q =
      Submodule.span ℂ (Set.range (sixClasses q L v)) := by
  let P := Submodule.span ℂ (Set.range (sixClasses q L v))
  have rep (i : Fin 3 × Fin 2) :
      sixClasses q L v i = (X ^ i.1.val) ((Y ^ i.2.val) (q v)) := by
    unfold sixClasses
    rw [intertwine_pow q (L (-1)) Y qY, intertwine_pow q (L (-2)) X qX]
  have gen (i : Fin 3 × Fin 2) : (X ^ i.1.val) ((Y ^ i.2.val) (q v)) ∈ P :=
    (rep i) ▸ Submodule.subset_span ⟨i, rfl⟩
  have stableX : P ≤ P.comap X := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change X (sixClasses q L v i) ∈ P
    rw [rep, ← Module.End.mul_apply, ← pow_succ']
    by_cases h : i.1.val + 1 = 3
    · rw [h, hcube, LinearMap.zero_apply]
      exact P.zero_mem
    · exact gen (⟨i.1.val + 1, by have := i.1.isLt; omega⟩, i.2)
  have stableY : P ≤ P.comap Y := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change Y (sixClasses q L v i) ∈ P
    have move (z : W) : Y ((X ^ i.1.val) z) = (X ^ i.1.val) (Y z) :=
      LinearMap.congr_fun (hcomm.pow_right i.1.val).eq z
    rw [rep, move]
    have hi := i.2.isLt
    rcases (show i.2.val = 0 ∨ i.2.val = 1 by omega) with h | h
    · rw [h, pow_zero, Module.End.one_apply]
      simpa only [Fin.val_one, pow_one] using gen (i.1, 1)
    · rw [h, pow_one, hnull, map_smul, ← Module.End.mul_apply,
        ← pow_succ, pow_succ', Module.End.mul_apply]
      have hz : (X ^ i.1.val) (q v) ∈ P := by
        simpa only [Fin.val_zero, pow_zero, Module.End.one_apply] using gen (i.1, 0)
      exact P.smul_mem _ (stableX hz)
  rw [Submodule.map_span]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    change q (negativeWord L v w) ∈ P
    induction w with
    | nil =>
      simpa only [negativeWord, Fin.val_zero, pow_zero, Module.End.one_apply] using gen (0, 0)
    | cons k w ih =>
      rcases k with _ | k
      · rw [negativeWord, show -(↑(0 : ℕ) : ℤ) - 1 = -1 by decide, ← qY]
        exact stableY ih
      rcases k with _ | k
      · rw [negativeWord, show -(↑(1 : ℕ) : ℤ) - 1 = -2 by decide, ← qX]
        exact stableX ih
      · rw [negativeWord, hzero _ (by omega)]
        exact P.zero_mem
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    let w₂ := List.replicate i.1.val 1
    let w₁ := List.replicate i.2.val 0
    refine ⟨negativeWord L v (w₂ ++ w₁), ⟨w₂ ++ w₁, rfl⟩, ?_⟩
    have h₂ := negativeWord_replicate L v 1 i.1.val w₁
    have h₁ := negativeWord_replicate L v 0 i.2.val []
    rw [List.append_nil] at h₁
    change q (negativeWord L v (w₂ ++ w₁)) = _
    rw [h₂, h₁]
    rfl

private theorem map_level_two (q : V →ₗ[ℂ] W) (L : ℤ → Module.End ℂ V) (v : V)
    (X Y : Module.End ℂ W) (scalar : ℂ)
    (qX : ∀ m, X (q m) = q (L (-2) m)) (qY : ∀ m, Y (q m) = q (L (-1) m))
    (hnull : L (-1) (L (-1) v) = scalar • L (-2) v) :
    Y (Y (q v)) = scalar • X (q v) := by
  rw [qY, qY, qX, hnull, map_smul]

end LinearAlgebra

variable {D : LatticeData} {hu : IsUnit D.G.det} {a : Charge D} {s : ℂ}

local notation "C" => relativeC2 D hu a s
local notation "π" => Submodule.mkQ (relativeC2 D hu a s)
local notation "L" => axisMode D hu a s

/-- The relative C₂ image of the actual negative-mode cyclic span has six representatives
whenever its generator satisfies the indicated level-two relation. -/
theorem cyclic_image_span_six (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (v : Odd D hu) (scalar : ℂ) (hnull : L (-1) (L (-1) v) = scalar • L (-2) v) :
    (Submodule.span ℂ (Set.range (negativeWord L v))).map π =
      Submodule.span ℂ (Set.range (sixClasses π L v)) := by
  let X : Module.End ℂ (Odd D hu ⧸ C) := quotientMode ha hs (-2) (by decide)
  let Y : Module.End ℂ (Odd D hu ⧸ C) := quotientMode ha hs (-1) (by decide)
  have qX (m : Odd D hu) : X (π m) = π (L (-2) m) := quotientMode_mk ha hs (-2) (by decide) m
  have qY (m : Odd D hu) : Y (π m) = π (L (-1) m) := quotientMode_mk ha hs (-1) (by decide) m
  have hz (n : ℤ) (hn : n ≤ -3) (m : Odd D hu) : π (L n m) = 0 :=
    axisMode_zero_mod ha hs n hn m
  have hc : X ^ 3 = 0 := quotientMode_cube ha hs
  have hYX : Commute Y X := quotientMode_commute ha hs
  have hq : Y (Y (π v)) = scalar • X (π v) :=
    @map_level_two (Odd D hu) (Odd D hu ⧸ C) (paritySpace D hu (-1)).addCommGroup
      (paritySpace D hu (-1)).module _ _ π L v X Y scalar qX qY hnull
  exact @cyclic_image_span_six_aux (Odd D hu) (Odd D hu ⧸ C)
    (paritySpace D hu (-1)).addCommGroup (paritySpace D hu (-1)).module _ _
    π L v X Y scalar qX qY hz hc hYX hq

section HighestWeight

variable (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)

private theorem level_two_rescale {V : Type*} [AddCommGroup V] [Module ℂ V]
    (x y : V) (c d : ℂ) (hcd : d * c = 1) (h : y = c • x) :
    x = d • y := by
  rw [h, smul_smul, hcd, one_smul]

include ha hs in
/-- The checked orbifold level-two relations on actual odd highest-weight vectors. -/
theorem odd_highest_weight_level_two (v : Odd D hu) (h : ℂ)
    (hlabel : h = 1/2 ∨ h = 1/16) (hweight : L 0 v = h • v)
    (hpositive : ∀ n : ℤ, 0 < n → L n v = 0) :
    L (-1) (L (-1) v) = ((4*h+2)/3) • L (-2) v := by
  rcases hlabel with hh | hh <;> subst h
  · have hv := FixedSourceIsing.highest_weight_half_level_two v ha hs hweight hpositive
    exact @level_two_rescale (Odd D hu) (paritySpace D hu (-1)).addCommGroup
      (paritySpace D hu (-1)).module _ _ (3/4) ((4*(1/2)+2)/3) (by norm_num) hv
  · have hv := FixedSourceIsing.highest_weight_sixteenth_level_two v ha hs hweight hpositive
    exact @level_two_rescale (Odd D hu) (paritySpace D hu (-1)).addCommGroup
      (paritySpace D hu (-1)).module _ _ (4/3) ((4*(1/16)+2)/3) (by norm_num) hv

include ha hs in
/-- The relative C₂ image of each actual odd highest-weight cyclic span at weight
one half or one sixteenth is spanned by the six listed classes. -/
theorem odd_highest_weight_span_six (v : Odd D hu) (h : ℂ)
    (hlabel : h = 1/2 ∨ h = 1/16) (hweight : L 0 v = h • v)
    (hpositive : ∀ n : ℤ, 0 < n → L n v = 0) :
    (Submodule.span ℂ (Set.range (negativeWord L v))).map π =
      Submodule.span ℂ (Set.range (sixClasses π L v)) :=
  cyclic_image_span_six ha hs v _
    (odd_highest_weight_level_two ha hs v h hlabel hweight hpositive)

end HighestWeight

#print axioms cyclic_image_span_six
#print axioms odd_highest_weight_level_two
#print axioms odd_highest_weight_span_six

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2
