/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/IntegerSeparation
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp primitive height of an identifying probe. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations
import D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The smallest primitive integer direction separating all 64 native addresses. -/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes (primitive rationalProbe)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.Observations

set_option autoImplicit false

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation

/-- Native addresses have distinct output rays on this preparation. -/
def Separates (q : ℍ[ℚ]) : Prop :=
  ∀ p r : Address, sameProjectiveClass (endpoint q p) (endpoint q r) → p = r

instance (q : ℍ[ℚ]) : Decidable (Separates q) := by unfold Separates; infer_instance

def rationalUnit : ℍ[ℚ] := ⟨2/3, 2/3, 1/3, 0⟩

def outputOverlap (q : ℍ[ℚ]) (p r : Address) : ℚ :=
  ((star (endpoint q p)) * endpoint q r).re

private theorem scalar_mul_cycle (a b : ℍ[ℚ]) : (a*b).re = (b*a).re := by
  simp
  ring

private theorem label_unit_ax : ∀ a : Fin 8,
    star (trigram a) * trigram a = 1 := by decide +kernel

private theorem trigram_relative_identity : ∀ x y : Fin 8,
    sameProjectiveClass (star (trigram x) * trigram y) 1 → x = y := by
  decide +kernel

private theorem relative_label_present : ∀ x y : Fin 8,
    ∃ l : Side, sameProjectiveClass (star (trigram x) * trigram y) (projectiveHurwitz l) := by
  decide +kernel

private def relativeOverlap (l r : ℍ[ℚ]) : ℚ :=
  (star rationalUnit * l * rationalUnit * r).re

private theorem reduced_overlap_le :
    ∀ (labels : Side × Side), labels ≠ (.inl 0, .inl 0) →
      |relativeOverlap (projectiveHurwitz labels.1) (projectiveHurwitz labels.2)| ≤ 17/18 := by
  decide +kernel

private theorem reduce_overlap (p r : Address) :
    outputOverlap rationalUnit p r =
      relativeOverlap (star (trigram p.1) * trigram r.1) (star (trigram r.2) * trigram p.2) := by
  unfold outputOverlap endpoint probeOutput relativeOverlap
  unfold D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction.twoSided
  change (star (trigram p.1 * rationalUnit * star (trigram p.2)) *
    (trigram r.1 * rationalUnit * star (trigram r.2))).re = _
  rw [star_mul, star_mul, star_star]
  rw [show trigram p.2 * (star rationalUnit * star (trigram p.1)) *
      (trigram r.1 * rationalUnit * star (trigram r.2)) =
      trigram p.2 * (star rationalUnit * star (trigram p.1) *
        (trigram r.1 * rationalUnit * star (trigram r.2))) by simp only [mul_assoc]]
  rw [scalar_mul_cycle (trigram p.2)]
  simp only [mul_assoc]

private theorem relativeOverlap_congr {a b x y : ℍ[ℚ]}
    (hx : sameProjectiveClass a x) (hy : sameProjectiveClass b y) :
    |relativeOverlap a b| = |relativeOverlap x y| := by
  rcases of_decide_eq_true hx with hx | hx <;> rcases of_decide_eq_true hy with hy | hy <;>
    rw [hx,hy] <;>
    simp only [relativeOverlap, mul_neg, neg_mul, Quaternion.re_neg, neg_neg, abs_neg]

theorem rationalUnit_overlap (pair : Address × Address) (h : pair.1 ≠ pair.2) :
    |outputOverlap rationalUnit pair.1 pair.2| ≤ 17/18 := by
  obtain ⟨l,hl⟩ := relative_label_present pair.1.1 pair.2.1
  obtain ⟨r,hr⟩ := relative_label_present pair.2.2 pair.1.2
  have hnon : (l,r) ≠ ((.inl 0 : Side),(.inl 0 : Side)) := by
    intro he
    have hl' := congrArg Prod.fst he
    have hr' := congrArg Prod.snd he
    change l = .inl 0 at hl'
    change r = .inl 0 at hr'
    rw [hl'] at hl
    rw [hr'] at hr
    exact h (Prod.ext (trigram_relative_identity _ _ hl) (trigram_relative_identity _ _ hr).symm)
  rw [reduce_overlap, relativeOverlap_congr hl hr]
  exact reduced_overlap_le (l,r) hnon

theorem rationalUnit_overlap_attained :
    ∃ pair : Address × Address, pair.1 ≠ pair.2 ∧
      |outputOverlap rationalUnit pair.1 pair.2| = 17/18 := by
  refine ⟨((7,6),(6,4)), by decide, ?_⟩
  norm_num [outputOverlap, endpoint, trigramAddress, probeOutput, rationalUnit, projectiveHurwitz, trigram,
    D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction.twoSided,
    D5.S3.Quantum.AURICOmega.HurwitzChiralParity.doubledRotor,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

private theorem rationalUnit_norm :
    ∀ p : Address, Quaternion.normSq (endpoint rationalUnit p) = 1 := by
  decide +kernel

theorem rationalUnit_separates : Separates rationalUnit := by
  intro p r hp
  by_contra hn
  have h := rationalUnit_overlap (p,r) hn
  obtain hp | hp := of_decide_eq_true hp
  · unfold outputOverlap at h
    rw [hp, Quaternion.star_mul_self, rationalUnit_norm] at h
    norm_num at h
  · unfold outputOverlap at h
    rw [hp, star_neg, neg_mul, Quaternion.star_mul_self, rationalUnit_norm] at h
    norm_num at h


private def HasNonidentityMatch (q : ℍ[ℚ]) : Prop :=
  ∃ r : Side, r ≠ neutral ∧ ∃ l : Side,
    sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q)

private instance (q : ℍ[ℚ]) : Decidable (HasNonidentityMatch q) := by
  unfold HasNonidentityMatch
  infer_instance

private theorem sameClass_symm {a b : ℍ[ℚ]} (h : sameProjectiveClass a b) :
    sameProjectiveClass b a := by
  apply decide_eq_true
  rcases of_decide_eq_true h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,neg_neg])

private theorem sameClass_trans {a b c : ℍ[ℚ]} (h : sameProjectiveClass a b)
    (h' : sameProjectiveClass b c) : sameProjectiveClass a c := by
  apply decide_eq_true
  rcases of_decide_eq_true h with h | h <;> rcases of_decide_eq_true h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.trans h')
  · exact Or.inr (by rw [h,h'])
  · exact Or.inl (by rw [h,h',neg_neg])

private theorem relative_native_labels :
    ∀ k : Side, ∃ pair : Fin 8 × Fin 8,
      (k = neutral ↔ pair.1 = pair.2) ∧
      sameProjectiveClass (star (trigram pair.1) * trigram pair.2) (projectiveHurwitz k) := by
  decide +kernel

private theorem collision_of_common (q : ℍ[ℚ]) (h : HasNonidentityMatch q) :
    ∃ a b : Address, a ≠ b ∧ sameProjectiveClass (endpoint q a) (endpoint q b) := by
  obtain ⟨r,hr,l,hle⟩ := h
  obtain ⟨x,_,hx⟩ := relative_native_labels l
  obtain ⟨y,hy,hy'⟩ := relative_native_labels r
  refine ⟨(x.1,y.1),(x.2,y.2),?_,?_⟩
  · intro hn
    exact hr (hy.mpr (congrArg Prod.snd hn))
  apply (probe_fiber_iff q ((.inr x.1),(.inr y.1)) ((.inr x.2),(.inr y.2))).mpr
  have hl := projective_mul_transport 1 q hx
  have hr' := projective_mul_transport q 1 hy'
  simp only [one_mul] at hl
  simp only [mul_one] at hr'
  exact sameClass_trans hr' (sameClass_trans hle (sameClass_symm hl))

private def smallInt (a : Fin 5) : ℤ := (a.val : ℤ) - 2

private def smallProbe (a b c d : Fin 5) : ℍ[ℤ] :=
  ⟨smallInt a, smallInt b, smallInt c, smallInt d⟩

private theorem small_matches (a b : Fin 5) :
    ∀ t : Fin 5 × Fin 5, Quaternion.normSq (smallProbe a b t.1 t.2) ≤ 8 →
      HasNonidentityMatch (rationalProbe (smallProbe a b t.1 t.2)) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem coordinate_bound {a b c d : ℤ}
    (h : a^2+b^2+c^2+d^2 ≤ 8) : -2 ≤ a ∧ a ≤ 2 := by
  constructor <;> by_contra! hn
  · have h' : 0 ≤ (-a-3)^2 := sq_nonneg _
    nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
  · have h' : 0 ≤ (a-3)^2 := sq_nonneg _
    nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]

private theorem smallInt_covers {a : ℤ} (ha : -2 ≤ a ∧ a ≤ 2) :
    ∃ i : Fin 5, smallInt i = a := by
  let i : Fin 5 := ⟨(a+2).toNat,by omega⟩
  refine ⟨i,?_⟩
  change ((a+2).toNat : ℤ) - 2 = a
  omega

/-- Every integer probe below squared norm nine has an explicit projective collision. -/
theorem small_integer_collision (q : ℍ[ℤ]) (h : Quaternion.normSq q ≤ 8) :
    ∃ a b : Address, a ≠ b ∧ sameProjectiveClass
      (endpoint (rationalProbe q) a) (endpoint (rationalProbe q) b) := by
  rcases q with ⟨x,y,z,w⟩
  have hsum : x^2+y^2+z^2+w^2 ≤ 8 := by simpa [Quaternion.normSq_def, sq] using h
  obtain ⟨a,ha⟩ := smallInt_covers (coordinate_bound hsum)
  obtain ⟨b,hb⟩ := smallInt_covers
    (coordinate_bound (a := y) (b := x) (c := z) (d := w) (by linarith))
  obtain ⟨c,hc⟩ := smallInt_covers
    (coordinate_bound (a := z) (b := x) (c := y) (d := w) (by linarith))
  obtain ⟨d,hd⟩ := smallInt_covers
    (coordinate_bound (a := w) (b := x) (c := y) (d := z) (by linarith))
  have hh : smallProbe a b c d = ⟨x,y,z,w⟩ := Quaternion.ext _ _ ha hb hc hd
  rw [← hh] at h ⊢
  exact collision_of_common _ (small_matches a b (c,d) h)


private def integerDirection : ℍ[ℤ] := ⟨2,2,1,0⟩

private theorem integerDirection_primitive : primitive integerDirection := by
  intro d _ _ hc _
  exact isUnit_of_dvd_one hc

private theorem rationalUnit_scaled :
    rationalUnit = (1/3 : ℚ) • rationalProbe integerDirection := by
  ext <;> norm_num [rationalUnit, integerDirection, rationalProbe, Quaternion.re_smul, smul_eq_mul]

private theorem endpoint_smul (u : ℚ) (q : ℍ[ℚ]) (a : Address) :
    endpoint (u • q) a = u • endpoint q a := by
  simp only [endpoint, probeOutput,
    D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction.twoSided, mul_smul_comm, smul_mul_assoc]

private theorem integerDirection_separates : Separates (rationalProbe integerDirection) := by
  intro a b h
  apply rationalUnit_separates a b
  rw [rationalUnit_scaled, endpoint_smul, endpoint_smul]
  apply decide_eq_true
  rcases of_decide_eq_true h with h | h
  · exact Or.inl (congrArg ((1/3 : ℚ) • ·) h)
  · exact Or.inr (by rw [h, smul_neg])

/-- The least squared norm of a primitive integral direction that separates
every address is nine, attained by the direction with coordinates (2,2,1,0). -/
theorem sharp_identifying_integer_norm :
    IsLeast {n : ℤ | ∃ q : ℍ[ℤ], primitive q ∧ Quaternion.normSq q = n ∧
      Separates (rationalProbe q)} 9 := by
  constructor
  · exact ⟨integerDirection, integerDirection_primitive, by decide, integerDirection_separates⟩
  · rintro n ⟨q, _, hq, hsep⟩
    by_contra! hn
    have hsmall : Quaternion.normSq q ≤ 8 := by omega
    obtain ⟨a,b,hab,h⟩ := small_integer_collision q hsmall
    exact hab (hsep a b h)

/-- The squared fidelity maximum and minimum angle are attained by a pair of
distinct outputs of the normalized squared-norm-nine preparation. -/
theorem rationalUnit_gaps :
    IsGreatest {v : ℚ | ∃ a b : Address, a ≠ b ∧ (outputOverlap rationalUnit a b)^2 = v} (289/324) ∧
    IsLeast {v : ℝ | ∃ a b : Address, a ≠ b ∧ Real.arccos (|(outputOverlap rationalUnit a b : ℚ)| : ℚ) = v} (Real.arccos (17/18)) := by
  obtain ⟨⟨a,b⟩,hab,he⟩ := rationalUnit_overlap_attained
  have hq : |outputOverlap rationalUnit a b| = 17/18 := he
  constructor
  · constructor
    · refine ⟨a,b,hab,?_⟩
      rw [← sq_abs, hq]
      norm_num
    · rintro v ⟨c,d,hcd,rfl⟩
      rw [← sq_abs]
      have b := rationalUnit_overlap (c,d) hcd
      exact (pow_le_pow_left₀ (abs_nonneg _) b 2).trans_eq (by norm_num)
  · constructor
    · refine ⟨a,b,hab,?_⟩
      rw [hq]
      norm_num
    · rintro v ⟨c,d,hcd,rfl⟩
      apply Real.arccos_le_arccos
      have bound : |outputOverlap rationalUnit c d| ≤ 17/18 := rationalUnit_overlap (c,d) hcd
      calc
        (↑|outputOverlap rationalUnit c d| : ℝ) ≤ (↑(17/18 : ℚ) : ℝ) := Rat.cast_le.mpr bound
        _ = _ := by norm_num

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe.IntegerSeparation
