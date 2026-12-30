/- GID: D5/S3/Geometry/AngularReadouts/FixedQueryCosinePairs
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FixedQueryCosinePairs
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform finite integer measurements of two projective cosine gates. -/

import D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Omega original.

A uniform product grid in a region of constant activity identifies a
quadratic branch of the sum of two clipped squared-cosine gates. -/

namespace D5.S3.Geometry.AngularReadouts.FixedQueryCosinePairs

open MvPolynomial ProjectiveCosineGates
open FixedQueryCosineCollision (LatticePoint embed)
open scoped RealInnerProductSpace LinearAlgebra.Projectivization BigOperators

noncomputable section

private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev Poly := MvPolynomial (Fin 4) ℝ

private def point (z : Fin 4 → ℝ) : V := WithLp.toLp 2 z

private theorem sum_sq (z : V) : (∑ i, z i^2) = ‖z‖^2 :=
  (EuclideanSpace.real_norm_sq_eq z).symm

private theorem inner_sum (u v : V) : ⟪u, v⟫ = ∑ i, u i * v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, Pi.star_apply, mul_comm]

private def quadratic (u : V) : Poly :=
  (∑ i, C (u i) * X i)^2 - C (1/8) * ∑ i, (X i)^2

private theorem eval_quadratic (u : V) (z : Fin 4 → ℝ) :
    eval z (quadratic u) = ⟪u, point z⟫^2 - ‖point z‖^2/8 := by
  simp only [quadratic, map_sub, map_pow, map_mul, eval_C, eval_X, eval_sum, inner_sum,
    ← sum_sq]
  change (∑ i, u i * z i)^2 - 1/8 * ∑ i, z i^2 =
    (∑ i, u i * z i)^2 - (∑ i, z i^2)/8
  ring

private theorem degree_quadratic (u : V) : (quadratic u).totalDegree ≤ 2 := by
  have linear : (∑ i : Fin 4, C (u i) * X i : Poly).totalDegree ≤ 1 := by
    apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp)
  have normTerm : (∑ i : Fin 4, X i ^ 2 : Poly).totalDegree ≤ 2 := by
    apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    simp
  apply (totalDegree_sub _ _).trans
  exact max_le ((totalDegree_pow _ _).trans (by omega))
    ((totalDegree_mul _ _).trans (by simpa using normTerm))

private theorem degree_add₂ {p q : Poly} (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2) :
    (p+q).totalDegree ≤ 2 :=
  (totalDegree_add _ _).trans (max_le hp hq)

private theorem branch_match (S : Fin 4 → Finset ℝ) (hS : ∀ i, (S i).card = 7)
    (p q r : Poly) (hp : p.totalDegree ≤ 2) (hq : q.totalDegree ≤ 2)
    (hr : r.totalDegree ≤ 2)
    (h : ∀ z : Fin 4 → ℝ, (∀ i, z i ∈ S i) →
      0 < eval z p ∧ eval z p = max 0 (eval z q) + max 0 (eval z r)) :
    p = q ∨ p = r ∨ p = q+r := by
  have degree (a b : Poly) (ha : a.totalDegree ≤ 2) (hb : b.totalDegree ≤ 2) :
      (a-b).totalDegree ≤ 2 := (totalDegree_sub _ _).trans (max_le ha hb)
  have htot : ((p-q)*(p-r)*(p-(q+r))).totalDegree ≤ 6 := by
    have e₁ := totalDegree_mul (p-q) (p-r)
    have e₂ := totalDegree_mul ((p-q)*(p-r)) (p-(q+r))
    have e₃ := degree p q hp hq
    have e₄ := degree p r hp hr
    have e₅ := degree p (q+r) hp (degree_add₂ hq hr)
    omega
  have zero := eq_zero_of_eval_zero_at_prod_finset ((p-q)*(p-r)*(p-(q+r))) S
    (fun i => by rw [hS]; exact (degreeOf_le_totalDegree _ _).trans_lt (by omega))
    (fun z hz => by
      obtain ⟨hpos, he⟩ := h z hz
      simp only [map_mul, map_sub, map_add]
      by_cases hq' : 0 ≤ eval z q <;> by_cases hr' : 0 ≤ eval z r
      · rw [max_eq_right hq', max_eq_right hr'] at he
        rw [he, sub_self, mul_zero]
      · rw [max_eq_right hq', max_eq_left (le_of_not_ge hr'), add_zero] at he
        rw [show eval z p-eval z q = 0 by linarith, zero_mul, zero_mul]
      · rw [max_eq_left (le_of_not_ge hq'), max_eq_right hr', zero_add] at he
        rw [show eval z p-eval z r = 0 by linarith, mul_zero, zero_mul]
      · rw [max_eq_left (le_of_not_ge hq'), max_eq_left (le_of_not_ge hr'), add_zero] at he
        linarith)
  rcases mul_eq_zero.mp zero with hz | hz
  · rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl (sub_eq_zero.mp hz)
    · exact Or.inr (Or.inl (sub_eq_zero.mp hz))
  · exact Or.inr (Or.inr (sub_eq_zero.mp hz))

private def axis (i : Fin 4) : V := EuclideanSpace.single i 1

private def trace (p : Poly) : ℝ := ∑ i, eval (axis i).ofLp p

private theorem trace_add (p q : Poly) : trace (p+q) = trace p + trace q := by
  simp only [trace, map_add, Finset.sum_add_distrib]

private theorem trace_quadratic (u : V) (hu : ‖u‖ = 1) : trace (quadratic u) = 1/2 := by
  have term (i : Fin 4) : eval (axis i).ofLp (quadratic u) = u i^2-1/8 := by
    have he : point (axis i).ofLp = axis i := rfl
    rw [eval_quadratic, he]
    have huv : ⟪u, axis i⟫ = u i := by rw [axis, EuclideanSpace.inner_single_right]; simp
    have hn : ‖axis i‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp [axis]
    rw [huv, hn]
  simp only [trace, term, Finset.sum_sub_distrib, sum_sq, hu, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num


private def castInt : ℤ ↪ ℝ := ⟨Int.cast, Int.cast_injective⟩

private def grid (v : V) (i : Fin 4) : Finset ℝ :=
  (Finset.Icc (round (28 * v i) - 3) (round (28 * v i) + 3)).map castInt

private theorem grid_card (v : V) (i : Fin 4) : (grid v i).card = 7 := by
  rw [grid, Finset.card_map, Int.card_Icc]
  have h : round (28 * v i) + 3 + 1 - (round (28 * v i) - 3) = 7 := by ring
  rw [h]
  rfl

private theorem grid_data (v : V) (hv : ‖v‖ = 1) (z : Fin 4 → ℝ)
    (hz : ∀ i, z i ∈ grid v i) :
    ∃ q : LatticePoint, embed q = point z ∧ (∀ i, |q.val i| ≤ 31) ∧
      ‖point z - (28 : ℝ) • v‖ ≤ 7 ∧ 21 ≤ ‖point z‖ ∧ ‖point z‖ ≤ 35 := by
  have choosing (i : Fin 4) :
      ∃ q : ℤ, (q : ℝ) = z i ∧
        round (28 * v i)-3 ≤ q ∧ q ≤ round (28 * v i)+3 := by
    obtain ⟨q, hq, eq⟩ := Finset.mem_map.mp (hz i)
    exact ⟨q, eq, (Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2⟩
  choose f hfe hlo hhi using choosing
  have hrd (i : Fin 4) := abs_le.mp (abs_sub_round (28 * v i))
  have hcoord (i : Fin 4) :
      |((point z - (28 : ℝ) • v : V) i)| ≤ 7/2 := by
    have hl : ((round (28 * v i) : ℤ) : ℝ)-3 ≤ (f i : ℝ) := by exact_mod_cast hlo i
    have hh : (f i : ℝ) ≤ ((round (28 * v i) : ℤ) : ℝ)+3 := by exact_mod_cast hhi i
    change |z i-28 * v i| ≤ 7/2
    rw [← hfe i]
    exact abs_le.mpr ⟨by linarith [(hrd i).2], by linarith [(hrd i).1]⟩
  have hnorm : ‖point z - (28 : ℝ) • v‖ ≤ 7 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin 4, (7/2 : ℝ)^2 := Finset.sum_le_sum fun i _ => by
        have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 (hcoord i)
        rwa [sq_abs] at h
      _ = _ := by norm_num
  have h28 : ‖(28 : ℝ) • v‖ = 28 := by norm_num [norm_smul, hv]
  have hlo' : 21 ≤ ‖point z‖ := by
    have h := norm_sub_norm_le ((28 : ℝ) • v) (point z)
    rw [h28, norm_sub_rev] at h
    linarith
  have hhi' : ‖point z‖ ≤ 35 := by
    have h := norm_sub_norm_le (point z) ((28 : ℝ) • v)
    rw [h28] at h
    linarith
  have hf : f ≠ 0 := by
    intro eq
    have hzero : point z = 0 := by
      ext i
      change z i = 0
      rw [← hfe i, eq]
      simp
    rw [hzero, norm_zero] at hlo'
    linarith
  refine ⟨⟨f,hf⟩, ?_, ?_, hnorm, hlo', hhi'⟩
  · ext i
    exact hfe i
  · intro i
    have hvcoord : |v i| ≤ 1 := by
      have hsq : v i^2 ≤ 1 := by
        rw [← one_pow 2, ← hv, ← sum_sq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
      exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1 (by simpa only [sq_abs, one_pow] using hsq)
    have hv' := abs_le.mp hvcoord
    have hl : (-29 : ℝ) < ((round (28 * v i) : ℤ) : ℝ) := by linarith [(hrd i).2, hv'.1]
    have hh : ((round (28 * v i) : ℤ) : ℝ) < 29 := by linarith [(hrd i).1, hv'.2]
    have hlow : (-29 : ℤ) < round (28 * v i) := by exact_mod_cast hl
    have hhigh : round (28 * v i) < (29 : ℤ) := by exact_mod_cast hh
    change |f i| ≤ 31
    exact abs_le.mpr ⟨by have := hlo i; omega, by have := hhi i; omega⟩

private theorem dot_error (u v z : V) (hu : ‖u‖ = 1)
    (he : ‖z - (28 : ℝ) • v‖ ≤ 7) :
    |⟪u,z⟫ - 28 * ⟪u,v⟫| ≤ 7 := by
  have h := abs_real_inner_le_norm u (z-(28 : ℝ) • v)
  rw [inner_sub_right, real_inner_smul_right, hu, one_mul] at h
  exact h.trans he

private theorem active_branch {u v z : V} (hu : ‖u‖ = 1)
    (hv : (7 : ℝ)/10 ≤ ⟪u,v⟫)
    (he : ‖z - (28 : ℝ) • v‖ ≤ 7) (hhi : ‖z‖ ≤ 35) :
    0 < ⟪u,z⟫^2 - ‖z‖^2/8 := by
  have habs := (abs_le.mp (dot_error u v z hu he)).1
  have hdot : (63 : ℝ)/5 ≤ ⟪u,z⟫ := by linarith
  have hl := (sq_le_sq₀ (by norm_num : 0 ≤ (63 : ℝ)/5)
    (by linarith : 0 ≤ ⟪u,z⟫)).2 hdot
  have hh := (sq_le_sq₀ (norm_nonneg z) (by norm_num)).2 hhi
  linarith only [hl, hh]

private theorem inactive_branch {u v z : V} (hu : ‖u‖ = 1)
    (hv : ⟪u,v⟫ = 0) (he : ‖z - (28 : ℝ) • v‖ ≤ 7) (hlo : 21 ≤ ‖z‖) :
    ⟪u,z⟫^2 - ‖z‖^2/8 ≤ 0 := by
  have habs := dot_error u v z hu he
  rw [hv, mul_zero, sub_zero] at habs
  have hdot := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).2 habs
  rw [sq_abs] at hdot
  have hn := (sq_le_sq₀ (by norm_num) (norm_nonneg z)).2 hlo
  linarith only [hdot, hn]

private theorem both_center {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : 0 ≤ ⟪a,b⟫) :
    ∃ v : V, ‖v‖ = 1 ∧ (7 : ℝ)/10 ≤ ⟪a,v⟫ ∧ (7 : ℝ)/10 ≤ ⟪b,v⟫ := by
  have hadd : ‖a+b‖^2 = 2+2*⟪a,b⟫ := by rw [norm_add_sq_real, ha, hb]; ring
  have hne : a+b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hadd
    nlinarith only [hadd, hc]
  let v := NormedSpace.normalize (a+b)
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize hne
  have hs : ‖a+b‖ • v = a+b := NormedSpace.norm_smul_normalize _
  have an : ‖a+b‖ * ⟪a,v⟫ = 1+⟪a,b⟫ := by
    rw [← real_inner_smul_right, hs, inner_add_right, real_inner_self_eq_norm_sq, ha, one_pow]
  have bn : ‖a+b‖ * ⟪b,v⟫ = 1+⟪a,b⟫ := by
    rw [← real_inner_smul_right, hs, inner_add_right, real_inner_self_eq_norm_sq, hb,
      one_pow, real_inner_comm a b, add_comm]
  have hn := norm_pos_iff.mpr hne
  have hhalf : (7 : ℝ)/5 ≤ ‖a+b‖ := by
    apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1
    nlinarith only [hadd, hc]
  refine ⟨v, hv, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hn
    have he : ‖a+b‖ * ((7 : ℝ)/10) ≤ ‖a+b‖^2/2 := by
      have h := mul_nonneg (sub_nonneg.mpr hhalf) hn.le
      nlinarith only [h]
    linarith only [he, hadd, an]
  · have he : ⟪a,v⟫ = ⟪b,v⟫ := mul_left_cancel₀ hn.ne' (an.trans bn.symm)
    rw [← he]
    apply le_of_mul_le_mul_left _ hn
    have h := mul_nonneg (sub_nonneg.mpr hhalf) hn.le
    nlinarith only [h, hadd, an]

private theorem inner_bound {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |⟪a,b⟫| ≤ 1 := by simpa only [ha, hb, mul_one] using abs_real_inner_le_norm a b

private theorem eq_or_neg_of_inner_sq {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ⟪a,b⟫^2 = 1) : a = b ∨ a = -b := by
  have h' : ⟪a,b⟫ = 1 ∨ ⟪a,b⟫ = -1 :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow _).symm)
  rcases h' with h' | h'
  · left
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs := norm_sub_sq_real a b
    rw [ha, hb, h'] at hs
    nlinarith only [hs, norm_nonneg (a-b)]
  · right
    apply eq_neg_of_add_eq_zero_left
    apply norm_eq_zero.mp
    have hs := norm_add_sq_real a b
    rw [ha, hb, h'] at hs
    nlinarith only [hs, norm_nonneg (a+b)]

private theorem pair_sum {a b c d : V} (he : quadratic a + quadratic b = quadratic c + quadratic d)
    (x : V) : ⟪a,x⟫^2+⟪b,x⟫^2 = ⟪c,x⟫^2+⟪d,x⟫^2 := by
  have h := congrArg (eval x.ofLp) he
  simp only [map_add, eval_quadratic] at h
  have hx : point x.ofLp = x := rfl
  rw [hx] at h
  linarith

private theorem single_eq {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (he : quadratic a = quadratic b) : a = b ∨ a = -b := by
  apply eq_or_neg_of_inner_sq ha hb
  have h := congrArg (eval a.ofLp) he
  simp only [eval_quadratic] at h
  have hp : point a.ofLp = a := rfl
  rw [hp, real_inner_self_eq_norm_sq, ha, real_inner_comm a b] at h
  linarith

private theorem pair_span {a b c d : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hdet : 1 - ⟪a,b⟫^2 ≠ 0)
    (he : quadratic a + quadratic b = quadratic c + quadratic d) :
    ∃ α β : ℝ, c = α • a + β • b := by
  let g := ⟪a,b⟫
  let α := (⟪a,c⟫-g*⟪b,c⟫)/(1-g^2)
  let β := (⟪b,c⟫-g*⟪a,c⟫)/(1-g^2)
  let r := c-(α • a+β • b)
  have hcross : ⟪b,a⟫ = g := real_inner_comm a b
  have ha' : ⟪a,a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hb' : ⟪b,b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hdet' : 1-g^2 ≠ 0 := hdet
  have hac : ⟪a,r⟫ = 0 := by
    dsimp only [r]
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      ha']
    change ⟪a,c⟫ - (α * 1 + β*g) = 0
    dsimp only [α, β]
    field_simp
    ring
  have hbc : ⟪b,r⟫ = 0 := by
    dsimp only [r]
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hcross, hb']
    dsimp only [α, β]
    field_simp
    ring
  have hc : ⟪c,r⟫ = 0 := by
    have h := pair_sum he r
    rw [hac, hbc] at h
    have hz : ⟪c,r⟫^2 = 0 := by nlinarith [sq_nonneg ⟪d,r⟫]
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 hz
  have hrr : ⟪r,r⟫ = 0 := by
    rw [show ⟪r,r⟫ = ⟪c-(α • a+β • b),r⟫ from rfl, inner_sub_left,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, hac, hbc, hc]
    ring
  exact ⟨α, β, sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hrr)⟩

private theorem coefficient_line {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    {α β : ℝ} (hn : ‖α • a+β • b‖ = 1)
    (hg : ⟪a,b⟫ ≠ 0) (hcoeff : α^2+β^2 = 1) : α = 0 ∨ β = 0 := by
  have hn' := norm_add_sq_real (α • a) (β • b)
  rw [hn, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ha, hb, mul_one,
    mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at hn'
  have hzero : α * β * ⟪a,b⟫ = 0 := by nlinarith only [hn', hcoeff]
  exact mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hg)

private def SignedEq (a b : V) : Prop := a = b ∨ a = -b

private theorem repeated_pair {a c d : V} (ha : ‖a‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (he : quadratic a + quadratic a = quadratic c + quadratic d) :
    SignedEq a c ∧ SignedEq a d := by
  have hc' := (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).2 (inner_bound ha hc)
  have hd' := (sq_le_sq₀ (abs_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).2 (inner_bound ha hd)
  rw [sq_abs, one_pow] at hc' hd'
  have h := pair_sum he a
  rw [real_inner_self_eq_norm_sq, ha, real_inner_comm a c, real_inner_comm a d] at h
  norm_num at h
  exact ⟨eq_or_neg_of_inner_sq ha hc (by nlinarith only [h, hc', hd']),
    eq_or_neg_of_inner_sq ha hd (by nlinarith only [h, hc', hd'])⟩

private theorem nonorthogonal_pair {a b c d : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hg : 0 < ⟪a,b⟫)
    (he : quadratic a + quadratic b = quadratic c + quadratic d) :
    (SignedEq a c ∧ SignedEq b d) ∨ (SignedEq a d ∧ SignedEq b c) := by
  let g := ⟪a,b⟫
  by_cases hdeg : 1-g^2 = 0
  · have hab : a = b := by
      rcases eq_or_neg_of_inner_sq ha hb (by linarith : g^2 = 1) with hab | hab
      · exact hab
      · exfalso
        have h : ⟪a,b⟫ = -1 := by
          rw [hab, inner_neg_left, real_inner_self_eq_norm_sq, hb, one_pow]
        linarith
    subst b
    exact Or.inl (repeated_pair ha hc hd he)
  obtain ⟨α, β, hce⟩ := pair_span ha hb hdeg he
  obtain ⟨γ, η, hde⟩ := pair_span ha hb hdeg (he.trans (add_comm _ _))
  let p := (1-g^2)⁻¹ • (a-g • b)
  let q := (1-g^2)⁻¹ • (b-g • a)
  have ha' : ⟪a,a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hb' : ⟪b,b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hcross : ⟪b,a⟫ = g := real_inner_comm a b
  have hap : ⟪a,p⟫ = 1 := by
    dsimp only [p]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, ha']
    change (1-g^2)⁻¹ * (1-g*g) = 1
    rw [← pow_two, inv_mul_cancel₀ hdeg]
  have hbq : ⟪b,q⟫ = 1 := by
    dsimp only [q]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hb', hcross,
      ← pow_two, inv_mul_cancel₀ hdeg]
  have hbp : ⟪b,p⟫ = 0 := by
    dsimp only [p]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hcross, hb']
    ring
  have haq : ⟪a,q⟫ = 0 := by
    dsimp only [q]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, ha']
    change (1-g^2)⁻¹*(g-g*1) = 0
    ring
  have hcp : ⟪c,p⟫ = α := by
    rw [hce, inner_add_left, real_inner_smul_left, real_inner_smul_left, hap, hbp]; ring
  have hcq : ⟪c,q⟫ = β := by
    rw [hce, inner_add_left, real_inner_smul_left, real_inner_smul_left, haq, hbq]; ring
  have hdp : ⟪d,p⟫ = γ := by
    rw [hde, inner_add_left, real_inner_smul_left, real_inner_smul_left, hap, hbp]; ring
  have hdq : ⟪d,q⟫ = η := by
    rw [hde, inner_add_left, real_inner_smul_left, real_inner_smul_left, haq, hbq]; ring
  have hrow₁ : α^2+γ^2 = 1 := by
    simpa [hap, hbp, hcp, hdp] using (pair_sum he p).symm
  have hrow₂ : β^2+η^2 = 1 := by
    simpa [haq, hbq, hcq, hdq] using (pair_sum he q).symm
  have hrow₃ : α*β+γ*η = 0 := by
    have h := pair_sum he (p+q)
    simp only [inner_add_right, hap, hbp, haq, hbq, hcp, hdp, hcq, hdq] at h
    nlinarith only [h, hrow₁, hrow₂]
  have hcol : α^2+β^2 = 1 := by
    have hdet₁ : (α*η-β*γ)^2 = 1 := by
      calc
        _ = (α^2+γ^2)*(β^2+η^2) - (α*β+γ*η)^2 := by ring
        _ = _ := by norm_num [hrow₁, hrow₂, hrow₃]
    calc
      α^2+β^2 = α^2*(β^2+η^2)+β^2*(α^2+γ^2) := by rw [hrow₁, hrow₂]; ring
      _ = (α*η-β*γ)^2 + 2*α*β*(α*β+γ*η) := by ring
      _ = 1 := by rw [hdet₁, hrow₃]; ring
  have heq (s : ℝ) (x y : V) (hxy : y = s • x) (hs : s^2 = 1) : SignedEq x y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (one_pow 2).symm) with h | h
    · left
      rw [hxy, h, one_smul]
    · right
      rw [hxy, h, neg_smul, one_smul, neg_neg]
  rw [hce] at hc
  rcases coefficient_line ha hb hc hg.ne' hcol with hα | hβ
  · have hβ' : β^2 = 1 := by simpa [hα] using hcol
    have hη : η = 0 := by rw [hβ'] at hrow₂; nlinarith only [hrow₂]
    have hγ' : γ^2 = 1 := by simpa [hα] using hrow₁
    right
    exact ⟨heq γ a d (by rw [hde, hη, zero_smul, add_zero]) hγ',
      heq β b c (by rw [hce, hα, zero_smul, zero_add]) hβ'⟩
  · have hα' : α^2 = 1 := by simpa [hβ] using hcol
    have hγ : γ = 0 := by rw [hα'] at hrow₁; nlinarith only [hrow₁]
    have hη' : η^2 = 1 := by simpa [hβ] using hrow₂
    left
    exact ⟨heq α a c (by rw [hce, hβ, zero_smul, add_zero]) hα',
      heq η b d (by rw [hde, hγ, zero_smul, zero_add]) hη'⟩

private theorem quadratic_neg (a : V) : quadratic (-a) = quadratic a := by
  have h (i : Fin 4) : (-a) i = -(a i) := rfl
  have hsum : (∑ i : Fin 4, C ((-a) i) * X i : Poly) = -(∑ i, C (a i) * X i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [h, map_neg, neg_mul]
  unfold quadratic
  rw [hsum, neg_sq]

private theorem signed_quadratic {a b : V} (h : SignedEq a b) : quadratic a = quadratic b := by
  rcases h with h | h
  · rw [h]
  · rw [h, quadratic_neg]

private theorem grid_match {a b c d v : V} (hv : ‖v‖ = 1)
    (p : Poly) (hp : p.totalDegree ≤ 2)
    (h : ∀ q : LatticePoint, embed q ≠ 0 → (∀ i, |q.val i| ≤ 31) →
      max 0 (eval (embed q).ofLp (quadratic a)) + max 0 (eval (embed q).ofLp (quadratic b)) =
      max 0 (eval (embed q).ofLp (quadratic c)) + max 0 (eval (embed q).ofLp (quadratic d)))
    (hlocal : ∀ z : V, ‖z-(28 : ℝ) • v‖ ≤ 7 → 21 ≤ ‖z‖ → ‖z‖ ≤ 35 →
      0 < eval z.ofLp p ∧
      eval z.ofLp p = max 0 (eval z.ofLp (quadratic a)) + max 0 (eval z.ofLp (quadratic b))) :
    p = quadratic c ∨ p = quadratic d ∨ p = quadratic c + quadratic d := by
  apply branch_match (grid v) (grid_card v) p _ _ hp (degree_quadratic _) (degree_quadratic _)
  intro z hz
  obtain ⟨q, hq, hbox, hdist, hlo, hhi⟩ := grid_data v hv z hz
  have ho := hlocal (point z) hdist hlo hhi
  have hne : embed q ≠ 0 := fun e => by rw [← hq, e, norm_zero] at hlo; linarith
  have hh := h q hne hbox
  rw [hq] at hh
  change _ = max 0 (eval z (quadratic c)) + max 0 (eval z (quadratic d)) at hh
  exact ⟨ho.1, ho.2.trans hh⟩

private theorem match_pair {a b c d : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (h : ∀ q : LatticePoint, embed q ≠ 0 → (∀ i, |q.val i| ≤ 31) →
      max 0 (eval (embed q).ofLp (quadratic a)) + max 0 (eval (embed q).ofLp (quadratic b)) =
      max 0 (eval (embed q).ofLp (quadratic c)) + max 0 (eval (embed q).ofLp (quadratic d))) :
    (SignedEq a c ∧ SignedEq b d) ∨ (SignedEq a d ∧ SignedEq b c) := by
  suffices core : ∀ (b : V), ‖b‖ = 1 → 0 ≤ ⟪a,b⟫ →
      ( ∀ q : LatticePoint, embed q ≠ 0 → (∀ i, |q.val i| ≤ 31) →
        max 0 (eval (embed q).ofLp (quadratic a)) + max 0 (eval (embed q).ofLp (quadratic b)) =
        max 0 (eval (embed q).ofLp (quadratic c)) + max 0 (eval (embed q).ofLp (quadratic d))) →
      (SignedEq a c ∧ SignedEq b d) ∨ (SignedEq a d ∧ SignedEq b c) by
    by_cases hn : 0 ≤ ⟪a,b⟫
    · exact core b hb hn h
    · have h' : 0 ≤ ⟪a,-b⟫ := by rw [inner_neg_right]; linarith
      have hs (x : V) : SignedEq (-b) x → SignedEq b x := by
        unfold SignedEq
        intro he
        rcases he with he | he
        · exact Or.inr (by rw [← he, neg_neg])
        · exact Or.inl (neg_inj.mp he)
      rcases core (-b) (by simpa only [norm_neg] using hb) h'
        (by simpa only [quadratic_neg] using h) with he | he
      · exact Or.inl ⟨he.1, hs d he.2⟩
      · exact Or.inr ⟨he.1, hs c he.2⟩
  intro b hb hgn h
  obtain ⟨v, hv, hav, hbv⟩ := both_center ha hb hgn
  have two := grid_match hv (quadratic a + quadratic b)
    (degree_add₂ (degree_quadratic a) (degree_quadratic b)) h (fun z he _ hhi => by
      have hza : point z.ofLp = z := rfl
      simp only [map_add, eval_quadratic, hza]
      have hpa := active_branch ha hav he hhi
      have hpb := active_branch hb hbv he hhi
      rw [max_eq_right hpa.le, max_eq_right hpb.le]
      exact ⟨add_pos hpa hpb, rfl⟩)
  have htr : trace (quadratic a + quadratic b) = 1 := by
    rw [trace_add, trace_quadratic a ha, trace_quadratic b hb]
    norm_num
  have he : quadratic a + quadratic b = quadratic c + quadratic d := by
    rcases two with he | he | he
    · rw [he, trace_quadratic c hc] at htr
      norm_num at htr
    · rw [he, trace_quadratic d hd] at htr
      norm_num at htr
    · exact he
  rcases hgn.eq_or_lt with hg | hg
  · have hv' : (7 : ℝ)/10 ≤ ⟪a,a⟫ := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    have hzero : ⟪b,a⟫ = 0 := (real_inner_comm a b).trans hg.symm
    have one := grid_match ha (quadratic a) (degree_quadratic a) h
      (fun z hes hlo hhi => by
        have hza : point z.ofLp = z := rfl
        simp only [eval_quadratic, hza]
        have hpa := active_branch ha hv' hes hhi
        have hpb := inactive_branch hb hzero hes hlo
        rw [max_eq_right hpa.le, max_eq_left hpb, add_zero]
        exact ⟨hpa, rfl⟩)
    rcases one with hca | hda | he'
    · left
      exact ⟨single_eq ha hc hca, single_eq hb hd (add_left_cancel (by rw [← hca] at he; exact he))⟩
    · right
      exact ⟨single_eq ha hd hda, single_eq hb hc (add_left_cancel (by rw [add_comm (quadratic c), ← hda] at he; exact he))⟩
    · have htr' := congrArg trace he'
      rw [trace_add, trace_quadratic a ha, trace_quadratic c hc, trace_quadratic d hd] at htr'
      norm_num at htr'
  · exact nonorthogonal_pair ha hb hc hd hg he

private def unitRep (p : ℙ ℝ V) : V := NormedSpace.normalize p.rep

private theorem unitRep_norm (p : ℙ ℝ V) : ‖unitRep p‖ = 1 :=
  NormedSpace.norm_normalize p.rep_nonzero

private theorem signed_ray {p q : ℙ ℝ V} (he : SignedEq (unitRep p) (unitRep q)) :
    p = q := by
  have eq (r : ℙ ℝ V) : r = Projectivization.mk ℝ (unitRep r)
      (fun h => r.rep_nonzero ((NormedSpace.normalize_eq_zero_iff _).1 h)) := by
    calc
      r = Projectivization.mk ℝ r.rep r.rep_nonzero := r.mk_rep.symm
      _ = _ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
        ⟨‖r.rep‖, NormedSpace.norm_smul_normalize _⟩
  rw [eq p, eq q]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
  rcases he with he | he
  · exact ⟨1, by rw [one_smul, he]⟩
  · exact ⟨-1, by rw [neg_smul, one_smul, he]⟩

private theorem eval_gate (k : ℙ ℝ V) (q : {x : V // x ≠ 0}) :
    ‖(q : V)‖^2 * gate (1/8) k q =
      max 0 (eval (q : V).ofLp (quadratic (unitRep k))) := by
  rw [eval_quadratic, gate_excess]
  change max 0 (⟪unitRep k,(q : V)⟫^2 - (1/8) * ‖(q : V)‖^2) =
    max 0 (⟪unitRep k,(q : V)⟫^2 - ‖(q : V)‖^2/8)
  congr 1
  ring

/-- Nonzero queries in the closed integer coordinate cube. -/
def InCube (radius : ℤ) (q : {x : V // x ≠ 0}) : Prop :=
  ∃ p : LatticePoint, embed p = q ∧ ∀ i, |p.val i| ≤ radius

private theorem recover_at_cube (radius : ℤ) (hr : 31 ≤ radius) (a b c d : ℙ ℝ V)
    (h : ∀ q, InCube radius q →
      gate (1/8) a q + gate (1/8) b q = gate (1/8) c q + gate (1/8) d q) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hobs (q : LatticePoint) (hn : embed q ≠ 0) (hq : ∀ i, |q.val i| ≤ 31) :
      max 0 (eval (embed q).ofLp (quadratic (unitRep a))) +
        max 0 (eval (embed q).ofLp (quadratic (unitRep b))) =
      max 0 (eval (embed q).ofLp (quadratic (unitRep c))) +
        max 0 (eval (embed q).ofLp (quadratic (unitRep d))) := by
    let q' : {x : V // x ≠ 0} := ⟨embed q, hn⟩
    have he := congrArg (fun t : ℝ => ‖(q' : V)‖^2 * t)
      (h q' ⟨q, rfl, fun i => (hq i).trans hr⟩)
    simp only [mul_add] at he
    rw [eval_gate a q', eval_gate b q', eval_gate c q', eval_gate d q'] at he
    exact he
  rcases match_pair (unitRep_norm a) (unitRep_norm b) (unitRep_norm c) (unitRep_norm d) hobs with e | e
  · exact Or.inl ⟨signed_ray e.1, signed_ray e.2⟩
  · exact Or.inr ⟨signed_ray e.1, signed_ray e.2⟩

private theorem cube_finite (radius : ℤ) : {q | InCube radius q}.Finite := by
  let N := (2*radius+1).toNat
  let decode (f : Fin 4 → Fin N) : V :=
    point fun i => (((f i).val : ℤ) - radius : ℤ)
  have finite := (Set.finite_range decode).preimage
    (f := (Subtype.val : {x : V // x ≠ 0} → V)) Subtype.val_injective.injOn
  apply finite.subset
  intro q hq
  obtain ⟨p, hp, hb⟩ : InCube radius q := hq
  have limits (i : Fin 4) := abs_le.mp (hb i)
  let encode (i : Fin 4) : Fin N := ⟨(p.val i+radius).toNat, by
    dsimp [N]
    have h₁ := (limits i).1
    have h₂ := (limits i).2
    omega⟩
  change (q : V) ∈ Set.range decode
  refine ⟨encode, ?_⟩
  rw [← hp]
  ext i
  have h : (0 : ℤ) ≤ p.val i+radius := by linarith [(limits i).1]
  change (((((p.val i+radius).toNat : ℕ) : ℤ)-radius : ℤ) : ℝ) = (p.val i : ℝ)
  simp [Int.toNat_of_nonneg h]

/-- The finite integer cube of any radius at least 31 determines an unordered
pair of real projective directions, with multiplicity. -/
theorem cube_recovers (radius : ℤ) (hr : 31 ≤ radius) :
    ∃ S : Finset {x : V // x ≠ 0},
      (∀ q, q ∈ S ↔ InCube radius q) ∧
      ∀ a b c d : ℙ ℝ V,
        (∀ q ∈ S, gate (1/8) a q + gate (1/8) b q =
          gate (1/8) c q + gate (1/8) d q) →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let hfinite := cube_finite radius
  refine ⟨hfinite.toFinset, fun q => Set.Finite.mem_toFinset hfinite, ?_⟩
  intro a b c d h
  exact recover_at_cube radius hr a b c d (fun q hq => h q (Set.Finite.mem_toFinset hfinite |>.2 hq))

end

end D5.S3.Geometry.AngularReadouts.FixedQueryCosinePairs
