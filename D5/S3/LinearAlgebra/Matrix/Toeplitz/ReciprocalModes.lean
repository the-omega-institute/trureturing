/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/ReciprocalModes
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/ReciprocalModes
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Separation of signed modes at positive transcendental parameters. -/

import D5.S3.LinearAlgebra.Matrix.Toeplitz.ReciprocalModeAlgebra
import D5.S3.LinearAlgebra.Matrix.Toeplitz.SignedSelections
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.AlgebraicCard

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open Polynomial
open scoped Polynomial LaurentSeries PowerSeries

namespace EulerianToeplitz

private noncomputable def rationalLaurent : RatFunc ℚ →+* ℝ⸨X⸩ :=
  IsFractionRing.lift (g := (algebraMap ℝ[X] ℝ⸨X⸩).comp
    (Polynomial.mapRingHom (algebraMap ℚ ℝ)))
    ((FaithfulSMul.algebraMap_injective ℝ[X] ℝ⸨X⸩).comp
      (Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℚ ℝ)))

private theorem rationalLaurent_X :
    rationalLaurent RatFunc.X = ((PowerSeries.X : ℝ⟦X⟧) : ℝ⸨X⸩) := by
  rw [← RatFunc.algebraMap_X]
  unfold rationalLaurent
  rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, coe_mapRingHom, map_X,
    Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_X]

private noncomputable def realParameter (x : ℝ) (hx : Transcendental ℚ x) :
    RatFunc ℚ →+* ℝ :=
  IsFractionRing.lift (g := (aeval (R := ℚ) x).toRingHom)
    (show Function.Injective (aeval (R := ℚ) x) from transcendental_iff_injective.mp hx)

private theorem realParameter_X (x : ℝ) (hx : Transcendental ℚ x) :
    realParameter x hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X]
  unfold realParameter
  rw [IsFractionRing.lift_algebraMap]
  exact aeval_X (R := ℚ) x

private theorem specialized_products_injective (k : ℕ) (hk : Even (k + 2))
    (x : ℝ) (hx : Transcendental ℚ x) (hs : (distantFactor k x).Splits)
    {ι : Type*} [Fintype ι] (q : ι → ℝ) (hq : Function.Injective q)
    (hroot : ∀ i, (distantFactor k x).IsRoot (q i))
    (hnz : ∀ i, q i ≠ 0) (hpair : ∀ i j, q i ≠ (q j)⁻¹) :
    Function.Injective (fun b : ι → ℤ => ∏ i, q i ^ b i) := by
  let _ : Algebra (RatFunc ℚ) ℝ⸨X⸩ := rationalLaurent.toAlgebra
  let _ : Algebra (RatFunc ℚ) ℝ := (realParameter x hx).toAlgebra
  let p := distantFactor k (RatFunc.X : RatFunc ℚ)
  have hp : Irreducible p := irreducible_distantFactor_ratFunc k
  have hL : p.map (algebraMap (RatFunc ℚ) ℝ⸨X⸩) =
      distantFactor k ((PowerSeries.X : ℝ⟦X⟧) : ℝ⸨X⸩) := by
    dsimp only [p]
    rw [RingHom.algebraMap_toAlgebra, distantFactor_map, rationalLaurent_X]
  have hR : p.map (algebraMap (RatFunc ℚ) ℝ) = distantFactor k x := by
    dsimp only [p]
    rw [RingHom.algebraMap_toAlgebra, distantFactor_map, realParameter_X]
  obtain ⟨s, hc, h0, hr⟩ := distantFactor_zero_simple_roots k
  obtain ⟨hsL, a, ha, _, ho, _, hb⟩ := distantFactor_laurent_witness k hk s hc h0 hr
  apply products_injective_of_splitting_transfer hp (hL.symm ▸ hsL) a
    (by rwa [aeval_def, eval₂_eq_eval_map, hL]) ho
    (fun b hbr hba hbi => hb b (by rwa [aeval_def, eval₂_eq_eval_map, hL] at hbr) hba hbi)
    (hR.symm ▸ hs) q hq ?_ hnz hpair
  intro i
  rw [aeval_def, eval₂_eq_eval_map, hR]
  exact hroot i

/-- For an increasing list of all roots at a transcendental real parameter, the
lower-half representatives have distinct integer products and distinct signed modes. -/
theorem distantFactor_mode_bases_injective {m k : ℕ} (hk : k + 2 = m + m)
    {x : ℝ} (hx : Transcendental ℚ x) (hxp : 0 < x)
    (q : Fin (m + m) → ℝ) (hq : StrictMono q)
    (hqr : ∀ i, (distantFactor k x).IsRoot (q i))
    (hneg : ∀ i, q i < 0) :
    (∀ i, q i.rev = (q i)⁻¹) ∧
    Function.Injective (fun b : Fin m → ℤ =>
      x * ∏ i, q (ReciprocalSelection.lower i) ^ b i) := by
  classical
  have he : Even (k + 2) := ⟨m, hk⟩
  let P := distantFactor k x
  have hnz : P ≠ 0 := by
    intro h
    have heval := distantFactor_eval_zero k x
    rw [show distantFactor k x = 0 from h, eval_zero] at heval
    exact hxp.ne' heval.symm
  let s := Finset.univ.image q
  have hcard : s.card = k + 2 := by
    rw [Finset.card_image_of_injective _ hq.injective, Finset.card_univ, Fintype.card_fin, hk]
  have hsub : s ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hnz).mpr (hqr i))
  have hl := Finset.card_le_card hsub
  have hm := Multiset.toFinset_card_le P.roots
  have hh := card_roots' P
  have hd : P.natDegree ≤ k + 2 := distantFactor_natDegree_le k x
  have hsplit : P.Splits := splits_iff_card_roots.mpr (by omega)
  have hclosed (i : Fin (m + m)) : ∃ j, q j = (q i)⁻¹ := by
    have hi := distantFactor_isRoot_inv k he (hneg i).ne (hqr i)
    have hmem : (q i)⁻¹ ∈ s := by
      rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
      exact Multiset.mem_toFinset.mpr ((mem_roots hnz).mpr hi)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, hj⟩
  have hrev := ReciprocalSelection.reciprocal_at_reverse hq hneg hclosed
  refine ⟨hrev, ?_⟩
  have hinj := specialized_products_injective k he x hx hsplit
    (fun i : Fin m => q (ReciprocalSelection.lower i))
    (hq.injective.comp ReciprocalSelection.lower.injective)
    (fun i => hqr _) (fun i => (hneg _).ne)
    (fun i j h => ReciprocalSelection.lower_ne_upper i j (hq.injective
      (h.trans (hrev _).symm)))
  intro b d h
  exact hinj (mul_left_cancel₀ hxp.ne' h)

end EulerianToeplitz

end

section

open Finset

namespace ReciprocalSelection

def signedExponent : Option Bool → ℤ
  | none => 0
  | some false => 1
  | some true => -1

private theorem signedExponent_injective : Function.Injective signedExponent := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => cases b <;> norm_num [signedExponent] at h
  | some a =>
    cases b with
    | none => cases a <;> norm_num [signedExponent] at h
    | some b => cases a <;> cases b <;> simp_all [signedExponent]

variable {K : Type*} [Field K] {m : ℕ}

private theorem signed_selection_prod (q : Fin (m + m) → K) (hq : ∀ i, q i ≠ 0)
    (hrev : ∀ i, q i.rev = (q i)⁻¹) (e : SignedLabel m)
    {F : Finset (Fin m)} (hF : F ⊆ (lowerOnly e ∪ upperOnly e)ᶜ) :
    (∏ j ∈ selection (lowerOnly e) (upperOnly e) F, q j) =
      ∏ i, q (lower i) ^ signedExponent (e i) := by
  classical
  rw [selection_prod q (fun i => by rw [upper_eq_rev, hrev, mul_inv_cancel₀ (hq _)]) hF]
  simp only [selection, union_empty]
  have hd : Disjoint ((lowerOnly e).map lower) ((upperOnly e).map upper) := by
    rw [disjoint_left]
    intro j hj hk
    obtain ⟨i, _, hi⟩ := mem_map.mp hj
    obtain ⟨l, _, hl⟩ := mem_map.mp hk
    exact lower_ne_upper i l (hi.trans hl.symm)
  rw [prod_union hd, prod_map, prod_map]
  unfold lowerOnly upperOnly
  rw [prod_filter, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases e i with
  | none => simp [signedExponent]
  | some b => cases b <;> simp [signedExponent, upper_eq_rev, hrev]

theorem signedNumericBase_injective {x : K} {q : Fin (m + m) → K} (hq : ∀ i, q i ≠ 0)
    (hrev : ∀ i, q i.rev = (q i)⁻¹)
    (h : Function.Injective (fun b : Fin m → ℤ => x * ∏ i, q (lower i) ^ b i)) :
    Function.Injective (signedNumericBase x q) := by
  intro e d he
  unfold signedNumericBase at he
  rw [signed_selection_prod q hq hrev e (empty_subset _),
      signed_selection_prod q hq hrev d (empty_subset _)] at he
  have hb : (fun i => signedExponent (e i)) = fun i => signedExponent (d i) := h he
  exact funext fun i => signedExponent_injective (congrFun hb i)

theorem map_signedNumericBase {L : Type*} [Field L] (f : K →+* L)
    (x : K) (q : Fin (m + m) → K) (e : SignedLabel m) :
    f (signedNumericBase x q e) = signedNumericBase (f x) (fun i => f (q i)) e := by
  simp only [signedNumericBase, map_mul, map_prod]

end ReciprocalSelection

end
