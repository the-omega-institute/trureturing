/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ModThreeRowCovariance
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Signed cube covariance transports exterior row certificates over the field of three elements. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

/-! Cube relabeling preserves the exterior Huang row condition modulo three. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeRowCovariance

open Finset
open scoped BigOperators Classical
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open Q9IsotropicHuang (flipSign)
open Q9ChosenBankTransport (chosenSupport exists_mod_three_label maskWord bank11_row_coefficients)
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang

/-- The transverse Huang row evaluated on a label modulo three. -/
def huangRow (x : Q 4 → ZMod 3) (p : Q 4) : ZMod 3 :=
  ∑ i : Fin 4, (flipSign i p : ZMod 3) * x (flip p i)

/-- Each word in `S` is detected by a label supported on `S` that kills every exterior row. -/
def RowSupported (S : Finset (Q 4)) : Prop :=
  ∀ q ∈ S, ∃ x : Q 4 → ZMod 3, x q ≠ 0 ∧
    (∀ p ∉ S, x p = 0) ∧ ∀ p ∉ S, huangRow x p = 0

/-- Every chosen support of a balanced cubic component satisfies the exterior rows. -/
theorem rowSupported_chosenSupport {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) : RowSupported (chosenSupport C b) :=
  fun q hq => exists_mod_three_label hr hb q hq

private theorem rowSupported_map (g : Q 4 ≃ Q 4) (pi : Equiv.Perm (Fin 4))
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i))
    {S : Finset (Q 4)} (hS : RowSupported S) : RowSupported (S.map g.toEmbedding) := by
  classical
  obtain ⟨theta, htheta, hedge, _⟩ := HuangCubeCovariance.exists_signed_covariance g pi hg
  let thetaInt (p : Q 4) : ℤ := if theta p = 1 then 1 else -1
  have hthetaInt (p : Q 4) : (thetaInt p : ℝ) = theta p := by
    rcases htheta p with hp | hp <;> norm_num [thetaInt, hp]
  let sign (p : Q 4) : ZMod 3 := (thetaInt p : ZMod 3)
  have hunit (p : Q 4) : sign p * sign p = 1 := by
    dsimp only [sign, thetaInt]
    split <;> norm_num
  have hne (p : Q 4) : sign p ≠ 0 := by
    intro hp
    simpa [hp] using hunit p
  have hedgeInt (p : Q 4) (i : Fin 4) :
      flipSign (pi i) (g p) = thetaInt p * flipSign i p * thetaInt (flip p i) := by
    apply Int.cast_injective (α := ℝ)
    simpa only [Int.cast_mul, hthetaInt, flipSign_cast, hg] using hedge p i
  have hedgeMod (p : Q 4) (i : Fin 4) :
      (flipSign (pi i) (g p) : ZMod 3) = sign p * (flipSign i p : ZMod 3) * sign (flip p i) := by
    simpa only [Int.cast_mul, sign] using
      congrArg (fun a : ℤ => (a : ZMod 3)) (hedgeInt p i)
  intro q hq
  obtain ⟨x, hxq, hzero, hrow⟩ := hS (g.symm q) (mem_map_equiv.mp hq)
  let y (r : Q 4) : ZMod 3 := sign (g.symm r) * x (g.symm r)
  refine ⟨y, mul_ne_zero (hne _) hxq, ?_, ?_⟩
  · intro r hr
    exact mul_eq_zero_of_right _ (hzero _ (fun h => hr (mem_map_equiv.mpr h)))
  · intro r hr
    obtain ⟨p, rfl⟩ := g.surjective r
    have hp : p ∉ S := fun h => hr (mem_map.mpr ⟨p, h, rfl⟩)
    calc
      huangRow y (g p) = ∑ i : Fin 4, (flipSign (pi i) (g p) : ZMod 3) * y (flip (g p) (pi i)) :=
        (Equiv.sum_comp pi (fun j => (flipSign j (g p) : ZMod 3) * y (flip (g p) j))).symm
      _ = sign p * huangRow x p := by
        rw [huangRow, mul_sum]
        apply sum_congr rfl
        intro i _
        rw [hedgeMod, ← hg]
        simp only [y, Equiv.symm_apply_apply]
        calc
          _ = (sign p * ((flipSign i p : ZMod 3) * x (flip p i))) *
              (sign (flip p i) * sign (flip p i)) := by ring
          _ = _ := by rw [hunit, mul_one]
      _ = 0 := by rw [hrow p hp, mul_zero]

/-- Relabeling supported words by any cube equivalence preserves the exterior row condition. -/
theorem rowSupported_map_iff (g : Q 4 ≃ Q 4) (pi : Equiv.Perm (Fin 4))
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) (S : Finset (Q 4)) :
    RowSupported (S.map g.toEmbedding) ↔ RowSupported S := by
  refine ⟨?_, rowSupported_map g pi hg⟩
  intro hS
  have hinv (p : Q 4) (i : Fin 4) :
      g.symm (flip p i) = flip (g.symm p) (pi.symm i) := by
    apply g.injective
    simp only [hg, Equiv.apply_symm_apply]
  have hback := rowSupported_map g.symm pi.symm hinv hS
  have hmap : (S.map g.toEmbedding).map g.symm.toEmbedding = S := by
    ext p
    simp only [mem_map_equiv, Equiv.symm_symm, Equiv.symm_apply_apply]
  rwa [hmap] at hback

open Classical in
/-- The algebra from `no_mod_three_row_certificate` uses only the exterior row condition.
A weighted sum of exterior rows giving the coordinate row of `q` forces its label to vanish. -/
theorem not_rowSupported_of_row_certificate {S T : Finset (Q 4)} {q : Q 4}
    (hq : q ∈ S) (hT : Disjoint T S) (weight : Q 4 → ZMod 3)
    (hcoeff : ∀ r ∈ S,
      (∑ p ∈ T, ∑ i : Fin 4, if flip p i = r then
        weight p * (flipSign i p : ZMod 3) else 0) = if r = q then 1 else 0) :
    ¬ RowSupported S := by
  intro hS
  obtain ⟨x, hxq, hzero, hrow⟩ := hS q hq
  let a (p : Q 4) (i : Fin 4) : ZMod 3 := weight p * (flipSign i p : ZMod 3)
  have hterm (p : Q 4) (i : Fin 4) :
      (∑ r ∈ S, (if flip p i = r then a p i else 0) * x r) = a p i * x (flip p i) := by
    by_cases hp : flip p i ∈ S
    · simp [ite_mul, hp]
    · simp [ite_mul, hp, hzero _ hp]
  have hc : (∑ r ∈ S, (∑ p ∈ T, ∑ i : Fin 4,
      if flip p i = r then a p i else 0) * x r) = x q := by
    refine (sum_congr rfl fun r hr => congrArg (fun s : ZMod 3 => s * x r) (hcoeff r hr)).trans ?_
    simp [ite_mul, hq]
  have hc' : (∑ r ∈ S, (∑ p ∈ T, ∑ i : Fin 4,
      if flip p i = r then a p i else 0) * x r) = 0 := by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro p hp
    rw [sum_comm]
    simp_rw [hterm, a, mul_assoc, ← mul_sum]
    rw [← huangRow, hrow p (disjoint_left.mp hT hp), mul_zero]
  exact hxq (hc.symm.trans hc')

/-- An obstruction for the representative excludes every relabeled chosen support. -/
theorem chosenSupport_ne_map_of_not_rowSupported {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (g : Q 4 ≃ Q 4) (pi : Equiv.Perm (Fin 4))
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) {S : Finset (Q 4)}
    (hS : ¬ RowSupported S) : chosenSupport C b ≠ S.map g.toEmbedding := by
  intro heq
  have hs := rowSupported_chosenSupport (b := b) hr hb
  rw [heq] at hs
  exact hS ((rowSupported_map_iff g pi hg S).mp hs)

open Classical in
/-- The certificate needs to be checked only on the representative's exterior rows. -/
theorem chosenSupport_ne_map_of_row_certificate {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (g : Q 4 ≃ Q 4) (pi : Equiv.Perm (Fin 4))
    (hg : ∀ p i, g (flip p i) = flip (g p) (pi i)) {S T : Finset (Q 4)} {q : Q 4}
    (hq : q ∈ S) (hT : Disjoint T S) (weight : Q 4 → ZMod 3)
    (hcoeff : ∀ r ∈ S,
      (∑ p ∈ T, ∑ i : Fin 4, if flip p i = r then
        weight p * (flipSign i p : ZMod 3) else 0) = if r = q then 1 else 0) :
    chosenSupport C b ≠ S.map g.toEmbedding :=
  chosenSupport_ne_map_of_not_rowSupported hr hb g pi hg
    (not_rowSupported_of_row_certificate hq hT weight hcoeff)

open private bank11Weight from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3

private def flipAxisZero : Q 4 ≃ Q 4 where
  toFun p := flip p 0
  invFun p := flip p 0
  left_inv p := BalancedCriticalSpectrum.flip_flip p 0
  right_inv p := BalancedCriticalSpectrum.flip_flip p 0

private theorem flipAxisZero_flip (p : Q 4) (i : Fin 4) :
    flipAxisZero (flip p i) = flip (flipAxisZero p) ((Equiv.refl (Fin 4)) i) :=
  BalancedCubeGirth.flip_comm p i 0

local notation "Bank11Support" =>
  ({maskWord 1, maskWord 2, maskWord 4, maskWord 11, maskWord 13} : Finset (Q 4))

/-- Flipping axis zero carries the bank-11 obstruction to the support with masks
`0, 3, 5, 10, 12`. Its exclusion uses the source certificate on rows `0, 3, 6`. -/
theorem no_chosenSupport_masks_0_3_5_10_12 {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) :
    chosenSupport C b ≠ {maskWord 0, maskWord 3, maskWord 5, maskWord 10, maskWord 12} := by
  have hmap : (Bank11Support).map flipAxisZero.toEmbedding =
      {maskWord 0, maskWord 3, maskWord 5, maskWord 10, maskWord 12} := by decide
  rw [← hmap]
  exact chosenSupport_ne_map_of_row_certificate hr hb flipAxisZero (Equiv.refl _) flipAxisZero_flip
    (q := maskWord 11) (T := {maskWord 0, maskWord 3, maskWord 6})
    (by decide) (by decide) bank11Weight bank11_row_coefficients

#print axioms rowSupported_chosenSupport
#print axioms rowSupported_map_iff
#print axioms not_rowSupported_of_row_certificate
#print axioms chosenSupport_ne_map_of_not_rowSupported
#print axioms chosenSupport_ne_map_of_row_certificate
#print axioms no_chosenSupport_masks_0_3_5_10_12

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeRowCovariance
