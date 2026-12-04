/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/SignCancellation/Q9FourNeighbourObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Three opposite-corner Huang cancellations force an eight-neighbour star. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeComponentBoundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Omega original.

Three two-term exterior rows link four neighbours of z along a path. Each row
is at the opposite corner of the square through z and its two linked neighbours.
The actual negative square makes cancellation there imply alignment at z.
Four aligned unit terms need at least four further occupied neighbours to cancel.
If support degree is at most three, z is exterior, so a seven-neighbour row
cannot have this pattern.

In the canonical 6-by-8 contact torus, the centre has bitmask 16 and the
opposite corners have bitmasks 56, 8, and 64 in that order. The obstruction
applies through the square signs, which are independent of the choice of gauge.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FourNeighbourObstruction

open scoped BigOperators Classical
open BalancedCriticalSpectrum (Q flip flip_adj gamma_apply)
open BalancedCubeGirth (flip_comm)
open Q9IsotropicHuang (flipSign weightedAction)
open private flipSign_cast from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
open private huangMatrix huangMatrix_symmetric from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum

/-- One actual unweighted signed Huang contribution to a row. -/
def term (f : Q 9 → ℝ) (z : Q 9) (i : Fin 9) : ℝ :=
  (flipSign i z : ℝ) * f (flip z i)

/-- Occupied neighbours, indexed by their actual flip coordinates. -/
def occupiedDirections (f : Q 9 → ℝ) (z : Q 9) : Finset (Fin 9) :=
  Finset.univ.filter fun i => f (flip z i) ≠ 0

/-- The square corner opposite z for directions i and j. -/
def corner (z : Q 9) (i j : Fin 9) : Q 9 := flip (flip z i) j

/-- Local support conditions, without assuming any signed cancellation identity.
Nonzero values at the two remaining neighbours are supplied separately. -/
structure TwoTermExterior (f : Q 9 → ℝ) (z : Q 9) (i j : Fin 9) : Prop where
  exterior : f (corner z i j) = 0
  only : ∀ k : Fin 9, k ≠ i → k ≠ j → f (flip (corner z i j) k) = 0

private theorem sign_abs (z : Q 9) (i : Fin 9) : |(flipSign i z : ℝ)| = 1 := by
  rw [flipSign_cast]
  exact SupportedEigenSaturation.matrix_abs_of_adj (flip_adj z i)

private theorem sign_square (z : Q 9) (i : Fin 9) : (flipSign i z : ℝ) ^ 2 = 1 := by
  rw [flipSign_cast]
  exact SupportedEigenSaturation.matrix_sq_of_adj (flip_adj z i)

private theorem sign_ne_zero (z : Q 9) (i : Fin 9) : (flipSign i z : ℝ) ≠ 0 := by
  intro h
  have hs := sign_abs z i
  simp [h] at hs

private theorem sign_reverse (z : Q 9) (i : Fin 9) :
    (flipSign i (flip z i) : ℝ) = (flipSign i z : ℝ) := by
  rw [flipSign_cast, flipSign_cast, BalancedCriticalSpectrum.flip_flip,
    huangMatrix_symmetric]

private theorem negative_square (z : Q 9) {i j : Fin 9} (hij : i ≠ j) :
    (flipSign i z : ℝ) * (flipSign j (flip z i) : ℝ) =
      -((flipSign j z : ℝ) * (flipSign i (flip z j) : ℝ)) := by
  simpa only [flipSign_cast, gamma_apply, mul_one, Pi.neg_apply] using
    congrFun (BalancedCubeGirth.gamma_anticommute hij (fun _ : Q 9 => (1 : ℝ))) z

private theorem row_eq_two_terms (f : Q 9 → ℝ) (r : Q 9)
    {i j : Fin 9} (hij : i ≠ j)
    (honly : ∀ k : Fin 9, k ≠ i → k ≠ j → f (flip r k) = 0) :
    weightedAction (fun _ => (1 : ℝ)) f r = term f r i + term f r j := by
  simp only [weightedAction, one_mul]
  change (∑ k : Fin 9, term f r k) = term f r i + term f r j
  calc
    _ = ∑ k ∈ ({i, j} : Finset (Fin 9)), term f r k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
      simp [term, honly k hk'.1 hk'.2]
    _ = _ := by simp [hij]

/-- A two-term exterior row at the opposite corner forces equality of the
two actual signed terms at z. The negative square is proved from gamma
anticommutation, rather than imposed as a hypothesis. -/
theorem terms_eq_of_twoTermExterior (f : Q 9 → ℝ) (z : Q 9)
    (hext : ∀ r, f r = 0 → weightedAction (fun _ => (1 : ℝ)) f r = 0)
    {i j : Fin 9} (hij : i ≠ j) (hpair : TwoTermExterior f z i j) :
    term f z i = term f z j := by
  let r := corner z i j
  have hri : flip r i = flip z j := by
    dsimp [r, corner]
    rw [flip_comm (flip z i) j i, BalancedCriticalSpectrum.flip_flip]
  have hrj : flip r j = flip z i := by
    simp [r, corner]
  have hsi : (flipSign i r : ℝ) = (flipSign i (flip z j) : ℝ) := by
    calc
      _ = (flipSign i (flip r i) : ℝ) := (sign_reverse r i).symm
      _ = _ := by rw [hri]
  have hsj : (flipSign j r : ℝ) = (flipSign j (flip z i) : ℝ) := by
    calc
      _ = (flipSign j (flip r j) : ℝ) := (sign_reverse r j).symm
      _ = _ := by rw [hrj]
  have hr : term f r i + term f r j = 0 :=
    (row_eq_two_terms f r hij hpair.only).symm.trans (hext r hpair.exterior)
  simp only [term, hri, hrj, hsi, hsj] at hr
  have hs := negative_square z hij
  have hc := sign_square (flip z i) j
  have hd := sign_square (flip z j) i
  unfold term
  linear_combination
    ((flipSign i z : ℝ) * (flipSign j (flip z i) : ℝ)) * hr -
    ((flipSign i (flip z j) : ℝ) * f (flip z j)) * hs -
    ((flipSign i z : ℝ) * f (flip z i)) * hc +
    ((flipSign j z : ℝ) * f (flip z j)) * hd

/-- Three local two-term exterior rows along a path align four distinct
Huang contributions, and one nonzero starting label makes all four nonzero.
The three rows are indexed by consecutive positions (0,1), (1,2), (2,3). -/
theorem four_terms_aligned (f : Q 9 → ℝ) (z : Q 9)
    (hext : ∀ r, f r = 0 → weightedAction (fun _ => (1 : ℝ)) f r = 0)
    (axes : Fin 4 → Fin 9) (hinj : Function.Injective axes)
    (hpairs : ∀ k : Fin 3, TwoTermExterior f z (axes k.castSucc) (axes k.succ))
    (hstart : f (flip z (axes 0)) ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ k : Fin 4, term f z (axes k) = a := by
  have hne (k : Fin 3) : axes k.castSucc ≠ axes k.succ := by
    intro h
    have hv := congrArg Fin.val (hinj h)
    simp at hv
  have h01 : term f z (axes 0) = term f z (axes 1) := by
    simpa using terms_eq_of_twoTermExterior f z hext (hne 0) (hpairs 0)
  have h12 : term f z (axes 1) = term f z (axes 2) := by
    simpa using terms_eq_of_twoTermExterior f z hext (hne 1) (hpairs 1)
  have h23 : term f z (axes 2) = term f z (axes 3) := by
    simpa using terms_eq_of_twoTermExterior f z hext (hne 2) (hpairs 2)
  have hnonzero : term f z (axes 0) ≠ 0 :=
    mul_ne_zero (sign_ne_zero z (axes 0)) hstart
  refine ⟨term f z (axes 0), hnonzero, ?_⟩
  intro k
  fin_cases k
  · rfl
  · exact h01.symm
  · exact h12.symm.trans h01.symm
  · exact h23.symm.trans (h12.symm.trans h01.symm)

private theorem term_abs_le_one (f : Q 9 → ℝ)
    (hunit : ∀ x, f x = 0 ∨ |f x| = 1) (z : Q 9) (i : Fin 9) :
    |term f z i| ≤ 1 := by
  rw [term, abs_mul, sign_abs, one_mul]
  rcases hunit (flip z i) with h | h
  · simp [h]
  · exact h.le

private theorem four_axes_card (axes : Fin 4 → Fin 9) (hinj : Function.Injective axes) :
    (Finset.univ.image axes).card = 4 := by
  rw [Finset.card_image_of_injective _ hinj]
  simp

private theorem four_axes_subset (f : Q 9 → ℝ) (z : Q 9) (axes : Fin 4 → Fin 9)
    (hsupport : ∀ k : Fin 4, f (flip z (axes k)) ≠ 0) :
    Finset.univ.image axes ⊆ occupiedDirections f z := by
  intro i hi
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
  simp [occupiedDirections, hsupport k]

/-- Four equal unit contributions to a zero Huang row require at least eight
occupied neighbours in that row. The labels outside the four are only used
through their unit bound. -/
theorem eight_le_occupied_of_four_aligned (f : Q 9 → ℝ) (z : Q 9)
    (hunit : ∀ x, f x = 0 ∨ |f x| = 1)
    (hrow : weightedAction (fun _ => (1 : ℝ)) f z = 0)
    (axes : Fin 4 → Fin 9) (hinj : Function.Injective axes)
    (hsupport : ∀ k : Fin 4, f (flip z (axes k)) ≠ 0)
    {a : ℝ} (halign : ∀ k : Fin 4, term f z (axes k) = a) :
    8 ≤ (occupiedDirections f z).card := by
  let N := occupiedDirections f z
  let I : Finset (Fin 9) := Finset.univ.image axes
  have hIc : I.card = 4 := four_axes_card axes hinj
  have hIN : I ⊆ N := four_axes_subset f z axes hsupport
  have hunit0 : |f (flip z (axes 0))| = 1 :=
    (hunit _).resolve_left (hsupport 0)
  have ha : |a| = 1 := by
    rw [← halign 0, term, abs_mul, sign_abs, one_mul]
    exact hunit0
  have hzero : (∑ i ∈ N, term f z i) = 0 := by
    have hall : (∑ i : Fin 9, term f z i) = 0 := by
      simpa only [weightedAction, term, one_mul] using hrow
    rw [← hall]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hz : f (flip z i) = 0 := by simpa [N, occupiedDirections] using hi
    simp [term, hz]
  have hsumI : (∑ i ∈ I, term f z i) = 4 * a := by
    calc
      _ = ∑ _i ∈ I, a := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        exact halign k
      _ = _ := by simp [hIc]
  have hsplit : (∑ i ∈ N \ I, term f z i) + (∑ i ∈ I, term f z i) = 0 :=
    (Finset.sum_sdiff hIN).trans hzero
  have hneg : (∑ i ∈ N \ I, term f z i) = -(4 * a) := by
    rw [hsumI] at hsplit
    linarith
  have hbound : |∑ i ∈ N \ I, term f z i| ≤ ((N \ I).card : ℝ) := by
    calc
      _ ≤ ∑ i ∈ N \ I, |term f z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ N \ I, (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => term_abs_le_one f hunit z i)
      _ = _ := by simp
  have hfourR : (4 : ℝ) ≤ ((N \ I).card : ℝ) := by
    simpa [hneg, abs_mul, ha] using hbound
  have hfour : 4 ≤ (N \ I).card := by exact_mod_cast hfourR
  have hcard := Finset.card_sdiff_add_card_eq_card hIN
  change 8 ≤ N.card
  omega

/-- The signed four-neighbour obstruction on the actual Q9 Huang operator.
Support degree at most three forces the centre exterior. Its zero row cannot
contain four terms aligned by the three opposite-corner rows if at most seven
neighbours are occupied. All hypotheses concern the actual function support
and signed action; no classification of contact components is assumed. -/
theorem no_seven_neighbour_pattern (f : Q 9 → ℝ)
    (hunit : ∀ x, f x = 0 ∨ |f x| = 1)
    (hext : ∀ r, f r = 0 → weightedAction (fun _ => (1 : ℝ)) f r = 0)
    (hdegree : ∀ x, f x ≠ 0 → (occupiedDirections f x).card ≤ 3)
    (z : Q 9) (axes : Fin 4 → Fin 9) (hinj : Function.Injective axes)
    (hsupport : ∀ k : Fin 4, f (flip z (axes k)) ≠ 0)
    (hpairs : ∀ k : Fin 3, TwoTermExterior f z (axes k.castSucc) (axes k.succ))
    (hseven : (occupiedDirections f z).card ≤ 7) : False := by
  have hfour : 4 ≤ (occupiedDirections f z).card := by
    calc
      4 = (Finset.univ.image axes).card := (four_axes_card axes hinj).symm
      _ ≤ _ := Finset.card_le_card (four_axes_subset f z axes hsupport)
  have hz : f z = 0 := by
    by_contra hn
    have hthree := hdegree z hn
    omega
  obtain ⟨a, _, halign⟩ := four_terms_aligned f z hext axes hinj hpairs (hsupport 0)
  have height := eight_le_occupied_of_four_aligned f z hunit (hext z hz)
    axes hinj hsupport halign
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9FourNeighbourObstruction
