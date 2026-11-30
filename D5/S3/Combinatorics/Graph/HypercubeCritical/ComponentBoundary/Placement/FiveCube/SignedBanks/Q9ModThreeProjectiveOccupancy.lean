import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeProportionalBanks
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Four distinct projective lines over F₃ have a common zero or exactly one zero
at each evaluation. Pull the incidence count back through the common free-word
involution before taking cardinalities of the actual chosen banks. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeProjectiveOccupancy

open Finset
open scoped BigOperators

local notation "𝔽₃" => ZMod 3

/-- The natural-number indicator of a nonzero field entry. -/
def occupancy (z : 𝔽₃) : ℕ := if z ≠ 0 then 1 else 0

/-- The four normalized projective lines of a two-dimensional space over F₃. -/
theorem normalized_occupancy (a b : 𝔽₃) :
    occupancy a + occupancy b + occupancy (a + b) + occupancy (a - b) =
      if a ≠ 0 ∨ b ≠ 0 then 3 else 0 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem occupancy_mul_left (c z : 𝔽₃) (hc : c ≠ 0) :
    occupancy (c * z) = occupancy z := by
  simp [occupancy, mul_eq_zero, hc]

private theorem eq_neg_of_distinct_nonzero (x y : 𝔽₃) :
    x ≠ 0 → y ≠ 0 → x ≠ y → x = -y := by
  have cases_three (z : 𝔽₃) : z = 0 ∨ z = 1 ∨ z = 2 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  intro hx hy hxy
  rcases cases_three x with rfl | rfl | rfl
  · exact (hx rfl).elim
  all_goals
    rcases cases_three y with rfl | rfl | rfl <;>
      first | exact (hy rfl).elim | exact (hxy rfl).elim | decide

/-- Choose the first two distinct projective coordinate functionals as a basis.
The remaining two have coefficients `(c,d)` and `(e,f)`. Nonzero coefficients
and unequal cross products express precisely the remaining pairwise projective
distinctness conditions. The result is invariant under all representative signs. -/
theorem projective_occupancy (a b c d e f : 𝔽₃)
    (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hdet : c * f ≠ d * e) :
    occupancy a + occupancy b + occupancy (c * a + d * b) +
      occupancy (e * a + f * b) = if a ≠ 0 ∨ b ≠ 0 then 3 else 0 := by
  have hneg : c * f = -(d * e) :=
    eq_neg_of_distinct_nonzero _ _ (mul_ne_zero hc hf) (mul_ne_zero hd he) hdet
  have hcross : c * (e * a + f * b) = e * (c * a - d * b) := by
    linear_combination b * hneg
  have hlast : occupancy (e * a + f * b) = occupancy (c * a - d * b) := by
    calc
      _ = occupancy (c * (e * a + f * b)) :=
        (occupancy_mul_left c _ hc).symm
      _ = occupancy (e * (c * a - d * b)) := congrArg occupancy hcross
      _ = _ := occupancy_mul_left e _ he
  calc
    _ = occupancy (c * a) + occupancy (d * b) +
        occupancy (c * a + d * b) + occupancy (c * a - d * b) := by
      rw [occupancy_mul_left c a hc, occupancy_mul_left d b hd, hlast]
    _ = _ := by simpa [mul_eq_zero, hc, hd] using normalized_occupancy (c * a) (d * b)

/-- The actual nonzero free-word support of a finite-field-valued function. -/
def wordSupport {ι : Type*} [Fintype ι] (v : ι → 𝔽₃) : Finset ι :=
  univ.filter fun u => v u ≠ 0

/-- Summing the four projective incidences over any finite set of words gives
exactly three times the cardinality of their union. -/
theorem projective_support_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B X Y : ι → 𝔽₃) {c d e f : 𝔽₃}
    (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hdet : c * f ≠ d * e)
    (hX : ∀ u, X u = c * A u + d * B u)
    (hY : ∀ u, Y u = e * A u + f * B u) :
    (wordSupport A).card + (wordSupport B).card + (wordSupport X).card +
      (wordSupport Y).card =
      3 * (wordSupport A ∪ wordSupport B ∪ wordSupport X ∪ wordSupport Y).card := by
  have hUnion : wordSupport A ∪ wordSupport B ∪ wordSupport X ∪ wordSupport Y =
      univ.filter (fun u => A u ≠ 0 ∨ B u ≠ 0) := by
    ext u
    by_cases ha : A u = 0 <;> by_cases hb : B u = 0 <;>
      simp [wordSupport, hX u, hY u, ha, hb]
  calc
    _ = ∑ u, (occupancy (A u) + occupancy (B u) +
          occupancy (X u) + occupancy (Y u)) := by
      simp only [occupancy, wordSupport, sum_add_distrib, sum_boole, Nat.cast_id]
    _ = ∑ u, 3 * (if A u ≠ 0 ∨ B u ≠ 0 then 1 else 0) := by
      apply sum_congr rfl
      intro u _
      rw [hX u, hY u, projective_occupancy _ _ _ _ _ _ hc hd he hf hdet]
      split <;> simp
    _ = _ := by rw [← mul_sum, sum_boole, hUnion]; simp only [Nat.cast_id]

open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching)
open Q9IsotropicHuang (flipSign)
open Q9ChosenBankTransport (transverse lift chosenSupport bankVector
  mem_chosenSupport_iff_bankVector)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9ModThreeTransverseCompression (freeTwist freeTwist_involutive twistBanks
  transverseAction bank_annihilation_iff)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private bankMod bankMod_ne_zero bankMod_annihilation transverseAction_apply from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private bankVector_ne_zero_iff_mem_bank bank_card_eq_free_words from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ExteriorBankIncidence

/-- Free words of the actual chosen-parity bank, in its original free chart. -/
def freeBank (C : Finset (Q 9)) (b : Bool) (p : Q 4) : Finset (Q 5) :=
  univ.filter fun u => lift u p ∈ bank C transverse b p

/-- The free-coordinate chart is a bijection with the actual occupied vertices. -/
theorem card_freeBank (C : Finset (Q 9)) (b : Bool) (p : Q 4) :
    (freeBank C b p).card = (bank C transverse b p).card :=
  (bank_card_eq_free_words (C := C) (b := b) (p := p)).symm

private theorem wordSupport_bankMod {C : Finset (Q 9)} {σ : Q 9 → ℝ}
    (hs : IsSwitching C σ) (b : Bool) (p : Q 4) :
    wordSupport (bankMod C σ b p) = freeBank C b p := by
  ext u
  simp only [wordSupport, freeBank, mem_filter, mem_univ, true_and]
  exact (bankMod_ne_zero hs b p u).trans
    (bankVector_ne_zero_iff_mem_bank hs b p u)

open Classical in
/-- Pull a linear relation on every supported transverse eigenvector back to the
actual bank functions. All three banks must have the same transverse parity,
so the twist is identical at them and can be cancelled by linearity. -/
private theorem bankMod_relation {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) {p q r : Q 4}
    (hqp : cubeParity q = cubeParity p) (hrp : cubeParity r = cubeParity p)
    (c d : 𝔽₃)
    (hrel : ∀ x : Q 4 → 𝔽₃,
      (∀ v ∉ chosenSupport C b, x v = 0) →
      (∀ v, (∑ i : Fin 4, (flipSign i v : 𝔽₃) *
        x (BalancedCriticalSpectrum.flip v i)) = x v) →
      x r = c * x p + d * x q) :
    ∀ u, bankMod C σ b r u = c * bankMod C σ b p u + d * bankMod C σ b q u := by
  let F := bankMod C σ b
  let G := twistBanks F
  have hG : ∀ v, transverseAction G v = G v :=
    (bank_annihilation_iff F).mp (bankMod_annihilation hr hs)
  have hzero (v : Q 4) (hv : v ∉ chosenSupport C b) : F v = 0 := by
    funext u
    by_contra hn
    exact hv ((mem_chosenSupport_iff_bankVector hs).mpr
      ⟨u, (bankMod_ne_zero hs b v u).mp hn⟩)
  have hGzero (v : Q 4) (hv : v ∉ chosenSupport C b) : G v = 0 := by
    simp [G, twistBanks, hzero v hv]
  have hV : G r = c • G p + d • G q := by
    funext u
    exact hrel (fun v => G v u)
      (fun v hv => congrFun (hGzero v hv) u)
      (fun v => by simpa only [transverseAction_apply] using congrFun (hG v) u)
  have hF : F r = c • F p + d • F q := by
    cases hp : cubeParity p
    · have hq := hqp.trans hp
      have hr' := hrp.trans hp
      simpa only [G, twistBanks, hp, hq, hr', Bool.false_eq_true, ite_false] using hV
    · have hq := hqp.trans hp
      have hr' := hrp.trans hp
      have hJ : freeTwist (F r) =
          c • freeTwist (F p) + d • freeTwist (F q) := by
        simpa only [G, twistBanks, hp, hq, hr', ite_true] using hV
      apply freeTwist_involutive.injective
      simpa only [map_add, map_smul] using hJ
  intro u
  exact congrFun hF u

open Classical in
/-- Four distinct projective coordinate functionals of a supported signed
transverse eigenspace force the sum of their original chosen-bank sizes to be
three times the size of the union of their original free-word projections.
The first two functionals serve as the projective basis. The coefficients and
linear relations can be supplied directly by a rank-two eigenspace certificate. -/
theorem chosen_bank_projective_card {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) (p q r s : Q 4)
    (hqp : cubeParity q = cubeParity p) (hrp : cubeParity r = cubeParity p)
    (hsp : cubeParity s = cubeParity p)
    {c d e f : 𝔽₃} (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (hdet : c * f ≠ d * e)
    (hrel : ∀ x : Q 4 → 𝔽₃,
      (∀ v ∉ chosenSupport C b, x v = 0) →
      (∀ v, (∑ i : Fin 4, (flipSign i v : 𝔽₃) *
        x (BalancedCriticalSpectrum.flip v i)) = x v) →
      x r = c * x p + d * x q ∧ x s = e * x p + f * x q) :
    (bank C transverse b p).card + (bank C transverse b q).card +
      (bank C transverse b r).card + (bank C transverse b s).card =
      3 * (freeBank C b p ∪ freeBank C b q ∪
        freeBank C b r ∪ freeBank C b s).card := by
  obtain ⟨σ, hs⟩ := hb
  have hR := bankMod_relation (b := b) hr hs hqp hrp c d
    (fun x hx hxe => (hrel x hx hxe).1)
  have hS := bankMod_relation (b := b) hr hs hqp hsp e f
    (fun x hx hxe => (hrel x hx hxe).2)
  have h := projective_support_card (bankMod C σ b p) (bankMod C σ b q)
    (bankMod C σ b r) (bankMod C σ b s) hc hd he hf hdet hR hS
  simp only [wordSupport_bankMod hs] at h
  simpa only [card_freeBank] using h

#print axioms normalized_occupancy
#print axioms projective_occupancy
#print axioms projective_support_card
#print axioms chosen_bank_projective_card

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ModThreeProjectiveOccupancy
