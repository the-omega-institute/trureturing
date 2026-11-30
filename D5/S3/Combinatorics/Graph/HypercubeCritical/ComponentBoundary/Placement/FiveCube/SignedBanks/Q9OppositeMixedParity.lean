import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeBankGram
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9TransverseOverlap

/-! The free-word twist reverses the Gram pairing, so two mixed banks of
opposite transverse parity have joint chosen occupation divisible by three. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9OppositeMixedParity

open Finset
open BalancedCriticalSpectrum (Q IsBalanced)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (chosenSupport transverse)
open Q9TransverseEdgeProfile (bank)
open Q9ModThreeRowCovariance (huangRow rowSupported_chosenSupport)
open Q9ModThreeTransverseCompression (chosen_bank_gram_relation)
open Q9TransverseOverlap (proportional_of_inter_pair)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "𝔽₃" => ZMod 3

open Classical in
/-- If the only shared banks have opposite transverse parity, each colour's
combined chosen occupation in them is a multiple of three. -/
theorem mixed_pair_card_mod_three {C D : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hpar : cubeParity p ≠ cubeParity q)
    (hST : chosenSupport C b ∩ chosenSupport D b = {p, q}) :
    (↑((bank C transverse b p).card + (bank C transverse b q).card) : 𝔽₃) = 0 ∧
      (↑((bank D transverse b p).card + (bank D transverse b q).card) : 𝔽₃) = 0 := by
  have hpq : p ≠ q := fun h => hpar (congrArg cubeParity h)
  have hC := rowSupported_chosenSupport (b := b) hrC hbC
  have hD := rowSupported_chosenSupport (b := b) hrD hbD
  let w (r : Q 4) : 𝔽₃ := (if r = p then 1 else 0) - (if r = q then 1 else 0)
  have hsum (x : Q 4 → 𝔽₃) : (∑ r, w r * x r) = x p - x q := by
    simp [w, sub_mul, sum_sub_distrib, ite_mul]
  have self {A : Finset (Q 9)}
      (hr : ((hypercube 9).induce (A : Set (Q 9))).IsRegularOfDegree 3) (hb : IsBalanced A)
      {a : 𝔽₃} (ha : a ≠ 0)
      (h : ∀ f : Q 4 → 𝔽₃, (∀ r ∉ chosenSupport A b, f r = 0) →
        (∀ r, huangRow f r = f r) → f p = a * f q) :
      (↑((bank A transverse b p).card + (bank A transverse b q).card) : 𝔽₃) = 0 := by
    have ha₂ := (by decide +kernel : ∀ t : 𝔽₃, t ≠ 0 → t * t = 1) a ha
    have he := chosen_bank_gram_relation (b := b) hr hb w (fun f hz hf => by
      rw [hsum, h f hz hf]
      change (a * f q) * (a * f q) - f q * f q = 0
      rw [show (a * f q) * (a * f q) = (a * a) * (f q * f q) by ring, ha₂, one_mul, sub_self])
    rw [hsum] at he
    cases hp : cubeParity p <;> cases hq : cubeParity q
    · exact False.elim (hpar (hp.trans hq.symm))
    · push_cast
      simp [hp, hq, sub_eq_add_neg] at he
      exact he
    · push_cast
      simp [hp, hq] at he
      linear_combination -he
    · exact False.elim (hpar (hp.trans hq.symm))
  obtain ⟨a, ha, h⟩ := proportional_of_inter_pair hpq hST hC hD
  obtain ⟨a', ha', h'⟩ := proportional_of_inter_pair hpq ((inter_comm _ _).trans hST) hD hC
  exact ⟨self hrC hbC ha h, self hrD hbD ha' h'⟩

end Q9OppositeMixedParity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
