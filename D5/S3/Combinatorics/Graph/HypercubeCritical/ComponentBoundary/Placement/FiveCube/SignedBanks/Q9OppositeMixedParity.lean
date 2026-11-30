/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9OppositeMixedParity
   generality: G
   mirror-B: none(waiver:covered-by-q9-opposite-mixed-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Opposite-parity mixed occupations have sum divisible by three. -/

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
open Q9ChosenBankTransport (chosenSupport transverse lift mem_chosenSupport_iff)
open Q9MinimumDistanceOperator (minimumDisplacements)
open private mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open Q9TransverseEdgeProfile (bank mem_bank bank_eq_parityBank)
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

private abbrev free : Fin 5 ↪ Fin 9 :=
  ⟨Fin.castAdd 4, fun _ _ h => Fin.ext (congrArg (fun i : Fin 9 => i.val) h)⟩

open Classical in
private theorem mixed_shape {C D : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (hm : p ∈ chosenSupport C b ∩ chosenSupport D b) :
    let a := (bank C transverse b p).card
    let d := (bank D transverse b p).card
    1 ≤ a ∧ 1 ≤ d ∧ a + d ≤ 6 ∧ (min a d = 1 ∨ (a = 2 ∧ d = 2)) := by
  let z := lift (fun _ => false) p
  have hcover : ∀ j, j ∉ univ.map free ↔ ∃ i, transverse i = j := by decide +kernel
  have hC : (bank C transverse b p).Nonempty := by
    obtain ⟨u, hu, hub⟩ := mem_chosenSupport_iff.mp (mem_inter.mp hm).1
    exact ⟨lift u p, mem_bank.mpr ⟨hu, hub, lift_transverse u p⟩⟩
  have hD : (bank D transverse b p).Nonempty := by
    obtain ⟨u, hu, hub⟩ := mem_chosenSupport_iff.mp (mem_inter.mp hm).2
    exact ⟨lift u p, mem_bank.mpr ⟨hu, hub, lift_transverse u p⟩⟩
  have hCb := bank_eq_parityBank C transverse free hcover b p (lift_transverse (fun _ => false) p)
  have hDb := bank_eq_parityBank D transverse free hcover b p (lift_transverse (fun _ => false) p)
  unfold Q9FibreTransverseDegree.parityBank at hCb hDb
  have hs := mixed_five_axis_fibre_shape b z free hsep hmask (hCb ▸ hC) (hDb ▸ hD)
  change _ ≤ 5 ∧ _ ≤ 5 ∧ _ + _ ≤ 6 ∧ _ at hs
  rw [← hCb, ← hDb] at hs
  have hc := card_pos.mpr hC
  have hd := card_pos.mpr hD
  obtain ⟨_, _, hsum, ha, hb⟩ := hs
  exact ⟨hc, hd, hsum, by omega⟩

open Classical in
/-- With exactly two mixed banks of opposite transverse parity, the two-by-two
array of chosen occupations has a singleton. The only possible configuration
with no singleton would give two plus two in each colour, contradicting the
mod-three law. -/
theorem opposite_mixed_has_singleton {C D : Finset (Q 9)} {b : Bool} {p q : Q 4}
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbC : IsBalanced C) (hbD : IsBalanced D)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (hpar : cubeParity p ≠ cubeParity q)
    (hST : chosenSupport C b ∩ chosenSupport D b = {p, q}) :
    (bank C transverse b p).card = 1 ∨ (bank D transverse b p).card = 1 ∨
      (bank C transverse b q).card = 1 ∨ (bank D transverse b q).card = 1 := by
  have hp : p ∈ chosenSupport C b ∩ chosenSupport D b := hST.symm ▸ mem_insert_self p {q}
  have hq : q ∈ chosenSupport C b ∩ chosenSupport D b :=
    hST.symm ▸ mem_insert_of_mem (mem_singleton_self q)
  have hP := (mixed_shape hsep hmask hp).2.2.2
  have hQ := (mixed_shape hsep hmask hq).2.2.2
  by_contra! hn
  have hCp := (hP.resolve_left (by omega)).1
  have hCq := (hQ.resolve_left (by omega)).1
  have hR := (mixed_pair_card_mod_three hrC hrD hbC hbD hpar hST).1
  rw [hCp, hCq] at hR
  exact (by decide : ((4 : ℕ) : 𝔽₃) ≠ 0) hR

end Q9OppositeMixedParity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
