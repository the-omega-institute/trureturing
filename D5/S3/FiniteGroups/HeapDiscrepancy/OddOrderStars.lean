/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/OddOrderStars
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/OddOrderStars
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Inversion pairs returning elements in an odd-order group and fixes every centralizer moment modulo four. -/

import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

noncomputable section
open Finset

namespace D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars

variable {G : Type*} [Group G] [Fintype G]

private def centralSize (g : G) : ℕ := Nat.card (Subgroup.centralizer ({g} : Set G))

omit [Fintype G] in
private theorem inv_size (g : G) : centralSize g⁻¹ = centralSize g := by
  unfold centralSize
  congr 1
  congr 1
  ext h
  simp only [Subgroup.mem_centralizer_singleton_iff]
  exact Commute.inv_right_iff

private theorem size_one : centralSize (1 : G) = Fintype.card G := by
  have ht : Subgroup.centralizer ({1} : Set G) = ⊤ := by
    ext h
    simp [Subgroup.mem_centralizer_singleton_iff]
  simp [centralSize, ht, Nat.card_eq_fintype_card]

private theorem odd_size (hg : Odd (Fintype.card G)) (g : G) : Odd (centralSize g) := by
  apply hg.of_dvd_nat
  simpa only [centralSize, Nat.card_eq_fintype_card] using
    (Subgroup.centralizer ({g} : Set G)).card_subgroup_dvd_card

private theorem self_inverse (hg : Odd (Fintype.card G)) {g : G} (h : g⁻¹ = g) : g = 1 := by
  have hs : g ^ 2 = 1 := by simpa only [pow_two, h] using inv_mul_cancel g
  have hdiv : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hs
  have ho : Odd (orderOf g) := hg.of_dvd_nat orderOf_dvd_card
  have he : orderOf g = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h1 | h2
    · exact h1
    · obtain ⟨t, ht⟩ := ho
      omega
  simpa using (orderOf_eq_one_iff.mp he)

/-- Inversion pairs returns in an odd-order group, fixing the fourth residue of every star moment. -/
theorem centralizer_moment_mod_four (hg : Odd (Fintype.card G)) (n s : ℕ)
    [DecidableEq G] :
    (∑ g ∈ univ.filter (fun g : G => g ^ n = 1),
      Nat.card (Subgroup.centralizer ({g} : Set G)) ^ s) ≡
      (univ.filter (fun g : G => g ^ n = 1)).card * Fintype.card G ^ s [MOD 4] := by
  classical
  let S := univ.filter (fun g : G => g ^ n = 1)
  let w (g : G) : ZMod 4 := ((centralSize g ^ s : ℕ) : ZMod 4) - ((Fintype.card G ^ s : ℕ) : ZMod 4)
  have cancel (g : G) : w g + w g⁻¹ = 0 := by
    obtain ⟨u,hu⟩ := (odd_size hg g).pow (n := s)
    obtain ⟨v,hv⟩ := hg.pow (n := s)
    simp only [w, inv_size, hu, hv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    calc
      _ = (4 : ZMod 4) * (u - v : ZMod 4) := by ring
      _ = 0 := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
  have fixed (g : G) (hw : w g ≠ 0) (h : g⁻¹ = g) : False := by
    have ho := self_inverse hg h
    simp [w, ho, size_one] at hw
  have closed (g : G) (h : g ∈ S) : g⁻¹ ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and] at h ⊢
    simp [inv_pow, h]
  have zero : ∑ g ∈ S, w g = 0 :=
    sum_involution (fun g _ => g⁻¹) (fun g _ => cancel g) (fun g _ => fixed g) closed
      (fun g _ => inv_inv g)
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  simpa [S, w, centralSize, sum_sub_distrib, sub_eq_zero, nsmul_eq_mul] using zero

end D5.S3.FiniteGroups.HeapDiscrepancy.OddOrderStars
