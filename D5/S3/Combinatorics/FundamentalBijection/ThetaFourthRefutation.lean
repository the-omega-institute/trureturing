/- GID: D5/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.List.Permutation, mathlib/module/Mathlib.Data.List.Sublists, mathlib/module/Mathlib.RingTheory.PowerSeries.Basic]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/FundamentalBijection/ThetaFixedDefs.fourthClaim; result=D5/S3/Combinatorics/FundamentalBijection/ThetaFourthRefutation.result; claim=D5/S3/Combinatorics/FundamentalBijection/ThetaFixedDefs.fourthClaim
   digest: The length-six count of 231-avoiders fixed by theta to the fourth power refutes the proposed series. -/

import D5.S3.Combinatorics.FundamentalBijection.ThetaFixedDefs
import Lean.Elab.Tactic.Cbv
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.FundamentalBijection.ThetaFourthRefutation

open D5.S3.Combinatorics.ArrowWilfDefs
open ThetaFixedDefs PowerSeries

private def is231 : List ℕ → Bool
  | [b, c, a] => decide (a < b ∧ b < c)
  | _ => false

private theorem contains231_iff (p : List ℕ) :
    Contains [2, 3, 1] [] 3 p ↔ (p.sublistsLen 3).any is231 = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hlt, _, hsub, _⟩
    change [x 2, x 3, x 1].Sublist p at hsub
    refine ⟨[x 2, x 3, x 1], List.mem_sublistsLen.mpr ⟨hsub, rfl⟩, ?_⟩
    simpa only [is231, decide_eq_true_eq] using
      And.intro (hlt 1 (by decide) (by decide)) (hlt 2 (by decide) (by decide))
  · rintro ⟨word, hw, horder⟩
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hw
    obtain ⟨b, c, a, rfl⟩ := List.length_eq_three.mp hlen
    have habc : a < b ∧ b < c := by
      simpa only [is231, decide_eq_true_eq] using horder
    have ha : a ∈ p := hsub.subset (by simp)
    have hb : b ∈ p := hsub.subset (by simp)
    have hc : c ∈ p := hsub.subset (by simp)
    let x : ℕ → ℕ := fun i => if i = 1 then a else if i = 2 then b else c
    refine ⟨x, ?_, ?_, ?_, by simp⟩
    · intro i hlo hhi
      have hi : i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl
      · simpa [x] using habc.1
      · simpa [x] using habc.2
    · intro i hlo hhi
      have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi with rfl | rfl | rfl <;> simp [x, ha, hb, hc]
    · simpa [x] using hsub

private def fixed231Words (n : ℕ) : List (List ℕ) :=
  (List.range' 1 n).permutations'.filter fun p =>
    !((p.sublistsLen 3).any is231) && decide (theta^[4] p = p)

private theorem fixed231_eq (n : ℕ) :
    fixedAvoiders n 4 [2, 3, 1] = ((fixed231Words n).toFinset : Set (List ℕ)) := by
  ext p
  change (p.Perm (List.range' 1 n) ∧ ¬ Contains [2, 3, 1] [] 3 p ∧ theta^[4] p = p)
    ↔ p ∈ ((fixed231Words n).toFinset : Set (List ℕ))
  have not_eq_true_iff (b : Bool) : (!b) = true ↔ b = false := by
    cases b <;> decide
  simp only [Finset.mem_coe, List.mem_toFinset, fixed231Words, List.mem_filter,
    List.mem_permutations', Bool.and_eq_true, not_eq_true_iff, Bool.eq_false_iff,
    decide_eq_true_eq, contains231_iff]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 2000000 in
private theorem fixed231_length_six : (fixed231Words 6).length = 25 := by
  decide_cbv

private theorem fixed231_ncard_six : (fixedAvoiders 6 4 [2, 3, 1]).ncard = 25 := by
  have hnodup : (fixed231Words 6).Nodup :=
    ((List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ List.nodup_range')).filter _
  simpa only [fixed231_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]
    using fixed231_length_six

private theorem required_coeff_six (F : PowerSeries ℤ)
    (h : F * (1 - X - X ^ 2 - 2 * X ^ 4 - X ^ 5 - X ^ 6) = 1) : coeff 6 F = 26 := by
  have hshift : F * (1 - X - X ^ 2 - 2 * X ^ 4 - X ^ 5 - X ^ 6) =
      F - X ^ 1 * F - X ^ 2 * F - X ^ 4 * F - X ^ 4 * F - X ^ 5 * F - X ^ 6 * F := by
    ring
  rw [hshift] at h
  have coefficient (n : ℕ) := congrArg (coeff n) h
  simp only [map_sub, coeff_X_pow_mul', coeff_one] at coefficient
  have h0 := coefficient 0
  have h1 := coefficient 1
  have h2 := coefficient 2
  have h3 := coefficient 3
  have h4 := coefficient 4
  have h5 := coefficient 5
  have h6 := coefficient 6
  norm_num at h0 h1 h2 h3 h4 h5 h6
  omega

/-- The proposed fourth-iterate series fails for 231 at degree six. -/
theorem result : ¬ ThetaFixedDefs.fourthClaim := by
  intro h
  have h231 : [2, 3, 1] ∈ ({[2, 3, 1], [3, 1, 2]} : Set (List ℕ)) := by simp
  have h26 := required_coeff_six (gf 4 [2, 3, 1]) (h [2, 3, 1] h231)
  have h25 : coeff 6 (gf 4 [2, 3, 1]) = 25 := by
    simp only [gf, coeff_mk, fixed231_ncard_six, Nat.cast_ofNat]
  exact (by decide : (25 : ℤ) ≠ 26) (h25.symm.trans h26)

end D5.S3.Combinatorics.FundamentalBijection.ThetaFourthRefutation
