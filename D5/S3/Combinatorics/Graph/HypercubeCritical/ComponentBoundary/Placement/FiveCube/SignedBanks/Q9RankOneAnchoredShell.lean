/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9RankOneAnchoredShell
   generality: G
   mirror-B: none(waiver:lean-only-research-delivery)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An origin anchor confines a rank-one field to the five weight-four free words. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneBankCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9CycleShellCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.CubeBitMoves

/-! A chosen vertex at the free origin of a shared bank determines the
two chosen occupancy profiles of a rank-one component. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9RankOneAnchoredShell

open Finset Module
open BalancedCriticalSpectrum (Q IsBalanced flip)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.LinearAlgebra.DiagonalCodeShortening (shorten)
open Q9ChosenBankTransport (chosenSupport lift transverse)
open Q9TransverseEdgeProfile (bank mem_bank)
open Q9TransverseSelfDual (code)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ModThreeTransverseCompression (freeAction freeSignAction freeTwist)
open Q9IsotropicHuang (flipSign)
open Q9CycleShellCapacity (Label shellCoeff freeRow inCycle chosenParity chosenFreeMask chosenAt)
open private bank_ratio from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9RankOneBankCapacity
open private raw_sites raw_sites_nonempty cross_dist from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedSplitParity
open private sites mem_sites from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9MixedParityPlane
open private bankMod freeAction_apply freeSignAction_apply lift_parity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private freeSignInt from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private free from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9OppositeMixedParity
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "𝔽₃" => ZMod 3
local notation "origin" => (fun _ : Fin 5 => false)

private theorem shell_prefix_sign :
    ∀ u : Q 5, hammingDist origin u = 4 → freeSignInt u = -1 := by decide +kernel

open Classical in
/-- A chosen origin in the other component confines the anchor field to the
weight-four free shell. Rank one transports its support to banks of the same
transverse parity and the support of its free Huang image to the other parity. -/
theorem exists_anchored_shell_profile {C D : Finset (Q 9)} {b : Bool} {q : Q 4}
    (hr : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : IsBalanced D)
    (hline : finrank 𝔽₃ (shorten code (chosenSupport D b)) = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (hanchor : lift origin q ∈ bank C transverse b q)
    (hq : q ∈ chosenSupport D b) :
    ∃ f : Q 5 → 𝔽₃, f ≠ 0 ∧
      (∀ u, f u ≠ 0 → hammingDist origin u = 4) ∧
      ∀ (p : Q 4) (u : Q 5),
        lift u p ∈ bank D transverse b p ↔
          p ∈ chosenSupport D b ∧
            (if cubeParity p = cubeParity q then f u else freeAction f u) ≠ 0 := by
  obtain ⟨σ, hs⟩ := hbal
  let f := bankMod D σ b q
  have hshell (u : Q 5) (hu : f u ≠ 0) : hammingDist origin u = 4 :=
    cross_dist hsep hmask hanchor ((raw_sites hs q u).mp (mem_sites.mpr hu))
  have hsign : freeSignAction f = -f := by
    funext u
    rw [freeSignAction_apply, Pi.neg_apply]
    by_cases hu : f u = 0
    · rw [hu, mul_zero, neg_zero]
    · rw [shell_prefix_sign u (hshell u hu), Int.cast_neg, Int.cast_one, neg_one_mul]
  have htwist : freeTwist f = -freeAction f := by
    change freeAction (freeSignAction f) = _
    rw [hsign, map_neg]
  obtain ⟨v, hv⟩ := raw_sites_nonempty hs hq
  refine ⟨f, fun hz => (mem_sites.mp hv) (congrFun hz v), hshell, fun p u => ?_⟩
  by_cases hp : p ∈ chosenSupport D b
  · obtain ⟨a, ha, he⟩ := bank_ratio hr hs hline hq hp
    change bankMod D σ b p =
      a • (if cubeParity p = cubeParity q then f else freeTwist f) at he
    rw [← raw_sites hs p u, mem_sites, he]
    by_cases hpar : cubeParity p = cubeParity q <;>
      simp [hp, hpar, htwist, Pi.smul_apply, smul_eq_mul, ha]
  · have hempty : ¬ (bank D transverse b p).Nonempty := by
      simpa [chosenSupport] using hp
    exact ⟨fun hu => (hempty ⟨_, hu⟩).elim, fun h => (hp h.1).elim⟩

#print axioms exists_anchored_shell_profile

private def freeWord (u : Fin 32) : Q 5 := cubeBitVec 5 (BitVec.ofFin u)

private theorem code_exists (g : Fin 32 → 𝔽₃)
    (hzero : ∀ u, hammingDist origin (freeWord u) ≠ 4 → g u = 0) :
    ∃ label : Label, ∀ u : Fin 32, (shellCoeff label.val u.val : 𝔽₃) = g u := by
  let a := (g 15).val
  let b := (g 23).val
  let c := (g 27).val
  let d := (g 29).val
  let e := (g 30).val
  let n := a + 3 * b + 9 * c + 27 * d + 81 * e
  have ha : a < 3 := (g 15).val_lt
  have hb : b < 3 := (g 23).val_lt
  have hc : c < 3 := (g 27).val_lt
  have hd : d < 3 := (g 29).val_lt
  have he : e < 3 := (g 30).val_lt
  have hn : n < 243 ∧ n % 3 = a ∧ n / 3 % 3 = b ∧
      n / 9 % 3 = c ∧ n / 27 % 3 = d ∧ n / 81 % 3 = e := by
    dsimp [n]
    omega
  refine ⟨⟨n, hn.1⟩, fun u => ?_⟩
  let castDigit (k : ℕ) : 𝔽₃ := k
  fin_cases u <;> first
    | exact (congrArg castDigit hn.2.1).trans (ZMod.natCast_zmod_val _)
    | exact (congrArg castDigit hn.2.2.1).trans (ZMod.natCast_zmod_val _)
    | exact (congrArg castDigit hn.2.2.2.1).trans (ZMod.natCast_zmod_val _)
    | exact (congrArg castDigit hn.2.2.2.2.1).trans (ZMod.natCast_zmod_val _)
    | exact (congrArg castDigit hn.2.2.2.2.2).trans (ZMod.natCast_zmod_val _)
    | exact (hzero _ (by decide +kernel)).symm

-- Flipping either odd-indexed bit changes between the two prefix conventions.
private def rowSign (u : Q 5) : 𝔽₃ := if u 1 = u 3 then 1 else -1

private theorem rowSign_ne_zero (u : Q 5) : rowSign u ≠ 0 := by
  unfold rowSign
  split <;> simp

private def rowStep (u : Fin 32) (i : Fin 5) : ℕ := u.val ^^^ 2 ^ i.val

private def wordOdd (width word : ℕ) : Bool :=
  (List.range width).countP word.testBit % 2 == 1

private def rowCoeff (u : Fin 32) (i : Fin 5) : ℕ :=
  if wordOdd 5 (u.val &&& (2 ^ i.val - 1)) then 2 else 1

private theorem rowStep_signed_flip : ∀ (u : Fin 32) (i : Fin 5),
    let v := Fin.ofNat 32 (rowStep u i)
    v.val = rowStep u i ∧ freeWord v = flip (freeWord u) i ∧
      (rowCoeff u i : 𝔽₃) * rowSign (freeWord v) =
        rowSign (freeWord u) * (flipSign i (freeWord u) : 𝔽₃) := by
  decide +kernel

private theorem freeRow_cast (n : ℕ) (u : Fin 32) :
    (freeRow n u.val : 𝔽₃) =
      ∑ i : Fin 5, (rowCoeff u i : 𝔽₃) * (shellCoeff n (rowStep u i) : 𝔽₃) := by
  change ((([1, 2, 4, 8, 16].foldl (fun sum step =>
    sum + (if wordOdd 5 (u.val &&& (step - 1)) then 2 else 1) *
      shellCoeff n (u.val ^^^ step)) 0) % 3 : ℕ) : 𝔽₃) = _
  simp [rowCoeff, rowStep, Fin.sum_univ_succ, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    add_assoc]
  rw [Nat.mod_one, ← Nat.and_two_pow_sub_one_eq_mod u.val 2,
    ← Nat.and_two_pow_sub_one_eq_mod u.val 3, ← Nat.and_two_pow_sub_one_eq_mod u.val 4]

private theorem freeRow_eq_action (f : Q 5 → 𝔽₃) (label : Label)
    (hcoeff : ∀ u : Fin 32, (shellCoeff label.val u.val : 𝔽₃) =
      rowSign (freeWord u) * f (freeWord u)) (u : Fin 32) :
    (freeRow label.val u.val : 𝔽₃) = rowSign (freeWord u) * freeAction f (freeWord u) := by
  rw [freeRow_cast, freeAction_apply, mul_sum]
  apply sum_congr rfl
  intro i _
  obtain ⟨hv, hflip, hsign⟩ := rowStep_signed_flip u i
  rw [← hv, hcoeff, ← mul_assoc, hsign, hflip, mul_assoc]

open Classical in
/-- The five ternary shell digits encode both chosen bank profiles. The
free-row calculation uses the replay's true-prefix orientation. -/
theorem exists_anchored_shell_label {C D : Finset (Q 9)} {b : Bool} {q : Q 4}
    (hr : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : IsBalanced D)
    (hline : finrank 𝔽₃ (shorten code (chosenSupport D b)) = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map free)
    (hanchor : lift origin q ∈ bank C transverse b q)
    (hq : q ∈ chosenSupport D b) :
    ∃ label : Label, label.val ≠ 0 ∧ ∀ (p : Q 4) (u : Fin 32),
      lift (cubeBitVec 5 (BitVec.ofFin u)) p ∈ bank D transverse b p ↔
        p ∈ chosenSupport D b ∧
          (if cubeParity p = cubeParity q then (shellCoeff label.val u.val : 𝔽₃)
            else (freeRow label.val u.val : 𝔽₃)) ≠ 0 := by
  obtain ⟨f, hf, hshell, hprofile⟩ :=
    exists_anchored_shell_profile hr hbal hline hsep hmask hanchor hq
  obtain ⟨label, hcoeff⟩ := code_exists (fun u => rowSign (freeWord u) * f (freeWord u))
    (fun u hu => by rw [not_ne_iff.mp (fun hn => hu (hshell _ hn)), mul_zero])
  refine ⟨label, fun hz => hf ?_, fun p u => ?_⟩
  · funext v
    let u := ((cubeBitVec 5).symm v).toFin
    have hv : freeWord u = v := (cubeBitVec 5).apply_symm_apply v
    have hzero : ∀ x : Fin 32, shellCoeff 0 x.val = 0 := by decide +kernel
    have h := hcoeff u
    rw [hz, hzero, Nat.cast_zero, hv] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (rowSign_ne_zero v)
  · change lift (freeWord u) p ∈ bank D transverse b p ↔ _
    rw [hprofile, hcoeff, freeRow_eq_action f label hcoeff]
    by_cases hp : cubeParity p = cubeParity q <;> simp [hp, rowSign_ne_zero]

#print axioms exists_anchored_shell_label

private def bankWord (p : Fin 16) : Q 4 := cubeBitVec 4 (BitVec.ofFin p)

private theorem freeWord_parity :
    ∀ u : Fin 32, wordOdd 5 u.val = cubeParity (freeWord u) := by decide +kernel

private theorem bankWord_parity :
    ∀ p : Fin 16, wordOdd 4 p.val = cubeParity (bankWord p) := by decide +kernel

private theorem chosenFreeMask_bit (n : ℕ) (u : Fin 32) :
    (chosenFreeMask n).testBit u.val =
      (if wordOdd 5 u.val then freeRow n u.val != 0 else shellCoeff n u.val != 0) := by
  let test (v : ℕ) := if wordOdd 5 v then freeRow n v != 0 else shellCoeff n v != 0
  change Nat.testBit ((List.range 32).foldl
    (fun m v => if test v then m ||| (1 <<< v) else m) 0) u.val = test u.val
  have h (words : List ℕ) (mask : ℕ) :
      (words.foldl (fun m v => if test v then m ||| (1 <<< v) else m) mask).testBit u.val =
        (mask.testBit u.val || (test u.val && decide (u.val ∈ words))) := by
    induction words generalizing mask with
    | nil => simp
    | cons v words ih =>
      rw [List.foldl_cons, ih]
      by_cases hv : v = u.val
      · subst v
        cases test u.val <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
      · cases test v <;> simp [hv, Ne.symm hv, Nat.shiftLeft_eq]
  simpa [List.mem_range, u.isLt] using h (List.range 32) 0

private theorem cast_ne_zero {n : ℕ} (hn : n < 3) : (n : 𝔽₃) ≠ 0 ↔ n ≠ 0 := by
  constructor
  · intro h hz
    exact h (by simp [hz])
  · intro h hz
    apply h
    simpa [ZMod.val_natCast_of_lt hn] using congrArg ZMod.val hz

private theorem shellCoeff_lt (n u : ℕ) : shellCoeff n u < 3 := by
  unfold shellCoeff
  split <;> omega

private theorem freeRow_lt (n u : ℕ) : freeRow n u < 3 :=
  Nat.mod_lt _ (by decide)

open Classical in
/-- For a cycle support anchored at bank zero on the even chosen side, the
label's chosen bits agree with the actual graph at every bank and free word. -/
theorem exists_cycle_chosen_label {C D : Finset (Q 9)}
    (hr : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : IsBalanced D)
    (hline : finrank 𝔽₃ (shorten code (chosenSupport D false)) = 1)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hmask : ∀ T ∈ minimumDisplacements C D false 2, ¬ T ⊆ univ.map free)
    (hanchor : lift origin (cubeBitVec 4 0) ∈ bank C transverse false (cubeBitVec 4 0))
    (hcycle : ∀ p : Fin 16,
      cubeBitVec 4 (BitVec.ofFin p) ∈ chosenSupport D false ↔ inCycle p.val = true) :
    ∃ label : Label, label.val ≠ 0 ∧ ∀ (p : Fin 16) (u : Fin 32),
      lift (cubeBitVec 5 (BitVec.ofFin u)) (cubeBitVec 4 (BitVec.ofFin p)) ∈
        bank D transverse false (cubeBitVec 4 (BitVec.ofFin p)) ↔
      chosenAt label.val p.val u.val = true := by
  have hq : cubeBitVec 4 0 ∈ chosenSupport D false := (hcycle 0).mpr (by decide +kernel)
  have hqpar : cubeParity (cubeBitVec 4 (0 : BitVec 4)) = false := by decide +kernel
  obtain ⟨label, hn, hprofile⟩ :=
    exists_anchored_shell_label hr hbal hline hsep hmask hanchor hq
  refine ⟨label, hn, fun p u => ?_⟩
  change lift (freeWord u) (bankWord p) ∈ bank D transverse false (bankWord p) ↔ _
  have h := hprofile (bankWord p) u
  rw [hqpar] at h
  have hpar (hx : lift (freeWord u) (bankWord p) ∈ bank D transverse false (bankWord p)) :
      cubeParity (freeWord u) + cubeParity (bankWord p) = false :=
    (lift_parity _ _).symm.trans (mem_bank.mp hx).2.1
  have hcycle' : bankWord p ∈ chosenSupport D false ↔ inCycle p.val = true := hcycle p
  have hchosenParity : chosenParity p.val u.val = (wordOdd 4 p.val == wordOdd 5 u.val) := rfl
  rw [chosenAt, hchosenParity, chosenFreeMask_bit, bankWord_parity, freeWord_parity]
  simp only [Bool.and_eq_true_iff, ← hcycle']
  cases hp : cubeParity (bankWord p) <;> cases hu : cubeParity (freeWord u)
  · simpa [hp, hu, freeWord, cast_ne_zero (shellCoeff_lt label.val u.val)] using h
  · have hx : ¬ lift (freeWord u) (bankWord p) ∈ bank D transverse false (bankWord p) :=
      fun hm => by simpa [hp, hu, Bool.add_eq_xor] using hpar hm
    simp [hx]
  · have hx : ¬ lift (freeWord u) (bankWord p) ∈ bank D transverse false (bankWord p) :=
      fun hm => by simpa [hp, hu, Bool.add_eq_xor] using hpar hm
    simp [hx]
  · simpa [hp, hu, freeWord, cast_ne_zero (freeRow_lt label.val u.val)] using h

#print axioms exists_cycle_chosen_label

end Q9RankOneAnchoredShell
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
