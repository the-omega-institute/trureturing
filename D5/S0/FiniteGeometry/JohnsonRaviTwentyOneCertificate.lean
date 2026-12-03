/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyOneShiftMaximum.result_twentyone; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate.aggregateCheck
   digest: Checked modular deficit and occupancy bounds for twenty-one shifts. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyShiftMaximum

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open Finset
open scoped BigOperators
namespace TwentyOne

/-- The 21-shift deficit on the cyclic residue group. -/
def twentyOneDeficit (r : ZMod 27) : ℕ :=
  21 * r.val + 6 * omittedMin r.val - r.val ^ 2

/-- The 21-deficit is the checked 20-deficit increment by the truncated cyclic distance. -/
theorem increment (r : ZMod 27) :
    twentyOneDeficit r = Twenty.twentyDeficit r + min (cyclicDistance r) 9 := by
  exact (by decide +kernel :
    ∀ r : ZMod 27,
      twentyOneDeficit r = Twenty.twentyDeficit r + min (cyclicDistance r) 9) r

/-- The 21-deficit is subadditive on the cyclic residue group. -/
theorem subadditive : ∀ r t : ZMod 27,
    twentyOneDeficit (r + t) ≤ twentyOneDeficit r + twentyOneDeficit t := by
  decide +kernel

/-- Closed form after splitting off complete 27-point blocks. -/
theorem formula (t : ℕ) :
    21 * t - twentyOneDeficit (t : ZMod 27) =
      21 * (t - t % 27) + (t % 27) ^ 2 -
        6 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  rw [max_eq_right (Nat.zero_le _)]
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + twentyOneDeficit r =
      21 * r.val + 6 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have ht := Nat.mod_le t 27
  omega

/-- The deficit is even, which is the parity input at the odd endpoint. -/
theorem even : ∀ r : ZMod 27, Even (twentyOneDeficit r) := by
  decide +kernel

/-- Negating a residue preserves the deficit. -/
theorem neg : ∀ r : ZMod 27,
    twentyOneDeficit (-r) = twentyOneDeficit r := by
  decide +kernel

/-- The finite residue construction attains the 21-deficit. -/
theorem residue_attainment : ∀ r : ZMod 27,
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount (cubeInitialSegment 21) (cubeInitialSegment r.val) +
        twentyOneDeficit r = 21 * r.val := by
  decide +kernel

open scoped BigOperators
open Finset
open SeventeenCertificate (tripleResidue)
open EighteenCertificate (Profile M selectProfile profile_of_shiftCount M_sum_le tripleHorizontal)

/-- Prefix size, smaller residue, transverse loss, exact spread, and horizontal lower bound. -/
def profileRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(7, 8, 5, 5, 30), (7, 11, 6, 6, 36), (7, 12, 6, 6, 36),
   (9, 8, 5, 5, 40), (9, 11, 6, 6, 48), (9, 12, 6, 6, 48),
   (11, 8, 5, 5, 50), (11, 10, 7, 7, 44), (11, 11, 6, 6, 60),
   (11, 12, 6, 6, 60), (11, 13, 7, 7, 54)]

private def aggregateFits (s : ℕ) (r : ZMod 27) (q f h : ℕ) : Prop :=
  q + 2 ≤ min (cyclicDistance r) 9 ∧ f ≤ q ∧
    h ≤ (s - 1) * q ∧ h + (21 - s) * q + 2 ≤ twentyOneDeficit r

private instance (s : ℕ) (r : ZMod 27) (q f h : ℕ) :
    Decidable (aggregateFits s r q f h) := by
  unfold aggregateFits
  infer_instance

private def aggregateCheck (p : Profile) (r : ZMod 27) (q f : ℕ) : Bool :=
  decide ((selectProfile p.shiftCount q = p ∧
    (p.shiftCount, cyclicDistance r, q, f, M p r f) ∈ profileRows) ↔
    selectProfile p.shiftCount q = p ∧ aggregateFits p.shiftCount r q f (M p r f))

private theorem aggregate_checked (p : Profile) :
    ((List.range 27).all fun r => (List.range 8).all fun q =>
      (List.range 8).all (aggregateCheck p (r : ZMod 27) q)) = true := by
  cases p <;> decide +kernel

private def lastCheck (r : ZMod 27) (q f : ℕ) : Bool :=
  decide (¬ aggregateFits 19 r q f (Twenty.last r f))

private theorem last_checked :
    ((List.range 27).all fun r => (List.range 8).all fun q =>
      (List.range 8).all (lastCheck (r : ZMod 27) q)) = true := by
  decide +kernel

/-- A 19-shift prefix is impossible under the 21-shift cap and parity margin. -/
theorem last_prefix_impossible {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (q h f : ℕ) (r : ZMod 27)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, Twenty.lastLocal (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f)
    (hfg : f ≤ q) (hq : q + 2 ≤ min (cyclicDistance r) 9)
    (hhq : h ≤ 18 * q) (hstrict : h + 2 * q + 2 ≤ twentyOneDeficit r) : False := by
  have h8 : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ 8 := by omega
  have hsum := Twenty.last_sum I a b c h8
  rw [hr, hf] at hsum
  have hrCheck := List.all_eq_true.mp last_checked r.val (List.mem_range.mpr r.val_lt)
  have hqCheck := List.all_eq_true.mp hrCheck q (List.mem_range.mpr (by omega))
  have hcheck := List.all_eq_true.mp hqCheck f (List.mem_range.mpr (by omega))
  simp only [lastCheck, ZMod.natCast_zmod_val, decide_eq_true_eq, aggregateFits,
    Nat.reduceSub] at hcheck
  exact hcheck ⟨hq, hfg, hsum.trans (hh.trans hhq), by omega⟩

/-- A prefix of size 7 through 17 reduces to one of exactly eleven table rows. -/
theorem aggregate_profiles {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q h f : ℕ) (r : ZMod 27)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, tripleHorizontal s q (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f)
    (hfg : f ≤ q) (hq : q + 2 ≤ min (cyclicDistance r) 9)
    (hhq : h ≤ (s - 1) * q) (hstrict : h + (21 - s) * q + 2 ≤ twentyOneDeficit r) :
    ∃ low ≤ h, (s, cyclicDistance r, q, f, low) ∈ profileRows := by
  obtain ⟨p, hps, hp, hlocal⟩ := profile_of_shiftCount s q hs
  have h8 : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ 8 := by omega
  have hM := M_sum_le I a b c p h8
  simp only [hr, hf, hlocal] at hM
  have hM' := hM.trans hh
  have hrCheck := List.all_eq_true.mp (aggregate_checked p) r.val (List.mem_range.mpr r.val_lt)
  have hqCheck := List.all_eq_true.mp hrCheck q (List.mem_range.mpr (by omega))
  have hcheck := List.all_eq_true.mp hqCheck f (List.mem_range.mpr (by omega))
  simp only [aggregateCheck, ZMod.natCast_zmod_val, decide_eq_true_eq, hps] at hcheck
  exact ⟨_, hM', (hcheck.mpr ⟨hp, hq, hfg, hM'.trans hhq, by omega⟩).2⟩


/-- The partial fibre is described by total occupancy, minimum and maximum slice size. -/
def PartialPattern (s m a b c : ℕ) : Prop :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  let sum := a + b + c
  match m with
  | 8 => sum = 8 ∧ ((lo = 1 ∧ hi = 6) ∨ (s = 7 ∧ lo = 0 ∧ hi = 5))
  | 10 => sum = 10 ∧ lo = 1 ∧ hi = 8
  | 11 => sum = 11 ∧ lo = 0 ∧ hi = 6
  | 12 => sum = 12 ∧ ((lo = 0 ∧ hi = 6) ∨ (s = 11 ∧ lo = 2 ∧ hi = 8))
  | 13 => (sum = 13 ∧ lo = 2 ∧ hi = 9) ∨ (sum = 67 ∧ lo = 20 ∧ hi = 27)
  | _ => False

private def allowedOccupancy (s m : ℕ) (a b c : Fin 28) : Prop :=
  a.val + b.val + c.val = 0 ∨ a.val + b.val + c.val = 81 ∨
    PartialPattern s m a.val b.val c.val

private instance (s m : ℕ) (a b c : Fin 28) : Decidable (allowedOccupancy s m a b c) := by
  unfold allowedOccupancy PartialPattern
  split <;> infer_instance

private def stepCheck (s : ℕ) (r : ZMod 27) (q f a b c : ℕ) : Bool :=
  if ha : a < 28 then
    if hb : b < 28 then
      if hc : c < 28 then
        let a' : Fin 28 := ⟨a, ha⟩
        let b' : Fin 28 := ⟨b, hb⟩
        let c' : Fin 28 := ⟨c, hc⟩
        let g := spread a b c
        let h := tripleHorizontal s q a' b' c' +
          M (selectProfile s q) (r - tripleResidue a' b' c') (f - g)
        decide (g ≤ f → h ≤ (s - 1) * q → h + (21 - s) * q + 2 ≤ twentyOneDeficit r →
          allowedOccupancy s r.val a' b' c')
      else false
    else false
  else false

private def rowAt (s r q f a : ℕ) : Bool :=
  let lo := a - f
  let len := min 28 (a + f + 1) - lo
  (List.range' lo len).all fun b => (List.range' (max lo (b - f))
    (min (lo + len) (b + f + 1) - max lo (b - f))).all fun c =>
      stepCheck s (r : ZMod 27) q f a b c

private theorem step_checked_at {s q f a b c r : ℕ}
    (hrow : rowAt s r q f a = true) (hb : b < 28) (hc : c < 28)
    (hspread : spread a b c ≤ f) :
    stepCheck s (r : ZMod 27) q f a b c = true := by
  unfold rowAt at hrow
  have hdiff : b ≤ a + f ∧ a ≤ b + f ∧ c ≤ a + f ∧ a ≤ c + f ∧
      b ≤ c + f ∧ c ≤ b + f := by
    unfold spread at hspread
    omega
  have hb' : b ∈ List.range' (a - f) (min 28 (a + f + 1) - (a - f)) := by
    rw [List.mem_range']
    refine ⟨b - (a - f), by omega, ?_⟩
    simp
    omega
  have hc' : c ∈ List.range' (max (a - f) (b - f))
      (min (a - f + (min 28 (a + f + 1) - (a - f))) (b + f + 1) -
        max (a - f) (b - f)) := by
    rw [List.mem_range']
    refine ⟨c - max (a - f) (b - f), by omega, ?_⟩
    simp
    omega
  exact List.all_eq_true.mp (List.all_eq_true.mp hrow b hb') c hc'

private def checkRow (row : ℕ × ℕ × ℕ × ℕ × ℕ) (r : ℕ) : Bool :=
  (List.range 28).all (rowAt row.1 r row.2.2.1 row.2.2.2.1)

private theorem occupancy_0 : checkRow (7, 8, 5, 5, 30) 8 = true := by
  decide +kernel

private theorem occupancy_1 : checkRow (7, 11, 6, 6, 36) 11 = true := by
  decide +kernel

private theorem occupancy_2 : checkRow (7, 12, 6, 6, 36) 12 = true := by
  decide +kernel

private theorem occupancy_3 : checkRow (9, 8, 5, 5, 40) 8 = true := by
  decide +kernel

private theorem occupancy_4 : checkRow (9, 11, 6, 6, 48) 11 = true := by
  decide +kernel

private theorem occupancy_5 : checkRow (9, 12, 6, 6, 48) 12 = true := by
  decide +kernel

private theorem occupancy_6 : checkRow (11, 8, 5, 5, 50) 8 = true := by
  decide +kernel

private theorem occupancy_7 : checkRow (11, 10, 7, 7, 44) 10 = true := by
  decide +kernel

private theorem occupancy_8 : checkRow (11, 11, 6, 6, 60) 11 = true := by
  decide +kernel

private theorem occupancy_9 : checkRow (11, 12, 6, 6, 60) 12 = true := by
  decide +kernel

private theorem occupancy_10 : checkRow (11, 13, 7, 7, 54) 13 = true := by
  decide +kernel


private theorem steps_checked (row : ℕ × ℕ × ℕ × ℕ × ℕ)
    (hrow : row ∈ profileRows) : checkRow row row.2.1 = true := by
  simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact occupancy_0
  · exact occupancy_1
  · exact occupancy_2
  · exact occupancy_3
  · exact occupancy_4
  · exact occupancy_5
  · exact occupancy_6
  · exact occupancy_7
  · exact occupancy_8
  · exact occupancy_9
  · exact occupancy_10

private theorem step_checked {s m q f low : ℕ} (a b c : Fin 28)
    (hrow : (s, m, q, f, low) ∈ profileRows)
    (hg : spread a.val b.val c.val ≤ f) :
    stepCheck s (m : ZMod 27) q f a.val b.val c.val = true := by
  have ha := List.all_eq_true.mp (steps_checked _ hrow) a.val
    (List.mem_range.mpr a.isLt)
  exact step_checked_at ha b.isLt c.isLt hg

/-- Each individual step is classified by subtracting it and using the lower
bound for the remaining fibers. This applies to any number of fibers. -/
theorem forced_occupancy {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q h f : ℕ) (r : ZMod 27)
    (hm : r.val ≤ 13)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, tripleHorizontal s q (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f)
    (hfg : f ≤ q) (hq : q + 2 ≤ min (cyclicDistance r) 9)
    (hhq : h ≤ (s - 1) * q) (hstrict : h + (21 - s) * q + 2 ≤ twentyOneDeficit r)
    (j : ι) (hj : j ∈ I) :
    (a j).val + (b j).val + (c j).val = 0 ∨
      (a j).val + (b j).val + (c j).val = 81 ∨
      PartialPattern s r.val (a j).val (b j).val (c j).val := by
  classical
  obtain ⟨low, _, hrow⟩ := aggregate_profiles I a b c s q h f r hs hr hh hf hfg hq hhq hstrict
  have hdist : cyclicDistance r = r.val := by
    unfold cyclicDistance
    omega
  rw [hdist] at hrow
  obtain ⟨p, _, hp, hlocal⟩ := profile_of_shiftCount s q hs
  let g := spread (a j).val (b j).val (c j).val
  let rest := I.erase j
  have hrestf : (∑ i ∈ rest, spread (a i).val (b i).val (c i).val) + g = f :=
    (sum_erase_add _ _ hj).trans hf
  have hrestr : (∑ i ∈ rest, tripleResidue (a i) (b i) (c i)) =
      r - tripleResidue (a j) (b j) (c j) :=
    eq_sub_of_add_eq ((sum_erase_add _ _ hj).trans hr)
  have h8 : (∑ i ∈ rest, spread (a i).val (b i).val (c i).val) ≤ 8 := by omega
  have hM := M_sum_le rest a b c p h8
  rw [hrestr, show (∑ i ∈ rest, spread (a i).val (b i).val (c i).val) = f - g by omega, ← hp] at hM
  have hrestM : M (selectProfile s q) (r - tripleResidue (a j) (b j) (c j)) (f - g) ≤
      ∑ i ∈ rest, tripleHorizontal s q (a i) (b i) (c i) :=
    hM.trans_eq (sum_congr rfl fun i _ => by rw [hp, hlocal])
  have hadd := sum_erase_add I (fun i => tripleHorizontal s q (a i) (b i) (c i)) hj
  have hstep := step_checked (a j) (b j) (c j) hrow (by change g ≤ f; omega)
  rw [ZMod.natCast_zmod_val] at hstep
  simp only [stepCheck, dite_eq_left (a j).isLt, dite_eq_left (b j).isLt,
    dite_eq_left (c j).isLt, decide_eq_true_eq] at hstep
  let L := tripleHorizontal s q (a j) (b j) (c j) +
    M (selectProfile s q) (r - tripleResidue (a j) (b j) (c j)) (f - g)
  change g ≤ f → L ≤ (s - 1) * q → L + (21 - s) * q + 2 ≤ twentyOneDeficit r →
    allowedOccupancy s r.val (a j) (b j) (c j) at hstep
  have hL : L ≤ h := by
    dsimp only [L]
    change (∑ i ∈ rest, tripleHorizontal s q (a i) (b i) (c i)) + _ = _ at hadd
    omega
  exact hstep (by omega) (hL.trans hhq) (by omega)

end TwentyOne
end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
