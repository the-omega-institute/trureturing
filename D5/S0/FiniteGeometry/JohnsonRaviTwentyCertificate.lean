/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyShiftMaximum.result_twenty; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate.aggCheck
   digest: Finite prefix and occupancy bounds for the twenty-shift maximum. -/

import D5.S0.FiniteGeometry.JohnsonRaviEighteenShiftMaximum
import D5.S0.FiniteGeometry.JohnsonRaviNineteenCertificate

/-! # Finite occupancy certificates for twenty shifts -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Twenty

open Finset
open scoped BigOperators
open SeventeenCertificate (tripleResidue)
open NineteenCertificate (nineteenDeficit)
open EighteenCertificate (Profile M selectProfile profile_of_shiftCount M_sum_le tripleHorizontal)

def twentyDeficit (r : ZMod 27) : ℕ :=
  20 * r.val + 7 * omittedMin r.val - r.val ^ 2

theorem twenty_increment (r : ZMod 27) :
    twentyDeficit r = nineteenDeficit r + min (cyclicDistance r) 9 := by
  exact (by decide +kernel : ∀ t : ZMod 27, twentyDeficit t = nineteenDeficit t + min (cyclicDistance t) 9) r

theorem subadditive : ∀ r t : ZMod 27,
    twentyDeficit (r + t) ≤ twentyDeficit r + twentyDeficit t := by decide +kernel

theorem formula (t : ℕ) :
    20 * t - twentyDeficit (t : ZMod 27) =
      20 * (t - t % 27) + (t % 27) ^ 2 -
        7 * max 0 (max (t % 27 - 9) (2 * (t % 27) - 27)) := by
  rw [max_eq_right (Nat.zero_le _)]
  have h := (by decide +kernel : ∀ r : ZMod 27,
    r.val ^ 2 + twentyDeficit r = 20 * r.val + 7 * omittedMin r.val) (t : ZMod 27)
  rw [ZMod.val_natCast, omittedMin] at h
  have := Nat.mod_le t 27
  omega

theorem cube_upper (D C : Finset Cube) (hD : D.card = 20) :
    shiftTripleCount D C + twentyDeficit (C.card : ZMod 27) ≤ 20 * C.card := by
  have hC : C.card < 28 := (C.card_le_univ.trans_eq card_cube).trans_lt (by decide)
  have hOcc := (by decide +kernel : ∀ m : Fin 28,
    m.val ^ 2 + twentyDeficit (m.val : ZMod 27) = 20 * m.val + 7 * omittedMin m.val) ⟨C.card, hC⟩
  have h := cube_omitted_upper D C
  rw [hD] at h
  change _ + 7 * omittedMin C.card ≤ _ at h
  dsimp only at hOcc
  omega

theorem residue_attainment : ∀ r : ZMod 27,
    (cubeInitialSegment r.val).card = r.val ∧
      shiftTripleCount (cubeInitialSegment 20) (cubeInitialSegment r.val) +
        twentyDeficit r = 20 * r.val := by decide +kernel

private def lastRows : Array (Array ℕ) :=
#[
  #[0, 1000, 1000, 54, 1000, 1000, 102, 1000, 1000, 144, 1000, 1000, 180, 1000, 1000, 180, 1000, 1000, 144, 1000, 1000, 102, 1000, 1000, 54, 1000, 1000],
  #[1000, 18, 36, 1000, 70, 86, 1000, 116, 130, 1000, 156, 168, 1000, 190, 190, 1000, 168, 156, 1000, 130, 116, 1000, 86, 70, 1000, 36, 18],
  #[36, 54, 34, 52, 68, 84, 100, 114, 128, 142, 154, 166, 178, 188, 188, 178, 166, 154, 142, 128, 114, 100, 84, 68, 52, 34, 54],
  #[70, 52, 70, 48, 66, 82, 96, 112, 126, 138, 152, 164, 174, 186, 186, 174, 164, 152, 138, 126, 112, 96, 82, 66, 48, 70, 52],
  #[68, 84, 66, 84, 60, 78, 94, 106, 120, 136, 146, 158, 172, 180, 180, 172, 158, 146, 136, 120, 106, 94, 78, 60, 84, 66, 84],
  #[100, 82, 96, 78, 96, 70, 88, 104, 114, 130, 140, 152, 166, 174, 174, 166, 152, 140, 130, 114, 104, 88, 70, 96, 78, 96, 82],
  #[96, 112, 94, 106, 88, 106, 78, 96, 112, 120, 136, 148, 156, 170, 170, 156, 148, 136, 120, 112, 96, 78, 106, 88, 106, 94, 112],
  #[126, 108, 122, 104, 114, 96, 114, 84, 102, 118, 124, 140, 154, 158, 158, 154, 140, 124, 118, 102, 84, 114, 96, 114, 104, 122, 108],
  #[120, 136, 118, 130, 112, 120, 102, 120, 88, 106, 122, 126, 142, 156, 156, 142, 126, 122, 106, 88, 120, 102, 120, 112, 130, 118, 136]
]

private def last (r : ZMod 27) (f : ℕ) : ℕ :=
  (lastRows.getD f #[]).getD r.val 1000

def lastLocal (a b c : Fin 28) : ℕ :=
  nineteenDeficit (a.val : ZMod 27) + nineteenDeficit (b.val : ZMod 27) +
    nineteenDeficit (c.val : ZMod 27)

private def localCheck (a b c : ℕ) : Bool :=
  decide (spread a b c ≤ 8 →
    last ((a + b + c : ℕ) : ZMod 27) (spread a b c) ≤
      nineteenDeficit a + nineteenDeficit b + nineteenDeficit c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem local_checked :
    ((List.range 28).all fun a => (List.range 28).all fun b =>
      (List.range 28).all (localCheck a b)) = true := by
  decide +kernel

private theorem le_local (a b c : Fin 28) (hf : spread a.val b.val c.val ≤ 8) :
    last (tripleResidue a b c) (spread a.val b.val c.val) ≤ lastLocal a b c := by
  have ha := List.all_eq_true.mp local_checked a.val (List.mem_range.mpr a.isLt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)
  have h := List.all_eq_true.mp hb c.val (List.mem_range.mpr c.isLt)
  exact of_decide_eq_true h hf

private def addCheck (f g a b : ℕ) : Bool :=
  decide (f + g ≤ 8 →
    last ((a : ZMod 27) + (b : ZMod 27)) (f + g) ≤ last a f + last b g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem add_checked :
    ((List.range 9).all fun f => (List.range 9).all fun g =>
      (List.range 27).all fun a => (List.range 27).all (addCheck f g a)) = true := by
  decide +kernel

private theorem last_add (r t : ZMod 27) (f g : ℕ) (hfg : f + g ≤ 8) :
    last (r + t) (f + g) ≤ last r f + last t g := by
  have hf := List.all_eq_true.mp add_checked f (List.mem_range.mpr (by omega))
  have hg := List.all_eq_true.mp hf g (List.mem_range.mpr (by omega))
  have hr := List.all_eq_true.mp hg r.val (List.mem_range.mpr r.val_lt)
  have h := List.all_eq_true.mp hr t.val (List.mem_range.mpr t.val_lt)
  have hle := of_decide_eq_true h hfg
  simpa only [ZMod.natCast_zmod_val] using hle

private theorem last_sum {ι : Type*} (I : Finset ι) (a b c : ι → Fin 28)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ 8) :
    last (∑ i ∈ I, tripleResidue (a i) (b i) (c i))
      (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤
      ∑ i ∈ I, lastLocal (a i) (b i) (c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; decide
  | @insert i I hi ih =>
    simp only [sum_insert hi] at hf ⊢
    exact (last_add _ _ _ _ hf).trans (Nat.add_le_add (le_local _ _ _ (by omega)) (ih (by omega)))

private def strictCheck (r : ZMod 27) (q f : ℕ) : Bool :=
  decide (q + 1 ≤ min (cyclicDistance r) 9 →
    f ≤ q → last r f ≤ 18 * q → twentyDeficit r ≤ last r f + q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem strict_checked :
    ((List.range 27).all fun r => (List.range 9).all fun q =>
      (List.range 9).all (strictCheck (r : ZMod 27) q)) = true := by
  decide +kernel

/-- A rank-three prefix of nineteen shifts cannot produce a strict aggregate
violation with the nineteenth deficit as the single-slice loss. -/
theorem last_prefix_impossible {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (q h f : ℕ) (r : ZMod 27)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, lastLocal (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f)
    (hfg : f ≤ q) (hq : q + 1 ≤ min (cyclicDistance r) 9)
    (hhq : h ≤ 18 * q) (hstrict : h + q < twentyDeficit r) : False := by
  have h8 : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ 8 := by omega
  have hsum := last_sum I a b c h8
  rw [hr, hf] at hsum
  have hrCheck := List.all_eq_true.mp strict_checked r.val (List.mem_range.mpr r.val_lt)
  have hqCheck := List.all_eq_true.mp hrCheck q (List.mem_range.mpr (by omega))
  have hraw := List.all_eq_true.mp hqCheck f (List.mem_range.mpr (by omega))
  simp only [strictCheck, ZMod.natCast_zmod_val, decide_eq_true_eq] at hraw
  have hle := hraw hq hfg (hsum.trans (hh.trans hhq))
  omega

/-- The surviving rows, indexed by the smaller complementary residue. -/
def profileRows : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(7, 5, 4, 3, 22), (7, 5, 4, 4, 22), (7, 8, 5, 5, 30), (7, 12, 6, 6, 36),
   (9, 5, 4, 4, 30), (9, 8, 5, 5, 40), (9, 12, 6, 6, 48),
   (11, 5, 4, 4, 38), (11, 8, 5, 5, 50), (11, 11, 8, 8, 40),
   (11, 12, 6, 6, 60), (11, 13, 7, 7, 54)]

private def aggCheck (p : Profile) (r : ZMod 27) (q f : ℕ) : Bool :=
  let h := M p r f
  decide (selectProfile (Profile.shiftCount p) q = p → q + 1 ≤ min (cyclicDistance r) 9 →
    f ≤ q → h ≤ ((Profile.shiftCount p) - 1) * q → h + (20 - (Profile.shiftCount p)) * q < twentyDeficit r →
      ((Profile.shiftCount p), cyclicDistance r, q, f, h) ∈ profileRows)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem agg_checked (p : Profile) :
    ((List.range 27).all fun r => (List.range 9).all fun q =>
      (List.range 9).all (aggCheck p r q)) = true := by
  cases p <;> decide +kernel

/-- Every admissible aggregate with prefix 7 through 17 belongs to the listed rows. -/
theorem aggregate_profiles {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q h f : ℕ) (r : ZMod 27)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, tripleHorizontal s q (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f)
    (hfg : f ≤ q) (hq : q + 1 ≤ min (cyclicDistance r) 9)
    (hhq : h ≤ (s - 1) * q) (hstrict : h + (20 - s) * q < twentyDeficit r) :
    ∃ low ≤ h, (s, cyclicDistance r, q, f, low) ∈ profileRows := by
  obtain ⟨p, hps, hp, hlocal⟩ := profile_of_shiftCount s q hs
  have h8 : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) ≤ 8 := by omega
  have hM := M_sum_le I a b c p h8
  simp only [hr, hf, hlocal] at hM
  have hM' := hM.trans hh
  have hrCheck := List.all_eq_true.mp (agg_checked p) r.val (List.mem_range.mpr r.val_lt)
  have hqCheck := List.all_eq_true.mp hrCheck q (List.mem_range.mpr (by omega))
  have hcheck := List.all_eq_true.mp hqCheck f (List.mem_range.mpr (by omega))
  simp only [aggCheck, ZMod.natCast_zmod_val, decide_eq_true_eq, hps] at hcheck
  exact ⟨_, hM', hcheck hp hq hfg (hM'.trans hhq)
    ((Nat.add_le_add_right hM' _).trans_lt hstrict)⟩

/-- Sorted occupancy triples in the partial fiber, in the smaller orientation. -/
private def shapes (s r f : ℕ) : List (ℕ × ℕ × ℕ) :=
  match s, r, f with
  | 7, 5, 3 => [(0, 2, 3)]
  | _, 5, 4 => [(0, 1, 4)]
  | 7, 8, 5 => [(0, 3, 5), (1, 1, 6)]
  | _, 8, 5 => [(1, 1, 6)]
  | 11, 11, 8 => [(1, 1, 9)]
  | 11, 12, 6 => [(0, 6, 6), (2, 2, 8)]
  | _, 12, 6 => [(0, 6, 6)]
  | 11, 13, 7 => [(2, 2, 9)]
  | _, _, _ => []

private def occupanciesMatch (a b c : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (a + b + c = t.1 + t.2.1 + t.2.2 ∧ min a (min b c) = t.1 ∧ max a (max b c) = t.2.2)

/-- Empty and full fibers are allowed. The partial fiber has the indicated shape
or its complement according to the residue. -/
def allowedOccupancy (s : ℕ) (r : ZMod 27) (f : ℕ) (a b c : Fin 28) : Bool :=
  occupanciesMatch a.val b.val c.val (0, 0, 0) ||
    occupanciesMatch a.val b.val c.val (27, 27, 27) ||
    (shapes s (cyclicDistance r) f).any (fun t =>
      if r.val ≤ 13 then occupanciesMatch a.val b.val c.val t
      else occupanciesMatch (27 - a.val) (27 - b.val) (27 - c.val) t)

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
        decide (g ≤ f → h ≤ (s - 1) * q → h + (20 - s) * q < twentyDeficit r →
          allowedOccupancy s r f a' b' c' = true)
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_0_0 : checkRow (7, 5, 4, 3, 22) 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_0_1 : checkRow (7, 5, 4, 3, 22) 22 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_1_0 : checkRow (7, 5, 4, 4, 22) 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_1_1 : checkRow (7, 5, 4, 4, 22) 22 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_2_0 : checkRow (7, 8, 5, 5, 30) 8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_2_1 : checkRow (7, 8, 5, 5, 30) 19 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_3_0 : checkRow (7, 12, 6, 6, 36) 12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_3_1 : checkRow (7, 12, 6, 6, 36) 15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_4_0 : checkRow (9, 5, 4, 4, 30) 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_4_1 : checkRow (9, 5, 4, 4, 30) 22 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_5_0 : checkRow (9, 8, 5, 5, 40) 8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_5_1 : checkRow (9, 8, 5, 5, 40) 19 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_6_0 : checkRow (9, 12, 6, 6, 48) 12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_6_1 : checkRow (9, 12, 6, 6, 48) 15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_7_0 : checkRow (11, 5, 4, 4, 38) 5 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_7_1 : checkRow (11, 5, 4, 4, 38) 22 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_8_0 : checkRow (11, 8, 5, 5, 50) 8 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_8_1 : checkRow (11, 8, 5, 5, 50) 19 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_9_0 : checkRow (11, 11, 8, 8, 40) 11 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_9_1 : checkRow (11, 11, 8, 8, 40) 16 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_10_0 : checkRow (11, 12, 6, 6, 60) 12 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_10_1 : checkRow (11, 12, 6, 6, 60) 15 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_11_0 : checkRow (11, 13, 7, 7, 54) 13 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem row_11_1 : checkRow (11, 13, 7, 7, 54) 14 = true := by
  decide +kernel

set_option maxHeartbeats 12000000 in
private theorem steps_checked (row : ℕ × ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (hrow : row ∈ profileRows) (hr : r ∈ [row.2.1, 27 - row.2.1]) :
    checkRow row r = true := by
  simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
  · exact row_0_0
  · exact row_0_1
  · exact row_1_0
  · exact row_1_1
  · exact row_2_0
  · exact row_2_1
  · exact row_3_0
  · exact row_3_1
  · exact row_4_0
  · exact row_4_1
  · exact row_5_0
  · exact row_5_1
  · exact row_6_0
  · exact row_6_1
  · exact row_7_0
  · exact row_7_1
  · exact row_8_0
  · exact row_8_1
  · exact row_9_0
  · exact row_9_1
  · exact row_10_0
  · exact row_10_1
  · exact row_11_0
  · exact row_11_1

private theorem step_checked {s q f low : ℕ} {r : ZMod 27} (a b c : Fin 28)
    (hrow : (s, cyclicDistance r, q, f, low) ∈ profileRows)
    (hg : spread a.val b.val c.val ≤ f) :
    stepCheck s r q f a.val b.val c.val = true := by
  have hr : r.val ∈ [cyclicDistance r, 27 - cyclicDistance r] := by
    have hb := ZMod.val_lt r
    simp only [List.mem_cons, List.not_mem_nil, or_false, cyclicDistance]
    omega
  have hcast : (r.val : ZMod 27) = r := ZMod.natCast_zmod_val r
  have ha := List.all_eq_true.mp (steps_checked _ r.val hrow hr) a.val
    (List.mem_range.mpr a.isLt)
  have h := step_checked_at ha b.isLt c.isLt hg
  rwa [hcast] at h

/-- Each individual step is classified by subtracting it and using the lower
bound for the remaining fibers. This applies to any number of fibers. -/
theorem forced_occupancy {ι : Type*}
    (I : Finset ι) (a b c : ι → Fin 28) (s q h f : ℕ) (r : ZMod 27)
    (hs : s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17)
    (hr : (∑ i ∈ I, tripleResidue (a i) (b i) (c i)) = r)
    (hh : (∑ i ∈ I, tripleHorizontal s q (a i) (b i) (c i)) ≤ h)
    (hf : (∑ i ∈ I, spread (a i).val (b i).val (c i).val) = f)
    (hfg : f ≤ q) (hq : q + 1 ≤ min (cyclicDistance r) 9)
    (hhq : h ≤ (s - 1) * q) (hstrict : h + (20 - s) * q < twentyDeficit r)
    (j : ι) (hj : j ∈ I) :
    allowedOccupancy s r f (a j) (b j) (c j) = true := by
  classical
  obtain ⟨low, _, hrow⟩ := aggregate_profiles I a b c s q h f r hs hr hh hf hfg hq hhq hstrict
  obtain ⟨p, hps, hp, hlocal⟩ := profile_of_shiftCount s q hs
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
  simp only [stepCheck, dite_eq_left (a j).isLt, dite_eq_left (b j).isLt,
    dite_eq_left (c j).isLt, decide_eq_true_eq] at hstep
  let L := tripleHorizontal s q (a j) (b j) (c j) +
    M (selectProfile s q) (r - tripleResidue (a j) (b j) (c j)) (f - g)
  change g ≤ f → L ≤ (s - 1) * q → L + (20 - s) * q < twentyDeficit r →
    allowedOccupancy s r f (a j) (b j) (c j) = true at hstep
  have hL : L ≤ h := by
    dsimp only [L]
    change (∑ i ∈ rest, tripleHorizontal s q (a i) (b i) (c i)) + _ = _ at hadd
    omega
  exact hstep (by omega) (hL.trans hhq) ((Nat.add_le_add_right hL _).trans_lt hstrict)

/-- The small-residue interpretation of the marked-step profile certificate. -/
def SliceShape (a b c lo hi : ℕ) : Prop :=
  min a (min b c) = lo ∧ max a (max b c) = hi

def PartialPattern (m a b c : ℕ) : Prop :=
  m = 5 ∨ m = 8 ∨
  (m = 11 ∧ SliceShape a b c 1 9) ∨
  (m = 12 ∧ (SliceShape a b c 0 6 ∨ SliceShape a b c 2 8)) ∨
  (m = 13 ∧ SliceShape a b c 2 9)

theorem occupancy_data (s m q f low : ℕ) (a b c : Fin 28)
    (hrow : (s,m,q,f,low) ∈ profileRows)
    (hocc : allowedOccupancy s (m : ZMod 27) f a b c = true) :
    a.val + b.val + c.val = 0 ∨ a.val + b.val + c.val = 81 ∨
    (a.val + b.val + c.val = m ∧ spread a.val b.val c.val = f ∧
      PartialPattern m a.val b.val c.val) := by
  simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  rcases hrow with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (0, 2, 3) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (0, 1, 4) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0,0,0) || occupanciesMatch a.val b.val c.val (27,27,27) || (occupanciesMatch a.val b.val c.val (0, 3, 5) || (occupanciesMatch a.val b.val c.val (1, 1, 6) || false))) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (0, 6, 6) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (0, 1, 4) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (1, 1, 6) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (0, 6, 6) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (0, 1, 4) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (1, 1, 6) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (1, 1, 9) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0,0,0) || occupanciesMatch a.val b.val c.val (27,27,27) || (occupanciesMatch a.val b.val c.val (0, 6, 6) || (occupanciesMatch a.val b.val c.val (2, 2, 8) || false))) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega
  · change (occupanciesMatch a.val b.val c.val (0, 0, 0) || occupanciesMatch a.val b.val c.val (27, 27, 27) || (occupanciesMatch a.val b.val c.val (2, 2, 9) || false)) = true at hocc
    simp only [occupanciesMatch, Bool.or_eq_true, decide_eq_true_eq, Nat.reduceAdd, Bool.false_eq_true, or_false] at hocc
    simp [PartialPattern, SliceShape, spread]
    rcases hocc with (h | h) | h <;> omega

theorem row_data (s m q f low : ℕ)
    (hrow : (s,m,q,f,low) ∈ profileRows) :
    0 < f ∧ (m = 5 ∨ m = 8 ∨ m = 11 ∨ m = 12 ∨ m = 13) ∧
    (m = 12 → q = 6 ∧ low = (s-1)*q) ∧
    (m = 11 → s = 11 ∧ q = 8 ∧ low = 40) ∧
    (m = 13 → s = 11 ∧ q = 7 ∧ low = 54) := by
  simp only [profileRows, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrow
  rcases hrow with h | h | h | h | h | h | h | h | h | h | h | h <;>
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Twenty
