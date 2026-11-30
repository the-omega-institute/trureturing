/- GID: D5/S3/Arith/Miller/WordScan
   generality: G
   mirror-B: D5/B/S3/Arith/Miller/WordScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Framed single-base Miller residue testing after binary modular powering. -/
import D5.S3.Arith.Miller.WordPower

/-!
A successive-square scan on the bounded-word RAM, composed with binary modular powering.
The scan checks the current residue before squaring and omits the final unused square.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Miller.WordScan

open Lax13.Ram

/-- The fifteen-instruction scan, entering at twenty and leaving at thirty-five. -/
def code : Program := [
  .set 10 0, .jzero 9 35,
  .sub 7 3 8, .sub 5 8 3, .add 7 7 5, .jzero 7 33,
  .sub 9 9 0, .jzero 9 35,
  .mul 3 3 3, .div 5 3 1, .mul 5 5 1, .sub 3 3 5, .jump 22,
  .set 10 1, .jump 35]

/-- The first equality among at most `k` successive squared residues. -/
def firstHit (n t : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | k + 1, v => if v = t then some 0 else (firstHit n t k (v * v % n)).map Nat.succ

/-- Exact scan time, including its two initialization instructions. -/
def scanCost (k : ℕ) (h : Option ℕ) : ℕ :=
  if k = 0 then 2 else 8 + 11 * h.getD (k - 1)

/-- The combined power and scan blocks preserve this caller frame. -/
def Frame (s f : State) : Prop :=
  f.inp = s.inp ∧ f.out = s.out ∧
    ∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 7 → i ≠ 9 → i ≠ 10 →
      f.mem i = s.mem i

private def scanCode (p : ℕ) : Program := [
  .set 10 0, .jzero 9 (p + 15),
  .sub 7 3 8, .sub 5 8 3, .add 7 7 5, .jzero 7 (p + 13),
  .sub 9 9 0, .jzero 9 (p + 15),
  .mul 3 3 3, .div 5 3 1, .mul 5 5 1, .sub 3 3 5, .jump (p + 2),
  .set 10 1, .jump (p + 15)]

private def ScanFrame (s f : State) : Prop :=
  f.inp = s.inp ∧ f.out = s.out ∧
    ∀ i, i ≠ 3 → i ≠ 5 → i ≠ 7 → i ≠ 9 → i ≠ 10 → f.mem i = s.mem i

private def Ready (p n t k v : ℕ) (s : State) : Prop :=
  s.pc = p + 2 ∧ s.mem 0 = 1 ∧ s.mem 1 = n ∧ s.mem 3 = v ∧
    s.mem 8 = t ∧ s.mem 9 = k ∧ s.mem 10 = 0

private def residue (n v j : ℕ) : ℕ := v ^ (2 ^ j) % n

private theorem residue_step (n v j : ℕ) :
    residue n (v * v % n) j = residue n v (j + 1) := by
  unfold residue
  rw [← Nat.pow_mod, ← pow_two, ← pow_mul, pow_succ]
  congr 2
  omega

private theorem hit_spec (n t k v j : ℕ) (hv : v < n) :
    firstHit n t k v = some j ↔
      j < k ∧ residue n v j = t ∧ ∀ i < j, residue n v i ≠ t := by
  induction k generalizing v j with
  | zero => simp [firstHit]
  | succ k ih =>
    by_cases hvt : v = t
    · cases hvt
      simp only [firstHit, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h
        subst j
        simp [residue, Nat.mod_eq_of_lt hv]
      · rintro ⟨hj, hval, hprev⟩
        by_contra hzero
        have := hprev 0 (by omega)
        simp [residue, Nat.mod_eq_of_lt hv] at this
    · rw [firstHit, if_neg hvt]
      cases j with
      | zero =>
        simp only [Option.map_eq_some_iff]
        simp [residue, Nat.mod_eq_of_lt hv, hvt]
      | succ j =>
        have hsq : v * v % n < n := Nat.mod_lt _ (by omega)
        rw [Option.map_eq_some_iff]
        constructor
        · rintro ⟨a, ha, haj⟩
          have : a = j := by omega
          subst a
          obtain ⟨hj, hval, hprev⟩ := (ih _ _ hsq).mp ha
          refine ⟨by omega, by rwa [residue_step] at hval, ?_⟩
          intro i hi
          cases i with
          | zero => simpa [residue, Nat.mod_eq_of_lt hv] using hvt
          | succ i => rw [← residue_step]; exact hprev i (by omega)
        · rintro ⟨hj, hval, hprev⟩
          refine ⟨j, (ih _ _ hsq).mpr ⟨by omega, ?_, ?_⟩, rfl⟩
          · rwa [residue_step]
          · intro i hi
            rw [residue_step]
            exact hprev (i + 1) (by omega)

set_option maxHeartbeats 1000000 in
-- Concrete transitions expand nested bounded-memory updates.
private theorem miss_round (p : ℕ) (front tail : Program) (hp : front.length = p)
    (w n t k v : ℕ) (s : State)
    (hn : 2 ≤ n) (hwidth : n * n ≤ 2 ^ w) (haddr : 11 ≤ 2 ^ w)
    (ht : t < 2 ^ w) (hk : k + 2 ≤ 2 ^ w) (hv : v < n) (hvt : v ≠ t)
    (hs : Ready p n t (k + 2) v s) :
    ∃ s', run w (front ++ scanCode p ++ tail) 11 s = some s' ∧
      Ready p n t (k + 1) (v * v % n) s' ∧ ScanFrame s s' := by
  have later (i : ℕ) : ¬ p + i < p := by omega
  rcases hs with ⟨hpc, h0, h1, h3, h8, h9, h10⟩
  have hnfit : n < 2 ^ w := by nlinarith
  have hvfit : v < 2 ^ w := lt_trans hv hnfit
  have hdiff1 : v - t < 2 ^ w := by omega
  have hdiff2 : t - v < 2 ^ w := by omega
  have hdiff : v - t + (t - v) < 2 ^ w := by omega
  have hne : v - t + (t - v) ≠ 0 := by omega
  have htest : ¬ (v - t = 0 ∧ t - v = 0) := by omega
  have hsquare : v * v < 2 ^ w := by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hv) (Nat.succ_le_of_lt hv)
    nlinarith
  have hquot : v * v / n < 2 ^ w := lt_of_le_of_lt (Nat.div_le_self _ _) hsquare
  have hprod : v * v / n * n < 2 ^ w :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) hsquare
  have hrem : v * v - v * v / n * n = v * v % n := by
    have : v * v % n + v * v / n * n = v * v := by
      simpa [Nat.mul_comm] using Nat.mod_add_div (v * v) n
    omega
  have hres : v * v % n < 2 ^ w := lt_trans (Nat.mod_lt _ (by omega)) hnfit
  have hcount : k + 1 < 2 ^ w := by omega
  have idx (i : ℕ) (hi : i < 11) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  simp [run, step, scanCode, List.getElem?_append, Nat.add_assoc, later, hp, Instr.effect, setCell,
    Ready, ScanFrame, hpc, h0, h1, h3, h8, h9, h10, hne, htest,
    idx 0, idx 1, idx 3, idx 5, idx 7, idx 8, idx 9, idx 10,
    Nat.mod_eq_of_lt hdiff1, Nat.mod_eq_of_lt hdiff2, Nat.mod_eq_of_lt hdiff,
    Nat.mod_eq_of_lt hcount, Nat.mod_eq_of_lt hsquare, Nat.mod_eq_of_lt hquot,
    Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt hres, hrem]
  intro i h3 h5 h7 h9 h10
  simp [h3, h5, h7, h9, h10]

set_option maxHeartbeats 1000000 in
-- Concrete transitions expand nested bounded-memory updates.
private theorem loop (p r : ℕ) (front tail : Program) (hp : front.length = p)
    (w n t v : ℕ) (s : State)
    (hn : 2 ≤ n) (hwidth : n * n ≤ 2 ^ w) (haddr : 11 ≤ 2 ^ w)
    (ht : t < 2 ^ w) (hk : r + 1 ≤ 2 ^ w) (hv : v < n)
    (hs : Ready p n t (r + 1) v s) :
    let h := firstHit n t (r + 1) v
    let d := h.getD r
    ∃ f, run w (front ++ scanCode p ++ tail) (6 + 11 * d) s = some f ∧
      f.pc = p + 15 ∧ f.mem 10 = h.isSome.toNat ∧ f.mem 3 = residue n v d ∧
      f.mem 9 = (if h.isSome then r + 1 - d else 0) ∧ ScanFrame s f := by
  have later (i : ℕ) : ¬ p + i < p := by omega
  induction r generalizing v s with
  | zero =>
    rcases hs with ⟨hpc, h0, h1, h3, h8, h9, h10⟩
    have hnfit : n < 2 ^ w := by nlinarith
    have hvfit : v < 2 ^ w := lt_trans hv hnfit
    have hd1 : v - t < 2 ^ w := by omega
    have hd2 : t - v < 2 ^ w := by omega
    have hd : v - t + (t - v) < 2 ^ w := by omega
    have idx (i : ℕ) (hi : i < 11) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
    by_cases hvt : v = t
    · cases hvt
      simp [firstHit, run, step, scanCode, List.getElem?_append, Nat.add_assoc, later, hp, Instr.effect,
        setCell, ScanFrame, residue, hpc, h0, h3, h8, h9, h10,
        idx 0, idx 3, idx 5, idx 7, idx 8, idx 9, idx 10,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega)]
      intro i h3 h5 h7 h9 h10
      simp [h3, h5, h7, h9, h10]
    · have hne : v - t + (t - v) ≠ 0 := by omega
      have htest : ¬ (v - t = 0 ∧ t - v = 0) := by omega
      simp [firstHit, hvt, run, step, scanCode, List.getElem?_append, Nat.add_assoc, later, hp, Instr.effect,
        setCell, ScanFrame, residue, hpc, h0, h3, h8, h9, h10, hne, htest,
        idx 0, idx 3, idx 5, idx 7, idx 8, idx 9, idx 10,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2,
        Nat.mod_eq_of_lt hd]
      intro i h3 h5 h7 h9 h10
      simp [h3, h5, h7, h9, h10]
  | succ r ih =>
    by_cases hvt : v = t
    · rcases hs with ⟨hpc, h0, h1, h3, h8, h9, h10⟩
      cases hvt
      have idx (i : ℕ) (hi : i < 11) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
      simp [firstHit, run, step, scanCode, List.getElem?_append, Nat.add_assoc, later, hp, Instr.effect,
        setCell, ScanFrame, residue, hpc, h0, h3, h8, h9, h10,
        idx 0, idx 3, idx 5, idx 7, idx 8, idx 9, idx 10,
        Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega)]
      intro i h3 h5 h7 h9 h10
      simp [h3, h5, h7, h9, h10]
    · obtain ⟨s', hstep, hready, hframe⟩ := miss_round p front tail hp w n t r v s
        hn hwidth haddr ht hk hv hvt hs
      obtain ⟨f, hf, hpc, h10, h3, h9, hframe'⟩ := ih (v * v % n) s'
        (by omega) (Nat.mod_lt _ (by omega)) hready
      let h := firstHit n t (r + 1) (v * v % n)
      have hhit : firstHit n t (r + 1 + 1) v = h.map Nat.succ := by
        simp [firstHit, hvt, h]
      have hd : (h.map Nat.succ).getD (r + 1) = h.getD r + 1 := by cases h <;> rfl
      have hb : (h.map Nat.succ).isSome = h.isSome := by cases h <;> rfl
      change ∃ f, run w (front ++ scanCode p ++ tail)
        (6 + 11 * (firstHit n t (r + 1 + 1) v).getD (r + 1)) s = some f ∧ _
      rw [hhit, hd]
      refine ⟨f, ?_, hpc, ?_, ?_, ?_, ?_⟩
      · rw [show 6 + 11 * (h.getD r + 1) = 11 + (6 + 11 * h.getD r) by omega,
          WordPower.run_add, hstep]
        exact hf
      · simpa only [hhit, hb] using h10
      · simpa only [residue_step] using h3
      · simpa only [hhit, hb, hd, Nat.add_sub_add_right] using h9
      · rcases hframe with ⟨hin, hout, hm⟩
        rcases hframe' with ⟨hin', hout', hm'⟩
        exact ⟨hin'.trans hin, hout'.trans hout,
          fun i h3 h5 h7 h9 h10 => (hm' i h3 h5 h7 h9 h10).trans (hm i h3 h5 h7 h9 h10)⟩

set_option maxHeartbeats 1000000 in
-- Concrete transitions expand nested bounded-memory updates.
private theorem scan (p : ℕ) (front tail : Program) (hp : front.length = p)
    (w n t k v : ℕ) (s : State)
    (hn : 2 ≤ n) (hwidth : n * n ≤ 2 ^ w) (haddr : 11 ≤ 2 ^ w)
    (ht : t < 2 ^ w) (hk : k ≤ 2 ^ w) (hv : v < n)
    (hpc : s.pc = p) (h0 : s.mem 0 = 1) (h1 : s.mem 1 = n)
    (h3 : s.mem 3 = v) (h8 : s.mem 8 = t) (h9 : s.mem 9 = k) :
    let h := firstHit n t k v
    let d := h.getD (k - 1)
    ∃ f, run w (front ++ scanCode p ++ tail) (scanCost k h) s = some f ∧
      f.pc = p + 15 ∧ f.mem 10 = h.isSome.toNat ∧ f.mem 3 = residue n v d ∧
      f.mem 9 = (if h.isSome then k - d else 0) ∧ ScanFrame s f := by
  have later (i : ℕ) : ¬ p + i < p := by omega
  have idx (i : ℕ) (hi : i < 11) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  cases k with
  | zero =>
    simp [scanCost, firstHit, run, step, scanCode, List.getElem?_append, Nat.add_assoc, later, hp,
      Instr.effect, setCell, ScanFrame, residue, hpc, h3, h9,
      idx 9, idx 10, Nat.mod_eq_of_lt hv]
    intro i h3 h5 h7 h9 h10
    simp [h10]
  | succ r =>
    have hsetup : ∃ s', run w (front ++ scanCode p ++ tail) 2 s = some s' ∧
        Ready p n t (r + 1) v s' ∧ ScanFrame s s' := by
      simp [run, step, scanCode, List.getElem?_append, Nat.add_assoc, later, hp, Instr.effect, setCell,
        Ready, ScanFrame, hpc, h0, h1, h3, h8, h9, idx 9, idx 10]
      intro i h3 h5 h7 h9 h10
      simp [h10]
    obtain ⟨s', hsetup, hready, hframe⟩ := hsetup
    obtain ⟨f, hf, hpc', h10', h3', h9', hframe'⟩ := loop p r front tail hp w n t v s'
      hn hwidth haddr ht hk hv hready
    refine ⟨f, ?_, hpc', h10', h3', h9', ?_⟩
    · simp only [scanCost, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [show 8 + 11 * (firstHit n t (r + 1) v).getD r =
        2 + (6 + 11 * (firstHit n t (r + 1) v).getD r) by omega,
        WordPower.run_add, hsetup]
      exact hf
    · rcases hframe with ⟨hin, hout, hm⟩
      rcases hframe' with ⟨hin', hout', hm'⟩
      exact ⟨hin'.trans hin, hout'.trans hout,
        fun i h3 h5 h7 h9 h10 => (hm' i h3 h5 h7 h9 h10).trans (hm i h3 h5 h7 h9 h10)⟩

/-- Exact execution, first-hit characterization and caller frame for power followed by scan. -/
theorem power_scan_runs (front tail : Program) (hp : front.length = 7)
    (w n e y x t k : ℕ) (s : State)
    (hn : 2 ≤ n) (he : e < 2 ^ w) (hy : y < n) (hx : x < n)
    (hw : 2 * n.size ≤ w) (hs : WordPower.Ready n e y x s)
    (ht : t < 2 ^ w) (hk : k ≤ 2 ^ w) (h8 : s.mem 8 = t) (h9 : s.mem 9 = k) :
    let v := y * x ^ e % n
    let h := firstHit n t k v
    let d := h.getD (k - 1)
    ∃ f, run w (front ++ WordPower.code ++ code ++ tail)
        (9 * e.size + 4 * e.bits.count true + 1 + scanCost k h) s = some f ∧
      f.pc = 35 ∧ f.mem 2 = 0 ∧ f.mem 10 = h.isSome.toNat ∧
      (f.mem 10 = 1 ↔ ∃ j < k, v ^ (2 ^ j) % n = t) ∧
      f.mem 3 = v ^ (2 ^ d) % n ∧
      f.mem 9 = (if h.isSome then k - d else 0) ∧ Frame s f ∧
      (∀ j, h = some j ↔ j < k ∧ v ^ (2 ^ j) % n = t ∧
        ∀ i < j, v ^ (2 ^ i) % n ≠ t) := by
  let v := y * x ^ e % n
  let h := firstHit n t k v
  have hv : v < n := Nat.mod_lt _ (by omega)
  have hsize : 2 ≤ n.size := by
    have := Nat.lt_size.mpr (show 2 ^ 1 ≤ n by simpa using hn)
    omega
  have haddr : 11 ≤ 2 ^ w := by
    have hw4 : 4 ≤ w := by omega
    have hpow : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw4
    exact (by decide : 11 ≤ 2 ^ 4).trans hpow
  have hwidth : n * n ≤ 2 ^ w := by
    calc
      n * n ≤ 2 ^ n.size * 2 ^ n.size := Nat.mul_le_mul
        (Nat.le_of_lt (Nat.lt_size_self n)) (Nat.le_of_lt (Nat.lt_size_self n))
      _ = 2 ^ (2 * n.size) := by rw [two_mul, pow_add]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  obtain ⟨s', hpower, hpc, hezero, hval, hin, hout, hmem⟩ :=
    WordPower.block_runs front (code ++ tail) hp w n e y x s hn he hy hx hw hs
  have hready0 : s'.mem 0 = 1 := (hmem 0 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hs.2.1
  have hready1 : s'.mem 1 = n := (hmem 1 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hs.2.2.1
  have hready8 : s'.mem 8 = t := (hmem 8 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans h8
  have hready9 : s'.mem 9 = k := (hmem 9 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans h9
  obtain ⟨f, hscan, hfpc, hf10, hf3, hf9, hfin, hfout, hfmem⟩ :=
    scan 20 (front ++ WordPower.code) tail (by simp [WordPower.code, hp]) w n t k v s'
      hn hwidth haddr ht hk hv hpc hready0 hready1 hval hready8 hready9
  refine ⟨f, ?_, hfpc, ?_, hf10, ?_, hf3, hf9, ?_, ?_⟩
  · rw [WordPower.run_add]
    simp only [List.append_assoc] at hscan hpower ⊢
    rw [hpower]
    exact hscan
  · exact (hfmem 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hezero
  · rw [hf10]
    constructor
    · intro hh
      cases hhval : firstHit n t k v with
      | none => simp [hhval] at hh
      | some j =>
        have hspec := (hit_spec n t k v j hv).mp hhval
        exact ⟨j, hspec.1, hspec.2.1⟩
    · intro hex
      have hex' : ∃ j, j < k ∧ residue n v j = t := hex
      let j := Nat.find hex'
      have hj := Nat.find_spec hex'
      have hprev : ∀ i < j, residue n v i ≠ t := by
        intro i hi heq
        exact Nat.find_min hex' hi ⟨by omega, heq⟩
      have hhval : firstHit n t k v = some j := (hit_spec n t k v j hv).mpr ⟨hj.1, hj.2, hprev⟩
      simp [hhval]
  · exact ⟨hfin.trans hin, hfout.trans hout, fun i h2 h3 h4 h5 h7 h9 h10 =>
      (hfmem i h3 h5 h7 h9 h10).trans (hmem i h2 h3 h4 h5 h7)⟩
  · intro j
    exact hit_spec n t k v j hv

private def oneGuard : Program := [
  .div 7 0 3, .jzero 7 24, .set 10 1, .jump 39]

/-- A single Miller residue test, including initial-one acceptance. -/
def testCode : Program := WordPower.code ++ oneGuard ++ scanCode 24

private theorem scan_cost_bound (n t k v : ℕ) (hv : v < n) :
    scanCost k (firstHit n t k v) + 3 ≤ max 5 (11 * k) := by
  cases k with
  | zero => simp [scanCost]
  | succ r =>
    have hd : (firstHit n t (r + 1) v).getD r ≤ r := by
      cases hh : firstHit n t (r + 1) v with
      | none => simp
      | some j =>
        have hj := ((hit_spec n t (r + 1) v j hv).mp hh).1
        simp only [Option.getD_some]
        omega
    simp only [scanCost, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have := le_max_right 5 (11 * (r + 1))
    omega

set_option maxHeartbeats 1000000 in
private theorem test_after_power (front tail : Program) (hp : front.length = 20)
    (w n k v : ℕ) (s : State)
    (hn : 2 ≤ n) (hwidth : n * n ≤ 2 ^ w) (haddr : 11 ≤ 2 ^ w)
    (hk : k ≤ 2 ^ w) (hv : v < n)
    (hpc : s.pc = 20) (h0 : s.mem 0 = 1) (h1 : s.mem 1 = n)
    (h3 : s.mem 3 = v) (h8 : s.mem 8 = n - 1) (h9 : s.mem 9 = k) :
    ∃ f, run w (front ++ oneGuard ++ scanCode 24 ++ tail)
        (if v = 1 then 4 else 2 + scanCost k (firstHit n (n - 1) k v)) s = some f ∧
      f.pc = 39 ∧
      f.mem 10 = (if v = 1 then 1 else (firstHit n (n - 1) k v).isSome.toNat) ∧
      ScanFrame s f := by
  have idx (i : ℕ) (hi : i < 11) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  have hone : 1 < 2 ^ w := by omega
  by_cases hvone : v = 1
  · rw [hvone] at h3 ⊢
    simp [run, step, oneGuard, List.getElem?_append, hp, Instr.effect, setCell,
      ScanFrame, hpc, h0, h3, idx 0, idx 3, idx 7, idx 10,
      Nat.mod_eq_of_lt hone]
    intro i h3 h5 h7 h9 h10
    simp [h7, h10]
  · have hdiv : 1 / v = 0 := by
      cases v with
      | zero => simp
      | succ v => exact Nat.div_eq_of_lt (by omega)
    have hsetup : ∃ g,
        run w (front ++ oneGuard ++ scanCode 24 ++ tail) 2 s = some g ∧
        g.pc = 24 ∧ g.mem 3 = v ∧ g.mem 9 = k ∧ ScanFrame s g := by
      simp [run, step, oneGuard, List.getElem?_append, hp, Instr.effect, setCell,
        ScanFrame, hpc, h0, h3, h9, hdiv, idx 0, idx 3, idx 7]
      intro i h3 h5 h7 h9 h10
      simp [h7]
    obtain ⟨g, hg, hgpc, hg3, hg9, hgin, hgout, hgm⟩ := hsetup
    have hnfit : n < 2 ^ w := by nlinarith
    have ht : n - 1 < 2 ^ w := by omega
    obtain ⟨f, hf, hfpc, hf10, _, _, hfin, hfout, hfm⟩ :=
      scan 24 (front ++ oneGuard) tail (by simp [oneGuard, hp]) w n (n - 1) k v g
        hn hwidth haddr ht hk hv hgpc
        ((hgm 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0)
        ((hgm 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
        hg3
        ((hgm 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8)
        hg9
    refine ⟨f, ?_, hfpc, ?_, hfin.trans hgin, hfout.trans hgout, ?_⟩
    · rw [if_neg hvone, WordPower.run_add, hg]
      simpa [List.append_assoc] using hf
    · simpa only [if_neg hvone] using hf10
    · intro i h3 h5 h7 h9 h10
      exact (hfm i h3 h5 h7 h9 h10).trans (hgm i h3 h5 h7 h9 h10)

/-- A concrete single-base Miller test with exact flag, time and caller frame. -/
theorem power_test_runs (front tail : Program) (hp : front.length = 7)
    (w n e x k : ℕ) (s : State)
    (hn : 2 ≤ n) (he : e < 2 ^ w) (hx : x < n)
    (hw : 2 * n.size ≤ w) (hs : WordPower.Ready n e 1 x s)
    (hk : k ≤ 2 ^ w) (h8 : s.mem 8 = n - 1) (h9 : s.mem 9 = k) :
    let v := x ^ e % n
    let h := firstHit n (n - 1) k v
    let T := 9 * e.size + 4 * e.bits.count true + 1 +
      (if v = 1 then 4 else 2 + scanCost k h)
    ∃ f, run w (front ++ testCode ++ tail) T s = some f ∧
      f.pc = 39 ∧ f.mem 2 = 0 ∧
      f.mem 10 = (if v = 1 then 1 else h.isSome.toNat) ∧
      (f.mem 10 = 1 ↔ v = 1 ∨ ∃ j < k, v ^ (2 ^ j) % n = n - 1) ∧
      Frame s f ∧ T ≤ 9 * e.size + 4 * e.bits.count true + max 5 (11 * k) := by
  let v := x ^ e % n
  have hv : v < n := Nat.mod_lt _ (by omega)
  have hsize : 2 ≤ n.size := by
    have := Nat.lt_size.mpr (show 2 ^ 1 ≤ n by simpa using hn)
    omega
  have haddr : 11 ≤ 2 ^ w := by
    have hpow : 2 ^ 4 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by decide : 11 ≤ 2 ^ 4).trans hpow
  have hwidth : n * n ≤ 2 ^ w := by
    calc
      n * n ≤ 2 ^ n.size * 2 ^ n.size := Nat.mul_le_mul
        (Nat.le_of_lt (Nat.lt_size_self n)) (Nat.le_of_lt (Nat.lt_size_self n))
      _ = 2 ^ (2 * n.size) := by rw [two_mul, pow_add]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  obtain ⟨g, hg, hgpc, hezero, hg3, hgin, hgout, hgm⟩ :=
    WordPower.block_runs front (oneGuard ++ scanCode 24 ++ tail) hp w n e 1 x s
      hn he (by omega) hx hw hs
  have hgval : g.mem 3 = v := by simpa only [one_mul] using hg3
  obtain ⟨f, hf, hfpc, hf10, hfin, hfout, hfm⟩ :=
    test_after_power (front ++ WordPower.code) tail (by simp [WordPower.code, hp])
      w n k v g hn hwidth haddr hk hv hgpc
      ((hgm 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.2.1)
      ((hgm 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.2.2.1)
      hgval
      ((hgm 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8)
      ((hgm 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9)
  refine ⟨f, ?_, hfpc, ?_, hf10, ?_, ?_, ?_⟩
  · rw [WordPower.run_add]
    simp only [testCode, List.append_assoc] at hg hf ⊢
    rw [hg]
    exact hf
  · exact (hfm 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hezero
  · change f.mem 10 = 1 ↔ v = 1 ∨ ∃ j < k, v ^ (2 ^ j) % n = n - 1
    rw [hf10]
    by_cases h : v = 1
    · simp [h]
    · simp only [if_neg h, h, false_or]
      constructor
      · intro hh
        cases hhval : firstHit n (n - 1) k v with
        | none => simp [hhval] at hh
        | some j =>
          obtain ⟨hj, hval, _⟩ := (hit_spec n (n - 1) k v j hv).mp hhval
          exact ⟨j, hj, hval⟩
      · intro hex
        have hex' : ∃ j, j < k ∧ residue n v j = n - 1 := hex
        let j := Nat.find hex'
        have hj := Nat.find_spec hex'
        have hprev : ∀ i < j, residue n v i ≠ n - 1 := by
          intro i hi heq
          exact Nat.find_min hex' hi ⟨by omega, heq⟩
        have hhval := (hit_spec n (n - 1) k v j hv).mpr ⟨hj.1, hj.2, hprev⟩
        simp [hhval]
  · exact ⟨hfin.trans hgin, hfout.trans hgout, fun i h2 h3 h4 h5 h7 h9 h10 =>
      (hfm i h3 h5 h7 h9 h10).trans (hgm i h2 h3 h4 h5 h7)⟩
  · change 9 * e.size + 4 * e.bits.count true + 1 +
      (if v = 1 then 4 else 2 + scanCost k (firstHit n (n - 1) k v)) ≤
        9 * e.size + 4 * e.bits.count true + max 5 (11 * k)
    have hb := scan_cost_bound n (n - 1) k v hv
    have hmax := le_max_left 5 (11 * k)
    split_ifs <;> omega


end D5.S3.Arith.Miller.WordScan
