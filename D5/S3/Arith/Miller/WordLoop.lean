/- GID: D5/S3/Arith/Miller/WordLoop
   generality: G
   mirror-B: D5/B/S3/Arith/Miller/WordLoop
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bounded Miller base enumeration with an overflow-free cap and execution bound. -/
import D5.S3.Arith.Miller.WordScan

/-! A word-RAM base loop with a saturated cap and an instruction-count invariant. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Miller.WordLoop

open Lax13.Ram

private def loopPrefix : Program := [
  .set 2 0, .sub 7 11 14, .jzero 7 4, .jump 43,
  .add 9 13 2, .add 4 11 2, .add 2 12 2]

private def baseTail : Program := [
  .jzero 10 43, .add 11 11 0, .set 3 1, .jump 0]

private def loopCode : Program := loopPrefix ++ WordScan.testCode ++ baseTail

private def capCode : Program := [
  .add 14 14 6, .sub 14 1 14, .sub 14 1 14,
  .shiftl 14 14 6, .sub 14 1 14, .sub 14 1 14,
  .mul 14 14 14, .sub 14 1 14, .sub 14 1 14, .sub 14 14 0]

/-- The loop, its exit halt, and an entry block computing the capped base interval. -/
def program : Program := loopCode ++ [.halt] ++ capCode ++ [.jump 7]

/-- The residue predicate tested for a base, without primality assumptions. -/
def Pass (n e k a : ℕ) : Prop :=
  a ^ e % n = 1 ∨ ∃ j < k, (a ^ e % n) ^ (2 ^ j) % n = n - 1

/-- The initialized caller enters at the cap block; untouched cells are unrestricted. -/
def Initialized (n e k b : ℕ) (s : State) : Prop :=
  s.pc = 44 ∧ s.mem 0 = 1 ∧ s.mem 1 = n ∧ s.mem 2 = e ∧
    s.mem 3 = 1 ∧ s.mem 4 = 2 ∧ s.mem 6 = 2 ∧ s.mem 8 = n - 1 ∧
    s.mem 9 = k ∧ s.mem 11 = 2 ∧ s.mem 12 = e ∧ s.mem 13 = k ∧ s.mem 14 = b

/-- Both tapes and all cells outside the loop's scratch registers are preserved. -/
def Frame (s f : State) : Prop :=
  f.inp = s.inp ∧ f.out = s.out ∧
    ∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 7 → i ≠ 9 →
      i ≠ 10 → i ≠ 11 → i ≠ 14 → f.mem i = s.mem i

/-- Acceptance reaches the successor of the cap; rejection reports its least failing base. -/
def Outcome (n e k a B : ℕ) (f : State) : Prop :=
  (f.mem 10 = 1 ∧ f.mem 11 = B + 1 ∧ ∀ x, a ≤ x → x ≤ B → Pass n e k x) ∨
  (f.mem 10 = 0 ∧ a ≤ f.mem 11 ∧ f.mem 11 ≤ B ∧ ¬ Pass n e k (f.mem 11) ∧
    ∀ x, a ≤ x → x < f.mem 11 → Pass n e k x)

private def LoopFrame (s f : State) : Prop :=
  f.inp = s.inp ∧ f.out = s.out ∧
    ∀ i, i ≠ 2 → i ≠ 3 → i ≠ 4 → i ≠ 5 → i ≠ 7 → i ≠ 9 →
      i ≠ 10 → i ≠ 11 → f.mem i = s.mem i

private def Context (n e k a B : ℕ) (s : State) : Prop :=
  s.mem 0 = 1 ∧ s.mem 1 = n ∧ s.mem 6 = 2 ∧ s.mem 8 = n - 1 ∧
    s.mem 11 = a ∧ s.mem 12 = e ∧ s.mem 13 = k ∧ s.mem 14 = B

private def Ready (n e k a B : ℕ) (s : State) : Prop :=
  s.pc = 7 ∧ s.mem 2 = e ∧ s.mem 3 = 1 ∧ s.mem 4 = a ∧ s.mem 9 = k ∧
    Context n e k a B s

private theorem test_length : WordScan.testCode.length = 32 := rfl

set_option maxHeartbeats 1000000 in
-- Concrete transitions expand nested memory updates.
private theorem continue_run (after : Program) (w n e k a B : ℕ) (s : State)
    (haddr : 15 ≤ 2 ^ w) (he : e < 2 ^ w) (hk : k < 2 ^ w)
    (ha : a + 1 < 2 ^ w) (hB : B < 2 ^ w) (haB : a < B)
    (hpc : s.pc = 39) (h2 : s.mem 2 = 0) (h10 : s.mem 10 = 1)
    (hs : Context n e k a B s) :
    ∃ g, run w (loopCode ++ after) 10 s = some g ∧
      Ready n e k (a + 1) B g ∧ LoopFrame s g := by
  rcases hs with ⟨h0, h1, h6, h8, h11, h12, h13, h14⟩
  have idx (i : ℕ) (hi : i < 15) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  have hdiff : a + 1 - B = 0 := by omega
  simp [run, step, loopCode, loopPrefix, baseTail, List.getElem?_append, List.getElem_append, test_length,
    Instr.effect, setCell, Ready, Context, LoopFrame, hpc, h2, h10,
    h0, h1, h6, h8, h11, h12, h13, h14, hdiff,
    idx 0, idx 1, idx 2, idx 3, idx 4, idx 6, idx 7, idx 8, idx 9,
    idx 10, idx 11, idx 12, idx 13, idx 14,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hk]
  intro i h2 h3 h4 h5 h7 h9 h10 h11
  simp [h2, h3, h4, h7, h9, h11]

set_option maxHeartbeats 1000000 in
-- Concrete transitions expand nested memory updates.
private theorem accept_run (after : Program) (w n e k B : ℕ) (s : State)
    (haddr : 15 ≤ 2 ^ w) (hB : B + 1 < 2 ^ w)
    (hpc : s.pc = 39) (h2 : s.mem 2 = 0) (h10 : s.mem 10 = 1)
    (hs : Context n e k B B s) :
    ∃ g, run w (loopCode ++ after) 8 s = some g ∧
      g.pc = 43 ∧ g.mem 2 = 0 ∧ g.mem 10 = 1 ∧ g.mem 11 = B + 1 ∧
      LoopFrame s g := by
  rcases hs with ⟨h0, h1, h6, h8, h11, h12, h13, h14⟩
  have idx (i : ℕ) (hi : i < 15) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  have hdiff : B + 1 - B = 1 := by omega
  simp [run, step, loopCode, loopPrefix, baseTail, List.getElem?_append, List.getElem_append, test_length,
    Instr.effect, setCell, LoopFrame, hpc, h2, h10, h0, h11, h14, hdiff,
    idx 0, idx 2, idx 3, idx 7, idx 10, idx 11, idx 14,
    Nat.mod_eq_of_lt hB, Nat.mod_eq_of_lt (show 1 < 2 ^ w by omega)]
  intro i h2 h3 h4 h5 h7 h9 h10 h11
  simp [h2, h3, h7, h11]

private theorem reject_run (after : Program) (w : ℕ) (s : State)
    (haddr : 15 ≤ 2 ^ w) (hpc : s.pc = 39) (h10 : s.mem 10 = 0) :
    ∃ g, run w (loopCode ++ after) 1 s = some g ∧
      g.pc = 43 ∧ g.mem = s.mem ∧ g.inp = s.inp ∧ g.out = s.out := by
  simp [run, step, loopCode, loopPrefix, baseTail, List.getElem?_append, List.getElem_append, test_length,
    Instr.effect, hpc, h10, Nat.mod_eq_of_lt (show 10 < 2 ^ w by omega)]

private theorem context_frame (n e k a B : ℕ) (s g : State)
    (hs : Context n e k a B s) (hf : WordScan.Frame s g) : Context n e k a B g := by
  rcases hf with ⟨_, _, hm⟩
  rcases hs with ⟨h0, h1, h6, h8, h11, h12, h13, h14⟩
  have eq (i : ℕ) (h2 : i ≠ 2) (h3 : i ≠ 3) (h4 : i ≠ 4) (h5 : i ≠ 5)
      (h7 : i ≠ 7) (h9 : i ≠ 9) (h10 : i ≠ 10) := hm i h2 h3 h4 h5 h7 h9 h10
  exact ⟨(eq 0 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h0,
    (eq 1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h1,
    (eq 6 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h6,
    (eq 8 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h8,
    (eq 11 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h11,
    (eq 12 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h12,
    (eq 13 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h13,
    (eq 14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans h14⟩

private theorem frame_comp (s g f : State) (hsg : LoopFrame s g) (hgf : LoopFrame g f) :
    LoopFrame s f := by
  rcases hsg with ⟨hin, hout, hm⟩
  rcases hgf with ⟨hin', hout', hm'⟩
  exact ⟨hin'.trans hin, hout'.trans hout, fun i h2 h3 h4 h5 h7 h9 h10 h11 =>
    (hm' i h2 h3 h4 h5 h7 h9 h10 h11).trans (hm i h2 h3 h4 h5 h7 h9 h10 h11)⟩

private def bound (e k : ℕ) : ℕ := 9 * e.size + 4 * e.bits.count true + max 5 (11 * k)

private def testCost (n e k a : ℕ) : ℕ :=
  9 * e.size + 4 * e.bits.count true + 1 +
    (if a ^ e % n = 1 then 4 else 2 + WordScan.scanCost k
      (WordScan.firstHit n (n - 1) k (a ^ e % n)))

private theorem interval_run (r : ℕ) (after : Program) (w n e k a : ℕ) (s : State)
    (hn : 2 ≤ n) (he : e < 2 ^ w) (hk : k < 2 ^ w)
    (hw : 2 * n.size ≤ w) (hcap : a + r < n) (hs : Ready n e k a (a + r) s) :
    ∃ T f, run w (loopCode ++ after) T s = some f ∧
      f.pc = 43 ∧ f.mem 2 = 0 ∧ Outcome n e k a (a + r) f ∧ LoopFrame s f ∧
      T + 2 ≤ (r + 1) * (bound e k + 10) := by
  induction r generalizing a s with
  | zero =>
    rcases hs with ⟨hpc, h2, h3, h4, h9, hc⟩
    obtain ⟨h0, h1, h6, h8, h11, h12, h13, h14⟩ := hc
    have hsize : 2 ≤ n.size := by
      have := Nat.lt_size.mpr (show 2 ^ 1 ≤ n by simpa using hn)
      omega
    have haddr : 15 ≤ 2 ^ w := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show 4 ≤ w by omega)
      omega
    have hnfit : n < 2 ^ w := lt_of_lt_of_le (Nat.lt_size_self n)
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨g, hg, hgpc, hg2, hg10, hspec, hframe, hcost⟩ :=
      WordScan.power_test_runs loopPrefix (baseTail ++ after) (by rfl) w n e a k s
        hn he (by omega) hw ⟨hpc, h0, h1, h2, h3, h4, h6⟩ (by omega) h8 h9
    have hrun : run w (loopCode ++ after) (testCost n e k a) s = some g := by
      simpa only [loopCode, List.append_assoc, testCost] using hg
    have hcg := context_frame n e k a (a + 0) s g ⟨h0, h1, h6, h8, h11, h12, h13, h14⟩ hframe
    have hfg : LoopFrame s g := ⟨hframe.1, hframe.2.1,
      fun i h2 h3 h4 h5 h7 h9 h10 _ => hframe.2.2 i h2 h3 h4 h5 h7 h9 h10⟩
    by_cases hp : Pass n e k a
    · have hbit : g.mem 10 = 1 := hspec.mpr hp
      obtain ⟨f, hf, hfpc, hf2, hf10, hf11, hgf⟩ :=
        accept_run after w n e k a g haddr (by omega) hgpc hg2 hbit (by simpa using hcg)
      refine ⟨testCost n e k a + 8, f, ?_, hfpc, hf2, Or.inl ⟨hf10, by simpa using hf11, ?_⟩,
        frame_comp s g f hfg hgf, ?_⟩
      · rw [WordPower.run_add, hrun]; exact hf
      · intro x hx hx'
        have hxa : x = a := by omega
        simpa only [hxa] using hp
      · simp only [Nat.zero_add, Nat.add_zero, one_mul]
        change _ ≤ bound e k + 10
        change testCost n e k a ≤ bound e k at hcost
        omega
    · have hbit : g.mem 10 = 0 := by
        have hbinary : g.mem 10 = 0 ∨ g.mem 10 = 1 := by
          rw [hg10]
          split_ifs
          · exact Or.inr rfl
          · cases (WordScan.firstHit n (n - 1) k (a ^ e % n)).isSome <;> decide
        exact hbinary.resolve_right (fun h => hp (hspec.mp h))
      obtain ⟨f, hf, hfpc, hfm, hfin, hfout⟩ := reject_run after w g haddr hgpc hbit
      refine ⟨testCost n e k a + 1, f, ?_, hfpc, by rw [hfm]; exact hg2,
        Or.inr ⟨by rw [hfm]; exact hbit, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [WordPower.run_add, hrun]; exact hf
      · rw [hfm, hcg.2.2.2.2.1]
      · rw [hfm, hcg.2.2.2.2.1]; omega
      · rw [hfm, hcg.2.2.2.2.1]; exact hp
      · rw [hfm, hcg.2.2.2.2.1]; intro x hx hx'; omega
      · exact frame_comp s g f hfg ⟨hfin, hfout, fun i _ _ _ _ _ _ _ _ => congrFun hfm i⟩
      · simp only [Nat.zero_add, Nat.add_zero, one_mul]
        change _ ≤ bound e k + 10
        change testCost n e k a ≤ bound e k at hcost
        omega
  | succ r ih =>
    rcases hs with ⟨hpc, h2, h3, h4, h9, hc⟩
    obtain ⟨h0, h1, h6, h8, h11, h12, h13, h14⟩ := hc
    have hsize : 2 ≤ n.size := by
      have := Nat.lt_size.mpr (show 2 ^ 1 ≤ n by simpa using hn)
      omega
    have haddr : 15 ≤ 2 ^ w := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show 4 ≤ w by omega)
      omega
    have hnfit : n < 2 ^ w := lt_of_lt_of_le (Nat.lt_size_self n)
      (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨g, hg, hgpc, hg2, hg10, hspec, hframe, hcost⟩ :=
      WordScan.power_test_runs loopPrefix (baseTail ++ after) (by rfl) w n e a k s
        hn he (by omega) hw ⟨hpc, h0, h1, h2, h3, h4, h6⟩ (by omega) h8 h9
    have hrun : run w (loopCode ++ after) (testCost n e k a) s = some g := by
      simpa only [loopCode, List.append_assoc, testCost] using hg
    have hcg := context_frame n e k a (a + (r + 1)) s g ⟨h0, h1, h6, h8, h11, h12, h13, h14⟩ hframe
    have hfg : LoopFrame s g := ⟨hframe.1, hframe.2.1,
      fun i h2 h3 h4 h5 h7 h9 h10 _ => hframe.2.2 i h2 h3 h4 h5 h7 h9 h10⟩
    by_cases hp : Pass n e k a
    · have hbit : g.mem 10 = 1 := hspec.mpr hp
      obtain ⟨g', hg', hready, hgg'⟩ := continue_run after w n e k a (a + (r + 1)) g
        haddr he hk (by omega) (by omega) (by omega) hgpc hg2 hbit hcg
      obtain ⟨T, f, hf, hfpc, hf2, houtcome, hgf, hbound⟩ :=
        ih (a + 1) g' (by omega) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hready)
      refine ⟨testCost n e k a + (10 + T), f, ?_, hfpc, hf2, ?_, frame_comp s g' f (frame_comp s g g' hfg hgg') hgf, ?_⟩
      · rw [WordPower.run_add, hrun, Option.bind_some, WordPower.run_add, hg']
        exact hf
      · rcases houtcome with ⟨hb, hc, hall⟩ | ⟨hb, hlo, hhi, hbad, hall⟩
        · refine Or.inl ⟨hb, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc, ?_⟩
          intro x hx hxB
          by_cases hxa : x = a
          · simpa [hxa] using hp
          · exact hall x (by omega) (by omega)
        · refine Or.inr ⟨hb, by omega, by omega, hbad, ?_⟩
          intro x hx hxc
          by_cases hxa : x = a
          · simpa [hxa] using hp
          · exact hall x (by omega) hxc
      · change testCost n e k a ≤ bound e k at hcost
        have hmul : (r + 1 + 1) * (bound e k + 10) =
            (r + 1) * (bound e k + 10) + (bound e k + 10) := Nat.succ_mul _ _
        omega
    · have hbit : g.mem 10 = 0 := by
        have hbinary : g.mem 10 = 0 ∨ g.mem 10 = 1 := by
          rw [hg10]
          split_ifs
          · exact Or.inr rfl
          · cases (WordScan.firstHit n (n - 1) k (a ^ e % n)).isSome <;> decide
        exact hbinary.resolve_right (fun h => hp (hspec.mp h))
      obtain ⟨f, hf, hfpc, hfm, hfin, hfout⟩ := reject_run after w g haddr hgpc hbit
      refine ⟨testCost n e k a + 1, f, ?_, hfpc, by rw [hfm]; exact hg2,
        Or.inr ⟨by rw [hfm]; exact hbit, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [WordPower.run_add, hrun]; exact hf
      · rw [hfm, hcg.2.2.2.2.1]
      · rw [hfm, hcg.2.2.2.2.1]; omega
      · rw [hfm, hcg.2.2.2.2.1]; exact hp
      · rw [hfm, hcg.2.2.2.2.1]; intro x hx hx'; omega
      · exact frame_comp s g f hfg ⟨hfin, hfout, fun i _ _ _ _ _ _ _ _ => congrFun hfm i⟩
      · change testCost n e k a ≤ bound e k at hcost
        have hm : bound e k + 10 ≤ (r + 1 + 1) * (bound e k + 10) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega

private theorem clamp_mul (n x : ℕ) : min n (4 * min n x) = min n (4 * x) := by
  by_cases hx : x ≤ n
  · rw [min_eq_right hx]
  · have hnx : n ≤ x := by omega
    rw [min_eq_left hnx, min_eq_left (by omega), min_eq_left (by omega)]

private theorem clamp_square (n x : ℕ) : min n (min n x * min n x) = min n (x * x) := by
  by_cases hx : x ≤ n
  · rw [min_eq_right hx]
  · have hnx : n ≤ x := by omega
    have hnn : n ≤ n * n := Nat.le_mul_self n
    have hxx : n ≤ x * x := hnx.trans (Nat.le_mul_self x)
    rw [min_eq_left hnx, min_eq_left hnn, min_eq_left hxx]

set_option maxHeartbeats 1500000 in
-- The straight-line block expands ten nested memory updates.
private theorem cap_run (front after : Program) (hp : front.length = 44)
    (w n b : ℕ) (s : State)
    (hn : 2 ≤ n) (hb : n < 2 ^ b) (hw : 2 * b ≤ w)
    (hpc : s.pc = 44) (h0 : s.mem 0 = 1) (h1 : s.mem 1 = n)
    (h6 : s.mem 6 = 2) (h14 : s.mem 14 = b) :
    ∃ f, run w (front ++ capCode ++ after) 10 s = some f ∧
      f.pc = 54 ∧ f.mem 14 = min n (16 * (b + 2) ^ 2) - 1 ∧
      f.inp = s.inp ∧ f.out = s.out ∧ (∀ i, i ≠ 14 → f.mem i = s.mem i) := by
  have hb2 : 2 ≤ b := by
    by_contra h
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show b ≤ 1 by omega)
    omega
  have haddr : 15 ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (show 4 ≤ w by omega)
    omega
  have hnfit : n < 2 ^ w := lt_of_lt_of_le hb
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hsquare : n * n < 2 ^ w := by
    calc
      n * n < 2 ^ b * 2 ^ b := Nat.mul_self_lt_mul_self hb
      _ = 2 ^ (2 * b) := by rw [two_mul, pow_add]
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hfour : 4 * n < 2 ^ w := by
    calc
      4 * n < 4 * 2 ^ b := Nat.mul_lt_mul_of_pos_left hb (by decide)
      _ = 2 ^ (b + 2) := by rw [pow_add]; omega
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hab : b + 2 < 2 ^ w := by
    have hpow := Nat.mul_le_pow (by decide : 2 ≠ 1) b
    exact lt_of_le_of_lt (show b + 2 ≤ 2 ^ b by omega)
      (Nat.pow_lt_pow_right (by decide) (show b < w by omega))
  have hc : min n (b + 2) < 2 ^ w := lt_of_le_of_lt (min_le_left _ _) hnfit
  have hshift : min n (b + 2) * 2 ^ 2 < 2 ^ w := by
    have := min_le_left n (b + 2)
    norm_num at *
    omega
  have hd : min n (min n (b + 2) * 2 ^ 2) < 2 ^ w :=
    lt_of_le_of_lt (min_le_left _ _) hnfit
  have hsqd : min n (min n (b + 2) * 2 ^ 2) * min n (min n (b + 2) * 2 ^ 2) < 2 ^ w := by
    have := Nat.mul_le_mul (min_le_left n (min n (b + 2) * 2 ^ 2))
      (min_le_left n (min n (b + 2) * 2 ^ 2))
    omega
  have clamp (x : ℕ) : n - (n - x) = min n x := by omega
  have modsub (x : ℕ) : (n - x) % 2 ^ w = n - x := Nat.mod_eq_of_lt (by omega)
  have modmin (x : ℕ) : min n x % 2 ^ w = min n x := Nat.mod_eq_of_lt (by omega)
  have modlast (x : ℕ) : (min n x - 1) % 2 ^ w = min n x - 1 := Nat.mod_eq_of_lt (by omega)
  have hvalue : min n (min n (min n (b + 2) * 2 ^ 2) *
      min n (min n (b + 2) * 2 ^ 2)) = min n (16 * (b + 2) ^ 2) := by
    have hdval : min n (min n (b + 2) * 2 ^ 2) = min n (4 * (b + 2)) := by
      simpa only [Nat.reducePow, Nat.mul_comm] using clamp_mul n (b + 2)
    rw [hdval]
    rw [clamp_square]
    congr 1
    calc
      4 * (b + 2) * (4 * (b + 2)) = (4 * 4) * ((b + 2) * (b + 2)) := by ac_rfl
      _ = 16 * (b + 2) ^ 2 := by simp only [pow_two]
  have hshift4 : min n (b + 2) * 4 < 2 ^ w := by simpa using hshift
  have hsqd4 : min n (min n (b + 2) * 4) * min n (min n (b + 2) * 4) < 2 ^ w := by
    simpa using hsqd
  have hvalue4 : min n (min n (min n (b + 2) * 4) * min n (min n (b + 2) * 4)) =
      min n (16 * (b + 2) ^ 2) := by simpa using hvalue
  have idx (i : ℕ) (hi : i < 15) : i % 2 ^ w = i := Nat.mod_eq_of_lt (by omega)
  simp [run, step, capCode, List.getElem?_append, List.getElem_append, Instr.effect, setCell,
    hp, hpc, h0, h1, h6, h14, idx 0, idx 1, idx 6, idx 14,
    Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hshift,
    Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hsqd4, Nat.mod_eq_of_lt hshift4,
    modsub, clamp, modmin, modlast, hvalue4]
  intro i hi
  simp [hi]

/-- Exact capped-interval execution, first rejection, caller frame and instruction envelope. -/
theorem capped_loop_runs (w n e k b : ℕ) (s : State)
    (hn : 3 ≤ n) (hb : n < 2 ^ b) (hw : 2 * b ≤ w)
    (he : e < 2 ^ w) (hk : k < 2 ^ w) (hs : Initialized n e k b s) :
    let B := min n (16 * (b + 2) ^ 2) - 1
    let N := min n (16 * (b + 2) ^ 2) - 2
    let Q := 9 * e.size + 4 * e.bits.count true + max 5 (11 * k)
    ∃ T f, run w program T s = some f ∧ f.pc = 43 ∧ f.mem 2 = 0 ∧
      Outcome n e k 2 B f ∧ Frame s f ∧ T + 2 ≤ N * (Q + 10) + 11 := by
  rcases hs with ⟨hpc, h0, h1, h2, h3, h4, h6, h8, h9, h11, h12, h13, h14⟩
  let B := min n (16 * (b + 2) ^ 2) - 1
  have hK : 3 ≤ 16 * (b + 2) ^ 2 := by nlinarith
  have hB : 2 ≤ B ∧ B < n := by dsimp [B]; omega
  have hnfit : n < 2 ^ w := lt_of_lt_of_le hb
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hfront : (loopCode ++ [Instr.halt]).length = 44 := by
    simp [loopCode, loopPrefix, baseTail, test_length]
  obtain ⟨g, hg, hgpc, hg14, hgin, hgout, hgm⟩ :=
    cap_run (loopCode ++ [Instr.halt]) [.jump 7] hfront w n b s (by omega) hb hw
      hpc h0 h1 h6 h14
  have hcap : run w program 10 s = some g := by
    simpa only [program, List.append_assoc] using hg
  have hlink : ∃ g', run w program 1 g = some g' ∧ g'.pc = 7 ∧
      g'.mem = g.mem ∧ g'.inp = g.inp ∧ g'.out = g.out := by
    have hpc54 : g.pc = 54 := by omega
    simp [run, step, program, loopCode, loopPrefix, baseTail, capCode,
      List.getElem?_append, List.getElem_append, test_length, Instr.effect, hpc54]
  obtain ⟨g', hlink, hg'pc, hg'm, hg'in, hg'out⟩ := hlink
  have mem (i : ℕ) (hi : i ≠ 14) : g'.mem i = s.mem i :=
    (congrFun hg'm i).trans (hgm i hi)
  have hready : Ready n e k 2 B g' := by
    refine ⟨hg'pc, (mem 2 (by decide)).trans h2, (mem 3 (by decide)).trans h3,
      (mem 4 (by decide)).trans h4, (mem 9 (by decide)).trans h9,
      (mem 0 (by decide)).trans h0, (mem 1 (by decide)).trans h1,
      (mem 6 (by decide)).trans h6, (mem 8 (by decide)).trans h8,
      (mem 11 (by decide)).trans h11, (mem 12 (by decide)).trans h12,
      (mem 13 (by decide)).trans h13, ?_⟩
    exact (congrFun hg'm 14).trans hg14
  obtain ⟨T, f, hf, hfpc, hf2, houtcome, hframe, hbound⟩ :=
    interval_run (B - 2) ([.halt] ++ capCode ++ [.jump 7]) w n e k 2 g'
      (by omega) he hk (by have := Nat.size_le.mpr hb; omega) (by omega)
      (by simpa only [Nat.add_sub_of_le hB.1] using hready)
  refine ⟨10 + (1 + T), f, ?_, hfpc, hf2, ?_, ?_, ?_⟩
  · rw [WordPower.run_add, hcap, Option.bind_some, WordPower.run_add, hlink]
    simpa only [program, List.append_assoc, Option.bind_some] using hf
  · simpa only [Nat.add_sub_of_le hB.1] using houtcome
  · rcases hframe with ⟨hin, hout, hm⟩
    exact ⟨hin.trans (hg'in.trans hgin), hout.trans (hg'out.trans hgout),
      fun i h2 h3 h4 h5 h7 h9 h10 h11 h14 =>
        (hm i h2 h3 h4 h5 h7 h9 h10 h11).trans (mem i h14)⟩
  · change _ ≤ (min n (16 * (b + 2) ^ 2) - 2) * (bound e k + 10) + 11
    have hcount : B - 2 + 1 = min n (16 * (b + 2) ^ 2) - 2 := by dsimp [B]; omega
    rw [hcount] at hbound
    omega

end D5.S3.Arith.Miller.WordLoop
