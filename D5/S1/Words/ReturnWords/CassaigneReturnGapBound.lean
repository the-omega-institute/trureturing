/- GID: D5/S1/Words/ReturnWords/CassaigneReturnGapBound
   generality: G
   mirror-B: D5/B/S1/Words/ReturnWords/CassaigneReturnGapBound
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: Fourfold return gaps in uniformly recurrent aperiodic words. -/
import D5.S1.Words.Complexity.MorseHedlund
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.ENat.Lattice
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Topology.Algebra.Order.Field

/-! Paired left extensions and cyclic order of returns give a universal lower bound
for the product of Cassaigne’s two finite asymptotic invariants. -/

namespace D5.S1.Words.ReturnWords.CassaigneReturnGapBound

open D5.S1.Words.Complexity Set
variable {A : Type*}

/-- Every length admits a window size in which every factor of that length occurs. -/
def HasRecurrenceBound (u : ℕ → A) (n L : ℕ) : Prop :=
  ∀ i s : ℕ, ∃ t, s ≤ t ∧ t + n ≤ s + L ∧ wordFactor u n t = wordFactor u n i

def UniformlyRecurrent (u : ℕ → A) : Prop := ∀ n, ∃ L, HasRecurrenceBound u n L

/-- A gap between consecutive starts of one factor. -/
def Consecutive (u : ℕ → A) (n i j : ℕ) : Prop :=
  i < j ∧ wordFactor u n i = wordFactor u n j ∧
    ∀ k, i < k → k < j → wordFactor u n k ≠ wordFactor u n i

noncomputable def minGap (u : ℕ → A) (n : ℕ) : ℕ :=
  sInf {d | ∃ i j, i < j ∧ wordFactor u n i = wordFactor u n j ∧ d = j - i}

noncomputable def maxGap (u : ℕ → A) (n : ℕ) : ℕ :=
  sSup {d | ∃ i j, Consecutive u n i j ∧ d = j - i}

private theorem block_eq {u v : ℕ → A} {n i j : ℕ} :
    wordFactor u n i = wordFactor v n j ↔ ∀ k < n, u (i + k) = v (j + k) := by
  exact ⟨fun h k hk => congrFun h ⟨k, hk⟩, fun h => funext fun k => h k k.isLt⟩

private theorem prefix_eq {u v : ℕ → A} {n m i j : ℕ} (h : n ≤ m)
    (he : wordFactor u m i = wordFactor v m j) :
    wordFactor u n i = wordFactor v n j :=
  block_eq.mpr fun k hk => block_eq.mp he k (hk.trans_le h)

private theorem succ_eq {u v : ℕ → A} {n i j : ℕ}
    (hw : wordFactor u n i = wordFactor v n j) (hr : u (i + n) = v (j + n)) :
    wordFactor u (n + 1) i = wordFactor v (n + 1) j := by
  apply block_eq.mpr
  intro k hk
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h | rfl
  · exact block_eq.mp hw k h
  · exact hr

private theorem future (u : ℕ → A) (hu : UniformlyRecurrent u) (n i s : ℕ) :
    ∃ j, s ≤ j ∧ wordFactor u n j = wordFactor u n i := by
  obtain ⟨L, hL⟩ := hu n
  obtain ⟨j, hj, _, he⟩ := hL i s
  exact ⟨j, hj, he⟩

private theorem gap_le_bound {u : ℕ → A} {n L i j : ℕ}
    (hL : HasRecurrenceBound u n L) (h : Consecutive u n i j) : j - i ≤ L - n + 1 := by
  obtain ⟨t, ht, hend, he⟩ := hL i (i + 1)
  have hj : j ≤ t := by
    by_contra! hj
    exact h.2.2 t (by omega) hj he
  omega

private theorem gap_le_max {u : ℕ → A} (hu : UniformlyRecurrent u) {n i j : ℕ}
    (h : Consecutive u n i j) : j - i ≤ maxGap u n := by
  obtain ⟨L, hL⟩ := hu n
  apply le_csSup
  · refine ⟨L - n + 1, ?_⟩
    rintro d ⟨a, b, hab, rfl⟩
    exact gap_le_bound hL hab
  · exact ⟨i, j, h, rfl⟩

private theorem min_le_gap {u : ℕ → A} {n i j : ℕ} (h : i < j)
    (he : wordFactor u n i = wordFactor u n j) : minGap u n ≤ j - i :=
  Nat.sInf_le ⟨i, j, h, he, rfl⟩

private theorem exists_consecutive {P : ℕ → Prop} {i : ℕ} (h : ∃ j, i < j ∧ P j) :
    ∃ j, i < j ∧ P j ∧ ∀ k, i < k → k < j → ¬ P k := by
  classical
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, ?_⟩
  exact fun k hik hkj hk => Nat.find_min h hkj ⟨hik, hk⟩

private theorem left_special [Finite A] (u : ℕ → A) (hu : UniformlyRecurrent u)
    (ha : ¬ EventuallyPeriodicWord u) (n : ℕ) :
    ∃ i j, wordFactor u n (i + 1) = wordFactor u n (j + 1) ∧ u i ≠ u j := by
  classical
  by_contra! h
  let _ := Fintype.ofFinite A
  let W (k : ℕ) := ↥(wordFactorSet u k)
  let win (k i : ℕ) : W k := ⟨wordFactor u k i, mem_wordFactorSet.mpr ⟨i, rfl⟩⟩
  let pre (v : W (n + 1)) : W n := ⟨fun k => v.1 k.castSucc, by
    obtain ⟨i, hi⟩ := mem_wordFactorSet.mp v.2
    exact mem_wordFactorSet.mpr ⟨i, by rw [hi]; rfl⟩⟩
  let suf (v : W (n + 1)) : W n := ⟨fun k => v.1 k.succ, by
    obtain ⟨i, hi⟩ := mem_wordFactorSet.mp v.2
    refine mem_wordFactorSet.mpr ⟨i + 1, ?_⟩
    rw [hi]
    funext k
    simp [wordFactor, Nat.add_assoc, Nat.add_comm 1]⟩
  have pre_win (i : ℕ) : pre (win (n + 1) i) = win n i := rfl
  have suf_win (i : ℕ) : suf (win (n + 1) i) = win n (i + 1) := by
    apply Subtype.ext
    funext k
    change u (i + (k.val + 1)) = u (i + 1 + k.val)
    ac_rfl
  have cover (k : ℕ) (v : W k) : ∃ i, v = win k i := by
    obtain ⟨i, hi⟩ := mem_wordFactorSet.mp v.2
    exact ⟨i, Subtype.ext hi⟩
  have hsur : Function.Surjective pre := by
    intro v
    obtain ⟨i, rfl⟩ := cover n v
    exact ⟨win _ i, pre_win i⟩
  have hsinj : Function.Injective suf := by
    intro v w he
    obtain ⟨i, rfl⟩ := cover _ v
    obtain ⟨j, rfl⟩ := cover _ w
    have hs : wordFactor u n (i + 1) = wordFactor u n (j + 1) :=
      congrArg Subtype.val ((suf_win i).symm.trans (he.trans (suf_win j)))
    apply Subtype.ext
    apply block_eq.mpr
    intro k hk
    cases k with
    | zero => simpa using h i j hs
    | succ k =>
      simpa [Nat.add_assoc, Nat.add_comm 1] using block_eq.mp hs k (by omega)
  have hpinj : Function.Injective pre :=
    ((Fintype.bijective_iff_surjective_and_card pre).mpr
      ⟨hsur, le_antisymm (Fintype.card_le_of_injective _ hsinj)
        (Fintype.card_le_of_surjective _ hsur)⟩).1
  obtain ⟨j, hj, he⟩ := future u hu n 0 1
  have hshift (k : ℕ) : win n k = win n (j + k) := by
    induction k with
    | zero => simpa using Subtype.ext (p := (· ∈ wordFactorSet u n)) he.symm
    | succ k ih =>
      have hlong := hpinj ((pre_win k).trans (ih.trans (pre_win (j + k)).symm))
      simpa [suf_win, Nat.add_assoc] using congrArg suf hlong
  apply ha
  refine ⟨0, j, by omega, ?_⟩
  intro k
  have hlong := hpinj ((pre_win k).trans ((hshift k).trans (pre_win (j + k)).symm))
  have hv : wordFactor u (n + 1) k = wordFactor u (n + 1) (j + k) :=
    congrArg Subtype.val hlong
  simpa [Nat.add_comm k j] using (block_eq.mp hv 0 (by omega)).symm

private theorem finite_unbounded {B : Type*} [Finite B] (P : ℕ → B → Prop)
    (h : ∀ N, ∃ n ≥ N, ∃ b, P n b) : ∃ b, ∀ N, ∃ n ≥ N, P n b := by
  classical
  let _ := Fintype.ofFinite B
  by_contra! bad
  choose bound hb using bad
  obtain ⟨n, hn, b, hp⟩ := h (Finset.univ.sup bound)
  exact hb b n ((Finset.le_sup (Finset.mem_univ b)).trans hn) hp

private theorem common_continuation [Finite A] (u : ℕ → A) (hu : UniformlyRecurrent u)
    (ha : ¬ EventuallyPeriodicWord u) :
    ∃ x : ℕ → A, ∃ a b : A, a ≠ b ∧
      ∀ n, (∃ i, u i = a ∧ wordFactor u n (i + 1) = wordFactor x n 0) ∧
           (∃ i, u i = b ∧ wordFactor u n (i + 1) = wordFactor x n 0) := by
  classical
  let P (n : ℕ) (ab : A × A) : Prop :=
    ∃ i j, wordFactor u n (i + 1) = wordFactor u n (j + 1) ∧
      u i = ab.1 ∧ u j = ab.2 ∧ ab.1 ≠ ab.2
  obtain ⟨⟨a, b⟩, hab⟩ := finite_unbounded P (fun N => by
    obtain ⟨i, j, he, hne⟩ := left_special u hu ha N
    exact ⟨N, le_rfl, (u i, u j), i, j, he, rfl, rfl, hne⟩)
  obtain ⟨_, _, _, _, _, _, _, hne⟩ := hab 0
  let Live (k : ℕ) (w : Fin k → A) : Prop :=
    ∀ N, ∃ n ≥ N, ∃ i j, wordFactor u n (i + 1) = wordFactor u n (j + 1) ∧
      u i = a ∧ u j = b ∧ wordFactor u k (i + 1) = w
  have empty : Live 0 (fun i => Fin.elim0 i) := by
    intro N
    obtain ⟨n, hn, i, j, he, hi, hj, _⟩ := hab N
    exact ⟨n, hn, i, j, he, hi, hj, funext fun t => Fin.elim0 t⟩
  have extend (k : ℕ) (w : Fin k → A) (hw : Live k w) :
      ∃ c : A, Live (k + 1) (Fin.snoc w c) := by
    let Q (n : ℕ) (c : A) : Prop :=
      ∃ i j, wordFactor u n (i + 1) = wordFactor u n (j + 1) ∧
        u i = a ∧ u j = b ∧ wordFactor u k (i + 1) = w ∧ u (i + 1 + k) = c
    obtain ⟨c, hc⟩ := finite_unbounded Q (fun N => by
      obtain ⟨n, hn, i, j, he, hi, hj, hp⟩ := hw N
      exact ⟨n, hn, u (i + 1 + k),i, j, he, hi, hj, hp, rfl⟩)
    refine ⟨c, fun N => ?_⟩
    obtain ⟨n, hn, i, j, he, hi, hj, hp, hr⟩ := hc N
    refine ⟨n, hn, i, j, he, hi, hj,?_⟩
    funext t
    refine Fin.lastCases ?_ (fun r => ?_) t
    · simpa [wordFactor, Fin.snoc_last] using hr
    · simpa [wordFactor, Fin.snoc_castSucc] using congrFun hp r
  let stage : (k : ℕ) → {w : Fin k → A // Live k w} :=
    Nat.rec ⟨_, empty⟩ fun k v => ⟨Fin.snoc v.1 (Classical.choose (extend k v.1 v.2)),
      Classical.choose_spec (extend k v.1 v.2)⟩
  let x (k : ℕ) := (stage (k + 1)).1 (Fin.last k)
  have hx (n : ℕ) : wordFactor x n 0 = (stage n).1 := by
    induction n with
    | zero => funext k; exact Fin.elim0 k
    | succ n ih =>
      funext k
      refine Fin.lastCases ?_ (fun j => ?_) k
      · simp [wordFactor, x]
      · have hj := congrFun ih j
        change x (0 + j.val) =
          Fin.snoc (α := fun _ => A) (stage n).1
            (Classical.choose (extend n (stage n).1 (stage n).2)) j.castSucc
        rwa [Fin.snoc_castSucc]
  refine ⟨x, a, b, hne, fun n => ?_⟩
  obtain ⟨m, hm, i, j, he, hi, hj, hp⟩ := (stage n).2 n
  rw [hx]
  exact ⟨⟨i, hi, hp⟩, ⟨j, hj,(prefix_eq hm he).symm.trans hp⟩⟩

private theorem right_special_unbounded (u x : ℕ → A) (hu : UniformlyRecurrent u)
    (ha : ¬ EventuallyPeriodicWord u)
    (hx : ∀ n, ∃ i, wordFactor u n i = wordFactor x n 0) (N : ℕ) :
    ∃ n ≥ N, ∃ i, wordFactor u n i = wordFactor x n 0 ∧ u (i + n) ≠ x n := by
  by_contra! no
  obtain ⟨i, hi⟩ := hx N
  obtain ⟨j, hij, hj⟩ := future u hu N i (i + 1)
  have all (s : ℕ) (hs : wordFactor u N s = wordFactor x N 0) (k : ℕ) :
      wordFactor u (N + k) s = wordFactor x (N + k) 0 := by
    induction k with
    | zero => exact hs
    | succ k ih =>
      apply succ_eq ih
      simpa using no (N + k) (by omega) s ih
  apply ha
  refine ⟨i, j - i, by omega, fun k => ?_⟩
  have he := (all j (hj.trans hi) (k + 1)).trans (all i hi (k + 1)).symm
  simpa only [show i + k + (j - i) = j + k by omega] using
    block_eq.mp he k (by omega)

private theorem assemble_context {u : ℕ → A} {n i j : ℕ}
    (hw : wordFactor u n (i + 1) = wordFactor u n (j + 1))
    (hl : u i = u j) (hr : u (i + 1 + n) = u (j + 1 + n)) :
    wordFactor u (n + 2) i = wordFactor u (n + 2) j := by
  have he := succ_eq hw hr
  apply block_eq.mpr
  intro k hk
  cases k with
  | zero => simpa using hl
  | succ k => simpa [Nat.add_assoc, Nat.add_comm 1] using block_eq.mp he k (by omega)

private theorem disassemble_context {u : ℕ → A} {n i j : ℕ}
    (he : wordFactor u (n + 2) i = wordFactor u (n + 2) j) :
    wordFactor u n (i + 1) = wordFactor u n (j + 1) ∧
      (u i, u (i + 1 + n)) = (u j, u (j + 1 + n)) := by
  refine ⟨block_eq.mpr ?_, Prod.ext ?_ ?_⟩
  · intro k hk
    simpa [Nat.add_assoc, Nat.add_comm 1] using block_eq.mp he (1 + k) (by omega)
  · simpa using block_eq.mp he 0 (by omega)
  · simpa [Nat.add_assoc] using block_eq.mp he (1 + n) (by omega)

private theorem with_left_context_late (u x : ℕ → A) (hu : UniformlyRecurrent u)
    {a : A} {n : ℕ} (h : ∃ i, u i = a ∧ wordFactor u n (i + 1) = wordFactor x n 0)
    (s : ℕ) : ∃ i ≥ s, u i = a ∧ wordFactor u n (i + 1) = wordFactor x n 0 := by
  obtain ⟨i, hi, hw⟩ := h
  obtain ⟨j, hj, he⟩ := future u hu (n + 1) i s
  refine ⟨j, hj,?_,?_⟩
  · simpa using (block_eq.mp he 0 (by omega)).trans hi
  · apply block_eq.mpr
    intro k hk
    apply Eq.trans _ (block_eq.mp hw k hk)
    simpa [Nat.add_assoc] using block_eq.mp he (1 + k) (by omega)

private theorem cycle_label {B : Type*} (label : ℕ → B) {a b c : B}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (cover : ∀ k, ∀ d, d = a ∨ d = b ∨ d = c →
      label k = d ∨ label (k + 1) = d ∨ label (k + 2) = d) :
    (∀ k, label k = a ∨ label k = b ∨ label k = c) ∧
    ∀ i j k, label (i + k) = label (j + k) → label i = label j := by
  have period (i : ℕ) : label (i + 3) = label i := by
    have ha := cover i a (Or.inl rfl)
    have hb := cover i b (Or.inr (Or.inl rfl))
    have hc := cover i c (Or.inr (Or.inr rfl))
    have ha' := cover (i + 1) a (Or.inl rfl)
    have hb' := cover (i + 1) b (Or.inr (Or.inl rfl))
    have hc' := cover (i + 1) c (Or.inr (Or.inr rfl))
    change label (i + 1) = a ∨ label (i + 2) = a ∨ label (i + 3) = a at ha'
    change label (i + 1) = b ∨ label (i + 2) = b ∨ label (i + 3) = b at hb'
    change label (i + 1) = c ∨ label (i + 2) = c ∨ label (i + 3) = c at hc'
    grind
  refine ⟨fun i => ?_, fun i j k => ?_⟩
  · have ha := cover i a (Or.inl rfl)
    have hb := cover i b (Or.inr (Or.inl rfl))
    have hc := cover i c (Or.inr (Or.inr rfl))
    grind
  · have canon (t : ℕ) : label t = label (t % 3) := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        by_cases ht : t < 3
        · rw [Nat.mod_eq_of_lt ht]
        · have hp := period (t - 3)
          rw [show t - 3 + 3 = t by omega] at hp
          rw [hp, ih (t - 3) (by omega), show (t - 3)%3 = t%3 by omega]
    have residues (s t : ℕ) (hs : s < 3) (ht : t < 3) (he : label s = label t) :
        s = t := by
      have ha := cover 0 a (Or.inl rfl)
      have hb := cover 0 b (Or.inr (Or.inl rfl))
      have hc := cover 0 c (Or.inr (Or.inr rfl))
      interval_cases s <;> interval_cases t <;> grind
    intro he
    have hm := residues ((i + k)%3) ((j + k)%3) (by omega) (by omega)
      ((canon (i + k)).symm.trans (he.trans (canon (j + k))))
    rw [canon i, canon j, show i % 3 = j % 3 by omega]

private noncomputable def firstAt (P : ℕ → Prop) (hP : ∀ s, ∃ t ≥ s, P t)
    (s : ℕ) : ℕ := by
  classical
  exact Nat.find (hP s)

private theorem firstAt_spec {P : ℕ → Prop} (hP : ∀ s, ∃ t ≥ s, P t) (s : ℕ) :
    s ≤ firstAt P hP s ∧ P (firstAt P hP s) ∧
      ∀ t, s ≤ t → t < firstAt P hP s → ¬ P t := by
  classical
  exact ⟨(Nat.find_spec (hP s)).1, (Nat.find_spec (hP s)).2,
    fun t ht hlt hp => Nat.find_min (hP s) hlt ⟨ht, hp⟩⟩

private noncomputable def visits (P : ℕ → Prop) (hP : ∀ s, ∃ t ≥ s, P t)
    (s : ℕ) : ℕ → ℕ
  | 0 => firstAt P hP s
  | k + 1 => firstAt P hP (visits P hP s k + 1)

private theorem visits_cover {P : ℕ → Prop} (hP : ∀ s, ∃ t ≥ s, P t)
    {s t : ℕ} (hst : s ≤ t) (ht : P t) : ∃ k, visits P hP s k = t := by
  classical
  have hmono (k : ℕ) : k ≤ visits P hP s k := by
    induction k with
    | zero => omega
    | succ k ih =>
      have h := (firstAt_spec hP (visits P hP s k + 1)).1
      change visits P hP s k + 1 ≤ visits P hP s (k + 1) at h
      omega
  let ex : ∃ k, t ≤ visits P hP s k := ⟨t, hmono t⟩
  let k := Nat.find ex
  have hk : t ≤ visits P hP s k := Nat.find_spec ex
  refine ⟨k, le_antisymm ?_ hk⟩
  by_contra! h
  cases he : k with
  | zero =>
    rw [he] at h
    exact (firstAt_spec hP s).2.2 t hst h ht
  | succ j =>
    have hj : j < Nat.find ex := by change j < k; omega
    have hjt : visits P hP s j < t := lt_of_not_ge (Nat.find_min ex hj)
    rw [he] at h
    exact (firstAt_spec hP (visits P hP s j + 1)).2.2 t (by omega) h ht

set_option maxHeartbeats 1600000 in
-- The comparison uses arithmetic on two consecutive occurrence lists.
private theorem maxGap_ge_four_at_prefix (u x : ℕ → A) (hu : UniformlyRecurrent u)
    {a b : A} (hab : a ≠ b)
    (hx : ∀ L, (∃ i, u i = a ∧ wordFactor u L (i + 1) = wordFactor x L 0) ∧
                (∃ i, u i = b ∧ wordFactor u L (i + 1) = wordFactor x L 0))
    {n p : ℕ} (hp : wordFactor u n p = wordFactor x n 0)
    (hd : u (p + n) ≠ x n) :
    4 * minGap u n ≤ maxGap u (n + 2) := by
  classical
  by_contra! small
  let w := wordFactor x n 0
  let P (s : ℕ) := wordFactor u n (s + 1) = w
  let ctx (s : ℕ) := (u s, u (s + 1 + n))
  let ca := (a, x n)
  let cb := (b, x n)
  obtain ⟨i, hi, hia⟩ := (hx (n + 1)).1
  obtain ⟨j, hj, hjb⟩ := (hx (n + 1)).2
  have visitA : P i := prefix_eq (Nat.le_succ _) hia
  have visitB : P j := prefix_eq (Nat.le_succ _) hjb
  have ctxA : ctx i = ca := Prod.ext hi (by simpa using block_eq.mp hia n (by omega))
  have ctxB : ctx j = cb := Prod.ext hj (by simpa using block_eq.mp hjb n (by omega))
  obtain ⟨k', hk', hkc⟩ := future u hu (n + 1) p 1
  let k := k'-1
  have ke : k + 1 = k' := by dsimp [k]; omega
  have visitC : P k := by
    change wordFactor u n (k + 1) = w
    rw [ke]
    exact (prefix_eq (Nat.le_succ _) hkc).trans hp
  let cc := ctx k
  have diff : cc.2 ≠ x n := by
    change u (k + 1 + n) ≠ x n
    rw [ke, block_eq.mp hkc n (by omega)]
    exact hd
  have ab : ca ≠ cb := fun h => hab (congrArg Prod.fst h)
  have ac : ca ≠ cc := fun h => diff (congrArg Prod.snd h).symm
  have bc : cb ≠ cc := fun h => diff (congrArg Prod.snd h).symm
  have hP (s : ℕ) : ∃ t ≥ s, P t := by
    obtain ⟨t, ht, he⟩ := future u hu n (i + 1) (s + 1)
    have e : t - 1 + 1 = t := by omega
    exact ⟨t - 1, by omega, by
      change wordFactor u n (t - 1 + 1) = w
      rw [e]
      exact he.trans visitA⟩
  let S := max i (max j k) + 1
  let v := visits P hP S
  let label (r : ℕ) := ctx (v r)
  have vv (r : ℕ) : v r < v (r + 1) ∧ P (v (r + 1)) ∧
      ∀ t, v r < t → t < v (r + 1) → ¬ P t := by
    have h := firstAt_spec hP (v r + 1)
    exact ⟨h.1, h.2.1, fun t h1 h2 => h.2.2 t (by omega) h2⟩
  have hvisit (r : ℕ) : P (v r) := by
    cases r with
    | zero => exact (firstAt_spec hP S).2.1
    | succ r => exact (vv r).2.1
  have hcut (r : ℕ) : S ≤ v r := by
    induction r with
    | zero => exact (firstAt_spec hP S).1
    | succ r ih => exact ih.trans (vv r).1.le
  have hlow (s t : ℕ) (hs : P s) (ht : P t) (hst : s < t) :
      minGap u n ≤ t - s := by
    have h := min_le_gap (i := s + 1) (j := t + 1) (by omega) (hs.trans ht.symm)
    omega
  have recover (s t : ℕ) (hs : P s) (ht : P t) (he : ctx t = ctx s) :
      wordFactor u (n + 2) t = wordFactor u (n + 2) s :=
    assemble_context (ht.trans hs.symm) (congrArg Prod.fst he) (congrArg Prod.snd he)
  have cover (r : ℕ) (d : A × A) (hd : d = ca ∨ d = cb ∨ d = cc) :
      label r = d ∨ label (r + 1) = d ∨ label (r + 2) = d := by
    obtain ⟨t, ht, hctx, hts⟩ : ∃ t, P t ∧ ctx t = d ∧ t < S := by
      rcases hd with rfl | rfl | rfl
      · exact ⟨i, visitA, ctxA, by dsimp [S]; omega⟩
      · exact ⟨j, visitB, ctxB, by dsimp [S]; omega⟩
      · exact ⟨k, visitC, rfl, by dsimp [S]; omega⟩
    by_contra! missing
    let T := {z | z < v r ∧ P z ∧ ctx z = d}
    have hT : T.Nonempty := ⟨t, hts.trans_le (hcut r), ht, hctx⟩
    have hTb : BddAbove T := ⟨v r, fun z hz => hz.1.le⟩
    let l := sSup T
    have hl : l < v r ∧ P l ∧ ctx l = d := Nat.sSup_mem hT hTb
    have hsv : ∀ s, ∃ z ≥ s, P z ∧ ctx z = d := by
      intro s
      obtain ⟨z, hz, he⟩ := future u hu (n + 2) t s
      exact ⟨z, hz,(disassemble_context he).1.trans ht,
        (disassemble_context he).2.trans hctx⟩
    let e := firstAt (fun z => P z ∧ ctx z = d) hsv (v (r + 2) + 1)
    have he : v (r + 2) + 1 ≤ e ∧ (P e ∧ ctx e = d) ∧
        ∀ z, v (r + 2) + 1 ≤ z → z < e → ¬ (P z ∧ ctx z = d) :=
      firstAt_spec hsv _
    have hstep₁ := (vv r).1
    have hstep₂ : v (r + 1) < v (r + 2) := (vv (r + 1)).1
    have hcon : Consecutive u (n + 2) l e := by
      refine ⟨by omega,(recover l e hl.2.1 he.2.1.1
        (he.2.1.2.trans hl.2.2.symm)).symm,?_⟩
      intro z hlz hze hz
      have hzP : P z := (disassemble_context hz).1.trans hl.2.1
      have hzC := (disassemble_context hz).2.trans hl.2.2
      by_cases hz0 : z < v r
      · exact (not_le_of_gt hlz) (le_csSup hTb ⟨hz0, hzP, hzC⟩)
      rcases eq_or_lt_of_le (Nat.le_of_not_gt hz0) with hzr | hzr
      · apply missing.1
        change ctx (v (r)) = d
        rwa [hzr]
      by_cases hz1 : z < v (r + 1)
      · exact (vv r).2.2 z hzr hz1 hzP
      rcases eq_or_lt_of_le (Nat.le_of_not_gt hz1) with hzr1 | hzr1
      · apply missing.2.1
        change ctx (v (r + 1)) = d
        rwa [hzr1]
      by_cases hz2 : z < v (r + 2)
      · exact (vv (r + 1)).2.2 z hzr1 hz2 hzP
      rcases eq_or_lt_of_le (Nat.le_of_not_gt hz2) with hzr2 | hzr2
      · apply missing.2.2
        change ctx (v (r + 2)) = d
        rwa [hzr2]
      exact he.2.2 z (by omega) hze ⟨hzP, hzC⟩
    have h1 := hlow l (v r) hl.2.1 (hvisit r) hl.1
    have h2 := hlow (v r) (v (r + 1)) (hvisit r) (hvisit (r + 1)) hstep₁
    have h3 := hlow (v (r + 1)) (v (r + 2)) (hvisit (r + 1)) (hvisit (r + 2)) hstep₂
    have h4 := hlow (v (r + 2)) e (hvisit (r + 2)) he.2.1.1 (by omega)
    have hmax := gap_le_max hu hcon
    omega
  have cycle := cycle_label label ab ac bc cover
  have consec (r : ℕ) : Consecutive u n (v r + 1) (v (r + 1) + 1) := by
    refine ⟨by have := (vv r).1; omega, (hvisit r).trans (hvisit (r + 1)).symm, ?_⟩
    intro t h1 h2 ht
    have hP' : P (t - 1) := by
      change wordFactor u n (t - 1 + 1) = w
      rw [show t - 1 + 1 = t by omega]
      exact ht.trans (hvisit r)
    exact (vv r).2.2 (t - 1) (by omega) (by omega) hP'
  have steps (r : ℕ) : v (r + 1) - v r ≤ maxGap u n :=
    by have h := gap_le_max hu (consec r); omega
  let L := n + 2 * maxGap u n + 1
  obtain ⟨s, hs, hsa, hsx⟩ := with_left_context_late u x hu (hx L).1 S
  obtain ⟨t, ht, htb, htx⟩ := with_left_context_late u x hu (hx L).2 S
  obtain ⟨r, hr⟩ := visits_cover hP hs (P := P) (prefix_eq (by dsimp [L]; omega) hsx)
  obtain ⟨q, hq⟩ := visits_cover hP ht (P := P) (prefix_eq (by dsimp [L]; omega) htx)
  change v r = s at hr
  change v q = t at hq
  have vm : StrictMono v := strictMono_nat_of_lt_succ fun k => (vv k).1
  have same := hsx.trans htx.symm
  have stepBound (h : ℕ) : v (h + 2) ≤ v h + 2 * maxGap u n := by
    have h1 := steps h
    have h2 : v (h + 2) - v (h + 1) ≤ maxGap u n := steps (h + 1)
    omega
  have transport (f : ℕ) (hf : f ≤ 2 * maxGap u n) :
      (P (s + f) ↔ P (t + f)) ∧ (ctx (s + f)).2 = (ctx (t + f)).2 := by
    have he : wordFactor u n (s + f + 1) = wordFactor u n (t + f + 1) := by
      apply block_eq.mpr
      intro a ha
      simpa [Nat.add_assoc, Nat.add_comm f, Nat.add_left_comm f] using
        block_eq.mp same (f + a) (by dsimp [L]; omega)
    refine ⟨by dsimp [P]; rw [he], ?_⟩
    change u (s + f + 1 + n) = u (t + f + 1 + n)
    simpa [Nat.add_assoc, Nat.add_comm f, Nat.add_left_comm f] using
      block_eq.mp same (f + n) (by dsimp [L]; omega)
  have align : ∀ e ≤ 2, v (q + e) - t = v (r + e) - s := by
    intro e he
    induction e with
    | zero => simp [show v q = t from hq, show v r = s from hr]
    | succ e ih =>
      have ih' := ih (by omega)
      have hri := (vv (r + e)).1
      have hqi := (vv (q + e)).1
      have hseqr : s ≤ v (r + e) := hr ▸ vm.monotone (Nat.le_add_right r e)
      have hseqq : t ≤ v (q + e) := hq ▸ vm.monotone (Nat.le_add_right q e)
      have hbr : v (r + e + 1) - s ≤ 2 * maxGap u n := by
        have hb := (vm.monotone (show r + e + 1 ≤ r + 2 by omega)).trans (stepBound r)
        omega
      have hbq : v (q + e + 1) - t ≤ 2 * maxGap u n := by
        have hb := (vm.monotone (show q + e + 1 ≤ q + 2 by omega)).trans (stepBound q)
        omega
      have hpq : P (t + (v (r + e + 1) - s)) := (transport _ hbr).1.mp (by
        rw [show s + (v (r + e + 1) - s) = v (r + e + 1) by omega]
        exact hvisit _)
      have hpr : P (s + (v (q + e + 1) - t)) := (transport _ hbq).1.mpr (by
        rw [show t + (v (q + e + 1) - t) = v (q + e + 1) by omega]
        exact hvisit _)
      have leq : v (q + e + 1) ≤ t + (v (r + e + 1) - s) := by
        by_contra! hh
        exact (vv (q + e)).2.2 _ (by omega) hh hpq
      have ler : v (r + e + 1) ≤ s + (v (q + e + 1) - t) := by
        by_contra! hh
        exact (vv (r + e)).2.2 _ (by omega) hh hpr
      simp only [← Nat.add_assoc]
      omega
  obtain ⟨e, he, hl⟩ : ∃ e ≤ 2, label (r + e) = cc := by
    rcases cover r cc (Or.inr (Or.inr rfl)) with h | h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, by omega, h⟩
    · exact ⟨2, by omega, h⟩
  have hsle : s ≤ v (r + e) := hr ▸ vm.monotone (Nat.le_add_right r e)
  have htle : t ≤ v (q + e) := hq ▸ vm.monotone (Nat.le_add_right q e)
  have hend : v (r + e) - s ≤ 2 * maxGap u n := by
    have hb := (vm.monotone (show r + e ≤ r + 2 by omega)).trans (stepBound r)
    omega
  have hright := (transport _ hend).2
  rw [← align e he, show s + (v (q + e) - t) = v (r + e) by
    rw [align e he]; omega, show t + (v (q + e) - t) = v (q + e) by omega] at hright
  change (label (r + e)).2 = (label (q + e)).2 at hright
  rw [hl] at hright
  have sameCC : label (q + e) = cc := by
    rcases cycle.1 (q + e) with hh | hh | hh
    · exact (diff (by simpa [hh, ca] using hright)).elim
    · exact (diff (by simpa [hh, cb] using hright)).elim
    · exact hh
  have hl0 := congrArg Prod.fst (cycle.2 r q e (hl.trans sameCC.symm))
  change u (v r) = u (v q) at hl0
  rw [hr, hq, hsa, htb] at hl0
  exact hab hl0

/-- The return - gap lower bound holds at arbitrarily large positive lengths. -/
theorem unbounded_four_mul_minGap_le_maxGap [Finite A] (u : ℕ → A)
    (hu : UniformlyRecurrent u) (ha : ¬ EventuallyPeriodicWord u) (N : ℕ) :
    ∃ n ≥ N, 0 < n ∧ 4 * minGap u n ≤ maxGap u (n + 2) := by
  obtain ⟨x, a, b, hab, hx⟩ := common_continuation u hu ha
  obtain ⟨n, hn, p, hp, hd⟩ := right_special_unbounded u x hu ha (fun n => by
    obtain ⟨i, _, hi⟩ := (hx n).1
    exact ⟨i + 1, hi⟩) (max N 1)
  exact ⟨n, by omega, by omega, maxGap_ge_four_at_prefix u x hu hab hx hp hd⟩


open Filter
open scoped ENNReal Topology

/-- The least length of a window containing every length-`n` factor, with
infinity when no such window length exists. -/
noncomputable def recurrenceFunction (u : ℕ → A) (n : ℕ) : ℕ∞ :=
  sInf {R | ∃ L : ℕ, R = (L : ℕ∞) ∧ HasRecurrenceBound u n L}

private theorem exists_repeat [Finite A] (u : ℕ → A) (n : ℕ) :
    ∃ i j, i < j ∧ wordFactor u n i = wordFactor u n j := by
  let _ := Fintype.ofFinite A
  let starts : Fin (Fintype.card (Fin n → A) + 1) → (Fin n → A) :=
    fun i => wordFactor u n i
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt starts (by simp)
  have h : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨_, _, h, he⟩
  · exact ⟨_, _, h, he.symm⟩

private theorem minGap_spec [Finite A] (u : ℕ → A) (n : ℕ) :
    ∃ i j, i < j ∧ wordFactor u n i = wordFactor u n j ∧ minGap u n = j - i := by
  obtain ⟨i, j, h, he⟩ := exists_repeat u n
  unfold minGap
  exact Nat.sInf_mem (s := {d | ∃ i j, i < j ∧ wordFactor u n i = wordFactor u n j ∧ d = j - i})
    ⟨j - i, i, j, h, he, rfl⟩

private theorem maxGap_spec (u : ℕ → A) (hu : UniformlyRecurrent u) (n : ℕ) :
    ∃ i j, Consecutive u n i j ∧ maxGap u n = j - i := by
  obtain ⟨L, hL⟩ := hu n
  obtain ⟨j, hj, he⟩ := future u hu n 0 1
  obtain ⟨t, ht, hte, hno⟩ := exists_consecutive
    (P := fun t => wordFactor u n t = wordFactor u n 0) (i := 0) ⟨j, by omega, he⟩
  unfold maxGap
  exact Nat.sSup_mem (s := {d | ∃ i j, Consecutive u n i j ∧ d = j - i})
    ⟨t - 0, 0, t, ⟨ht, hte.symm, hno⟩,rfl⟩
    ⟨L - n + 1, fun d hd => by
      obtain ⟨i, j, h, hg⟩ := hd
      rw [hg]
      exact gap_le_bound hL h⟩

private theorem recurrence_iff (u : ℕ → A) (hu : UniformlyRecurrent u) (n L : ℕ) :
    HasRecurrenceBound u n L ↔ n + maxGap u n - 1 ≤ L := by
  obtain ⟨i, j, hcon, hM⟩ := maxGap_spec u hu n
  have hMp : 0 < maxGap u n := by have := hcon.1; omega
  constructor
  · intro h
    obtain ⟨t, ht, hend, _⟩ := h 0 0
    have hg := gap_le_bound h hcon
    omega
  · intro h i' s
    by_contra! missing
    let R := n + maxGap u n - 1
    obtain ⟨a, ha, he⟩ := future u hu R s (i'+1)
    have no (t : ℕ) (h₁ : a ≤ t) (h₂ : t < a + maxGap u n) :
        wordFactor u n t ≠ wordFactor u n i' := by
      intro hit
      let f := t - a
      have hlen : s + f + n ≤ s + L := by dsimp [f]; omega
      apply missing (s + f) (by omega) hlen
      apply Eq.trans _ hit
      apply block_eq.mpr
      intro k hk
      have hw := (block_eq.mp he (f + k) (by dsimp [f, R]; omega)).symm
      simpa only [← Nat.add_assoc, show a + f = t by dsimp [f]; omega] using hw
    let T := {t | t < a ∧ wordFactor u n t = wordFactor u n i'}
    have hT : T.Nonempty := ⟨i',by omega, rfl⟩
    have hTb : BddAbove T := ⟨a, fun t ht => ht.1.le⟩
    let l := sSup T
    have hl : l < a ∧ wordFactor u n l = wordFactor u n i' := Nat.sSup_mem hT hTb
    have hu' (s : ℕ) : ∃ t ≥ s, wordFactor u n t = wordFactor u n i' := future u hu n i' s
    let e := firstAt _ hu' a
    have he' := firstAt_spec hu' a
    have hgte : a + maxGap u n ≤ e := by
      by_contra! less
      exact no e he'.1 less he'.2.1
    have hgap : Consecutive u n l e := by
      refine ⟨by omega, hl.2.trans he'.2.1.symm, fun t hlt hte hhit => ?_⟩
      have hh := hhit.trans hl.2
      by_cases hta : t < a
      · exact (not_le_of_gt hlt) (le_csSup hTb ⟨hta, hh⟩)
      · exact he'.2.2 t (by omega) hte hh
    have := gap_le_max hu hgap
    omega

/-- The recurrence function equals the factor length plus the largest gap
between consecutive occurrences, minus one. This includes windows at position zero. -/
theorem recurrenceFunction_eq (u : ℕ → A) (hu : UniformlyRecurrent u) (n : ℕ) :
    recurrenceFunction u n = (↑(n + maxGap u n - 1) : ℕ∞) := by
  apply le_antisymm
  · exact sInf_le ⟨_, rfl,(recurrence_iff u hu n _).mpr le_rfl⟩
  · apply le_sInf
    rintro _ ⟨L, rfl, hL⟩
    exact_mod_cast (recurrence_iff u hu n L).mp hL

/-- The recurrence ratio at positive lengths. -/
noncomputable def recurrenceRatio (u : ℕ → A) (n : ℕ) : ℝ≥0∞ :=
  if n = 0 then 0 else (recurrenceFunction u n : ℝ≥0∞) / (n : ℝ≥0∞)

/-- The least positive period of the factor starting at `s` with length `n`. -/
noncomputable def leastPeriod (u : ℕ → A) (s n : ℕ) : ℕ :=
  sInf {p | 0 < p ∧ List.HasPeriod (List.ofFn (wordFactor u n s)) p}

private theorem period_iff (u : ℕ → A) (s n p : ℕ) :
    List.HasPeriod (List.ofFn (wordFactor u n s)) p ↔
      ∀ k, k + p < n → u (s + k) = u (s + (k + p)) := by
  rw [List.hasPeriod_iff_getElem?]
  simp only [List.length_ofFn]
  constructor
  · intro h k hk
    have hh := h k (by omega)
    simpa [List.getElem?_ofFn, hk, show k < n by omega, wordFactor] using hh
  · intro h k hk
    have h' : k + p < n := by omega
    simpa [List.getElem?_ofFn, h', show k < n by omega, wordFactor] using h k h'

private theorem leastPeriod_spec (u : ℕ → A) (s n : ℕ) :
    0 < leastPeriod u s n ∧ List.HasPeriod (List.ofFn (wordFactor u n s)) (leastPeriod u s n) := by
  unfold leastPeriod
  exact Nat.sInf_mem (s := {p | 0 < p ∧ List.HasPeriod (List.ofFn (wordFactor u n s)) p})
    ⟨n + 1, Nat.succ_pos _, List.hasPeriod_of_length_le _ _ (by simp)⟩

/-- The exponent of the length-`n` factor starting at `s`. -/
noncomputable def exponent (u : ℕ → A) (s n : ℕ) : ℝ≥0∞ :=
  (n : ℝ≥0∞) / (leastPeriod u s n : ℝ≥0∞)

private noncomputable def tailSup (f : ℕ → ℝ≥0∞) (N : ℕ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨆ (_ : N ≤ n), f n

/-- Cassaigne's asymptotic index over all finite factors and all length tails. -/
noncomputable def indStar (u : ℕ → A) : ℝ≥0∞ :=
  ⨅ N : ℕ, tailSup (fun n => ⨆ s : ℕ, exponent u s n) N

/-- Cassaigne's recurrence quotient with infinite recurrence retained. -/
noncomputable def rhoStar (u : ℕ → A) : ℝ≥0∞ :=
  ⨅ N : ℕ, tailSup (recurrenceRatio u) N

private theorem recurrence_mono_length {u : ℕ → A} {n k L : ℕ} (hn : n ≤ k)
    (h : HasRecurrenceBound u k L) : HasRecurrenceBound u n L := by
  intro i s
  obtain ⟨t, ht, hle, he⟩ := h i s
  exact ⟨t, ht, by omega, prefix_eq hn he⟩

private theorem tail_upper {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hc : (⨅ N, tailSup f N) < c) : ∃ N, ∀ n ≥ N, f n ≤ c := by
  have ex : ∃ N, tailSup f N < c := by
    by_contra! h
    exact (not_le_of_gt hc) (le_iInf h)
  obtain ⟨N, hN⟩ := ex
  refine ⟨N, fun n hn => ?_⟩
  have h₁ : f n ≤ ⨆ (_ : N ≤ n), f n := le_iSup (fun _ : N ≤ n => f n) hn
  have h₂ : (⨆ (_ : N ≤ n), f n) ≤ tailSup f N := le_iSup (fun n => ⨆ (_ : N ≤ n), f n) n
  exact h₁.trans (h₂.trans hN.le)

private theorem uniform_of_rhoStar_lt_top {u : ℕ → A} (hu : rhoStar u < ⊤) :
    UniformlyRecurrent u := by
  obtain ⟨c, hlo, hhi⟩ := exists_between hu
  obtain ⟨N, hN⟩ := tail_upper hlo
  intro n
  let k := max (max n N) 1
  have hratio : recurrenceRatio u k ≤ c := hN k (by dsimp [k]; omega)
  have hfin : recurrenceFunction u k ≠ ⊤ := by
    intro h
    have hk : k ≠ 0 := by dsimp [k]; omega
    rw [recurrenceRatio, ite_eq_right hk, h, ENat.toENNReal_top,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top k)] at hratio
    exact (not_le_of_gt hhi) hratio
  have he : {R | ∃ L : ℕ, R = (L : ℕ∞) ∧ HasRecurrenceBound u k L}.Nonempty := by
    by_contra! hz
    apply hfin
    unfold recurrenceFunction
    rw [hz, sInf_empty]
  obtain ⟨_, L, _, hL⟩ := he
  exact ⟨L, recurrence_mono_length (by dsimp [k]; omega) hL⟩

private theorem not_periodic_of_indStar_lt_top {u : ℕ → A} (hu : indStar u < ⊤) :
    ¬ EventuallyPeriodicWord u := by
  rintro ⟨s, p, hp, hper⟩
  obtain ⟨c, hlo, hhi⟩ := exists_between hu
  obtain ⟨N, hN⟩ := tail_upper hlo
  obtain ⟨m, hm⟩ := exists_nat_gt (c.toReal * p)
  let n := max N m
  have hbound : exponent u s n ≤ c :=
    (le_iSup (fun s => exponent u s n) s).trans (hN n (le_max_left _ _))
  have hperiod : leastPeriod u s n ≤ p := Nat.sInf_le ⟨hp, (period_iff u s n p).mpr
    fun k _ => by simpa [Nat.add_assoc] using (hper k).symm⟩
  have hrat : (n : ℝ≥0∞) / (p : ℝ≥0∞) ≤ exponent u s n :=
    ENNReal.div_le_div_left (by exact_mod_cast hperiod) _
  have hh := ENNReal.toReal_mono hhi.ne (hrat.trans hbound)
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast] at hh
  have hn : (m : ℝ) ≤ n := by exact_mod_cast le_max_right N m
  have hr := (div_le_iff₀ (show 0 < (p : ℝ) by exact_mod_cast hp)).mp hh
  linarith

private theorem eventually_le_real {f : ℕ → ℝ≥0∞} (hfin : (⨅ N, tailSup f N) < ⊤)
    {e : ℝ} (he : 0 < e) :
    ∃ N, ∀ n ≥ N, f n ≤ ENNReal.ofReal ((⨅ N, tailSup f N).toReal + e) := by
  apply tail_upper
  have h := ENNReal.ofReal_toReal hfin.ne
  calc
    _ = ENNReal.ofReal (⨅ N, tailSup f N).toReal := h.symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr (by linarith)

private theorem index_lower_at_repeat {u : ℕ → A} {n i j : ℕ}
    (hi : i < j) (hw : wordFactor u n i = wordFactor u n j) :
    ((n + (j - i) : ℕ) : ℝ≥0∞) / ((j - i : ℕ) : ℝ≥0∞) ≤
      exponent u i (n + (j - i)) := by
  have hperiod : leastPeriod u i (n + (j - i)) ≤ j - i :=
    Nat.sInf_le ⟨by omega, (period_iff _ _ _ _).mpr fun k hk => by
      have he := block_eq.mp hw k (by omega)
      rwa [show i + (k + (j - i)) = j + k by omega]⟩
  exact ENNReal.div_le_div_left (by exact_mod_cast hperiod) _

private theorem rho_one_le (u : ℕ → A) (hu : UniformlyRecurrent u) :
    (1 : ℝ≥0∞) ≤ rhoStar u := by
  apply le_iInf
  intro N
  let k := max N 1
  refine le_iSup_of_le k (le_iSup_of_le (le_max_left _ _) ?_)
  have hk : k ≠ 0 := by dsimp [k]; omega
  rw [recurrenceRatio, ite_eq_right hk, recurrenceFunction_eq u hu]
  have hm := maxGap_spec u hu k
  obtain ⟨i, j, hcon, he⟩ := hm
  have h : k ≤ k + maxGap u k - 1 := by have := hcon.1; omega
  rw [ENat.toENNReal_coe]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hk)) (Or.inl (by simp))).mpr
  rw [one_mul]
  exact_mod_cast h

private theorem ind_one_le (u : ℕ → A) : (1 : ℝ≥0∞) ≤ indStar u := by
  apply le_iInf
  intro N
  let n := max N 1
  refine le_iSup_of_le n (le_iSup_of_le (le_max_left _ _) (le_iSup_of_le 0 ?_))
  have hn : n ≠ 0 := by dsimp [n]; omega
  have h : leastPeriod u 0 n ≤ n :=
    Nat.sInf_le ⟨Nat.pos_of_ne_zero hn, List.hasPeriod_of_length_le _ _ (by simp)⟩
  have hp := (leastPeriod_spec u 0 n).1.ne'
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hp)) (Or.inl (by simp))).mpr
  rw [one_mul]
  exact_mod_cast h

/-- The full finite - invariant class in Cassaigne's infimum question has product
at least four. The `toReal` operations here are guarded by finiteness. -/
theorem four_le_source_product [Finite A] (u : ℕ → A) (hi : indStar u < ⊤) (hr : rhoStar u < ⊤) :
    (4 : ℝ) ≤ ((indStar u).toReal - 1) * ((rhoStar u).toReal - 1) := by
  have hun := uniform_of_rhoStar_lt_top hr
  have hap := not_periodic_of_indStar_lt_top hi
  let A' := (indStar u).toReal - 1
  let D := (rhoStar u).toReal - 1
  have hA : 0 ≤ A' := by
    have h := ENNReal.toReal_mono hi.ne (ind_one_le u)
    simpa [A', sub_nonneg] using h
  have hD : 0 ≤ D := by
    have h := ENNReal.toReal_mono hr.ne (rho_one_le u hun)
    simpa [D, sub_nonneg] using h
  have upper (ε : ℝ) (hε : 0 < ε) : 4 ≤ (A'+ε)*(D+ε) := by
    obtain ⟨NI, hI⟩ := eventually_le_real hi hε
    obtain ⟨NR, hR⟩ := eventually_le_real hr (half_pos hε)
    obtain ⟨K, hK⟩ := exists_nat_gt ((2*D+ε+1)/(ε/2))
    obtain ⟨n, hn, _, hgap⟩ :=
      unbounded_four_mul_minGap_le_maxGap u hun hap (max NI (max NR K))
    obtain ⟨i, j, hij, he, hm⟩ := minGap_spec u n
    have hmp : 0 < minGap u n := by omega
    have hindex := (index_lower_at_repeat hij he).trans
      ((le_iSup (fun s => exponent u s (n + (j - i))) i).trans (hI (n + (j - i)) (by omega)))
    have hi' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hindex
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity), ← hm, Nat.cast_add] at hi'
    have hmr : 0 < (minGap u n : ℝ) := by exact_mod_cast hmp
    have hi'' : (n : ℝ) ≤ (A'+ε) * (minGap u n : ℝ) := by
      have := (div_le_iff₀ hmr).mp hi'
      change (n : ℝ) + (minGap u n : ℝ) ≤ ((indStar u).toReal + ε) * _ at this
      dsimp [A']
      nlinarith only [this]
    have hr' := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hR (n + 2) (by omega))
    obtain ⟨a, b, hc, hmx⟩ := maxGap_spec u hun (n + 2)
    have hmxp : 0 < maxGap u (n + 2) := by have := hc.1; omega
    have hx : n + 2 + maxGap u (n + 2) - 1 = n + 1 + maxGap u (n + 2) := by omega
    rw [recurrenceRatio, ite_eq_right (by omega), recurrenceFunction_eq u hun, hx,
      ENat.toENNReal_coe, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at hr'
    push_cast at hr'
    have hKn : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hcorr := (div_lt_iff₀ (half_pos hε)).mp hK
    have hscale := mul_le_mul_of_nonneg_right hKn (show 0 ≤ ε/2 by positivity)
    have hrec : (maxGap u (n + 2) : ℝ) ≤ (D+ε)*(n : ℝ) := by
      have hn2 : 0 < (n : ℝ) + 2 := by positivity
      have := (div_le_iff₀ hn2).mp hr'
      change (n : ℝ) + 1 + (maxGap u (n + 2) : ℝ) ≤ ((rhoStar u).toReal + ε/2) * _ at this
      dsimp [D] at hcorr ⊢
      nlinarith only [this, hcorr, hscale]
    have hgap' : (4 : ℝ) * (minGap u n : ℝ) ≤ (maxGap u (n + 2) : ℝ) := by
      exact_mod_cast hgap
    apply le_of_mul_le_mul_right _ hmr
    calc
      4 * (minGap u n : ℝ) ≤ (maxGap u (n + 2) : ℝ) := hgap'
      _ ≤ (D+ε)*(n : ℝ) := hrec
      _ ≤ (D+ε)*((A'+ε)*(minGap u n : ℝ)) :=
        mul_le_mul_of_nonneg_left hi'' (by positivity)
      _ = (A'+ε)*(D+ε)*(minGap u n : ℝ) := by ring
  have hf : Tendsto (fun e : ℝ => (A'+e)*(D + e)) (𝓝[>] 0) (𝓝 (A'*D)) := by
    have h : Continuous (fun e : ℝ => (A'+e)*(D + e)) := by fun_prop
    have hh := h.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    unfold ContinuousWithinAt at hh
    simpa only [add_zero] using hh
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hf
    (Filter.Eventually.mono (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
      fun ε hε => upper ε hε)

end D5.S1.Words.ReturnWords.CassaigneReturnGapBound

#print axioms D5.S1.Words.ReturnWords.CassaigneReturnGapBound.unbounded_four_mul_minGap_le_maxGap
#print axioms D5.S1.Words.ReturnWords.CassaigneReturnGapBound.recurrenceFunction_eq
#print axioms D5.S1.Words.ReturnWords.CassaigneReturnGapBound.four_le_source_product
