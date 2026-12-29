/- GID: D5/S0/Automata/ReporterTestSuite
   generality: G
   mirror-B: D5/B/S0/Automata/ReporterTestSuite
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Silence, repeated suffixes and the least period determine the fewest tests. -/

import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.List.TakeDrop
import D5.S0.Automata.PeriodicReport

/-! Minimum number of fixed experiments identifying a periodic reporter.
Research 478 and Requests 4306. Each experiment starts at the same unknown
history. Equality of states means equality on every continuation, including
the whole emitted trace. The table starts at time one and may be silent. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Automata.ReporterTestSuite
open D5.S0.Automata.PeriodicReport

variable {Y : Type}

/-- A pair of histories can be distinguished exactly by the tests starting with y. -/
def Forces (w : Word) (A0 : ℕ → Y) (blank : Y) (y : Word) : Prop :=
  ∃ u v : Word, ∀ x : Word,
    desiredTraceNat w A0 blank u x ≠ desiredTraceNat w A0 blank v x ↔ y <+: x

/-- A fixed family of inputs separates any two behaviorally different histories. -/
def TestSuite (w : Word) (A0 : ℕ → Y) (blank : Y) (s : Finset Word) : Prop :=
  ∀ u v : Word, (∀ x ∈ s, desiredTraceNat w A0 blank u x = desiredTraceNat w A0 blank v x) →
    desiredTraceNat w A0 blank u = desiredTraceNat w A0 blank v

/-- The observation at positive time `i + 1`. -/
private theorem desiredTraceNat_getElem?_take
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (u x : Word) (i : ℕ) (hi : i < x.length) :
    (desiredTraceNat w A0 blank u x)[i]? =
      some (desiredNat w A0 blank (u ++ x.take (i + 1))) := by
  induction i generalizing u x with
  | zero =>
      cases x with
      | nil => simp at hi
      | cons b v => simp [desiredTraceNat]
  | succ i ih =>
      cases x with
      | nil => simp at hi
      | cons b v =>
          have h : i < v.length := by simpa using hi
          simpa [desiredTraceNat, List.append_assoc] using
            ih (u ++ [b]) v h

/-- A sufficiently long right operand contains the entire suffix. -/
private theorem word_suffix_append_iff_of_length_le
    (w u v : Word) (h : w.length ≤ v.length) :
    w <:+ (u ++ v) ↔ w <:+ v := by
  induction u with
  | nil => simp
  | cons a u ih =>
      constructor
      · rintro ⟨s, hs⟩
        cases s with
        | nil =>
            have hl := congrArg List.length hs
            simp at hl
            omega
        | cons b s =>
            change b :: (s ++ w) = a :: (u ++ v) at hs
            exact ih.mp ⟨s, (List.cons.inj hs).2⟩
      · intro hv
        obtain ⟨s, hs⟩ := ih.mpr hv
        exact ⟨a :: s, by simp [hs]⟩

open Classical in
/-- Once the new input covers the pattern, history affects only the clock. -/
private theorem desiredTraceNat_getElem?_suffix
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (u x : Word) (i : ℕ) (hi : i < x.length)
    (hd : w.length ≤ i + 1) :
    (desiredTraceNat w A0 blank u x)[i]? =
      some (if w <:+ x.take (i + 1)
            then A0 (u.length + (i + 1)) else blank) := by
  have ht : (x.take (i + 1)).length = i + 1 := by
    rw [List.length_take, Nat.min_eq_left hi]
  have hw : w.length ≤ (x.take (i + 1)).length := by
    rw [ht]
    exact hd
  rw [desiredTraceNat_getElem?_take w A0 blank u x i hi]
  unfold desiredNat
  simp only [word_suffix_append_iff_of_length_le w u _ hw,
    List.length_append, ht]

open Classical in
/-- One-based formulation, including the empty-pattern convention. -/
private theorem desiredTraceNat_getElem?_suffix_time
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (u x : Word) (k : ℕ)
    (hk : 1 ≤ k) (hx : k ≤ x.length) (hd : w.length ≤ k) :
    (desiredTraceNat w A0 blank u x)[k - 1]? =
      some (if w <:+ x.take k
            then A0 (u.length + k) else blank) := by
  cases k with
  | zero => omega
  | succ i =>
      exact desiredTraceNat_getElem?_suffix
        w A0 blank u x i hx hd

namespace SuffixCount

/-- A suffix of length n also occurs strictly earlier in t. -/
def Repeated (t : Word) (n : ℕ) : Prop :=
  ∃ y a b : Word,
    y.length = n ∧
    y <:+ t ∧
    a ++ y ++ b = t ∧
    b ≠ []

open Classical in
private noncomputable def repeatedLengths (t : Word) : Finset ℕ :=
  (Finset.Ioc 0 t.length).filter (Repeated t)

/-- Longest repeated nonempty suffix length, with default zero. -/
noncomputable def L (t : Word) : ℕ :=
  (insert 0 (repeatedLengths t)).max'
    ⟨0, Finset.mem_insert_self _ _⟩

/-- Maximality among suffixes under the prefix order. -/
private def MaximalSuffix (t y : Word) : Prop :=
  y <:+ t ∧
    ∀ z : Word, z <:+ t → y <+: z → z = y

open Classical in
private noncomputable def maximalLengths (t : Word) : Finset ℕ :=
  (Finset.Ioc 0 t.length).filter fun n =>
    ∃ y : Word, y.length = n ∧ MaximalSuffix t y

/-- A word has at most one suffix of any specified length. -/
private lemma suffix_unique {t x y : Word}
    (hx : x <:+ t) (hy : y <:+ t)
    (h : x.length = y.length) :
    x = y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hab : a ++ x = b ++ y := ha.trans hb.symm
  have hlen := congrArg List.length hab
  simp only [List.length_append] at hlen
  have he : a.length = b.length := by omega
  calc
    x = (a ++ x).drop a.length := by rw [List.drop_left]
    _ = (b ++ y).drop b.length := by rw [hab, he]
    _ = y := by rw [List.drop_left]

/-- Every admissible length is realized by a suffix. -/
private lemma suffix_exists (t : Word) (n : ℕ) (hn : n ≤ t.length) :
    ∃ y : Word, y.length = n ∧ y <:+ t := by
  refine ⟨t.drop (t.length - n), ?_, ?_⟩
  · rw [List.length_drop]
    omega
  · exact ⟨t.take (t.length - n), List.take_append_drop _ _⟩

/-- Repetition is downward closed, including overlapping occurrences. -/
private lemma repeated_down {t : Word} {m n : ℕ}
    (h : Repeated t n) (hm : m ≤ n) :
    Repeated t m := by
  obtain ⟨y, a, b, hy, hs, hab, hb⟩ := h
  obtain ⟨c, hc⟩ := hs
  let k := n - m
  refine ⟨y.drop k, a ++ y.take k, b, ?_, ?_, ?_, hb⟩
  · rw [List.length_drop]
    dsimp [k]
    omega
  · refine ⟨c ++ y.take k, ?_⟩
    rw [List.append_assoc, List.take_append_drop, hc]
  · rw [List.append_assoc a (y.take k) (y.drop k),
        List.take_append_drop]
    exact hab

/-- A suffix is maximal exactly when it has no earlier occurrence. -/
private lemma maximal_iff_not_repeated {t y : Word}
    (hs : y <:+ t) :
    MaximalSuffix t y ↔ ¬ Repeated t y.length := by
  constructor
  · rintro ⟨_, hmax⟩ ⟨x, a, b, hx, hxt, hab, hb⟩
    have he : x = y := suffix_unique hxt hs hx
    subst x
    have hz : y ++ b <:+ t := by
      refine ⟨a, ?_⟩
      rw [← List.append_assoc]
      exact hab
    have heq := hmax (y ++ b) hz ⟨b, rfl⟩
    have hlen := congrArg List.length heq
    rw [List.length_append] at hlen
    apply hb
    apply List.length_eq_zero_iff.mp
    omega
  · intro h
    refine ⟨hs, ?_⟩
    intro z hz hp
    obtain ⟨b, rfl⟩ := hp
    by_cases hb : b = []
    · simp [hb]
    · obtain ⟨a, ha⟩ := hz
      exfalso
      apply h
      refine ⟨y, a, b, rfl, hs, ?_, hb⟩
      rw [List.append_assoc]
      exact ha

private lemma L_mem (t : Word) :
    L t ∈ insert 0 (repeatedLengths t) := by
  unfold L
  exact Finset.max'_mem _ _

/-- The positive repeated suffix lengths form an initial interval. -/
private lemma repeated_iff_le_L {t : Word} {n : ℕ}
    (hn : 0 < n) (ht : n ≤ t.length) :
    Repeated t n ↔ n ≤ L t := by
  classical
  constructor
  · intro h
    have hm : n ∈ repeatedLengths t := by
      unfold repeatedLengths
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn, ht⟩, h⟩
    unfold L
    exact Finset.le_max' _ _ (Finset.mem_insert.mpr (Or.inr hm))
  · intro h
    rcases Finset.mem_insert.mp (L_mem t) with hz | hm
    · omega
    · unfold repeatedLengths at hm
      exact repeated_down (Finset.mem_filter.mp hm).2 h

/-- Exact classification of maximal nonempty suffixes by length. -/
private theorem maximalLengths_eq (t : Word) :
    maximalLengths t = Finset.Ioc (L t) t.length := by
  classical
  ext n
  unfold maximalLengths
  rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hn, ht⟩, y, hy, hmax⟩
    have hnr := (maximal_iff_not_repeated hmax.1).mp hmax
    rw [hy] at hnr
    exact ⟨lt_of_not_ge (fun h =>
      hnr ((repeated_iff_le_L hn ht).mpr h)), ht⟩
  · rintro ⟨hl, ht⟩
    have hn : 0 < n := by omega
    obtain ⟨y, hy, hs⟩ := suffix_exists t n ht
    refine ⟨⟨hn, ht⟩, y, hy,
      (maximal_iff_not_repeated hs).mpr ?_⟩
    rw [hy]
    exact fun h => (not_le_of_gt hl)
      ((repeated_iff_le_L hn ht).mp h)

/-- The required finite-word counting lemma. -/
private theorem card_maximalLengths (t : Word) :
    (maximalLengths t).card = t.length - L t := by
  rw [maximalLengths_eq, Nat.card_Ioc]

private theorem exists_maximalSuffix_cover (t : Word) :
    ∃ s : Finset Word,
      (∀ y : Word, y ∈ s ↔ y ≠ [] ∧ MaximalSuffix t y) ∧
      s.card = t.length - L t ∧
      ∀ y : Word, y <:+ t → y ≠ [] →
        ∃ z ∈ s, y <+: z := by
  classical
  let s := t.tails.toFinset.filter fun y =>
    y ≠ [] ∧ MaximalSuffix t y
  have hs (y : Word) : y ∈ s ↔ y ≠ [] ∧ MaximalSuffix t y := by
    simp only [s, Finset.mem_filter, List.mem_toFinset, List.mem_tails]
    exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩
  refine ⟨s, hs, ?_, ?_⟩
  · have him : s.image List.length = maximalLengths t := by
      ext n
      rw [Finset.mem_image, maximalLengths, Finset.mem_filter,
        Finset.mem_Ioc]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨hne, hm⟩ := (hs y).mp hy
        exact ⟨⟨List.length_pos_of_ne_nil hne, hm.1.length_le⟩,
          y, rfl, hm⟩
      · rintro ⟨⟨hn, _⟩, y, rfl, hm⟩
        exact ⟨y, (hs y).mpr
          ⟨by intro h; simp [h] at hn, hm⟩, rfl⟩
    have hinj : Set.InjOn List.length (↑s : Set Word) := by
      intro x hx y hy he
      exact suffix_unique ((hs x).mp hx).2.1
        ((hs y).mp hy).2.1 he
    rw [← Finset.card_image_of_injOn hinj, him, card_maximalLengths]
  · intro y hyt hne
    let c := t.tails.toFinset.filter fun z => y <+: z
    have hc (z : Word) : z ∈ c ↔ z <:+ t ∧ y <+: z := by
      simp only [c, Finset.mem_filter, List.mem_toFinset, List.mem_tails]
    have hmem : y ∈ c :=
      (hc y).mpr ⟨hyt, ⟨[], List.append_nil _⟩⟩
    obtain ⟨z, hz, hmax⟩ :=
      Finset.exists_max_image c List.length ⟨y, hmem⟩
    obtain ⟨hzt, hyz⟩ := (hc z).mp hz
    refine ⟨z, (hs z).mpr ⟨?_, hzt, ?_⟩, hyz⟩
    · intro he
      have hl := hyz.length_le
      rw [he, List.length_nil] at hl
      exact hne (List.length_eq_zero_iff.mp (by omega))
    · intro u hut hzu
      have hu := hmax u ((hc u).mpr ⟨hut, hyz.trans hzu⟩)
      exact suffix_unique hut hzt (Nat.le_antisymm hu hzu.length_le)

private lemma prefix_of_common_prefix_of_length_le
    {a b x : Word}
    (ha : a <+: x) (hb : b <+: x)
    (hle : a.length ≤ b.length) :
    a <+: b := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  have ea : x.take a.length = a := by
    rw [← hu, List.take_left]
  have eb : x.take b.length = b := by
    rw [← hv, List.take_left]
  have e : b.take a.length = a := by
    calc
      b.take a.length =
          (x.take b.length).take a.length := by rw [eb]
      _ = x.take a.length := by
        simp only [List.take_take, Nat.min_eq_left hle]
      _ = a := ea
  exact ⟨b.drop a.length, by
    calc
      a ++ b.drop a.length =
          b.take a.length ++ b.drop a.length := by rw [e]
      _ = b := List.take_append_drop _ _⟩

end SuffixCount

private theorem card_maximalLengths_le_of_forces
    (w : Word) (A0 : ℕ → Y) (blank : Y) (S : Finset Word)
    (hforce : ∀ y : Word, y <:+ w.tail → y ≠ [] →
      Forces w A0 blank y)
    (hS : TestSuite w A0 blank S) :
    (SuffixCount.maximalLengths w.tail).card ≤ S.card := by
  classical
  obtain ⟨s, hs, hcard, _⟩ :=
    SuffixCount.exists_maximalSuffix_cover w.tail
  have hit : ∀ y : ↥s, ∃ x : ↥S, y.val <+: x.val := by
    intro y
    obtain ⟨hne, hm⟩ := (hs y.val).mp y.property
    obtain ⟨u, v, huv⟩ := hforce y.val hm.1 hne
    by_contra h
    have he : desiredTraceNat w A0 blank u =
        desiredTraceNat w A0 blank v := by
      apply hS u v
      intro x hx
      by_contra hd
      exact h ⟨⟨x, hx⟩, (huv x).mp hd⟩
    exact (huv y.val).mpr
      ⟨[], List.append_nil _⟩ (congrFun he y.val)
  let f : ↥s → ↥S := fun y => Classical.choose (hit y)
  have hf (y : ↥s) : y.val <+: (f y).val :=
    Classical.choose_spec (hit y)
  have hinj : Function.Injective f := by
    intro i j hij
    have hi := ((hs i.val).mp i.property).2
    have hj := ((hs j.val).mp j.property).2
    have pi := hf i
    have pj := hf j
    rw [hij] at pi
    apply Subtype.ext
    rcases le_total i.val.length j.val.length with h | h
    · exact (hi.2 j.val hj.1
        (SuffixCount.prefix_of_common_prefix_of_length_le
          pi pj h)).symm
    · exact hj.2 i.val hi.1
        (SuffixCount.prefix_of_common_prefix_of_length_le
          pj pi h)
  rw [SuffixCount.card_maximalLengths, ← hcard]
  simpa only [Fintype.card_coe] using
    Fintype.card_le_of_injective f hinj

private theorem desiredTraceNat_eq_of_same_phase_of_suffix_cover
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (s : Finset Word) (u v : Word)
    (hphase : ∀ k : ℕ, A0 (u.length + k) = A0 (v.length + k))
    (hcover : ∀ y : Word, y ≠ [] → y <:+ w.tail →
      ∃ z ∈ s, y <+: z)
    (hobs : ∀ z ∈ s, desiredTraceNat w A0 blank u z =
      desiredTraceNat w A0 blank v z) :
    desiredTraceNat w A0 blank u = desiredTraceNat w A0 blank v := by
  classical
  have hlen (a x : Word) :
      (desiredTraceNat w A0 blank a x).length = x.length := by
    induction x generalizing a with
    | nil => simp [desiredTraceNat]
    | cons b x ih => simp [desiredTraceNat, ih]
  funext x
  apply List.ext_getElem?
  intro i
  by_cases hi : i < x.length
  · by_cases hd : w.length ≤ i + 1
    · rw [desiredTraceNat_getElem?_suffix w A0 blank u x i hi hd,
          desiredTraceNat_getElem?_suffix w A0 blank v x i hi hd,
          hphase]
    rw [desiredTraceNat_getElem?_take w A0 blank u x i hi,
        desiredTraceNat_getElem?_take w A0 blank v x i hi]
    let y := x.take (i + 1)
    have hy : y.length = i + 1 := by
      simp only [y, List.length_take, Nat.min_eq_left hi]
    have hforce (a : Word) (ha : w <:+ (a ++ y)) :
        y <:+ w.tail := by
      obtain ⟨p, hp⟩ := ha
      have hs : y <:+ (p ++ w) := ⟨a, hp.symm⟩
      cases w with
      | nil => simp at hd
      | cons b t =>
          change y <:+ t
          apply (word_suffix_append_iff_of_length_le y (p ++ [b]) t
            (by simp at hd; omega)).mp
          simpa [List.append_assoc] using hs
    change some (desiredNat w A0 blank (u ++ y)) =
      some (desiredNat w A0 blank (v ++ y))
    by_contra hdiff
    have hs : y <:+ w.tail := by
      by_cases hu : w <:+ (u ++ y)
      · exact hforce u hu
      by_cases hv : w <:+ (v ++ y)
      · exact hforce v hv
      exact (hdiff (by simp [desiredNat, hu, hv])).elim
    have hne : y ≠ [] := by
      intro he
      simp [he] at hy
    obtain ⟨z, hz, r, hr⟩ := hcover y hne hs
    subst z
    have hir : i < (y ++ r).length := by
      rw [List.length_append, hy]
      omega
    have he := congrArg (fun l : List Y => l[i]?) (hobs (y ++ r) hz)
    rw [desiredTraceNat_getElem?_take w A0 blank u _ i hir,
        desiredTraceNat_getElem?_take w A0 blank v _ i hir,
        ← hy, List.take_left] at he
    exact hdiff he
  · rw [List.getElem?_eq_none (by rw [hlen]; omega),
        List.getElem?_eq_none (by rw [hlen]; omega)]

private def pad (w : Word) (r : ℕ) : Word := List.replicate r (!(w.headD false))

private theorem padded_hit (w z : Word) (r : ℕ) :
    w <:+ (pad w r ++ z) ↔ w <:+ z := by
  cases w with
  | nil => simp
  | cons a w =>
      induction r with
      | zero => simp [pad]
      | succ r ih =>
          have hp : pad (a :: w) (r + 1) =
              (!a) :: pad (a :: w) r := by
            simp [pad, List.replicate_succ]
          rw [hp, List.cons_append]
          constructor
          · rintro ⟨s, hs⟩
            cases s with
            | nil =>
                have ha : a = !a := (List.cons.inj hs).1
                cases a <;> simp at ha
            | cons b s =>
                exact ih.mp ⟨s, (List.cons.inj hs).2⟩
          · intro h
            obtain ⟨s, hs⟩ := ih.mpr h
            exact ⟨(!a) :: s, by simp [hs]⟩

private theorem hit_iff (a b : Bool) (p y z : Word) (n : ℕ) :
    let w := a :: (p ++ y)
    w <:+ ((List.replicate n (!a) ++ (b :: p)) ++ z) ↔
      (b = a ∧ z = y) ∨ w <:+ (p ++ z) := by
  dsimp only
  rw [List.append_assoc, List.cons_append]
  refine (padded_hit (a :: (p ++ y)) (b :: (p ++ z)) n).trans ?_
  constructor
  · rintro ⟨s, hs⟩
    cases s with
    | nil =>
        change a :: (p ++ y) = b :: (p ++ z) at hs
        obtain ⟨hab, hyz⟩ := List.cons.inj hs
        exact Or.inl ⟨hab.symm, (List.append_cancel_left hyz).symm⟩
    | cons c s =>
        exact Or.inr ⟨s, (List.cons.inj hs).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨s, hs⟩)
    · exact ⟨[], rfl⟩
    · exact ⟨b :: s, by simp [hs]⟩

private theorem no_hit_self (a : Bool) (p y : Word) :
    ¬ (a :: (p ++ y)) <:+ (p ++ y) := by
  intro h
  have hl := h.length_le
  simp only [List.length_cons] at hl
  omega

open Classical in
private theorem forces_of_active (a : Bool) (p y : Word) (A0 : ℕ → Y) (blank : Y)
    (hy : y ≠ []) (n : ℕ)
    (hn : A0 (n + (a :: (p ++ y)).length) ≠ blank) :
    Forces (a :: (p ++ y)) A0 blank y := by
  let w := a :: (p ++ y)
  let u := List.replicate n (!a) ++ (a :: p)
  let v := List.replicate n (!a) ++ ((!a) :: p)
  have hflip : (!a) ≠ a := by
    cases a <;> decide
  have hu (z : Word) :
      w <:+ (u ++ z) ↔
        (a = a ∧ z = y) ∨ w <:+ (p ++ z) :=
    hit_iff a a p y z n
  have hv (z : Word) :
      w <:+ (v ++ z) ↔
        ((!a) = a ∧ z = y) ∨ w <:+ (p ++ z) :=
    hit_iff a (!a) p y z n
  have hclock (z : Word) :
      (u ++ z).length = (v ++ z).length := by
    simp only [u, v, List.length_append, List.length_replicate,
      List.length_cons]
  have hactive :
      (u ++ y).length = n + w.length := by
    simp only [u, w, List.length_append, List.length_replicate,
      List.length_cons]
    omega
  have hlen (s x : Word) :
      (desiredTraceNat w A0 blank s x).length = x.length := by
    induction x generalizing s with
    | nil => simp [desiredTraceNat]
    | cons b x ih => simp [desiredTraceNat, ih]
  have heq (z : Word) (hz : z ≠ y) :
      desiredNat w A0 blank (u ++ z) =
        desiredNat w A0 blank (v ++ z) := by
    have hiff : w <:+ (u ++ z) ↔ w <:+ (v ++ z) := by
      rw [hu z, hv z]
      simp only [hz, and_false, false_or]
    unfold desiredNat
    by_cases h : w <:+ (u ++ z)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h), hclock z]
    · have h' : ¬ w <:+ (v ++ z) :=
        fun hv' => h (hiff.mpr hv')
      rw [ite_eq_right h, ite_eq_right h']
  have hne :
      desiredNat w A0 blank (u ++ y) ≠
        desiredNat w A0 blank (v ++ y) := by
    have huy : w <:+ (u ++ y) :=
      (hu y).mpr (Or.inl ⟨rfl, rfl⟩)
    have hvy : ¬ w <:+ (v ++ y) := by
      intro h
      rcases (hv y).mp h with h | h
      · exact hflip h.1
      · exact no_hit_self a p y h
    unfold desiredNat
    rw [ite_eq_left huy, ite_eq_right hvy, hactive]
    exact hn
  refine ⟨u, v, fun x => ⟨?_, ?_⟩⟩
  · intro hd
    by_contra hp
    apply hd
    apply List.ext_getElem?
    intro i
    by_cases hi : i < x.length
    · rw [desiredTraceNat_getElem?_take w A0 blank u x i hi,
          desiredTraceNat_getElem?_take w A0 blank v x i hi]
      apply congrArg some
      apply heq
      intro h
      exact hp ⟨x.drop (i + 1), by
        rw [← h, List.take_append_drop]⟩
    · rw [List.getElem?_eq_none (by rw [hlen]; omega),
          List.getElem?_eq_none (by rw [hlen]; omega)]
  · rintro ⟨t, rfl⟩ h
    have hypos : 0 < y.length := List.length_pos_iff.mpr hy
    have hi : y.length - 1 < (y ++ t).length := by
      rw [List.length_append]
      omega
    have he := congrArg (fun l : List Y => l[y.length - 1]?) h
    rw [desiredTraceNat_getElem?_take w A0 blank u _ _ hi,
        desiredTraceNat_getElem?_take w A0 blank v _ _ hi,
        Nat.sub_add_cancel hypos, List.take_left] at he
    exact hne (Option.some.inj he)

section
variable {w : Word} {A0 : ℕ → Y} {blank : Y}

private theorem silent_output
    (hblank : ∀ n, w.length ≤ n → A0 n = blank) (u : Word) :
    desiredNat w A0 blank u = blank := by
  classical
  unfold desiredNat
  split
  · next h => exact hblank _ h.length_le
  · rfl

private theorem silent_traces
    (hblank : ∀ n, w.length ≤ n → A0 n = blank) (u v x : Word) :
    desiredTraceNat w A0 blank u x =
      desiredTraceNat w A0 blank v x := by
  induction x generalizing u v with
  | nil =>
      rfl
  | cons b x ih =>
      simp only [desiredTraceNat, silent_output hblank]
      exact congrArg (List.cons blank) (ih (u ++ [b]) (v ++ [b]))

end

/-- For arbitrary schedules, a nonempty suffix of the tail forces a test
prefix exactly when a nonblank output is possible after the pattern fits. -/
theorem forced_iff_active {Y : Type} (w : Word) (A0 : ℕ → Y)
    (blank : Y) (y : Word) (hs : y <:+ w.tail) (hy : y ≠ []) :
    Forces w A0 blank y ↔ ∃ n, w.length ≤ n ∧ A0 n ≠ blank := by
  constructor
  · rintro ⟨u, v, huv⟩
    by_contra h
    have hsilent : ∀ n, w.length ≤ n → A0 n = blank := by
      intro n hn
      by_contra hne
      exact h ⟨n, hn, hne⟩
    exact ((huv y).mpr ⟨[], by simp⟩) (silent_traces hsilent u v y)
  · rintro ⟨n, hn, ha⟩
    cases w with
    | nil =>
        have hlen := hs.length_le
        simp at hlen
        exact (hy hlen).elim
    | cons a t =>
        obtain ⟨p, he⟩ := hs
        change p ++ y = t at he
        subst t
        apply forces_of_active a p y A0 blank hy
          (n - (a :: (p ++ y)).length)
        rw [Nat.sub_add_cancel hn]
        exact ha

private theorem all_forced (q : ℕ) (hq : 0 < q) (w : Word) (A0 : ℕ → Y)
    (blank : Y) (hp : ∀ n, A0 (n + q) = A0 n)
    (ha : ∃ n, A0 n ≠ blank) :
    ∀ y : Word, y <:+ w.tail → y ≠ [] → Forces w A0 blank y := by
  obtain ⟨m, hm⟩ := ha
  have hper : ∀ k : ℕ, A0 (m + k * q) = A0 m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
  intro y hs hy
  apply (forced_iff_active w A0 blank y hs hy).mpr
  have hd : w.length ≤ w.length * q := by
    simpa using Nat.mul_le_mul_left w.length hq
  refine ⟨m + w.length * q, by omega, ?_⟩
  rw [hper]
  exact hm

private theorem periodic_shift_mod (q : ℕ) (A0 : ℕ → Y)
    (hp : ∀ n, A0 (n + q) = A0 n) (a n : ℕ) :
    A0 (a + n % q) = A0 (a + n) := by
  have hm : ∀ m : ℕ, A0 (a + n % q + q * m) = A0 (a + n % q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]
  have he := hm (n / q)
  rw [Nat.add_assoc, Nat.mod_add_div] at he
  exact he.symm

private theorem phase_of_block (q : ℕ) (hq : 0 < q) (A0 : ℕ → Y)
    (hp : ∀ n, A0 (n + q) = A0 n)
    (u v l : ℕ)
    (h : ∀ i < q, A0 (u + l + (i + 1)) = A0 (v + l + (i + 1))) :
    ∀ k, A0 (u + k) = A0 (v + k) := by
  intro k
  let r := (l + 1) % q
  let t := k + q - r
  have hr : r < q := Nat.mod_lt _ hq
  have he (a : ℕ) : A0 (a + l + (t % q + 1)) = A0 (a + k) := by
    calc
      _ = A0 (a + l + 1 + t % q) := by congr 1; omega
      _ = A0 (a + l + 1 + t) := periodic_shift_mod q A0 hp _ t
      _ = A0 (a + t + (l + 1)) := by congr 1; omega
      _ = A0 (a + t + r) := (periodic_shift_mod q A0 hp _ (l + 1)).symm
      _ = A0 (a + k + q) := by
        congr 1
        dsimp [t]
        omega
      _ = A0 (a + k) := hp _
  exact (he u).symm.trans ((h (t % q) (Nat.mod_lt _ hq)).trans (he v))

private def block (q : ℕ) (w : Word) : Word :=
  List.replicate (q * w.length + 1 - w.length) false ++ w

private def train (q : ℕ) (w : Word) : ℕ → Word
  | 0 => []
  | i + 1 => train q w i ++ block q w

private theorem block_length (q : ℕ) (hq : 0 < q) (w : Word) :
    (block q w).length = q * w.length + 1 := by
  have h : w.length ≤ q * w.length := by
    simpa only [Nat.one_mul] using
      Nat.mul_le_mul_right w.length (show 1 ≤ q from hq)
  simp only [block, List.length_append, List.length_replicate]
  exact Nat.sub_add_cancel (by omega)

private theorem train_length (q : ℕ) (hq : 0 < q) (w : Word) (n : ℕ) :
    (train q w n).length = n * (q * w.length + 1) := by
  induction n with
  | zero => simp [train]
  | succ n ih =>
      rw [train, List.length_append, ih, block_length q hq,
        Nat.succ_mul]

private theorem train_add (q : ℕ) (w : Word) (m n : ℕ) :
    train q w (m + n) = train q w m ++ train q w n := by
  induction n with
  | zero => simp [train]
  | succ n ih =>
      change train q w (m + n) ++ block q w =
        train q w m ++ (train q w n ++ block q w)
      rw [ih, List.append_assoc]

private theorem periodic_add_mul (q : ℕ) (A0 : ℕ → Y)
    (hp : ∀ n, A0 (n + q) = A0 n) (n m : ℕ) :
    A0 (n + m * q) = A0 n := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]

private theorem train_observation (q : ℕ) (hq : 0 < q) (w : Word)
    (A0 : ℕ → Y) (blank : Y)
    (hp : ∀ n, A0 (n + q) = A0 n) (z u : Word) (i : ℕ) (hi : i < q) :
    (desiredTraceNat w A0 blank u (z ++ train q w q))[
      z.length + (i + 1) * (q * w.length + 1) - 1]? =
      some (A0 (u.length + z.length + (i + 1))) := by
  let k := z.length + (i + 1) * (q * w.length + 1)
  let P := z ++ train q w (i + 1)
  let R := train q w (q - (i + 1))
  have hsplit : z ++ train q w q = P ++ R := by
    dsimp only [P, R]
    rw [List.append_assoc, ← train_add,
      Nat.add_sub_of_le (show i + 1 ≤ q from hi)]
  have hlen : P.length = k := by
    dsimp only [P, k]
    rw [List.length_append, train_length q hq]
  have hsuffix : w <:+ P := by
    refine ⟨(z ++ train q w i) ++
      List.replicate (q * w.length + 1 - w.length) false, ?_⟩
    simp only [P, train, block, List.append_assoc]
  have hk : 1 ≤ k := by
    have hpos : 0 < (i + 1) * (q * w.length + 1) :=
      Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    dsimp only [k]
    omega
  have hx : k ≤ (z ++ train q w q).length := by
    rw [hsplit, List.length_append, hlen]
    omega
  have hd : w.length ≤ k := by
    rw [← hlen]
    exact hsuffix.length_le
  have ht : (z ++ train q w q).take k = P := by
    rw [hsplit, ← hlen, List.take_left]
  have hclock :
      u.length + k =
        (u.length + z.length + (i + 1)) + ((i + 1) * w.length) * q := by
    dsimp only [k]
    ring
  change (desiredTraceNat w A0 blank u (z ++ train q w q))[k - 1]? = _
  rw [desiredTraceNat_getElem?_suffix_time w A0 blank u _ k hk hx hd,
    ht, ite_eq_left hsuffix, hclock, periodic_add_mul q A0 hp]

private theorem train_test_suite (q : ℕ) (hq : 0 < q) (w : Word) (A0 : ℕ → Y) (blank : Y)
    (hp : ∀ n, A0 (n + q) = A0 n) (s : Finset Word) (hn : s.Nonempty)
    (hc : ∀ y : Word, y ≠ [] → y <:+ w.tail → ∃ z ∈ s, y <+: z) :
    TestSuite w A0 blank (s.image (fun z => z ++ train q w q)) := by
  classical
  intro u v h
  have he (z : Word) (hz : z ∈ s) :
      desiredTraceNat w A0 blank u (z ++ train q w q) =
      desiredTraceNat w A0 blank v (z ++ train q w q) :=
    h _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  have hphase : ∀ k, A0 (u.length + k) = A0 (v.length + k) := by
    obtain ⟨z, hz⟩ := hn
    apply phase_of_block q hq A0 hp u.length v.length z.length
    intro i hi
    have hi' := congrArg
      (fun l : List Y => l[z.length + (i + 1) * (q * w.length + 1) - 1]?)
      (he z hz)
    rw [train_observation q hq w A0 blank hp z u i hi,
        train_observation q hq w A0 blank hp z v i hi] at hi'
    exact Option.some.inj hi'
  apply desiredTraceNat_eq_of_same_phase_of_suffix_cover
    w A0 blank s u v hphase hc
  have htake (a z r : Word) :
      (desiredTraceNat w A0 blank a (z ++ r)).take z.length =
        desiredTraceNat w A0 blank a z := by
    induction z generalizing a with
    | nil => simp [desiredTraceNat]
    | cons b z ih =>
        simp [desiredTraceNat, ih]
  intro z hz
  have ht := congrArg (List.take z.length) (he z hz)
  rw [htake, htake] at ht
  exact ht

private theorem testSuite_nonempty_of_period_gt_one
    (q : ℕ) (hq : 1 < q) (w : Word) (A0 : ℕ → Y) (blank : Y)
    (hp : ∀ n, A0 (n + q) = A0 n)
    (hl : ∀ k, 0 < k → (∀ n, A0 (n + k) = A0 n) → q ≤ k)
    (S : Finset Word)
    (hS : TestSuite w A0 blank S) :
    S.Nonempty := by
  classical
  by_contra hSempty
  have heq :
      desiredTraceNat w A0 blank [] (train q w q) =
        desiredTraceNat w A0 blank [false] (train q w q) :=
    congrFun (hS [] [false] (by
      intro x hx
      exact (hSempty ⟨x, hx⟩).elim)) (train q w q)
  have hphase : ∀ i < q,
      A0 (0 + 0 + (i + 1)) = A0 (1 + 0 + (i + 1)) := by
    intro i hi
    have heq' := congrArg
      (fun t : List Y =>
        t[(i + 1) * (q * w.length + 1) - 1]?) heq
    have h0 :
        (desiredTraceNat w A0 blank [] (train q w q))[
            (i + 1) * (q * w.length + 1) - 1]? =
          some (A0 (0 + 0 + (i + 1))) := by
      simpa using
        train_observation q (by omega) w A0 blank hp [] [] i hi
    have h1 :
        (desiredTraceNat w A0 blank [false] (train q w q))[
            (i + 1) * (q * w.length + 1) - 1]? =
          some (A0 (1 + 0 + (i + 1))) := by
      simpa using
        train_observation q (by omega) w A0 blank hp [] [false] i hi
    rw [h0, h1] at heq'
    exact Option.some.inj heq'
  have hshift : ∀ n, A0 (n + 1) = A0 n := by
    intro n
    have hn := (phase_of_block q (by omega) A0 hp 0 1 0 hphase n).symm
    simpa only [Nat.zero_add, Nat.add_comm 1 n] using hn
  have := hl 1 (by omega) hshift
  omega

private theorem exists_testSuite_card_le
    (q : ℕ) (hq : 0 < q) (w : Word) (A0 : ℕ → Y) (blank : Y)
    (hp : ∀ n, A0 (n + q) = A0 n) :
    ∃ s : Finset Word,
      TestSuite w A0 blank s ∧
        s.card ≤ max (if 1 < q then 1 else 0)
          (w.tail.length - SuffixCount.L w.tail) := by
  classical
  obtain ⟨c, hc, hcard, hcover⟩ :=
    SuffixCount.exists_maximalSuffix_cover w.tail
  by_cases hq1 : q = 1
  · have hall : ∀ n, A0 n = A0 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          calc
            A0 (n + 1) = A0 n := by simpa [hq1] using hp n
            _ = A0 0 := ih
    have hphase :
        ∀ u v : Word, ∀ k : ℕ,
          A0 (u.length + k) = A0 (v.length + k) := by
      intro u v k
      exact (hall (u.length + k)).trans (hall (v.length + k)).symm
    refine ⟨c, ?_, ?_⟩
    · intro u v huv
      exact desiredTraceNat_eq_of_same_phase_of_suffix_cover
        w A0 blank c u v (hphase u v) (fun y hy ht => hcover y ht hy) huv
    · simpa [hq1] using
        (show c.card ≤ max 0 (w.tail.length - SuffixCount.L w.tail) by
          rw [hcard]
          exact Nat.le_max_right _ _)
  · have hq' : 1 < q := by omega
    by_cases hne : c.Nonempty
    · let s := c.image (fun z => z ++ train q w q)
      refine ⟨s, ?_, ?_⟩
      · exact train_test_suite q hq w A0 blank hp c hne (fun y hy ht => hcover y ht hy)
      · calc
          s.card ≤ c.card := by
            exact Finset.card_image_le
          _ = w.tail.length - SuffixCount.L w.tail := hcard
          _ ≤ max (if 1 < q then 1 else 0) (w.tail.length - SuffixCount.L w.tail) :=
            le_max_right _ _
    · have hcempty : c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      let s := ({[]} : Finset Word).image (fun z => z ++ train q w q)
      have hcover' :
          ∀ y : Word, y ≠ [] → y <:+ w.tail →
            ∃ z ∈ ({[]} : Finset Word), y <+: z := by
        intro y hy hyt
        obtain ⟨z, hz, hzy⟩ := hcover y hyt hy
        simp [hcempty] at hz
      refine ⟨s, ?_, ?_⟩
      · exact train_test_suite q hq w A0 blank hp
          ({[]} : Finset Word) (by simp) hcover'
      · simp [s, hq']

private theorem isLeast_testSuite_card
    (q : ℕ) (hq : 0 < q) (w : Word) (A0 : ℕ → Y)
    (blank : Y) (hp : ∀ n, A0 (n + q) = A0 n)
    (ha : ∃ n, A0 n ≠ blank)
    (hl : ∀ k, 0 < k → (∀ n, A0 (n + k) = A0 n) → q ≤ k) :
    IsLeast
      {n : ℕ | ∃ S : Finset Word,
        TestSuite w A0 blank S ∧ S.card = n}
      (max (if 1 < q then 1 else 0)
        (w.tail.length - SuffixCount.L w.tail)) := by
  classical
  have lower (S : Finset Word) (hS : TestSuite w A0 blank S) :
      max (if 1 < q then 1 else 0)
        (w.tail.length - SuffixCount.L w.tail) ≤ S.card := by
    apply max_le
    · split
      · next h =>
          exact Finset.card_pos.mpr
            (testSuite_nonempty_of_period_gt_one
              q h w A0 blank hp hl S hS)
      · exact Nat.zero_le _
    · rw [← SuffixCount.card_maximalLengths w.tail]
      exact card_maximalLengths_le_of_forces w A0 blank S
        (all_forced q hq w A0 blank hp ha) hS
  constructor
  · obtain ⟨S, hS, hcard⟩ :=
      exists_testSuite_card_le q hq w A0 blank hp
    exact ⟨S, hS, le_antisymm hcard (lower S hS)⟩
  · rintro n ⟨S, hS, rfl⟩
    exact lower S hS

section
variable {w : Word} {A0 : ℕ → Y} {blank : Y}

private theorem all_blank_empty_testSuite
    (hblank : ∀ n, A0 n = blank) :
    TestSuite w A0 blank ∅ := by
  intro u v _
  funext x
  exact silent_traces (fun n _ => hblank n) u v x

end

open Classical in
/-- The minimum is attained. A silent table has a single residual, certified
by the empty suite. Otherwise each maximal nonempty suffix needs a test,
and a nonconstant clock always needs at least one. -/
theorem minimum_tests {Y : Type}
    (q : ℕ) (hq : 0 < q) (w : Word) (A0 : ℕ → Y)
    (blank : Y) (hp : ∀ n, A0 (n + q) = A0 n)
    (hl : ∀ k, 0 < k → (∀ n, A0 (n + k) = A0 n) → q ≤ k) :
    IsLeast {n : ℕ | ∃ S : Finset Word, TestSuite w A0 blank S ∧ S.card = n}
      (if ∀ n, A0 n = blank then 0 else
        max (if 1 < q then 1 else 0) (w.tail.length - SuffixCount.L w.tail)) := by
  by_cases hblank : ∀ n, A0 n = blank
  · rw [ite_eq_left hblank]
    refine ⟨⟨∅, all_blank_empty_testSuite (w := w) hblank, by simp⟩, ?_⟩
    intro n _
    exact Nat.zero_le n
  · rw [ite_eq_right hblank]
    exact isLeast_testSuite_card q hq w A0 blank hp
      (Classical.not_forall.mp hblank) hl

end D5.S0.Automata.ReporterTestSuite
