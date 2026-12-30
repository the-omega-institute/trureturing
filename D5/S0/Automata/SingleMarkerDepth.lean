/- GID: D5/S0/Automata/SingleMarkerDepth
   generality: G
   mirror-B: D5/B/S0/Automata/SingleMarkerDepth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With one marked phase, feedback and preset inputs have equal optimal costs for constant and needle patterns. -/

import Batteries.Tactic.OpenPrivate
import D5.S0.Automata.ReporterIdentification
import D5.S0.Automata.ReporterHitSchedule

/-! Optimal fixed and adaptive experiment lengths for single-marker reporters. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Automata.SingleMarkerDepth

open D5.S0.Automata.ReporterTestSuite
open D5.S0.Automata.PeriodicReport hiding run
open D5.S0.Automata.ReporterIdentification
open D5.S0.Automata.ReporterIdentification.AdaptiveTest

open D5.S0.Automata.ReporterHitSchedule

open private desiredTraceNat_getElem?_take desiredTraceNat_getElem?_suffix_time
  word_suffix_append_iff_of_length_le
  desiredTraceNat_eq_of_same_phase_of_suffix_cover
  periodic_shift_mod from
  D5.S0.Automata.ReporterTestSuite

open private covers_of_distinct_hits covers_sorted_hits from
  D5.S0.Automata.ReporterHitSchedule

variable {Y : Type}

/-- A periodic clock with a visible reading precisely at the chosen residue. -/
def Single (q p : ℕ) (A : ℕ → Y) (blank : Y) : Prop :=
  (∀ i, A (i + q) = A i) ∧ ∀ i, A i ≠ blank ↔ i % q = p % q

/-- The budget bounds the run on each realizable history. -/
def AdaptiveCost (w : Word) (A : ℕ → Y) (blank : Y) (n : ℕ) : Prop :=
  ∃ T : Tree Y, Identifies w A blank T ∧
    ∀ u : Word, (run w A blank T u).length ≤ n

/-- One fixed word of length at most n identifies every history up to trace equivalence. -/
def FixedCost (w : Word) (A : ℕ → Y) (blank : Y) (n : ℕ) : Prop :=
  ∃ x : Word, x.length ≤ n ∧ ∀ u v : Word,
    desiredTraceNat w A blank u x = desiredTraceNat w A blank v x →
    desiredTraceNat w A blank u = desiredTraceNat w A blank v

/-- Input bits along the branch on which every answer is y. -/
def wordAlong (y : Y) : Tree Y → Word
  | .stop => []
  | .query b next => b :: wordAlong y (next y)

private lemma single_marker_depth
    {Y : Type} {q p : ℕ} {A : ℕ → Y} {blank : Y}
    (hsingle : Single q p A blank) (hq : 2 ≤ q) :
    (∀ a : ℕ, a < q →
      ∃ m : ℕ, ∀ j : ℕ,
        A (m + j) ≠ blank ↔ j % q = a) ∧
    (∀ u v j : ℕ,
      A (u + j) ≠ blank →
      A (v + j) ≠ blank →
      ∀ i : ℕ, A (u + i) = A (v + i)) := by
  have hqpos : 0 < q := by omega
  have hpr : p % q < q := Nat.mod_lt p hqpos
  constructor
  · intro a ha
    let m : ℕ := p % q + q - a
    have hma : m + a = p % q + q := by
      dsimp [m]
      omega
    have hmp : Nat.ModEq q (m + a) p := by
      change (m + a) % q = p % q
      rw [hma]
      simp [Nat.mod_eq_of_lt hpr]
    have hcancel :
        ∀ j : ℕ, Nat.ModEq q (m + j) p ↔ Nat.ModEq q j a := by
      intro j
      constructor
      · intro h
        exact Nat.ModEq.add_left_cancel' m (h.trans hmp.symm)
      · intro h
        exact (h.add_left m).trans hmp
    refine ⟨m, ?_⟩
    intro j
    have hc : (m + j) % q = p % q ↔ j % q = a % q := hcancel j
    rw [Nat.mod_eq_of_lt ha] at hc
    exact (hsingle.2 (m + j)).trans hc
  · intro u v j hu hv i
    have huv : Nat.ModEq q (u + j) (v + j) := by
      change (u + j) % q = (v + j) % q
      exact (hsingle.2 (u + j)).mp hu |>.trans ((hsingle.2 (v + j)).mp hv).symm
    have huv' : Nat.ModEq q u v :=
      Nat.ModEq.add_right_cancel' j huv
    have hh : u % q = v % q := huv'
    rw [Nat.add_comm u i, Nat.add_comm v i,
        ← periodic_shift_mod q A hsingle.1 i u,
        ← periodic_shift_mod q A hsingle.1 i v, hh]

private lemma blank_path_agree {w : Word} {A : ℕ → Y} {blank : Y}
    (T : Tree Y) (N : ℕ) (u : Word)
    (h : (run w A blank T u).length ≤ N)
    (hz : desiredTraceNat w A blank u ((wordAlong blank T).take N) =
      List.replicate ((wordAlong blank T).take N).length blank) :
    run w A blank T u =
      List.replicate ((wordAlong blank T).take N).length blank := by
  induction T generalizing N u with
  | stop =>
      simp [run, wordAlong]
  | query b next ih =>
      cases N with
      | zero =>
          simp [run] at h
      | succ N =>
          simp only [wordAlong, List.take_succ_cons, desiredTraceNat,
            List.length_cons, List.replicate_succ, List.cons.injEq] at hz
          obtain ⟨hy, htail⟩ := hz
          simp only [run, hy, List.length_cons] at h
          simp only [run, hy, wordAlong, List.take_succ_cons,
            List.length_cons, List.replicate_succ]
          exact congrArg (List.cons blank)
            (ih blank N (u ++ [b]) (Nat.le_of_succ_le_succ h) htail)

private theorem suffix_replicate_not_head
    (a : Bool) (v x : Word) (m : ℕ)
    (h : (a :: v) <:+ (List.replicate m (!a) ++ x)) :
    (a :: v) <:+ x := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
      rw [List.replicate_succ, List.cons_append] at h
      obtain ⟨s, hs⟩ := h
      cases s with
      | nil =>
          change a :: v = (!a) :: (List.replicate m (!a) ++ x) at hs
          have he : a = !a := (List.cons.inj hs).1
          cases a <;> simp at he
      | cons b s =>
          change b :: (s ++ (a :: v)) =
            (!a) :: (List.replicate m (!a) ++ x) at hs
          exact ih ⟨s, (List.cons.inj hs).2⟩

private theorem desiredTraceNat_replicate_blank
    (a : Bool) (v : Word) (A : ℕ → Y) (blank : Y)
    (m : ℕ) (x : Word)
    (h : ∀ j : ℕ, Hit (a :: v) x j → A (m + j) = blank) :
    desiredTraceNat (a :: v) A blank (List.replicate m (!a)) x =
      List.replicate x.length blank := by
  classical
  have hlen : ∀ u z : Word,
      (desiredTraceNat (a :: v) A blank u z).length = z.length := by
    intro u z
    induction z generalizing u with
    | nil => simp [desiredTraceNat]
    | cons b z ih => simp [desiredTraceNat, ih]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < x.length
  · rw [desiredTraceNat_getElem?_take (a :: v) A blank
      (List.replicate m (!a)) x i hi]
    have ht : (x.take (i + 1)).length = i + 1 := by
      rw [List.length_take, Nat.min_eq_left hi]
    have hout : desiredNat (a :: v) A blank
        (List.replicate m (!a) ++ x.take (i + 1)) = blank := by
      unfold desiredNat
      split
      · rename_i hs
        have hit : Hit (a :: v) x (i + 1) :=
          ⟨Nat.succ_pos i, hi,
            suffix_replicate_not_head a v (x.take (i + 1)) m hs⟩
        rw [List.length_append, List.length_replicate, ht]
        exact h (i + 1) hit
      · rfl
    rw [hout]
    simp [hi]
  · have hleft :
        (desiredTraceNat (a :: v) A blank
          (List.replicate m (!a)) x).length ≤ i := by
      rw [hlen]
      omega
    have hright :
        (List.replicate x.length blank).length ≤ i := by
      rw [List.length_replicate]
      omega
    rw [List.getElem?_eq_none hleft,
        List.getElem?_eq_none hright]

open Classical in
private theorem padded_distinct {w : Word} {q m l a b : ℕ}
    {A : ℕ → Y} {blank : Y}
    (hq : 2 ≤ q) (ha : a < q) (hb : b < q) (hab : a ≠ b)
    (hm : ∀ j, A (m + j) ≠ blank ↔ j % q = a)
    (hl : ∀ j, A (l + j) ≠ blank ↔ j % q = b) :
    desiredTraceNat w A blank (List.replicate m (!(w.headD false))) ≠
      desiredTraceNat w A blank (List.replicate l (!(w.headD false))) := by
  let j : ℕ := a + (w.length + 1) * q
  have hmul : w.length + 1 ≤ (w.length + 1) * q := by
    simpa using Nat.mul_le_mul_left (w.length + 1)
      (show 1 ≤ q by omega)
  have hj : 1 ≤ j := by unfold j; omega
  have hd : w.length ≤ j := by unfold j; omega
  have hmod : j % q = a := by
    unfold j
    rw [Nat.add_mod]
    simp [Nat.mod_eq_of_lt ha]
  let x : Word := List.replicate (j - w.length) false ++ w
  have hx : x.length = j := by
    simp only [x, List.length_append, List.length_replicate]
    omega
  have ht : x.take j = x := by
    rw [← hx, List.take_length]
  have hs : w <:+ x.take j := by
    rw [ht]
    exact ⟨List.replicate (j - w.length) false, rfl⟩
  intro heq
  let u : Word := List.replicate m (!(w.headD false))
  let v : Word := List.replicate l (!(w.headD false))
  have he :
      (desiredTraceNat w A blank u x)[j - 1]? =
      (desiredTraceNat w A blank v x)[j - 1]? :=
    congrArg (fun ys : List Y => ys[j - 1]?) (congrFun heq x)
  rw [desiredTraceNat_getElem?_suffix_time w A blank u x j hj hx.ge hd,
      desiredTraceNat_getElem?_suffix_time w A blank v x j hj hx.ge hd] at he
  simp only [ite_eq_left hs, u, v, List.length_replicate] at he
  have hval : A (m + j) = A (l + j) := Option.some.inj he
  have hactive : A (l + j) ≠ blank := by
    rw [← hval]
    exact (hm j).mpr hmod
  exact hab (hmod.symm.trans ((hl j).mp hactive))

private lemma desiredTraceNat_padded_blank
    (w : Word) (A : ℕ → Y) (blank : Y) (m : ℕ) (x : Word)
    (h : ∀ j : ℕ, Hit w x j → A (m + j) = blank) :
    desiredTraceNat w A blank (List.replicate m (!(w.headD false))) x =
      List.replicate x.length blank := by
  classical
  cases w with
  | cons a v =>
      exact desiredTraceNat_replicate_blank a v A blank m x h
  | nil =>
      have aux : ∀ u z : Word,
          (∀ j : ℕ, 0 < j → j ≤ z.length →
            A (u.length + j) = blank) →
          desiredTraceNat [] A blank u z =
            List.replicate z.length blank := by
        intro u z
        induction z generalizing u with
        | nil =>
            intro _
            simp [desiredTraceNat]
        | cons b z ih =>
            intro hz
            have hy : desiredNat [] A blank (u ++ [b]) = blank := by
              unfold desiredNat
              split
              · rw [List.length_append, List.length_singleton]
                exact hz 1 (by omega) (by simp)
              · rfl
            have ht : desiredTraceNat [] A blank (u ++ [b]) z =
                List.replicate z.length blank := by
              apply ih
              intro j hj hjz
              rw [List.length_append, List.length_singleton,
                Nat.add_assoc, Nat.add_comm 1 j]
              exact hz (j + 1) (by omega) (Nat.succ_le_succ hjz)
            simp only [desiredTraceNat, hy, ht, List.length_cons,
              List.replicate_succ]
      apply aux
      intro j hj hjx
      rw [List.length_replicate]
      exact h j ⟨hj, hjx, ⟨x.take j, List.append_nil _⟩⟩

private lemma blank_covers
    {w : Word} {q p N : ℕ} {A : ℕ → Y} {blank : Y}
    (hsingle : Single q p A blank) (hq : 2 ≤ q)
    (T : Tree Y) (hid : Identifies w A blank T)
    (hlen : ∀ u : Word, (run w A blank T u).length ≤ N) :
    Covers q w ((wordAlong blank T).take N) := by
  classical
  intro a b ha hb hab
  by_contra hn
  obtain ⟨hphase, _⟩ := single_marker_depth hsingle hq
  obtain ⟨m, hm⟩ := hphase a ha
  obtain ⟨l, hl⟩ := hphase b hb
  let x : Word := (wordAlong blank T).take N
  have hm0 : ∀ j : ℕ, Hit w x j → A (m + j) = blank := by
    intro j hj
    by_contra hne
    exact hn ⟨j, hj, Or.inl ((hm j).mp hne)⟩
  have hl0 : ∀ j : ℕ, Hit w x j → A (l + j) = blank := by
    intro j hj
    by_contra hne
    exact hn ⟨j, hj, Or.inr ((hl j).mp hne)⟩
  let u : Word := List.replicate m (!(w.headD false))
  let v : Word := List.replicate l (!(w.headD false))
  have hu : run w A blank T u = List.replicate x.length blank :=
    blank_path_agree T N u (hlen u)
      (desiredTraceNat_padded_blank w A blank m x hm0)
  have hv : run w A blank T v = List.replicate x.length blank :=
    blank_path_agree T N v (hlen v)
      (desiredTraceNat_padded_blank w A blank l x hl0)
  exact padded_distinct (w := w) hq ha hb hab hm hl
    (hid u v (hu.trans hv.symm))

private theorem fixedCost_of_covers_of_suffix_cover
    {q p : ℕ} {A : ℕ → Y} {blank : Y}
    (hsingle : Single q p A blank) (hq : 2 ≤ q)
    (w x : Word) (hcovers : Covers q w x)
    (hsuffix : ∀ y : Word, y ≠ [] → y <:+ w.tail → y <+: x) :
    FixedCost w A blank x.length := by
  classical
  refine ⟨x, le_rfl, ?_⟩
  intro u v heq
  have hpos : 0 < q := by omega
  let phase (n : ℕ) : ℕ := (p + q - n % q) % q
  have hlt (n : ℕ) : phase n < q :=
    Nat.mod_lt _ hpos
  have hmarked (n j : ℕ) (hj : j % q = phase n) :
      A (n + j) ≠ blank := by
    apply (hsingle.2 (n + j)).mpr
    have hn : n % q < q := Nat.mod_lt _ hpos
    have hadd : n % q + (p + q - n % q) = p + q := by omega
    calc
      (n + j) % q = (n % q + j % q) % q := Nat.add_mod _ _ _
      _ = (n % q + (p + q - n % q) % q) % q := by
        exact congrArg (fun z => (n % q + z) % q) hj
      _ = (n % q + (p + q - n % q)) % q := by
        simpa only [Nat.mod_mod] using
          (Nat.add_mod (n % q) (p + q - n % q) q).symm
      _ = p % q := by rw [hadd, Nat.add_mod_right]

  have hhit (j : ℕ) (hj : Hit w x j) :
      A (u.length + j) = A (v.length + j) := by
    obtain ⟨hjpos, hjle, hw⟩ := hj
    have hd : w.length ≤ j := by
      obtain ⟨s, hs⟩ := hw
      have hl := congrArg List.length hs
      rw [List.length_append, List.length_take,
        Nat.min_eq_left hjle] at hl
      omega
    have he :
        (desiredTraceNat w A blank u x)[j - 1]? =
        (desiredTraceNat w A blank v x)[j - 1]? :=
      congrArg (fun ys : List Y => ys[j - 1]?) heq
    rw [desiredTraceNat_getElem?_suffix_time w A blank u x j hjpos hjle hd,
        desiredTraceNat_getElem?_suffix_time w A blank v x j hjpos hjle hd] at he
    simp only [ite_eq_left hw] at he
    exact Option.some.inj he

  have hphase : ∀ k : ℕ, A (u.length + k) = A (v.length + k) := by
    have hsame := (single_marker_depth hsingle hq).2
    by_cases hab : phase u.length = phase v.length
    · have hu : phase u.length % q = phase u.length :=
        Nat.mod_eq_of_lt (hlt u.length)
      exact hsame u.length v.length (phase u.length)
        (hmarked u.length _ hu)
        (hmarked v.length _ (hu.trans hab))
    · obtain ⟨j, hj, hor⟩ :=
        hcovers (phase u.length) (phase v.length)
          (hlt u.length) (hlt v.length) hab
      rcases hor with ha | hb
      · have hu := hmarked u.length j ha
        have hv : A (v.length + j) ≠ blank := by
          rw [← hhit j hj]
          exact hu
        exact hsame u.length v.length j hu hv
      · have hv := hmarked v.length j hb
        have hu : A (u.length + j) ≠ blank := by
          rw [hhit j hj]
          exact hv
        exact hsame u.length v.length j hu hv

  apply desiredTraceNat_eq_of_same_phase_of_suffix_cover
    w A blank {x} u v hphase
  · intro y hy hs
    exact ⟨x, Finset.mem_singleton_self x, hsuffix y hy hs⟩
  · intro z hz
    have hz' : z = x := Finset.mem_singleton.mp hz
    subst z
    exact heq

private theorem fixedCost_adaptiveCost {w : Word} {A : ℕ → Y}
    {blank : Y} {n : ℕ} (h : FixedCost w A blank n) :
    AdaptiveCost w A blank n := by
  obtain ⟨x, hx, hid⟩ := h
  have hrun : ∀ u : Word, run w A blank (ofWord x) u =
      desiredTraceNat w A blank u x := by
    intro u
    clear hx hid
    induction x generalizing u with
    | nil => rfl
    | cons b x ih =>
        simp only [ofWord, run, desiredTraceNat, ih]
  have hlen : ∀ u : Word, (desiredTraceNat w A blank u x).length =
      x.length := by
    intro u
    clear hx hid hrun
    induction x generalizing u with
    | nil => rfl
    | cons b x ih =>
        simp only [desiredTraceNat, List.length_cons, ih]
  refine ⟨ofWord x, ?_, ?_⟩
  · intro u v huv
    apply hid u v
    simpa only [hrun] using huv
  · intro u
    rw [hrun, hlen]
    exact hx

private theorem sharp_cost_iff {w : Word} {A : ℕ → Y}
    {blank : Y} {L : ℕ}
    (lower : ∀ n : ℕ, AdaptiveCost w A blank n → L ≤ n)
    (upper : FixedCost w A blank L) (n : ℕ) :
    (AdaptiveCost w A blank n ↔ L ≤ n) ∧
    (FixedCost w A blank n ↔ L ≤ n) := by
  have hfixed : L ≤ n → FixedCost w A blank n := by
    intro h
    obtain ⟨x, hx, hid⟩ := upper
    exact ⟨x, Nat.le_trans hx h, hid⟩
  exact ⟨⟨lower n, fun h => fixedCost_adaptiveCost (hfixed h)⟩,
    ⟨fun h => lower n (fixedCost_adaptiveCost h), hfixed⟩⟩

private lemma unary_suffix_cover {w x : Word} {d : ℕ} {b : Bool}
    (hw : w.tail = List.replicate d b) (hx : w.tail <+: x) :
    ∀ y : Word, y ≠ [] → y <:+ w.tail → y <+: x := by
  intro y _ hy
  refine List.IsPrefix.trans ?_ hx
  obtain ⟨t, ht⟩ := hy
  have hle : t.length ≤ d := by
    have h := congrArg List.length (ht.trans hw)
    simp only [List.length_append, List.length_replicate] at h
    omega
  have he : y = List.replicate (d - t.length) b := by
    have h := congrArg (List.drop t.length) (ht.trans hw)
    simpa only [List.drop_left, List.drop_replicate] using h
  exact ⟨List.replicate t.length b, by
    rw [he, ← List.replicate_add, Nat.sub_add_cancel hle, hw]⟩

private theorem run_eq_of_prefix_agreement
    (w : Word) (A : ℕ → Y) (blank : Y)
    (T : Tree Y) (u v : Word) (n N : ℕ)
    (hcost : (run w A blank T u).length ≤ N)
    (hprefix : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      j ≤ ((wordAlong blank T).take N).length →
      desiredNat w A blank (u ++ ((wordAlong blank T).take N).take j) = blank ∧
      desiredNat w A blank (v ++ ((wordAlong blank T).take N).take j) = blank)
    (hlate : ∀ z : Word, n + 1 ≤ z.length →
      desiredNat w A blank (u ++ z) = desiredNat w A blank (v ++ z)) :
    run w A blank T u = run w A blank T v := by
  induction N generalizing T u v n with
  | zero =>
      cases T with
      | stop => rfl
      | query b next => simp [run] at hcost
  | succ N ih =>
      cases T with
      | stop => rfl
      | query b next =>
          cases n with
          | zero =>
              have hy :
                  desiredNat w A blank (u ++ [b]) =
                    desiredNat w A blank (v ++ [b]) :=
                hlate [b] (by simp)
              let y : Y := desiredNat w A blank (u ++ [b])
              have hc :
                  (run w A blank (next y) (u ++ [b])).length ≤ N := by
                simpa [run, y] using hcost
              have ht :
                  run w A blank (next y) (u ++ [b]) =
                    run w A blank (next y) (v ++ [b]) := by
                apply ih (next y) (u ++ [b]) (v ++ [b]) 0 hc
                · intro j hj hjn _
                  omega
                · intro z _
                  simpa [List.append_assoc] using
                    hlate (b :: z) (by simp)
              simp only [run, ← hy]
              exact congrArg (List.cons y) ht
          | succ n =>
              have hfirst :
                  desiredNat w A blank (u ++ [b]) = blank ∧
                  desiredNat w A blank (v ++ [b]) = blank := by
                simpa [wordAlong] using
                  hprefix 1 (by omega) (by omega) (by simp [wordAlong])
              have hc :
                  (run w A blank (next blank) (u ++ [b])).length ≤ N := by
                simpa [run, hfirst.1] using hcost
              have ht :
                  run w A blank (next blank) (u ++ [b]) =
                    run w A blank (next blank) (v ++ [b]) := by
                apply ih (next blank) (u ++ [b]) (v ++ [b]) n hc
                · intro j hj hjn hjx
                  have hx :
                      j + 1 ≤
                        ((wordAlong blank (.query b next)).take (N + 1)).length := by
                    simpa [wordAlong] using hjx
                  simpa [wordAlong, List.append_assoc] using
                    hprefix (j + 1) (by omega) (by omega) hx
                · intro z hz
                  have hz' : n + 1 + 1 ≤ (b :: z).length := by
                    simp only [List.length_cons]
                    omega
                  simpa [List.append_assoc] using hlate (b :: z) hz'
              simp only [run, hfirst.1, hfirst.2]
              exact congrArg (List.cons blank) ht

private theorem needle_missing_prefix_contradiction
    (a b : Bool) (n N : ℕ) (A : ℕ → Y) (blank : Y)
    (T : Tree Y) (u v : Word)
    (hid : Identifies (needle a b n) A blank T)
    (hcost : ∀ s : Word, (run (needle a b n) A blank T s).length ≤ N)
    (h : ¬ List.replicate n b <+: (wordAlong blank T).take N)
    (hne : desiredTraceNat (needle a b n) A blank u ≠
      desiredTraceNat (needle a b n) A blank v)
    (hlate : ∀ z : Word, n + 1 ≤ z.length →
      desiredNat (needle a b n) A blank (u ++ z) =
        desiredNat (needle a b n) A blank (v ++ z))
    (hearly : ∀ x : Word, (¬ List.replicate n b <+: x) →
      ∀ j : ℕ, 1 ≤ j → j ≤ n → j ≤ x.length →
        desiredNat (needle a b n) A blank (u ++ x.take j) = blank ∧
        desiredNat (needle a b n) A blank (v ++ x.take j) = blank) :
    False := by
  apply hne
  apply hid u v
  exact run_eq_of_prefix_agreement (needle a b n) A blank T u v n N
    (hcost u) (hearly ((wordAlong blank T).take N) h) hlate

private lemma needle_suffix_short {a b c : Bool} {m n : ℕ} {t : Word}
    (hab : a ≠ b) (ht : t.length ≤ n)
    (hs : needle a b n <:+ (List.replicate m b ++ [c]) ++ t) :
    c = a ∧ t = List.replicate n b := by
  obtain ⟨p, hp⟩ := hs
  rw [List.append_assoc] at hp
  have hlen := congrArg List.length hp
  simp [needle] at hlen
  have hpm : p.length = m := by
    by_contra hne
    have hlt : p.length < (List.replicate m b).length := by
      rw [List.length_replicate]
      omega
    have he :
        (p ++ needle a b n)[p.length]? =
          (List.replicate m b ++ ([c] ++ t))[p.length]? :=
      congrArg (fun l : Word => l[p.length]?) hp
    rw [List.getElem?_append_right (le_refl p.length),
      List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at he
    simp [needle, hab] at he
  have he : needle a b n = [c] ++ t :=
    by
      have hd := congrArg (List.drop p.length) hp
      have hl : p.length = (List.replicate m b).length := by
        simpa only [List.length_replicate] using hpm
      rw [List.drop_left, hl, List.drop_left] at hd
      exact hd
  simp [needle] at he
  exact ⟨he.1.symm, he.2.symm⟩

private lemma needle_outputs {a b : Bool} {m n : ℕ}
    {A : ℕ → Y} {blank : Y}
    (hab : a ≠ b) (_hn : 0 < n)
    (hA : A (m + n + 1) ≠ blank) :
    let w : Word := needle a b n
    let u : Word := List.replicate m b ++ [a]
    let v : Word := List.replicate (m + 1) b
    (∀ t : Word, t.length < n →
      desiredNat w A blank (u ++ t) = blank ∧
      desiredNat w A blank (v ++ t) = blank) ∧
    desiredNat w A blank (u ++ List.replicate n b) ≠
      desiredNat w A blank (v ++ List.replicate n b) ∧
    (∀ x : Word, ¬ (List.replicate n b <+: x) →
      ∀ j : ℕ, j ≤ n →
        desiredNat w A blank (u ++ x.take j) = blank ∧
        desiredNat w A blank (v ++ x.take j) = blank) := by
  classical
  dsimp only
  have hv : List.replicate (m + 1) b = List.replicate m b ++ [b] := by
    rw [List.replicate_add]
    simp
  rw [hv]
  have hblank (t : Word) (ht : t.length ≤ n)
      (hne : t ≠ List.replicate n b) (c : Bool) :
      desiredNat (needle a b n) A blank
        ((List.replicate m b ++ [c]) ++ t) = blank := by
    unfold desiredNat
    apply ite_eq_right
    intro hs
    exact hne (needle_suffix_short hab ht hs).2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hne : t ≠ List.replicate n b := by
      intro he
      rw [he, List.length_replicate] at ht
      omega
    exact ⟨hblank t ht.le hne a, hblank t ht.le hne b⟩
  · have hu : needle a b n <:+
        (List.replicate m b ++ [a]) ++ List.replicate n b :=
      ⟨List.replicate m b, by simp [needle, List.append_assoc]⟩
    have hv' : ¬ (needle a b n <:+
        (List.replicate m b ++ [b]) ++ List.replicate n b) := by
      intro hs
      have ht : (List.replicate n b).length ≤ n := by simp
      exact hab (needle_suffix_short hab ht hs).1.symm
    unfold desiredNat
    rw [ite_eq_left hu, ite_eq_right hv']
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hA
  · intro x hx j hj
    have ht : (x.take j).length ≤ n := by
      rw [List.length_take]
      omega
    have hne : x.take j ≠ List.replicate n b := by
      intro he
      apply hx
      exact ⟨x.drop j, by rw [← he, List.take_append_drop]⟩
    exact ⟨hblank (x.take j) ht hne a, hblank (x.take j) ht hne b⟩

private lemma forced_needle_prefix
    (q p : ℕ) (A : ℕ → Y) (blank : Y)
    (a b : Bool) (n N : ℕ) (T : Tree Y)
    (hsingle : Single q p A blank)
    (hq : 2 ≤ q) (hn : 0 < n) (hab : a ≠ b)
    (hid : Identifies (needle a b n) A blank T)
    (hcost : ∀ s : Word, (run (needle a b n) A blank T s).length ≤ N) :
    List.replicate n b <+: (wordAlong blank T).take N := by
  by_contra h
  let m : ℕ := p % q + q * (n + 1) - (n + 1)
  let u : Word := List.replicate m b ++ [a]
  let v : Word := List.replicate (m + 1) b
  let x : Word := List.replicate n b

  have hqprod : n + 1 ≤ q * (n + 1) := by
    have hp := Nat.mul_le_mul_right (n + 1) (show 1 ≤ q by omega)
    simpa using hp

  have hm : m + n + 1 = p % q + q * (n + 1) := by
    dsimp only [m]
    omega

  have hmod : (m + n + 1) % q = p % q := by
    rw [hm]
    simp [Nat.add_mod]

  have hA : A (m + n + 1) ≠ blank :=
    (hsingle.2 (m + n + 1)).2 hmod

  obtain ⟨_, hneq, htail⟩ :=
    needle_outputs (Y := Y) (m := m) (n := n) hab hn hA

  have hne :
      desiredTraceNat (needle a b n) A blank u ≠
        desiredTraceNat (needle a b n) A blank v := by
    intro he
    have hx : x.length = n := List.length_replicate
    have hi : n - 1 < x.length := by omega
    have ht : x.take (n - 1 + 1) = x :=
      List.take_of_length_le (by omega)
    have he' := congrArg (fun ys : List Y => ys[n - 1]?) (congrFun he x)
    have hu := desiredTraceNat_getElem?_take
      (needle a b n) A blank u x (n - 1) hi
    have hv := desiredTraceNat_getElem?_take
      (needle a b n) A blank v x (n - 1) hi
    have hout :
        desiredNat (needle a b n) A blank (u ++ x.take (n - 1 + 1)) =
          desiredNat (needle a b n) A blank (v ++ x.take (n - 1 + 1)) :=
      Option.some.inj (hu.symm.trans (he'.trans hv))
    rw [ht] at hout
    exact hneq hout

  have hlate :
      ∀ z : Word, n + 1 ≤ z.length →
        desiredNat (needle a b n) A blank (u ++ z) =
          desiredNat (needle a b n) A blank (v ++ z) := by
    intro z hz
    have hlen : (needle a b n).length ≤ z.length := by
      simpa only [needle, List.length_cons, List.length_replicate] using hz
    have huv : (u ++ z).length = (v ++ z).length := by
      simp only [u, v, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
    have hu := word_suffix_append_iff_of_length_le (needle a b n) u z hlen
    have hv := word_suffix_append_iff_of_length_le (needle a b n) v z hlen
    unfold desiredNat
    by_cases hs : needle a b n <:+ z
    · rw [ite_eq_left (hu.mpr hs), ite_eq_left (hv.mpr hs), huv]
    · rw [ite_eq_right (mt hu.mp hs), ite_eq_right (mt hv.mp hs)]

  have hearly :
      ∀ t : Word, (¬ List.replicate n b <+: t) →
        ∀ j : ℕ, 1 ≤ j → j ≤ n → j ≤ t.length →
          desiredNat (needle a b n) A blank (u ++ t.take j) = blank ∧
          desiredNat (needle a b n) A blank (v ++ t.take j) = blank := by
    intro t ht j _ hj _
    exact htail t ht j hj

  exact needle_missing_prefix_contradiction
    a b n N A blank T u v hid hcost h hne hlate hearly

private lemma covers_length_lower_bound {q : ℕ} {w x : Word}
    (hc : Covers q w x) (hq : 2 ≤ q) :
    max 1 w.length + q - 2 ≤ x.length := by
  obtain ⟨f, hf, hsort⟩ := covers_sorted_hits hc hq
  have hbase : max 1 w.length ≤ f 0 := by
    obtain ⟨hpos, hle, l, hl⟩ := hf 0 (by omega)
    have hlen := congrArg List.length hl
    simp [List.length_take, Nat.min_eq_left hle] at hlen
    exact max_le (by omega) (by omega)
  have hbound : ∀ i : ℕ, i < q - 1 → max 1 w.length + i ≤ f i := by
    intro i
    induction i with
    | zero =>
        intro _
        simpa using hbase
    | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hlt := (hsort i (i + 1) (by omega) hi).1
        omega
  have hlast := hbound (q - 2) (by omega)
  have hle := (hf (q - 2) (by omega)).2.1
  omega

private lemma replicate_hit (q d : ℕ) (b : Bool) (i : ℕ)
    (hi : i < q - 1) :
    Hit (List.replicate d b) (List.replicate (max 1 d + q - 2) b)
      (max 1 d + i) := by
  have hlen : max 1 d + i ≤ max 1 d + q - 2 := by omega
  refine ⟨by omega, by simpa using hlen, ?_⟩
  rw [List.take_replicate]
  simp only [min_eq_left hlen]
  refine ⟨List.replicate (max 1 d + i - d) b, ?_⟩
  rw [← List.replicate_add, Nat.sub_add_cancel (by omega : d ≤ max 1 d + i)]

private lemma replicate_mod_ne (q d i j : ℕ)
    (hij : i < j) (hj : j < q - 1) :
    (max 1 d + i) % q ≠ (max 1 d + j) % q := by
  intro h
  have he : i ≡ j [MOD q] := by
    exact Nat.ModEq.add_left_cancel' (max 1 d)
      (show max 1 d + i ≡ max 1 d + j [MOD q] from h)
  change i % q = j % q at he
  rw [Nat.mod_eq_of_lt (by omega : i < q),
      Nat.mod_eq_of_lt (by omega : j < q)] at he
  omega

/-- For a constant pattern the optimal depth includes the empty case. -/
theorem constant_depth {q p : ℕ} {A : ℕ → Y} {blank : Y}
    (hs : Single q p A blank) (hq : 2 ≤ q) (d : ℕ) (b : Bool) (N : ℕ) :
    (AdaptiveCost (List.replicate d b) A blank N ↔ max 1 d + q - 2 ≤ N) ∧
    (FixedCost (List.replicate d b) A blank N ↔ max 1 d + q - 2 ≤ N) := by
  apply sharp_cost_iff
  · rintro n ⟨T, hid, ht⟩
    have he := covers_length_lower_bound (blank_covers hs hq T hid ht) hq
    rw [List.length_replicate, List.length_take] at he
    omega
  · let x := List.replicate (max 1 d + q - 2) b
    have hc : Covers q (List.replicate d b) x :=
      covers_of_distinct_hits (fun i => max 1 d + i)
        (replicate_hit q d b) (replicate_mod_ne q d)
    have hh : (List.replicate d b).tail = List.replicate (d - 1) b := by
      cases d <;> simp [List.replicate_succ]
    have hp : (List.replicate d b).tail <+: x := by
      rw [hh]
      refine ⟨List.replicate (max 1 d + q - 2 - (d - 1)) b, ?_⟩
      unfold x
      rw [← List.replicate_add, Nat.add_sub_of_le (by omega : d - 1 ≤ max 1 d + q - 2)]
    have hu := fixedCost_of_covers_of_suffix_cover hs hq _ x hc (unary_suffix_cover hh hp)
    simpa only [x, List.length_replicate] using hu

/-- A different leading bit forces a new block per hit plus orbit delays. -/
theorem needle_depth {q p : ℕ} {A : ℕ → Y} {blank : Y}
    (hs : Single q p A blank) (hq : 2 ≤ q) {a b : Bool} (hab : a ≠ b)
    (n : ℕ) (hn : 0 < n) (N : ℕ) :
    (AdaptiveCost (needle a b n) A blank N ↔
      q * (n + 1) - 1 + (q - 2) / orbit q (n + 1) ≤ N) ∧
    (FixedCost (needle a b n) A blank N ↔
      q * (n + 1) - 1 + (q - 2) / orbit q (n + 1) ≤ N) := by
  apply sharp_cost_iff
  · rintro m ⟨T, hid, ht⟩
    have hc := blank_covers hs hq T hid ht
    have hp := forced_needle_prefix q p A blank a b n m T hs hq hn hab hid ht
    apply (needle_cover_iff q n a b hq hn hab m).mp
    refine ⟨_, hp, ?_, hc⟩
    rw [List.length_take]
    omega
  · obtain ⟨x, hp, hx, hc⟩ :=
      (needle_cover_iff q n a b hq hn hab
        (q * (n + 1) - 1 + (q - 2) / orbit q (n + 1))).mpr le_rfl
    have hh : (needle a b n).tail = List.replicate n b := rfl
    have hu := fixedCost_of_covers_of_suffix_cover hs hq _ x hc (unary_suffix_cover hh hp)
    obtain ⟨y, hy, hident⟩ := hu
    exact ⟨y, hy.trans hx, hident⟩

end D5.S0.Automata.SingleMarkerDepth
