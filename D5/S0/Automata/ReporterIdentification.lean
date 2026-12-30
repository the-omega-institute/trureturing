/- GID: D5/S0/Automata/ReporterIdentification
   generality: G
   mirror-B: D5/B/S0/Automata/ReporterIdentification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For nonsilent periodic tables either single-run test works iff the tail is unary. -/

import D5.S0.Automata.ReporterTestSuite

/-! Identification by one run of a periodic reporter with arbitrary labels.
A tree may stop early. Its cost is bounded on all starting histories.
There is no pre-query observation of the state or of the phase. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Automata.ReporterIdentification

open D5.S0.Automata.PeriodicReport
open D5.S0.Automata.ReporterTestSuite

variable {Y : Type}

namespace AdaptiveTest

/-- An adaptive experiment with one branch for each observable output. -/
inductive Tree (Y : Type) where
  | stop : Tree Y
  | query : Bool → (Y → Tree Y) → Tree Y

/-- The output transcript of a single run, without resets. -/
noncomputable def run (w : Word) (A0 : ℕ → Y) (blank : Y) :
    Tree Y → Word → List Y
  | .stop, _ => []
  | .query b next, u =>
      let y := desiredNat w A0 blank (u ++ [b])
      y :: run w A0 blank (next y) (u ++ [b])

/-- Equal transcripts must imply equal residuals. -/
def Identifies (w : Word) (A0 : ℕ → Y) (blank : Y)
    (T : Tree Y) : Prop :=
  ∀ u v : Word,
    run w A0 blank T u = run w A0 blank T v →
    desiredTraceNat w A0 blank u = desiredTraceNat w A0 blank v

variable (w : Word) (A0 : ℕ → Y) (blank : Y)

/-- Agreement on every continuation beginning with `b` gives
    equal immediate outputs and equal successor residuals. -/
private theorem firstBit_agreement {u v : Word} {b : Bool}
    (h : ∀ x : Word,
      desiredTraceNat w A0 blank u (b :: x) =
      desiredTraceNat w A0 blank v (b :: x)) :
    desiredNat w A0 blank (u ++ [b]) =
      desiredNat w A0 blank (v ++ [b]) ∧
    desiredTraceNat w A0 blank (u ++ [b]) =
      desiredTraceNat w A0 blank (v ++ [b]) := by
  constructor
  · have h0 := h []
    simp only [desiredTraceNat] at h0
    exact (List.cons.inj h0).1
  · funext x
    have hx := h x
    simp only [desiredTraceNat] at hx
    exact (List.cons.inj hx).2

/-- Every adaptive experiment respects extensional residual equality. -/
private theorem run_eq_of_trace_eq (T : Tree Y) {u v : Word}
    (h : desiredTraceNat w A0 blank u =
         desiredTraceNat w A0 blank v) :
    run w A0 blank T u = run w A0 blank T v := by
  induction T generalizing u v with
  | stop => rfl
  | query b next ih =>
      obtain ⟨hout, htail⟩ :=
        firstBit_agreement w A0 blank
          (u := u) (v := v) (b := b)
          (fun x => congrFun h (b :: x))
      simp only [run, hout]
      exact congrArg
        (List.cons (desiredNat w A0 blank (v ++ [b])))
        (ih (desiredNat w A0 blank (v ++ [b])) htail)

/-- Once the first bit is fixed, agreement on its entire cone
    forces agreement throughout the adaptive experiment. -/
private theorem run_query_eq_of_agreement
    {u v : Word} {b : Bool} (next : Y → Tree Y)
    (h : ∀ x : Word,
      desiredTraceNat w A0 blank u (b :: x) =
      desiredTraceNat w A0 blank v (b :: x)) :
    run w A0 blank (.query b next) u =
    run w A0 blank (.query b next) v := by
  obtain ⟨hout, htail⟩ :=
    firstBit_agreement w A0 blank h
  simp only [run, hout]
  exact congrArg
    (List.cons (desiredNat w A0 blank (v ++ [b])))
    (run_eq_of_trace_eq w A0 blank _ htail)

/-- If every possible first bit permanently loses some distinction,
    no adaptive experiment identifies all residuals. -/
private theorem no_adaptive_identification
    (hbad : ∀ b : Bool, ∃ u v : Word,
      desiredTraceNat w A0 blank u ≠
        desiredTraceNat w A0 blank v ∧
      ∀ x : Word,
        desiredTraceNat w A0 blank u (b :: x) =
        desiredTraceNat w A0 blank v (b :: x)) :
    ¬ ∃ T : Tree Y, Identifies w A0 blank T := by
  rintro ⟨T, hT⟩
  cases T with
  | stop =>
      obtain ⟨u, v, hne, _⟩ := hbad false
      exact hne (hT u v rfl)
  | query b next =>
      obtain ⟨u, v, hne, hagree⟩ := hbad b
      exact hne (hT u v
        (run_query_eq_of_agreement w A0 blank next hagree))

end AdaptiveTest

private theorem no_adaptive_of_forces
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    (hforce : ∀ y : Word, y <:+ w.tail → y ≠ [] → Forces w A0 blank y)
    (ht : true ∈ w.tail) (hf : false ∈ w.tail) :
    ¬ ∃ T, AdaptiveTest.Identifies w A0 blank T := by
  apply AdaptiveTest.no_adaptive_identification w A0 blank
  intro b
  have hm : (!b) ∈ w.tail := by
    cases b
    · exact ht
    · exact hf
  obtain ⟨p, s, hs⟩ := List.append_of_mem hm
  obtain ⟨u, v, huv⟩ :=
    hforce ((!b) :: s) ⟨p, hs.symm⟩ (by simp)
  refine ⟨u, v, ?_, ?_⟩
  · intro he
    exact ((huv ((!b) :: s)).mpr ⟨[], by simp⟩)
      (congrFun he _)
  · intro x
    by_contra hn
    obtain ⟨z, hz⟩ := (huv (b :: x)).mp hn
    cases b <;> simp at hz

namespace AdaptiveTest

/-- Follow a fixed input word, ignoring the observed outputs. -/
def ofWord : Word → Tree Y
  | [] => .stop
  | b :: x => .query b (fun _ => ofWord x)

variable (w : Word) (A0 : ℕ → Y) (blank : Y)

private theorem run_ofWord (x u : Word) :
    run w A0 blank (ofWord x) u =
      desiredTraceNat w A0 blank u x := by
  induction x generalizing u with
  | nil => rfl
  | cons b x ih =>
      simp only [ofWord, run, desiredTraceNat, ih]

private theorem identifies_ofWord (x : Word)
    (h : ∀ u v : Word,
      desiredTraceNat w A0 blank u x =
        desiredTraceNat w A0 blank v x →
      desiredTraceNat w A0 blank u =
        desiredTraceNat w A0 blank v) :
    Identifies w A0 blank (ofWord x) := by
  intro u v huv
  apply h u v
  simpa only [run_ofWord] using huv

end AdaptiveTest

/-- A unary word has a repeated suffix of all but its first letter. -/
private theorem unary_tail_length_sub_L_le_one (w : Word)
    (h : ¬ (true ∈ w.tail ∧ false ∈ w.tail)) :
    w.tail.length - SuffixCount.L w.tail ≤ 1 := by
  classical
  have hconst : ∃ b : Bool, ∀ a ∈ w.tail, a = b := by
    by_cases ht : true ∈ w.tail
    · refine ⟨true, ?_⟩
      intro a ha
      cases a with
      | false => exact (h ⟨ht, ha⟩).elim
      | true => rfl
    · refine ⟨false, ?_⟩
      intro a ha
      cases a with
      | false => rfl
      | true => exact (ht ha).elim
  have hcomm (b : Bool) (t : Word)
      (hc : ∀ a ∈ t, a = b) : t ++ [b] = b :: t := by
    induction t with
    | nil => rfl
    | cons a t ih =>
        have ha := hc a (by simp)
        subst a
        rw [List.cons_append]
        exact congrArg (List.cons b)
          (ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)))
  obtain ⟨b, hb⟩ := hconst
  generalize w.tail = t at hb ⊢
  cases t with
  | nil => simp
  | cons a t =>
      have ha := hb a (by simp)
      subst a
      by_cases ht : 0 < t.length
      · have hr : SuffixCount.Repeated (b :: t) t.length := by
          refine ⟨t, [], [b], rfl, ⟨[b], rfl⟩, ?_, by simp⟩
          exact hcomm b t
            (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        have hl : t.length ≤ SuffixCount.L (b :: t) := by
          unfold SuffixCount.L
          apply Finset.le_max'
          refine Finset.mem_insert.mpr (Or.inr ?_)
          change t.length ∈ (Finset.Ioc 0 (b :: t).length).filter
            (SuffixCount.Repeated (b :: t))
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨ht, by simp⟩, hr⟩
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        omega

/-- A suite of cardinality at most one yields a single fixed test,
including when the suite is empty. -/
private theorem exists_fixed_of_testSuite_card_le_one
    (w : Word) (A0 : ℕ → Y) (blank : Y)
    {s : Finset Word}
    (hs : TestSuite w A0 blank s) (hc : s.card ≤ 1) :
    ∃ x : Word, ∀ u v : Word,
      desiredTraceNat w A0 blank u x =
        desiredTraceNat w A0 blank v x →
      desiredTraceNat w A0 blank u =
        desiredTraceNat w A0 blank v := by
  by_cases hn : s.Nonempty
  · obtain ⟨x, hx⟩ := hn
    refine ⟨x, ?_⟩
    intro u v huv
    apply hs u v
    intro y hy
    have hyx : y = x := Finset.card_le_one.mp hc y hy x hx
    subst y
    exact huv
  · refine ⟨[], ?_⟩
    intro u v _
    apply hs u v
    intro x hx
    exact (hn ⟨x, hx⟩).elim

namespace AdaptiveTest

/-- The fixed-word tree makes exactly one query per input letter. -/
private theorem run_ofWord_length
    (w : Word) (A0 : ℕ → Y) (blank : Y) (x u : Word) :
    (run w A0 blank (ofWord x) u).length = x.length := by
  induction x generalizing u with
  | nil => rfl
  | cons b x ih =>
      simp only [ofWord, run, List.length_cons, ih]

end AdaptiveTest


/-- A single word, chosen before observing any output, determines the initial
residual. The word can be empty. -/
def Preset (w : Word) (A : ℕ → Y) (blank : Y) : Prop :=
  ∃ x : Word, ∀ u v : Word,
    desiredTraceNat w A blank u x = desiredTraceNat w A blank v x →
    desiredTraceNat w A blank u = desiredTraceNat w A blank v

/-- A single observation-dependent experiment of uniformly bounded length. -/
def Adaptive (w : Word) (A : ℕ → Y) (blank : Y) : Prop :=
  ∃ T : AdaptiveTest.Tree Y, AdaptiveTest.Identifies w A blank T ∧
    ∃ n : ℕ, ∀ u : Word, (AdaptiveTest.run w A blank T u).length ≤ n

/-- On a nonsilent periodic table, adaptation cannot change whether a single
experiment is possible. The criterion includes the empty tail. -/
theorem adaptive_iff_preset_and_unary
    (q : ℕ) (hq : 0 < q) (w : Word) (A : ℕ → Y) (blank : Y)
    (hp : ∀ n, A (n + q) = A n) (ha : ∃ n, A n ≠ blank) :
    (Adaptive w A blank ↔ Preset w A blank) ∧
      (Preset w A blank ↔ ¬ (true ∈ w.tail ∧ false ∈ w.tail)) := by
  classical
  have fix_adapt : Preset w A blank → Adaptive w A blank := by
    rintro ⟨x, hx⟩
    exact ⟨AdaptiveTest.ofWord x,
      AdaptiveTest.identifies_ofWord w A blank x hx,
      x.length, fun u =>
        le_of_eq (AdaptiveTest.run_ofWord_length w A blank x u)⟩
  have adapt_unary : Adaptive w A blank →
      ¬ (true ∈ w.tail ∧ false ∈ w.tail) := by
    rintro ⟨T, hT, _⟩ ⟨ht, hf⟩
    refine no_adaptive_of_forces w A blank ?_ ht hf ⟨T, hT⟩
    intro y hs hy
    apply (forced_iff_active w A blank y hs hy).mpr
    obtain ⟨m, hm⟩ := ha
    have hper : ∀ k : ℕ, A (m + k * q) = A m := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc, hp, ih]
    have hd : w.length ≤ w.length * q := by
      simpa using Nat.mul_le_mul_left w.length hq
    refine ⟨m + w.length * q, by omega, ?_⟩
    rw [hper]
    exact hm
  have unary_fix : ¬ (true ∈ w.tail ∧ false ∈ w.tail) → Preset w A blank := by
    intro h
    have hex : ∃ k : ℕ, 0 < k ∧ ∀ n, A (n + k) = A n := ⟨q, hq, hp⟩
    obtain ⟨hpos, hper⟩ := Nat.find_spec hex
    have hmin := minimum_tests (Nat.find hex) hpos w A blank hper
      (fun _ hk he => Nat.find_min' hex ⟨hk, he⟩)
    have ha' : ¬ ∀ n, A n = blank := by
      obtain ⟨i, hi⟩ := ha
      exact fun he => hi (he i)
    rw [ite_eq_right ha'] at hmin
    obtain ⟨s, hs, hc⟩ := hmin.1
    apply exists_fixed_of_testSuite_card_le_one w A blank hs
    rw [hc]
    exact max_le (by split <;> omega) (unary_tail_length_sub_L_le_one w h)
  exact ⟨⟨fun h => unary_fix (adapt_unary h), fix_adapt⟩,
    ⟨fun h => adapt_unary (fix_adapt h), unary_fix⟩⟩


/-! The silent boundary is intentionally separated from the nonsilent theorem
above. When every table entry is the blank label, no history distinction is
present at all, so the zero-query tree is already an exact identification
experiment. This is a quantitative depth-zero statement, not an assertion
about the non-silent depth optimum. -/
theorem silent_adaptive_preset_depth_zero
    (w : Word) (A : ℕ → Y) (blank : Y)
    (hblank : ∀ n, A n = blank) :
    Adaptive w A blank ∧ Preset w A blank ∧
      ∃ T : AdaptiveTest.Tree Y,
        AdaptiveTest.Identifies w A blank T ∧
          ∀ u : Word, (AdaptiveTest.run w A blank T u).length = 0 := by
  have hnat : ∀ u : Word, desiredNat w A blank u = blank := by
    intro u
    unfold desiredNat
    split
    · exact hblank _
    · rfl
  have htrace : ∀ u v : Word,
      desiredTraceNat w A blank u = desiredTraceNat w A blank v := by
    intro u v
    funext x
    induction x generalizing u v with
    | nil => rfl
    | cons b x ih =>
        simp only [desiredTraceNat, hnat]
        congr 1
        exact ih _ _
  have hstop : AdaptiveTest.Identifies w A blank AdaptiveTest.Tree.stop := by
    intro u v _
    exact funext (fun x => by simp [htrace u v])
  have hrun : ∀ u : Word,
      (AdaptiveTest.run w A blank AdaptiveTest.Tree.stop u).length = 0 := by
    intro u
    rfl
  refine ⟨?_, ?_, ⟨AdaptiveTest.Tree.stop, hstop, hrun⟩⟩
  · exact ⟨AdaptiveTest.Tree.stop, hstop, 0, fun u => by simp [hrun u]⟩
  · refine ⟨[], ?_⟩
    intro u v _
    exact htrace u v

end D5.S0.Automata.ReporterIdentification
