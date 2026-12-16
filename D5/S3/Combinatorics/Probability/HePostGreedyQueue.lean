/- GID: D5/S3/Combinatorics/Probability/HePostGreedyQueue
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/HePostGreedyQueue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two-run states and last-empty renewal for the He–Post greedy binary queue. -/

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Infix
import Mathlib.SetTheory.Cardinal.Finite

/-! The finite-input queue of He and Post, arXiv:2512.12077v1, equation (2.1). -/

namespace D5.S3.Combinatorics.Probability.HePostGreedyQueue

/-- Read a bit, deleting a matching head or appending the bit at the tail. -/
def step : List Bool → Bool → List Bool
  | [], bit => [bit]
  | head :: tail, bit => if bit = head then tail else (head :: tail) ++ [bit]

/-- Process the finite input from an arbitrary initial queue, in input order. -/
def run (queue input : List Bool) : List Bool := input.foldl step queue

@[simp] theorem run_nil (queue : List Bool) : run queue [] = queue := rfl

@[simp] theorem run_cons (queue : List Bool) (bit : Bool) (input : List Bool) :
    run queue (bit :: input) = run (step queue bit) input := rfl

theorem run_append (queue first second : List Bool) :
    run queue (first ++ second) = run (run queue first) second :=
  List.foldl_append

/-- The word with a head run of length `a` and a complementary run of length `b`. -/
def twoRuns (bit : Bool) (a b : ℕ) : List Bool :=
  List.replicate a bit ++ List.replicate b (!bit)

private theorem twoRuns_succ (bit : Bool) (a b : ℕ) :
    twoRuns bit (a + 1) b = bit :: twoRuns bit a b := rfl

private theorem twoRuns_zero (bit : Bool) (b : ℕ) :
    twoRuns bit 0 b = twoRuns (!bit) b 0 := by
  simp [twoRuns]

/-- A match deletes one head bit. The zero-length head run is represented by
the previously accumulated complementary run. -/
theorem step_match (bit : Bool) (a b : ℕ) :
    step (twoRuns bit (a + 1) b) bit = twoRuns bit a b := by
  simp [twoRuns_succ, step]

/-- A mismatch increments the complementary run, including when it is initially empty. -/
theorem step_mismatch (bit : Bool) (a b : ℕ) :
    step (twoRuns bit (a + 1) b) (!bit) = twoRuns bit (a + 1) (b + 1) := by
  simp only [twoRuns_succ, step, ite_eq_right (by cases bit <;> decide : (!bit) ≠ bit)]
  simp [twoRuns, List.replicate_succ', List.append_assoc]

/-- The last match of a stage ends it with a monochromatic queue of the opposite
color, or with the empty queue when no mismatches were read. -/
theorem step_last_match (bit : Bool) (b : ℕ) :
    step (twoRuns bit 1 b) bit = twoRuns (!bit) b 0 := by
  rw [step_match, twoRuns_zero]

/-- Every reachable queue is empty or consists of a nonempty head run and at most
one complementary run. -/
theorem reachable_twoRuns (input : List Bool) :
    run [] input = [] ∨ ∃ bit a b, run [] input = twoRuns bit (a + 1) b := by
  induction input using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton input bit ih =>
    rw [run_append]
    rcases ih with he | ⟨head, a, b, h⟩
    · rw [he]
      exact Or.inr ⟨bit, 0, 0, rfl⟩
    · rw [h, run_cons, run_nil]
      by_cases hbit : bit = head
      · subst bit
        cases a with
        | zero =>
          rw [step_last_match]
          cases b with
          | zero => exact Or.inl rfl
          | succ b => exact Or.inr ⟨!head, b, 0, rfl⟩
        | succ a => exact Or.inr ⟨head, a, b, step_match head (a + 1) b⟩
      · have hb : bit = !head := by cases bit <;> cases head <;> simp_all
        subst bit
        exact Or.inr ⟨head, a, b + 1, step_mismatch head a b⟩

/-- The excess of input length over the resulting queue length is twice the
number of deletions when the initial queue is empty. -/
theorem length_run (input : List Bool) :
    ∃ deletions : ℕ, input.length = (run [] input).length + 2 * deletions := by
  induction input using List.reverseRecOn with
  | nil => exact ⟨0, rfl⟩
  | append_singleton input bit ih =>
    obtain ⟨d, hd⟩ := ih
    rw [run_append, run_cons, run_nil]
    cases h : run [] input with
    | nil =>
      rw [h] at hd
      exact ⟨d, by simp [step] at hd ⊢; omega⟩
    | cons head tail =>
      rw [h] at hd
      by_cases hb : bit = head
      · exact ⟨d + 1, by simp [step, hb] at hd ⊢; omega⟩
      · exact ⟨d, by simp [step, hb] at hd ⊢; omega⟩

/-- No positive-length prefix of this input returns the initially empty queue
to the empty state. -/
def NoReturn (input : List Bool) : Prop :=
  ∀ ⦃pre : List Bool⦄, pre <+: input → pre ≠ [] → run [] pre ≠ []

private theorem exists_last_empty_split (input : List Bool) :
    ∃ first second, first ++ second = input ∧ run [] first = [] ∧ NoReturn second := by
  let times := (Finset.range (input.length + 1)).filter
    (fun k => run [] (input.take k) = [])
  have hzero : 0 ∈ times := by simp [times]
  let k := times.max' ⟨0, hzero⟩
  have hk : k ∈ times := Finset.max'_mem _ _
  have hmem : k ≤ input.length ∧ run [] (input.take k) = [] := by
    simpa [times, Nat.lt_succ_iff] using hk
  refine ⟨input.take k, input.drop k, List.take_append_drop _ _, hmem.2, ?_⟩
  intro pre hpre hpos he
  have hlen : (input.take k).length = k := List.length_take_of_le hmem.1
  have hcut : input.take (k + pre.length) = input.take k ++ pre := by
    conv_lhs => rw [← List.take_append_drop k input]
    rw [show k + pre.length = (input.take k).length + pre.length by rw [hlen],
      List.take_length_add_append, ← List.prefix_iff_eq_take.mp hpre]
  have hle : k + pre.length ≤ input.length := by
    have h := hpre.length_le
    simp only [List.length_drop] at h
    omega
  have hnew : k + pre.length ∈ times := by
    simp [times, hle, hcut, run_append, hmem.2, he]
  have hmax : k + pre.length ≤ k := Finset.le_max' _ _ hnew
  exact hpos (List.length_eq_zero_iff.mp (by omega))

private theorem last_empty_first_eq {first second first' second' : List Bool}
    (h : first ++ second = first' ++ second')
    (hf : run [] first = []) (hf' : run [] first' = [])
    (hs : NoReturn second) (hs' : NoReturn second') : first = first' := by
  have noProper {p q p' q' : List Bool} (he : p ++ q = p' ++ q')
      (hp : run [] p = []) (hp' : run [] p' = []) (hq : NoReturn q)
      (hin : p <+: p') : p = p' := by
    obtain ⟨extra, rfl⟩ := hin
    have hqeq : q = extra ++ q' := by
      apply List.append_right_injective p
      simpa [List.append_assoc] using he
    have hempty : run [] extra = [] := by simpa [run_append, hp] using hp'
    have hextra : extra = [] := by
      by_contra hn
      exact hq ⟨q', hqeq.symm⟩ hn hempty
    simp [hextra]
  have hprefix : first <+: first' ∨ first' <+: first :=
    List.prefix_or_prefix_of_prefix ⟨second, rfl⟩ ⟨second', h.symm⟩
  rcases hprefix with hp | hp
  · exact noProper h hf hf' hs hp
  · exact (noProper h.symm hf' hf hs' hp).symm

/-- Length-`n` inputs that end at the specified queue. -/
abbrev Ending (n : ℕ) (queue : List Bool) :=
  { input : List.Vector Bool n // run [] input.val = queue }

/-- Length-`n` inputs that reach the specified queue in the first excursion. -/
abbrev ExcursionEnding (n : ℕ) (queue : List Bool) :=
  { input : List.Vector Bool n // run [] input.val = queue ∧ NoReturn input.val }

private def joinAtLastEmpty (t : ℕ) (queue : List Bool) :
    (Σ j : Fin (t + 1), Ending (2 * (t - j.val)) [] ×
      ExcursionEnding (2 * j.val + queue.length) queue) →
    Ending (2 * t + queue.length) queue
  | ⟨j, first, second⟩ =>
    ⟨⟨first.val.val ++ second.val.val, by
      have hj := j.isLt
      rw [List.length_append, first.val.property, second.val.property]
      omega⟩, by
      rw [run_append, first.property, second.property.1]⟩

/-- Splitting at the last empty queue gives the exact finite convolution.
The suffix index counts pairs of input bits in excess of the final queue length. -/
theorem card_ending_renewal (t : ℕ) (queue : List Bool) :
    Nat.card (Ending (2 * t + queue.length) queue) =
      ∑ j : Fin (t + 1), Nat.card (Ending (2 * (t - j.val)) []) *
        Nat.card (ExcursionEnding (2 * j.val + queue.length) queue) := by
  classical
  have hinj : Function.Injective (joinAtLastEmpty t queue) := by
    rintro ⟨j, first, second⟩ ⟨j', first', second'⟩ h
    have he : first.val.val ++ second.val.val = first'.val.val ++ second'.val.val :=
      congrArg (fun x : Ending (2 * t + queue.length) queue => x.val.val) h
    have hfirst := last_empty_first_eq he first.property first'.property
      second.property.2 second'.property.2
    have hsecond : second.val.val = second'.val.val :=
      (List.append_right_inj first.val.val).mp (by simpa only [← hfirst] using he)
    have hidx : j = j' := by
      apply Fin.ext
      have hlen := congrArg List.length hsecond
      rw [second.val.property, second'.val.property] at hlen
      omega
    subst j'
    congr 1
    exact Prod.ext (Subtype.ext (Subtype.ext hfirst)) (Subtype.ext (Subtype.ext hsecond))
  have hsurj : Function.Surjective (joinAtLastEmpty t queue) := by
    intro input
    obtain ⟨first, second, he, hf, hs⟩ := exists_last_empty_split input.val.val
    have hsq : run [] second = queue := by
      have hq := input.property
      rwa [← he, run_append, hf] at hq
    obtain ⟨d, hd⟩ := length_run first
    obtain ⟨j, hj⟩ := length_run second
    rw [hf, List.length_nil, zero_add] at hd
    rw [hsq] at hj
    have hlen := input.val.property
    rw [← he, List.length_append, hd, hj] at hlen
    have hidx : j < t + 1 := by omega
    refine ⟨⟨⟨j, hidx⟩,
      ⟨⟨first, by change first.length = 2 * (t - j); omega⟩, hf⟩,
      ⟨⟨second, by change second.length = 2 * j + queue.length; omega⟩, hsq, hs⟩⟩, ?_⟩
    exact Subtype.ext (Subtype.ext he)
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Nat.card_sigma]
  simp only [Nat.card_prod]

private theorem length_eq_counts (bit : Bool) (input : List Bool) :
    input.length = input.count bit + input.count (!bit) := by
  induction input with
  | nil => rfl
  | cons hd tl ih =>
    cases bit <;> cases hd <;> simp at ih ⊢ <;> omega

private theorem twoRuns_count_head (bit : Bool) (a b : ℕ) :
    (twoRuns bit a b).count bit = a := by
  cases bit <;> simp [twoRuns, List.count_replicate]

private theorem twoRuns_count_tail (bit : Bool) (a b : ℕ) :
    (twoRuns bit a b).count (!bit) = b := by
  cases bit <;> simp [twoRuns, List.count_replicate]

/-- An input stays in the half-open stage exactly when it has yet to use the
last matching deletion. The empty input is included for a positive head length. -/
def StageOpen (bit : Bool) (l : ℕ) (input : List Bool) : Prop :=
  ∀ ⦃pre : List Bool⦄, pre <+: input → pre.count bit < l

private theorem stageOpen_iff (bit : Bool) (l : ℕ) (input : List Bool) :
    StageOpen bit l input ↔ input.count bit < l := by
  refine ⟨fun h => h ⟨[], by simp⟩, ?_⟩
  intro h pre hp
  obtain ⟨rest, hrest⟩ := hp
  rw [← hrest, List.count_append] at h
  omega

/-- Within a stage, every occurrence of the head bit deletes one head bit
and every occurrence of its complement appends one trailing bit. -/
theorem run_within_stage (bit : Bool) (l b : ℕ) (input : List Bool)
    (h : StageOpen bit l input) :
    run (twoRuns bit l b) input =
      twoRuns bit (l - input.count bit) (b + input.count (!bit)) := by
  rw [stageOpen_iff] at h
  induction input generalizing l b with
  | nil => simp
  | cons hd tl ih =>
    cases l with
    | zero => omega
    | succ l =>
      by_cases he : hd = bit
      · subst hd
        have hc : (bit :: tl).count bit = tl.count bit + 1 := by simp
        have hn : (bit :: tl).count (!bit) = tl.count (!bit) := by cases bit <;> simp
        rw [run_cons, step_match, ih l b (by omega), hc, hn]
        congr 1
        omega
      · have hb : hd = !bit := by cases bit <;> cases hd <;> simp_all
        subst hd
        have hc : ((!bit) :: tl).count bit = tl.count bit := by cases bit <;> simp
        have hn : ((!bit) :: tl).count (!bit) = tl.count (!bit) + 1 := by simp
        rw [run_cons, step_mismatch, ih (l + 1) (b + 1) (by omega), hc, hn]
        congr 1
        omega

/-- Appending the last matching deletion switches the stage color, and the
length at the switch is exactly the number of preceding mismatches. -/
theorem run_stage_exit (bit : Bool) (l : ℕ) (input : List Bool)
    (h : input.count bit = l) :
    run (twoRuns bit (l + 1) 0) (input ++ [bit]) =
      twoRuns (!bit) (input.count (!bit)) 0 := by
  rw [run_append, run_within_stage bit (l + 1) 0 input
    ((stageOpen_iff _ _ _).mpr (by omega)), h]
  simpa using step_last_match bit (input.count (!bit))

private theorem card_inputs_with_count (bit : Bool) (n k : ℕ) :
    Nat.card {input : List.Vector Bool n // input.val.count bit = k} = n.choose k := by
  classical
  let f (input : {input : List.Vector Bool n // input.val.count bit = k}) :
      {s : Finset (Fin n) // s.card = k} :=
    ⟨Finset.univ.filter (fun i => input.val.get i = bit), by
      rw [Fin.card_filter_univ_eq_vector_get_eq_count]
      exact input.property⟩
  have hi : Function.Injective f := by
    intro w w' hw
    apply Subtype.ext
    apply List.Vector.ext
    intro i
    have hm (v : {input : List.Vector Bool n // input.val.count bit = k}) :
        i ∈ (f v).val ↔ v.val.get i = bit := by simp [f]
    have he := (hm w).symm.trans (hw ▸ hm w')
    generalize w.val.get i = x at he ⊢
    generalize w'.val.get i = y at he ⊢
    cases bit <;> cases x <;> cases y <;> simp_all
  have hs : Function.Surjective f := by
    intro s
    let v : List.Vector Bool n := List.Vector.ofFn (fun i => if i ∈ s.val then bit else !bit)
    have hv : Finset.univ.filter (fun i => v.get i = bit) = s.val := by
      ext i
      by_cases h : i ∈ s.val <;> cases bit <;> simp [v, h]
    refine ⟨⟨v, ?_⟩, Subtype.ext hv⟩
    change v.toList.count bit = k
    rw [← Fin.card_filter_univ_eq_vector_get_eq_count, hv]
    exact s.property
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩), Nat.card_eq_fintype_card]
  simp [Fintype.card_finset_len]

/-- From a monochromatic stage of length `a+d`, an input of length `d+b`
visits the word with run lengths `a,b` in the same stage exactly when the
input contains `b` mismatches. This includes a visit at stage entry. -/
theorem stage_visit_iff (bit : Bool) (a d b : ℕ) (ha : 0 < a)
    (input : List.Vector Bool (d + b)) :
    (StageOpen bit (a + d) input.val ∧
      run (twoRuns bit (a + d) 0) input.val = twoRuns bit a b) ↔
    input.val.count (!bit) = b := by
  have hlen := length_eq_counts bit input.val
  rw [input.property] at hlen
  constructor
  · rintro ⟨ho, hq⟩
    rw [run_within_stage _ _ _ _ ho, zero_add] at hq
    simpa only [twoRuns_count_tail] using congrArg (List.count (!bit)) hq
  · intro hn
    have hc : input.val.count bit = d := by omega
    have ho := (stageOpen_iff bit (a + d) input.val).mpr (by omega)
    refine ⟨ho, ?_⟩
    rw [run_within_stage _ _ _ _ ho, hc, hn, zero_add]
    congr 1
    omega

/-- The stage-conditional finite visit law has `(d+b).choose b` equally
weighted input words of length `d+b`. -/
theorem card_stage_visit (bit : Bool) (a d b : ℕ) (ha : 0 < a) :
    Nat.card {input : List.Vector Bool (d + b) //
      StageOpen bit (a + d) input.val ∧
        run (twoRuns bit (a + d) 0) input.val = twoRuns bit a b} =
      (d + b).choose b := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (stage_visit_iff bit a d b ha))]
  exact card_inputs_with_count (!bit) _ _

end D5.S3.Combinatorics.Probability.HePostGreedyQueue
