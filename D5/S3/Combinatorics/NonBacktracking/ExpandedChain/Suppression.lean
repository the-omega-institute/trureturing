/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Degree-two continuation and its termination in connected graphs with a branch. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.SourceMetric

/-! # Suppressing degree-two vertices

A dart arriving at a vertex of degree two has a unique continuation. The
reversed rule recovers its predecessor. A forward orbit avoiding branch
vertices would be confined to an adjacency-closed set of degree-two vertices.
-/

open Function
open scoped Function

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices retained by suppression. -/
abbrev Branch := {v : V // 3 ≤ G.degree v}

/-- Darts starting a directed strand. -/
abbrev Start := {a : G.Dart // 3 ≤ G.degree a.fst}

/-- A nonbacktracking continuation through a vertex of degree two. -/
def Step (a b : G.Dart) : Prop :=
  G.degree a.snd = 2 ∧ a.snd = b.fst ∧ b ≠ a.symm

private theorem step_reverse {a b : G.Dart} (h : Step G a b) :
    Step G b.symm a.symm := by
  refine ⟨?_, h.2.1.symm, ?_⟩
  · change G.degree b.fst = 2
    rw [← h.2.1, h.1]
  · intro he
    exact h.2.2 (by simpa using he.symm)

private theorem step_unique {a b c : G.Dart} (hb : Step G a b) (hc : Step G a c) :
    b = c := unique_next_at_degree_two G hb.1 hb.2 hc.2

private theorem step_exists (a : G.Dart) (ha : G.degree a.snd = 2) :
    ∃ b, Step G a b := by
  classical
  have h : (G.neighborFinset a.snd).card = 2 := ha
  obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp h
  have hu : G.Adj a.snd u := G.mem_neighborFinset _ _ |>.mp (by simp [hpair])
  have hv : G.Adj a.snd v := G.mem_neighborFinset _ _ |>.mp (by simp [hpair])
  by_cases he : u = a.fst
  · exact ⟨⟨(a.snd, v), hv⟩, ha, rfl,
      fun hb => huv (he.trans (congrArg (fun d : G.Dart => d.snd) hb).symm)⟩
  · exact ⟨⟨(a.snd, u), hu⟩, ha, rfl,
      fun hb => he (congrArg (fun d : G.Dart => d.snd) hb)⟩

/-- Continue at degree two and keep the dart fixed at a terminal vertex. -/
noncomputable def advance (a : G.Dart) : G.Dart :=
  if ha : G.degree a.snd = 2 then (step_exists G a ha).choose else a

theorem advance_step {a : G.Dart} (ha : G.degree a.snd = 2) :
    Step G a (advance G a) := by
  rw [advance, dite_eq_left ha]
  exact (step_exists G a ha).choose_spec

theorem Step.advance_eq {a b : G.Dart} (h : Step G a b) : advance G a = b :=
  step_unique G (advance_step G h.1) h

/-- The degree-two rule is a bijection between darts arriving at and departing
from degree-two vertices. Its inverse advances the reversed dart and reverses
the result. -/
noncomputable def continuation :
    {a : G.Dart // G.degree a.snd = 2} ≃ {b : G.Dart // G.degree b.fst = 2} where
  toFun a := ⟨advance G a, (advance_step G a.property).2.1 ▸ a.property⟩
  invFun b := ⟨(advance G b.val.symm).symm,
    by
      change G.degree (advance G b.val.symm).fst = 2
      rw [← (advance_step G (show G.degree b.val.symm.snd = 2 from b.property)).2.1]
      exact b.property⟩
  left_inv a := by
    apply Subtype.ext
    change (advance G (advance G a).symm).symm = a.val
    rw [(step_reverse G (advance_step G a.property)).advance_eq G]
    simp
  right_inv b := by
    apply Subtype.ext
    change advance G (advance G b.val.symm).symm = b.val
    simpa using (step_reverse G (advance_step G
      (show G.degree b.val.symm.snd = 2 from b.property))).advance_eq G

/-- Every forward orbit hits a vertex of degree at least three. In a putative
infinite degree-two orbit, finiteness supplies a predecessor among the darts
which never leave degree two. Both neighbors of each tail then remain in the
same set of tails, contradicting connectedness to a branch. -/
theorem advance_hits_branch (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v)
    (hbranch : Nonempty (Branch G)) (a : G.Dart) :
    ∃ n : ℕ, 3 ≤ G.degree (((advance G)^[n]) a).snd := by
  classical
  by_contra! hn
  let Trapped := {b : G.Dart // ∀ n : ℕ, G.degree (((advance G)^[n]) b).snd = 2}
  let next (b : Trapped) : Trapped :=
    ⟨advance G b, fun n => by rw [← iterate_succ_apply]; exact b.property (n + 1)⟩
  have hstep (b : Trapped) : Step G b (next b) := advance_step G (b.property 0)
  have hinj : Injective next := by
    intro b c h
    apply Subtype.ext
    have he := step_unique G (step_reverse G (hstep b))
      (step_reverse G (h ▸ hstep c))
    simpa using congrArg SimpleGraph.Dart.symm he
  have hsurj := Finite.surjective_of_injective hinj
  let tails (v : V) := ∃ b : Trapped, b.val.fst = v
  have hclosed {u v : V} (hu : tails u) (huv : G.Adj u v) : tails v := by
    obtain ⟨b, rfl⟩ := hu
    obtain ⟨p, hp⟩ := hsurj b
    have hpstep : Step G p b := hp ▸ hstep p
    by_cases he : v = p.val.fst
    · exact ⟨p, he.symm⟩
    · let c : G.Dart := ⟨(b.val.fst, v), huv⟩
      have hpc : Step G p c := ⟨hpstep.1, hpstep.2.1,
        fun h => he (congrArg (fun d : G.Dart => d.snd) h)⟩
      exact ⟨next b, (hstep b).2.1.symm.trans
        (congrArg (fun d : G.Dart => d.snd) (step_unique G hpstep hpc))⟩
  have hevery {u v : V} (p : G.Walk u v) (hu : tails u) : tails v := by
    induction p with
    | nil => exact hu
    | cons h _ ih => exact ih (hclosed hu h)
  obtain ⟨w⟩ := hbranch
  obtain ⟨p⟩ := hc a.fst w.val
  have ha : tails a.fst := ⟨⟨a, fun n => by
    have hmin := hd (((advance G)^[n]) a).snd
    have hmax := hn n
    omega⟩, rfl⟩
  obtain ⟨b, hb⟩ := hevery p ha
  obtain ⟨c, he⟩ := hsurj b
  have hs : Step G c b := he ▸ hstep c
  have hw := w.property
  rw [← hb, ← hs.2.1, hs.1] at hw
  omega

/-- The branch count is bounded by the degree excess. A positive edge
surplus gives at least one branch. -/
theorem branch_card_bounds (hd : ∀ v, 2 ≤ G.degree v)
    (hm : Fintype.card V < G.edgeFinset.card) :
    0 < Fintype.card (Branch G) ∧
      Fintype.card (Branch G) ≤ 2 * (G.edgeFinset.card - Fintype.card V) := by
  classical
  have hsum : (∑ v, (G.degree v - 2)) = 2 * (G.edgeFinset.card - Fintype.card V) := by
    have he : (∑ v, ((G.degree v - 2) + 2)) = (∑ v, G.degree v) :=
      Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hd v)
    rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at he
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id] at he
    omega
  constructor
  · by_contra! h
    have hz (v : V) : G.degree v - 2 = 0 := by
      by_contra! hv
      have hp : 0 < Fintype.card (Branch G) := Fintype.card_pos_iff.mpr ⟨⟨v, by omega⟩⟩
      omega
    simp [hz] at hsum
    omega
  · rw [Fintype.card_subtype, ← hsum, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun v _ => by split <;> omega

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression
