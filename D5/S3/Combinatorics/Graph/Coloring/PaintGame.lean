/- GID: D5/S3/Combinatorics/Graph/Coloring/PaintGame
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/PaintGame
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite complete multipartite painting games and their paint number. -/

import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite complete multipartite painting games

The parts are indexed by `Fin r`, and part `i` has `a i` vertices.
A round marks a nonempty set of remaining vertices, deducts one token per
marked vertex, then paints an independent subset (possibly empty).
Exhaustion is tested among the vertices remaining after the reply.
This is the convention in arXiv:2403.11888v4, §1.1, and arXiv:1111.5458v2.
-/

namespace D5.S3.Combinatorics.Graph.Coloring.PaintGame

open scoped BigOperators

abbrev Vertex {r : ℕ} (a : Fin r → ℕ) := Σ i : Fin r, Fin (a i)

variable {r : ℕ} {a : Fin r → ℕ}

/-- Remaining vertices and their token vector. Tokens of painted vertices are ignored. -/
structure Position (a : Fin r → ℕ) where
  remaining : Finset (Vertex a)
  tokens : Vertex a → ℕ

/-- A position has not yet lost by token exhaustion. -/
def Safe (s : Position a) : Prop :=
  ∀ v ∈ s.remaining, 0 < s.tokens v

instance (s : Position a) : Decidable (Safe s) := by
  unfold Safe
  infer_instance

def LegalMark (s : Position a) (M : Finset (Vertex a)) : Prop :=
  M.Nonempty ∧ M ⊆ s.remaining

/-- An independent reply may include any number of vertices of a single part. -/
def LegalReply (M P : Finset (Vertex a)) : Prop :=
  P ⊆ M ∧ ∀ v ∈ P, ∀ w ∈ P, v.1 = w.1

def inPart (M : Finset (Vertex a)) (i : Fin r) : Finset (Vertex a) :=
  M.filter (fun v => v.1 = i)

theorem legalReply_iff_independent (M P : Finset (Vertex a)) :
    LegalReply M P ↔
      P ⊆ M ∧ (SimpleGraph.completeMultipartiteGraph (fun i => Fin (a i))).IsIndepSet
        (P : Set (Vertex a)) := by
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · rintro ⟨hsub, hsame⟩
    refine ⟨hsub, ?_⟩
    intro v hv w hw _
    simpa using hsame v hv w hw
  · rintro ⟨hsub, hind⟩
    refine ⟨hsub, ?_⟩
    intro v hv w hw
    by_cases h : v = w
    · rw [h]
    · simpa using hind hv hw h

theorem legalReply_inPart (M : Finset (Vertex a)) (i : Fin r) :
    LegalReply M (inPart M i) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro v hv w hw
  exact (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm

private theorem legalReply_subset_inPart {M P : Finset (Vertex a)}
    (h : LegalReply M P) (hne : P.Nonempty) :
    ∃ i : Fin r, P ⊆ inPart M i := by
  obtain ⟨v, hv⟩ := hne
  exact ⟨v.1, fun w hw => Finset.mem_filter.mpr ⟨h.1 hw, h.2 w hw v hv⟩⟩

theorem legalReply_parts_card {M P : Finset (Vertex a)} (h : LegalReply M P) :
    (P.image Sigma.fst).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hj
  exact h.2 v hv w hw

/-- Simultaneous token deduction and removal of the painted subset. -/
def next (s : Position a) (M P : Finset (Vertex a)) : Position a where
  remaining := s.remaining \ P
  tokens v := if v ∈ M then s.tokens v - 1 else s.tokens v

/-- Sum of the remaining tokens, ignoring the tokens on removed vertices. -/
def budget (s : Position a) : ℕ :=
  ∑ v : Vertex a, if v ∈ s.remaining then s.tokens v else 0

theorem budget_next_lt (s : Position a) (M P : Finset (Vertex a))
    (hs : Safe s) (hm : LegalMark s M) :
    budget (next s M P) < budget s := by
  unfold budget
  apply Finset.sum_lt_sum
  · intro v _
    by_cases hv : v ∈ s.remaining
    · by_cases hp : v ∈ P
      · simp [next, hv, hp]
      · by_cases hmark : v ∈ M <;> simp [next, hv, hp, hmark]
    · simp [next, hv]
  · obtain ⟨v, hv⟩ := hm.1
    have hrem := hm.2 hv
    have hpos := hs v hrem
    refine ⟨v, Finset.mem_univ _, ?_⟩
    by_cases hp : v ∈ P
    · simpa [next, hrem, hp] using hpos
    · simp [next, hrem, hp, hv, hpos]

/-- Actual rounds from safe states form a well-founded relation. -/
def Round (t s : Position a) : Prop :=
  Safe s ∧ ∃ M P, LegalMark s M ∧ LegalReply M P ∧ t = next s M P

theorem round_wellFounded : WellFounded (Round (a := a)) :=
  (measure budget).wf.mono (by
    rintro t s ⟨hs, M, P, hm, _, rfl⟩
    exact budget_next_lt s M P hs hm)

/-- Painter wins precisely when the position is safe and every legal mark has
a legal reply from which Painter wins. An empty remaining set wins vacuously. -/
def Winning (s : Position a) : Prop :=
  round_wellFounded.fix
    (fun s rec => if hs : Safe s then
      ∀ M, (hm : LegalMark s M) → ∃ P : { P // LegalReply M P },
        rec (next s M P.val) ⟨hs, M, P.val, hm, P.property, rfl⟩
      else False) s

theorem winning_iff (s : Position a) :
    Winning s ↔ Safe s ∧
      ∀ M, LegalMark s M → ∃ P, LegalReply M P ∧ Winning (next s M P) := by
  conv_lhs => rw [Winning, WellFounded.fix_eq]
  split <;> simp_all [Subtype.exists, Winning]

theorem winning_empty (s : Position a) (h : s.remaining = ∅) : Winning s := by
  rw [winning_iff]
  simp [Safe, LegalMark, h, Finset.nonempty_iff_ne_empty]

theorem not_winning_of_exhausted {s : Position a} {v : Vertex a}
    (hv : v ∈ s.remaining) (ht : s.tokens v = 0) : ¬ Winning s := by
  intro h
  have hpos := ((winning_iff s).mp h).1 v hv
  omega

/-- Removing vertices or increasing their tokens preserves Painter's win. -/
theorem winning_of_subset_of_tokens_ge {s t : Position a} (hw : Winning s)
    (hsub : t.remaining ⊆ s.remaining)
    (htok : ∀ v ∈ t.remaining, s.tokens v ≤ t.tokens v) : Winning t := by
  induction s using round_wellFounded.induction generalizing t with
  | h s ih =>
    obtain ⟨hs, hreply⟩ := (winning_iff s).mp hw
    apply (winning_iff t).mpr
    refine ⟨fun v hv => (hs v (hsub hv)).trans_le (htok v hv), ?_⟩
    intro M hm
    have hmark : LegalMark s M := ⟨hm.1, hm.2.trans hsub⟩
    obtain ⟨P, hp, hwin⟩ := hreply M hmark
    refine ⟨P, hp, ih (next s M P) ⟨hs, M, P, hmark, hp, rfl⟩ hwin ?_ ?_⟩
    · intro v hv
      obtain ⟨hrem, hnot⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_sdiff.mpr ⟨hsub hrem, hnot⟩
    · intro v hv
      have hle := htok v (Finset.mem_sdiff.mp hv).1
      by_cases h : v ∈ M
      · simpa [next, h] using Nat.sub_le_sub_right hle 1
      · simpa [next, h] using hle

/-- For a winning position, there is a marked part whose entire marked set is a winning reply. -/
theorem winning_iff_choose_part (s : Position a) : Winning s ↔ Safe s ∧
    ∀ M, LegalMark s M → ∃ i, (inPart M i).Nonempty ∧ Winning (next s M (inPart M i)) := by
  rw [winning_iff s]
  constructor
  · rintro ⟨hs, hreply⟩
    refine ⟨hs, fun M hm => ?_⟩
    obtain ⟨P, hp, hw⟩ := hreply M hm
    have hpart : ∃ i, P ⊆ inPart M i ∧ (inPart M i).Nonempty := by
      by_cases he : P.Nonempty
      · obtain ⟨i, hi⟩ := legalReply_subset_inPart hp he
        exact ⟨i, hi, he.mono hi⟩
      · obtain ⟨v, hv⟩ := hm.1
        have hempty : P = ∅ := by simpa [Finset.nonempty_iff_ne_empty] using he
        exact ⟨v.1, hempty ▸ Finset.empty_subset _, v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
    obtain ⟨i, hsub, hne⟩ := hpart
    refine ⟨i, hne, winning_of_subset_of_tokens_ge hw ?_ (fun _ _ => le_rfl)⟩
    intro v hv
    obtain ⟨hrem, hnot⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hrem, fun h => hnot (hsub h)⟩
  · rintro ⟨hs, hreply⟩
    refine ⟨hs, fun M hm => ?_⟩
    obtain ⟨i, _, hw⟩ := hreply M hm
    exact ⟨inPart M i, legalReply_inPart M i, hw⟩

/-- Initial positions assign all vertices the same number of tokens. -/
def initial (a : Fin r → ℕ) (n : ℕ) : Position a :=
  ⟨Finset.univ, fun _ => n⟩

def Paintable (a : Fin r → ℕ) (n : ℕ) : Prop :=
  Winning (initial a n)

/-- When every remaining vertex has at least as many tokens as vertices remain,
Painter can paint a single marked vertex on each turn. -/
theorem winning_of_card_le_tokens (s : Position a)
    (ht : ∀ v ∈ s.remaining, s.remaining.card ≤ s.tokens v) : Winning s := by
  induction s using round_wellFounded.induction with
  | h s ih =>
    have hs : Safe s := fun v hv => (Finset.card_pos.mpr ⟨v, hv⟩).trans_le (ht v hv)
    apply (winning_iff s).mpr
    refine ⟨hs, fun M hm => ?_⟩
    obtain ⟨v, hv⟩ := hm.1
    have hp : LegalReply M {v} := by simp [LegalReply, hv]
    refine ⟨{v}, hp, ih _ ⟨hs, M, {v}, hm, hp, rfl⟩ ?_⟩
    intro w hw
    have hrem := (Finset.mem_sdiff.mp hw).1
    have hle := ht w hrem
    have hcard : (next s M {v}).remaining.card = s.remaining.card - 1 := by
      simp [next, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem (hm.2 hv)]
    rw [hcard]
    by_cases h : w ∈ M
    · simpa [next, h] using Nat.sub_le_sub_right hle 1
    · simpa [next, h] using (Nat.sub_le _ 1).trans hle

private theorem exists_paintable (a : Fin r → ℕ) : ∃ n, Paintable a n :=
  ⟨Fintype.card (Vertex a), winning_of_card_le_tokens _ (by simp [initial])⟩

/-- The least uniform initial token budget for which Painter wins. -/
noncomputable def paintNumber (a : Fin r → ℕ) : ℕ := by
  classical
  exact Nat.find (exists_paintable a)

theorem paintable_iff_paintNumber_le {n : ℕ} : Paintable a n ↔ paintNumber a ≤ n := by
  classical
  constructor
  · exact Nat.find_min' (exists_paintable a)
  · intro hn
    exact winning_of_subset_of_tokens_ge (Nat.find_spec (exists_paintable a))
      Finset.Subset.rfl (fun _ _ => hn)

/-- Number of parts that still contain a vertex. -/
def occupied (s : Position a) : ℕ :=
  (s.remaining.image Sigma.fst).card

theorem occupied_le_next_add_one {s : Position a} {M P : Finset (Vertex a)}
    (hp : LegalReply M P) : occupied s ≤ occupied (next s M P) + 1 := by
  unfold occupied
  have hsub : s.remaining.image Sigma.fst ⊆
      (next s M P).remaining.image Sigma.fst ∪ P.image Sigma.fst := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    by_cases h : v ∈ P
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hv, h⟩))
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (legalReply_parts_card hp) _))

/-- Marking every remaining vertex each round proves the chromatic lower bound. -/
theorem occupied_le_of_winning (n : ℕ) (s : Position a) (hw : Winning s)
    (ht : ∀ v ∈ s.remaining, s.tokens v ≤ n) : occupied s ≤ n := by
  induction n generalizing s with
  | zero =>
    have hs := (winning_iff s).mp hw |>.1
    have hempty : s.remaining = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro v hv
      have := hs v hv
      have := ht v hv
      omega)
    simp [occupied, hempty]
  | succ n ih =>
    by_cases he : s.remaining = ∅
    · simp [occupied, he]
    · have hm : LegalMark s s.remaining :=
        ⟨Finset.nonempty_iff_ne_empty.mpr he, fun _ h => h⟩
      obtain ⟨P, hp, hwin⟩ := (winning_iff s).mp hw |>.2 _ hm
      have ht' : ∀ v ∈ (next s s.remaining P).remaining,
          (next s s.remaining P).tokens v ≤ n := by
        intro v hv
        have hrem := (Finset.mem_sdiff.mp hv).1
        have hle := ht v hrem
        simp [next, hrem]
        omega
      exact (occupied_le_next_add_one hp).trans (Nat.add_le_add_right (ih _ hwin ht') 1)

theorem parts_le_of_paintable (ha : ∀ i, 0 < a i) {n : ℕ}
    (hw : Paintable a n) : r ≤ n := by
  have h := occupied_le_of_winning n (initial a n) hw (by simp [initial])
  have himage : (Finset.univ : Finset (Vertex a)).image Sigma.fst = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_image.mpr ⟨⟨i, ⟨0, ha i⟩⟩, Finset.mem_univ _, rfl⟩
  simpa [occupied, initial, himage] using h

/-- Two parts of size m and k singleton parts represent K_{m,m} join K_k. -/
def sikoraParts (m k : ℕ) (i : Fin (k + 2)) : ℕ :=
  if i.val < 2 then m else 1

def SikoraPaintable (m k : ℕ) : Prop :=
  Paintable (sikoraParts m k) (k + 2)

theorem sikora_chromatic_lower (m k n : ℕ) (hm : 0 < m)
    (hw : Paintable (sikoraParts m k) n) : k + 2 ≤ n :=
  parts_le_of_paintable (fun i => by unfold sikoraParts; split <;> omega) hw

theorem sikora_paintable_iff_paintNumber_eq (m k : ℕ) (hm : 0 < m) :
    SikoraPaintable m k ↔ paintNumber (sikoraParts m k) = k + 2 := by
  unfold SikoraPaintable
  rw [paintable_iff_paintNumber_le]
  have hlower := sikora_chromatic_lower m k (paintNumber (sikoraParts m k)) hm
    (paintable_iff_paintNumber_le.mpr le_rfl)
  omega

/-- The threshold from Question 9.5, specified by its least successful clique size. -/
def IsSikoraThreshold (m k : ℕ) : Prop :=
  IsLeast {j | paintNumber (sikoraParts m j) = j + 2} k

end D5.S3.Combinatorics.Graph.Coloring.PaintGame
