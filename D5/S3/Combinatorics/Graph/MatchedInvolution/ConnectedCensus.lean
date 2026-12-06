/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/ConnectedCensus
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightDeficit.paper_deficit_eight; instance=D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/EightOrder2.steps
   digest: Checked insertion and relabeling cover every simple graph at a specified edge count. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.WeightedCatalogue
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.IntervalCases

namespace AndresRezan.ConnectedCensus
open SimpleGraph

abbrev Labels (n : ℕ) := List (Fin n × Fin n)
abbrev Edges (n : ℕ) := Finset (Sym2 (Fin n))

def edgesOf {n : ℕ} (l : Labels n) : Edges n :=
  (l.map fun (u, v) ↦ s(u, v)).toFinset

def graphOf {n : ℕ} (l : Labels n) : SimpleGraph (Fin n) :=
  fromEdgeSet (edgesOf l : Set _)

def pairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u ↦
    ((List.finRange n).filter fun v ↦ decide (u < v)).map fun v ↦ (u, v)

private theorem exists_pair {n : ℕ} (z : Sym2 (Fin n)) (hz : ¬ z.IsDiag) :
    ∃ q ∈ pairs n, s(q.1, q.2) = z := by
  induction z using Sym2.inductionOn with
  | _ u v =>
    have hn : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hz
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨(u, v), by simp [pairs, h], rfl⟩
    · exact ⟨(v, u), by simp [pairs, h], Sym2.eq_swap⟩

abbrev PermTable (n : ℕ) := Array (Fin n) × Array (Fin n)

def evalTable {n : ℕ} (p : Array (Fin n)) (u : Fin n) : Fin n :=
  p[u.val]?.getD u

def checkPerm {n : ℕ} (p : PermTable n) : Bool :=
  (List.finRange n).all fun u ↦ decide (evalTable p.2 (evalTable p.1 u) = u)

private noncomputable def permOf {n : ℕ} {p : PermTable n} (hp : checkPerm p = true) :
    Equiv.Perm (Fin n) :=
  let hi : Function.LeftInverse (evalTable p.2) (evalTable p.1) := fun u ↦
    of_decide_eq_true (List.all_eq_true.mp hp u (List.mem_finRange u))
  Equiv.ofBijective _ ⟨hi.injective, Finite.surjective_of_injective hi.injective⟩

def checkRow {n : ℕ} (l : Labels n) (next : Array (Labels n))
    (q : Fin n × Fin n) (row : Option (ℕ × PermTable n)) : Bool :=
  if s(q.1, q.2) ∈ edgesOf l then true else
    match row with
    | none => false
    | some (i, p) => (next[i]?).any fun target ↦
      checkPerm p && decide
        (((insert s(q.1, q.2) (edgesOf l)).image (Sym2.map (evalTable p.1))) = edgesOf target)

def checkLevel {n : ℕ} (prev next : List (Labels n))
    (rows : Array (Array (ℕ × PermTable n))) : Bool :=
  prev.zipIdx.all fun (l, i) ↦ (pairs n).zipIdx.all fun (q, j) ↦
    checkRow l next.toArray q (rows[i]?.getD #[])[j]?

def LevelCovers {n : ℕ} (prev next : List (Labels n)) : Prop :=
  ∀ l ∈ prev, ∀ q ∈ pairs n, s(q.1, q.2) ∉ edgesOf l →
    ∃ a ∈ next, ∃ p : Equiv.Perm (Fin n),
      (insert s(q.1, q.2) (edgesOf l)).image (Sym2.map p) = edgesOf a

private theorem all_zipIdx {α : Type} {l : List α} {f : α × ℕ → Bool}
    (h : l.zipIdx.all f = true) {a : α} (ha : a ∈ l) :
    ∃ i, f (a, i) = true := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  exact ⟨i, List.forall_mem_zipIdx'.mp (List.all_eq_true.mp h) i hi⟩

theorem checkLevel_sound {n : ℕ} {prev next : List (Labels n)}
    {rows : Array (Array (ℕ × PermTable n))} (h : checkLevel prev next rows = true) :
    LevelCovers prev next := by
  intro l hl q hq hne
  obtain ⟨i, hi⟩ := all_zipIdx h hl
  obtain ⟨j, hj⟩ := all_zipIdx hi hq
  change checkRow l next.toArray q (rows[i]?.getD #[])[j]? = true at hj
  unfold checkRow at hj
  rw [ite_eq_right hne] at hj
  cases hr : ((rows[i]?).getD #[])[j]? with
  | none => simp [hr] at hj
  | some r =>
    obtain ⟨k, p⟩ := r
    cases ht : next.toArray[k]? with
    | none => simp [hr, ht] at hj
    | some a =>
      simp only [hr, ht, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hj
      exact ⟨a, List.mem_of_getElem? (by simpa using ht), permOf hj.1, hj.2⟩

theorem relabel_covered {n : ℕ} (levels : ℕ → List (Labels n)) (k : ℕ)
    (h0 : [] ∈ levels 0) (hsteps : ∀ j < k, LevelCovers (levels j) (levels (j + 1)))
    (s : Edges n) (hs : s.card = k) (hsd : ∀ z ∈ s, ¬ z.IsDiag) :
    ∃ a ∈ levels k, ∃ p : Equiv.Perm (Fin n), s.image (Sym2.map p) = edgesOf a := by
  induction k generalizing s with
  | zero =>
    have he := Finset.card_eq_zero.mp hs
    subst s
    exact ⟨[], h0, Equiv.refl _, rfl⟩
  | succ k ih =>
    obtain ⟨z, t, hzt, rfl, hcard⟩ := Finset.card_eq_succ.mp hs
    obtain ⟨a, ha, p, hp⟩ := ih (fun j hj ↦ hsteps j (Nat.lt_succ_of_lt hj))
      t hcard (fun z hz ↦ hsd z (Finset.mem_insert_of_mem hz))
    have hdiag : ¬ (Sym2.map p z).IsDiag := by
      have hn := hsd z (Finset.mem_insert_self z t)
      induction z using Sym2.inductionOn with
      | _ u v =>
        simpa [Sym2.mk_isDiag_iff, p.injective.eq_iff] using hn
    obtain ⟨q, hq, heq⟩ := exists_pair (Sym2.map p z) hdiag
    have hn : s(q.1, q.2) ∉ edgesOf a := by
      rw [heq, ← hp]
      intro hz
      obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hz
      exact hzt (Sym2.map.injective p.injective he ▸ hw)
    obtain ⟨b, hb, r, hr⟩ := hsteps k (Nat.lt_succ_self k) a ha q hq hn
    refine ⟨b, hb, p.trans r, ?_⟩
    rw [← hr, heq, ← hp, ← Finset.image_insert, Finset.image_image]
    congr 1
    funext z
    change Sym2.map (p.trans r) z = Sym2.map r (Sym2.map p z)
    rw [Sym2.map_map]
    rfl

noncomputable def graphRelabel {n : ℕ} {G : SimpleGraph (Fin n)} {a : Labels n}
    [DecidableRel G.Adj] (p : Equiv.Perm (Fin n))
    (h : G.edgeFinset.image (Sym2.map p) = edgesOf a) : G ≃g graphOf a where
  toEquiv := p
  map_rel_iff' := by
    intro u v
    simp only [graphOf, fromEdgeSet_adj, Finset.mem_coe, ← h, p.injective.ne_iff]
    have hmem : s(p u, p v) ∈ G.edgeFinset.image (Sym2.map p) ↔ s(u, v) ∈ G.edgeFinset := by
      constructor
      · intro hz
        obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hz
        change Sym2.map p z = Sym2.map p s(u, v) at he
        exact (Sym2.map.injective p.injective he) ▸ hz
      · exact fun hz ↦ Finset.mem_image.mpr ⟨_, hz, rfl⟩
    rw [hmem, mem_edgeFinset, mem_edgeSet]
    exact ⟨And.left, fun h ↦ ⟨h, G.ne_of_adj h⟩⟩

theorem graph_covered {n : ℕ} (levels : ℕ → List (Labels n)) (k : ℕ)
    (h0 : [] ∈ levels 0) (hsteps : ∀ j < k, LevelCovers (levels j) (levels (j + 1)))
    (G : SimpleGraph (Fin n)) (he : Nat.card G.edgeSet = k) :
    ∃ a ∈ levels k, Nonempty (G ≃g graphOf a) := by
  classical
  have hcard : G.edgeFinset.card = k := by
    rw [← card_edgeSet, ← Nat.card_eq_fintype_card, he]
  obtain ⟨a, ha, p, hp⟩ := relabel_covered levels k h0 hsteps G.edgeFinset hcard
    (fun z hz ↦ G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp hz))
  exact ⟨a, ha, ⟨graphRelabel p hp⟩⟩


end AndresRezan.ConnectedCensus

namespace AndresRezan.ConnectedCensus
open SimpleGraph

instance graphOfDecidableAdj {n : ℕ} (l : Labels n) : DecidableRel (graphOf l).Adj :=
  fun u v ↦ decidable_of_iff (s(u,v) ∈ edgesOf l ∧ u ≠ v) (fromEdgeSet_adj _).symm

def edgeCount {n : ℕ} (l : Labels n) : ℕ := (graphOf l).edgeFinset.card

theorem edgeCount_eq {n : ℕ} (l : Labels n) : edgeCount l = Nat.card (graphOf l).edgeSet := by
  exact (card_edgeSet (G := graphOf l)).symm.trans Nat.card_eq_fintype_card.symm

end AndresRezan.ConnectedCensus
