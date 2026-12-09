/- GID: D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Both total rainbow connection numbers are six on the same eight-vertex tournament. -/

import D5.S3.ConceptDynamics.GraphIrregularity.LinkIrregularTournamentExistence
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-! One witness for both clauses of Problem 20 of Lei, Liu, Magnant and Shi
(arXiv:1701.04283v2). The finite checks concern the orientation and paths of
at most three arcs. The obstruction applies to arbitrary total colourings. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix

open D5.S3.ConceptDynamics.GraphIrregularity.LinkIrregularTournamentExistence (IsTournament)

/-- The list stores every vertex after the source, including the destination
when the path has positive length. An empty tail gives the zero-arc self path. -/
private def ValidPath {V : Type*} (R : V → V → Prop) (u v : V) (tail : List V) : Prop :=
  (u :: tail).IsChain R ∧ (u :: tail).Nodup ∧ (u :: tail).getLast? = some v

/-- A simple directed path with fixed endpoints, represented by its tail. -/
abbrev DirectedPath {V : Type*} (R : V → V → Prop) (u v : V) :=
  {tail : List V // ValidPath R u v tail}

private structure TotalColouring {V : Type*} (R : V → V → Prop) (k : ℕ) where
  vertex : V → Fin k
  arc : ∀ u v, R u v → Fin k

/-- Read the arcs and internal vertices in their order along the path. -/
private def pathColours {V : Type*} {R : V → V → Prop} {k : ℕ} (c : TotalColouring R k) :
    (u : V) → (tail : List V) → (u :: tail).IsChain R → List (Fin k)
  | _, [], _ => []
  | u, [v], h => [c.arc u v (List.isChain_pair.mp h)]
  | u, v :: w :: rest, h =>
      c.arc u v (List.isChain_cons_cons.mp h).1 :: c.vertex v ::
        pathColours c v (w :: rest) (List.isChain_cons_cons.mp h).2
termination_by structural _ tail _ => tail

private def IsTotalRainbow {V : Type*} {R : V → V → Prop} {k : ℕ} (c : TotalColouring R k)
    {u v : V} (p : DirectedPath R u v) : Prop :=
  (pathColours c u p.val p.property.1).Nodup

/-- An attained minimum of the lengths of all directed paths between the endpoints. -/
private def IsGeodesic {V : Type*} {R : V → V → Prop} {u v : V}
    (p : DirectedPath R u v) : Prop :=
  ∀ q : DirectedPath R u v, p.val.length ≤ q.val.length

private def TotalRainbowConnected {V : Type*} {R : V → V → Prop} {k : ℕ}
    (c : TotalColouring R k) : Prop :=
  ∀ u v, ∃ p : DirectedPath R u v, IsTotalRainbow c p

private def StronglyTotalRainbowConnected {V : Type*} {R : V → V → Prop} {k : ℕ}
    (c : TotalColouring R k) : Prop :=
  ∀ u v, ∃ p : DirectedPath R u v, IsTotalRainbow c p ∧ IsGeodesic p

/-- The natural infimum of palette sizes that give total rainbow connection. -/
noncomputable def totalRainbowConnectionNumber {V : Type*} (R : V → V → Prop) : ℕ :=
  sInf {k | ∃ c : TotalColouring R k, TotalRainbowConnected c}

/-- The natural infimum of palette sizes that give total rainbow geodesics. -/
noncomputable def strongTotalRainbowConnectionNumber {V : Type*} (R : V → V → Prop) : ℕ :=
  sInf {k | ∃ c : TotalColouring R k, StronglyTotalRainbowConnected c}

private theorem colours_length {V : Type*} {R : V → V → Prop} {k : ℕ}
    (c : TotalColouring R k) (u : V) (tail : List V) (h : (u :: tail).IsChain R) :
    (pathColours c u tail h).length = 2 * tail.length - 1 := by
  induction tail generalizing u with
  | nil => rfl
  | cons v rest ih =>
      cases rest with
      | nil => rfl
      | cons w rest =>
          have hrec := ih v (List.isChain_cons_cons.mp h).2
          simp only [pathColours, List.length_cons]
          simp only [List.length_cons] at hrec
          omega

private theorem rainbow_length_le_three {V : Type*} {R : V → V → Prop} {k : ℕ}
    {c : TotalColouring R k} {u v : V} {p : DirectedPath R u v}
    (hk : k ≤ 5) (hp : IsTotalRainbow c p) : p.val.length ≤ 3 := by
  change (pathColours c u p.val p.property.1).Nodup at hp
  have hcard := hp.length_le_card
  rw [colours_length, Fintype.card_fin] at hcard
  omega

private abbrev Vertex := Fin 8

/-- One-based colours from the hand proof. Zero marks an absent arc. -/
private def arcMatrix : Vertex → Vertex → ℕ :=
  ![![0, 0, 1, 0, 0, 0, 0, 0],
    ![1, 0, 0, 0, 5, 0, 0, 0],
    ![0, 3, 0, 3, 0, 4, 0, 0],
    ![1, 1, 0, 0, 0, 0, 4, 0],
    ![1, 0, 1, 1, 0, 1, 0, 0],
    ![2, 1, 0, 1, 0, 0, 0, 6],
    ![1, 1, 1, 0, 1, 1, 0, 0],
    ![1, 1, 1, 1, 1, 0, 1, 0]]

private def arc (u v : Vertex) : Prop := arcMatrix u v ≠ 0

private instance : DecidableRel arc :=
  fun u v => inferInstanceAs (Decidable (arcMatrix u v ≠ 0))

private theorem tournament : IsTournament arc := by
  unfold IsTournament
  constructor
  · decide
  · intro u
    fin_cases u <;> decide

private theorem arcMatrix_le_six : ∀ u v, arcMatrix u v ≤ 6 := by
  intro u
  fin_cases u <;> decide

private def sixColouring : TotalColouring arc 6 where
  vertex := ![2, 3, 1, 5, 1, 2, 1, 0]
  arc u v h := ⟨arcMatrix u v - 1, by
    have hupper := arcMatrix_le_six u v
    change arcMatrix u v ≠ 0 at h
    omega⟩

private def witnessInteriors : Vertex → Vertex → List Vertex :=
  ![![[],  [2], [],  [2], [2, 1], [2], [2, 3], [2, 5]],
    ![[],  [],  [4], [4], [],     [4], [4, 3], [4, 5]],
    ![[1], [],  [],  [],  [1],    [],  [3],    [5]],
    ![[],  [],  [6], [],  [1],    [6], [],     [6, 5]],
    ![[],  [2], [],  [],  [],     [],  [3],    [5]],
    ![[],  [],  [0], [],  [1],    [],  [3],    []],
    ![[],  [],  [],  [2], [],     [],  [],     [5]],
    ![[],  [],  [],  [],  [],     [2], [],     []]]

private def witnessTail (u v : Vertex) : List Vertex :=
  if u = v then [] else witnessInteriors u v ++ [v]

private instance (u v : Vertex) (tail : List Vertex) :
    Decidable (ValidPath arc u v tail) := by
  unfold ValidPath
  infer_instance

private theorem witnessValid : ∀ u v, ValidPath arc u v (witnessTail u v) := by
  intro u
  fin_cases u <;> decide

private def witness (u v : Vertex) : DirectedPath arc u v :=
  ⟨witnessTail u v, witnessValid u v⟩

private theorem witnessRainbow : ∀ u v, IsTotalRainbow sixColouring (witness u v) := by
  unfold IsTotalRainbow
  intro u
  fin_cases u <;> decide

/-- The three possible forms of an arc sequence strictly shorter than a length at most three. -/
private abbrev Shorter (u v : Vertex) (n : ℕ) : Prop :=
  (0 < n ∧ u = v) ∨
    (1 < n ∧ arc u v) ∨
    (2 < n ∧ ∃ w : Vertex, arc u w ∧ arc w v)

private theorem witnessNoShorter : ∀ u v,
    (witnessTail u v).length ≤ 3 ∧ ¬ Shorter u v (witnessTail u v).length := by
  intro u
  fin_cases u <;> decide

private theorem shorter_of_length {u v : Vertex} {tail : List Vertex} {n : ℕ}
    (hpath : ValidPath arc u v tail) (hlen : tail.length < n) (hn : n ≤ 3) :
    Shorter u v n := by
  rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨d, rest⟩⟩⟩
  · exact Or.inl ⟨by simpa using hlen, by simpa using hpath.2.2⟩
  · have hav : a = v := by simpa using hpath.2.2
    subst v
    exact Or.inr (Or.inl ⟨by simpa using hlen, List.isChain_pair.mp hpath.1⟩)
  · have hbv : b = v := by simpa using hpath.2.2
    subst v
    have hchain := List.isChain_cons_cons.mp hpath.1
    exact Or.inr (Or.inr ⟨by simpa using hlen, a, hchain.1, List.isChain_pair.mp hchain.2⟩)
  · simp only [List.length_cons] at hlen
    omega

private theorem witnessGeodesic (u v : Vertex) : IsGeodesic (witness u v) := by
  intro q
  apply Nat.le_of_not_gt
  intro hshort
  exact (witnessNoShorter u v).2 (shorter_of_length q.property hshort (witnessNoShorter u v).1)

private theorem sixStronglyConnected : StronglyTotalRainbowConnected sixColouring :=
  fun u v => ⟨witness u v, witnessRainbow u v, witnessGeodesic u v⟩

private theorem unique_three {u v a b : Vertex} {tail : List Vertex}
    (hpath : ValidPath arc u v tail) (hlen : tail.length = 3)
    (hunique : ∀ x y, arc u x → arc x y → arc y v → x = a ∧ y = b) :
    tail = [a, b, v] := by
  rcases tail with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · have hrest : rest = [] := by
      apply List.length_eq_zero_iff.mp
      simp only [List.length_cons] at hlen
      omega
    subst rest
    have hz : z = v := by simpa using hpath.2.2
    subst z
    have hfirst := List.isChain_cons_cons.mp hpath.1
    have hsecond := List.isChain_cons_cons.mp hfirst.2
    obtain ⟨rfl, rfl⟩ := hunique x y hfirst.1 hsecond.1 (List.isChain_pair.mp hsecond.2)
    rfl

private theorem forced_rainbow {k : ℕ} {c : TotalColouring arc k}
    (hconn : TotalRainbowConnected c) (hk : k ≤ 5) {u v a b : Vertex}
    (hwitness : witnessTail u v = [a, b, v])
    (hunique : ∀ x y, arc u x → arc x y → arc y v → x = a ∧ y = b) :
    IsTotalRainbow c (witness u v) := by
  obtain ⟨p, hp⟩ := hconn u v
  have hmin := witnessGeodesic u v p
  change (witnessTail u v).length ≤ p.val.length at hmin
  rw [hwitness] at hmin
  have hlen : p.val.length = 3 := le_antisymm (rainbow_length_le_three hk hp) hmin
  have heq : p = witness u v :=
    Subtype.ext ((unique_three p.property hlen hunique).trans hwitness.symm)
  exact heq ▸ hp

private theorem pair_eq_remaining {k : ℕ} (hk : k ≤ 5) {a b x s t : Fin k}
    (h : [a, b, x, s, t].Nodup) :
    ({s, t} : Finset (Fin k)) = Finset.univ \ {a, b, x} := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, and_true] at h
  have hab : a ≠ b := by tauto
  have hax : a ≠ x := by tauto
  have hbx : b ≠ x := by tauto
  have hst : s ≠ t := by tauto
  have ha : a ∉ ({b, x} : Finset (Fin k)) := by simp [hab, hax]
  have hexcluded : ({a, b, x} : Finset (Fin k)).card = 3 := by
    rw [Finset.card_insert_of_notMem ha, Finset.card_pair_eq_two_iff.mpr hbx]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    rcases hy with rfl | rfl
    · exact ⟨Ne.symm (by tauto), Ne.symm (by tauto), Ne.symm (by tauto)⟩
    · exact ⟨Ne.symm (by tauto), Ne.symm (by tauto), Ne.symm (by tauto)⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hexcluded,
      Finset.card_pair_eq_two_iff.mpr hst]
    omega

private theorem no_five_colouring {k : ℕ} {c : TotalColouring arc k}
    (hk : k ≤ 5) (hconn : TotalRainbowConnected c) : False := by
  have p0214 := forced_rainbow hconn hk (u := 0) (v := 4) (a := 2) (b := 1) rfl (by decide)
  have p0236 := forced_rainbow hconn hk (u := 0) (v := 6) (a := 2) (b := 3) rfl (by decide)
  have p0257 := forced_rainbow hconn hk (u := 0) (v := 7) (a := 2) (b := 5) rfl (by decide)
  have p1436 := forced_rainbow hconn hk (u := 1) (v := 6) (a := 4) (b := 3) rfl (by decide)
  have p1457 := forced_rainbow hconn hk (u := 1) (v := 7) (a := 4) (b := 5) rfl (by decide)
  have p3657 := forced_rainbow hconn hk (u := 3) (v := 7) (a := 6) (b := 5) rfl (by decide)
  let a := c.arc 0 2 (by decide)
  let b := c.vertex 2
  let x := c.arc 1 4 (by decide)
  let s := c.vertex 3
  let t := c.arc 3 6 (by decide)
  let u := c.vertex 5
  let v := c.arc 5 7 (by decide)
  change [a, b, c.arc 2 1 (by decide), c.vertex 1, x].Nodup at p0214
  change [a, b, c.arc 2 3 (by decide), s, t].Nodup at p0236
  change [a, b, c.arc 2 5 (by decide), u, v].Nodup at p0257
  change [x, c.vertex 4, c.arc 4 3 (by decide), s, t].Nodup at p1436
  change [x, c.vertex 4, c.arc 4 5 (by decide), u, v].Nodup at p1457
  change [t, c.vertex 6, c.arc 6 5 (by decide), u, v].Nodup at p3657
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or, not_false_eq_true, and_true] at p0214 p0236 p0257 p1436 p1457 p3657
  have hs : [a, b, x, s, t].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, and_true]
    tauto
  have hu : [a, b, x, u, v].Nodup := by
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, and_true]
    tauto
  have hsets : ({s, t} : Finset (Fin k)) = {u, v} :=
    (pair_eq_remaining hk hs).trans (pair_eq_remaining hk hu).symm
  have ht : t ∈ ({s, t} : Finset (Fin k)) := by simp
  rw [hsets] at ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  exact ht.elim (by tauto) (by tauto)

private theorem ordinary_of_strong {V : Type*} {R : V → V → Prop} {k : ℕ}
    {c : TotalColouring R k} (h : StronglyTotalRainbowConnected c) : TotalRainbowConnected c :=
  fun u v => (h u v).imp fun _ hp => hp.1

private theorem tournament_eight :
    IsTournament arc ∧ (∀ u v, Nonempty (DirectedPath arc u v)) ∧
      totalRainbowConnectionNumber arc = 6 ∧ strongTotalRainbowConnectionNumber arc = 6 := by
  have hlower (k : ℕ) (c : TotalColouring arc k) (hc : TotalRainbowConnected c) : 6 ≤ k := by
    by_contra h
    exact no_five_colouring (by omega) hc
  have hord : IsLeast {k | ∃ c : TotalColouring arc k, TotalRainbowConnected c} 6 := by
    refine ⟨⟨sixColouring, ordinary_of_strong sixStronglyConnected⟩, ?_⟩
    rintro k ⟨c, hc⟩
    exact hlower k c hc
  have hstrong : IsLeast {k | ∃ c : TotalColouring arc k, StronglyTotalRainbowConnected c} 6 := by
    refine ⟨⟨sixColouring, sixStronglyConnected⟩, ?_⟩
    rintro k ⟨c, hc⟩
    exact hlower k c (ordinary_of_strong hc)
  exact ⟨tournament, fun u v => ⟨witness u v⟩, hord.csInf_eq, hstrong.csInf_eq⟩

/-- The same order-eight tournament and even value six witness both existential clauses. -/
theorem result :
    ∃ (n k : ℕ) (R : Fin n → Fin n → Prop),
      n = 8 ∧ k = 6 ∧ 4 ≤ k ∧ k ≤ 2 * n - 4 ∧ Even k ∧ IsTournament R ∧
        (∀ u v, Nonempty (DirectedPath R u v)) ∧
        totalRainbowConnectionNumber R = k ∧ strongTotalRainbowConnectionNumber R = k := by
  exact ⟨8, 6, arc, rfl, rfl, by decide, by decide, ⟨3, rfl⟩, tournament_eight⟩

end D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix
