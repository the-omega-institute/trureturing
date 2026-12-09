/- GID: D5/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Tournaments/TotalRainbowConnectionSix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Both total rainbow connection numbers are six on a tournament of every order at least eight. -/

import D5.S3.ConceptDynamics.GraphIrregularity.LinkIrregularTournamentExistence
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Chain
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-! An unbounded family for both clauses of Problem 20 of Lei, Liu, Magnant and Shi
(arXiv:1701.04283v2). A transitive replacement lifts rainbow geodesics between
distinct fibres and preserves the six forced paths used in the palette obstruction. -/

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

/-- The three possible forms of an arc sequence strictly shorter than a length at most three. -/
private abbrev Shorter (u v : Vertex) (n : ℕ) : Prop :=
  (0 < n ∧ u = v) ∨
    (1 < n ∧ arc u v) ∨
    (2 < n ∧ ∃ w : Vertex, arc u w ∧ arc w v)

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

private theorem witnessGeodesic {u v : Vertex} {p : DirectedPath arc u v}
    (hnoShorter : p.val.length ≤ 3 ∧ ¬ Shorter u v p.val.length) : IsGeodesic p := by
  intro q
  apply Nat.le_of_not_gt
  intro hshort
  exact hnoShorter.2 (shorter_of_length q.property hshort hnoShorter.1)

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

private theorem ordinary_of_strong {V : Type*} {R : V → V → Prop} {k : ℕ}
    {c : TotalColouring R k} (h : StronglyTotalRainbowConnected c) : TotalRainbowConnected c :=
  fun u v => (h u v).imp fun _ hp => hp.1

namespace TransitiveReplacement

/-- The old vertices below seven and a nonempty ordered fibre over seven. -/
abbrev FamilyVertex (m : ℕ) := Fin 7 ⊕ Fin (m + 1)

private def baseVertex (a : Fin 7) : Vertex := ⟨a.val, Nat.lt_trans a.isLt (by decide)⟩

private theorem baseVertex_ne_seven (a : Fin 7) : baseVertex a ≠ 7 := by
  intro h
  have he : a.val = 7 := congrArg (fun x : Vertex => x.val) h
  exact (Nat.ne_of_lt a.isLt) he

private theorem baseVertex_injective : Function.Injective baseVertex :=
  fun _ _ h => Fin.ext (congrArg (fun x : Vertex => x.val) h)

private def project {m : ℕ} : FamilyVertex m → Vertex
  | Sum.inl a => baseVertex a
  | Sum.inr _ => 7

private def embed {m : ℕ} (i : Fin (m + 1)) (a : Vertex) : FamilyVertex m :=
  if h : a.val < 7 then Sum.inl ⟨a.val, h⟩ else Sum.inr i

@[simp] private theorem embed_baseVertex {m : ℕ} (i : Fin (m + 1)) (a : Fin 7) :
    embed i (baseVertex a) = (Sum.inl a : FamilyVertex m) := by
  unfold embed
  split
  · rfl
  · rename_i h
    exact (h a.isLt).elim

@[simp] private theorem embed_seven {m : ℕ} (i : Fin (m + 1)) :
    embed i 7 = (Sum.inr i : FamilyVertex m) := rfl

@[simp] private theorem project_embed {m : ℕ} (i : Fin (m + 1)) (a : Vertex) :
    project (embed i a) = a := by
  by_cases h : a.val < 7
  · simpa only [embed, dite_eq_left h, project] using
      (show baseVertex ⟨a.val, h⟩ = a from Fin.ext rfl)
  · simp only [embed, dite_eq_right h, project]
    apply Fin.ext
    have ha := a.isLt
    change 7 = a.val
    omega

private theorem embed_project_of_ne_seven {m : ℕ} (i : Fin (m + 1))
    {x : FamilyVertex m} (hx : project x ≠ 7) : embed i (project x) = x := by
  cases x with
  | inl a => exact embed_baseVertex i a
  | inr j => exact (hx rfl).elim

def familyArc {m : ℕ} (x y : FamilyVertex m) : Prop :=
  match x, y with
  | .inr i, .inr j => i < j
  | _, _ => arc (project x) (project y)

private theorem familyTournament (m : ℕ) (hbase : IsTournament arc) :
    IsTournament (familyArc (m := m)) := by
  constructor
  · rintro (a | i)
    · exact hbase.1 (baseVertex a)
    · exact lt_irrefl i
  · intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hbase.2 _ _ (fun h => hxy (congrArg Sum.inl (baseVertex_injective h)))
      | inr j => exact hbase.2 _ _ (baseVertex_ne_seven a)
    | inr i =>
      cases y with
      | inl b => exact hbase.2 _ _ (baseVertex_ne_seven b).symm
      | inr j =>
        change Xor (i < j) (j < i)
        rw [xor_iff_or_and_not_and]
        exact ⟨lt_or_gt_of_ne (fun h => hxy (congrArg Sum.inr h)),
          fun h => (lt_asymm h.1) h.2⟩

private theorem projectStep {m : ℕ} (x y : FamilyVertex m) (h : familyArc x y) :
    project x = project y ∨ arc (project x) (project y) := by
  cases x <;> cases y
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl rfl

private theorem embedArc {m : ℕ} (i : Fin (m + 1)) (hbase : IsTournament arc)
    (a b : Vertex) (h : arc a b) : familyArc (embed i a) (embed i b) := by
  have liftStep (x y : FamilyVertex m) (hab : arc (project x) (project y)) : familyArc x y := by
    cases x <;> cases y
    · exact hab
    · exact hab
    · exact hab
    · exact (hbase.1 7 hab).elim
  apply liftStep
  simpa only [project_embed] using h

/-- Delete repetitions from a walk whose projected steps are either stationary
or arcs, retaining a sublist with the original endpoints. -/
private theorem compressChain {V : Type*} {R : V → V → Prop} {u v : V}
    (tail : List V) (hc : (u :: tail).IsChain (fun a b => a = b ∨ R a b))
    (hv : (u :: tail).getLast? = some v) :
    ∃ q : DirectedPath R u v, List.Sublist (u :: q.val) (u :: tail) := by
  classical
  induction tail generalizing u with
  | nil =>
      have huv : u = v := by simpa using hv
      subst v
      exact ⟨⟨[], List.IsChain.singleton _, by simp, rfl⟩, List.Sublist.refl _⟩
  | cons a tail ih =>
      obtain ⟨hstep, hchain⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨q, hsub⟩ := @ih a hchain (by simpa only [List.getLast?_cons_cons] using hv)
      by_cases hu : u ∈ a :: q.val
      · obtain ⟨before, after, hsplit⟩ := List.append_of_mem hu
        have hq := q.property
        change (a :: q.val).IsChain R ∧ (a :: q.val).Nodup ∧
          (a :: q.val).getLast? = some v at hq
        rw [hsplit] at hq hsub
        refine ⟨⟨after, ?_⟩, ((List.sublist_append_right before (u :: after)).trans hsub).cons u⟩
        exact ⟨(List.isChain_split.mp hq.1).2,
          (List.nodup_append.mp hq.2.1).2.1,
          by simpa only [List.getLast?_append_cons] using hq.2.2⟩
      · have hua : u ≠ a := fun e => hu (by simp [e])
        exact ⟨⟨a :: q.val, List.isChain_cons_cons.mpr ⟨hstep.resolve_left hua, q.property.1⟩,
          List.nodup_cons.mpr ⟨hu, q.property.2.1⟩,
          by simpa only [List.getLast?_cons_cons] using q.property.2.2⟩, hsub.cons_cons u⟩

/-- Projecting and compressing a path can only delete vertices. -/
private theorem projectPath {m : ℕ} {x y : FamilyVertex m} (p : DirectedPath familyArc x y) :
    ∃ q : DirectedPath arc (project x) (project y),
      List.Sublist (project x :: q.val) ((x :: p.val).map project) := by
  apply compressChain (p.val.map project)
  · exact List.isChain_cons_map_of_isChain_cons project projectStep p.property.1
  · change ((x :: p.val).map project).getLast? = some (project y)
    simp only [List.getLast?_map, p.property.2.2, Option.map_some]

private theorem projectPathAt {m : ℕ} {x y : FamilyVertex m} {u v : Vertex}
    (p : DirectedPath familyArc x y) (hu : project x = u) (hv : project y = v) :
    ∃ q : DirectedPath arc u v, List.Sublist (u :: q.val) ((x :: p.val).map project) := by
  subst u
  subst v
  exact projectPath p

private def mapPath {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}
    (f : V → W) (hf : Function.Injective f) (harc : ∀ a b, R a b → S (f a) (f b))
    {u v : V} (p : DirectedPath R u v) : DirectedPath S (f u) (f v) :=
  ⟨p.val.map f, List.isChain_cons_map_of_isChain_cons f harc p.property.1,
    p.property.2.1.map hf, by
      change ((u :: p.val).map f).getLast? = some (f v)
      simp only [List.getLast?_map, p.property.2.2, Option.map_some]⟩

private theorem pathColours_map {V W : Type*} {R : V → V → Prop} {S : W → W → Prop}
    {k : ℕ} (c : TotalColouring R k) (d : TotalColouring S k)
    (f : V → W) (harc : ∀ a b, R a b → S (f a) (f b))
    (hv : ∀ a, d.vertex (f a) = c.vertex a)
    (he : ∀ a b (h : R a b), d.arc (f a) (f b) (harc a b h) = c.arc a b h)
    (u : V) (tail : List V) (h : (u :: tail).IsChain R) :
    pathColours d (f u) (tail.map f) (List.isChain_cons_map_of_isChain_cons f harc h) =
      pathColours c u tail h := by
  induction tail generalizing u with
  | nil => rfl
  | cons a rest ih =>
      cases rest with
      | nil =>
          have ha := List.isChain_pair.mp h
          simpa only [List.map_cons, List.map_nil, pathColours] using
            congrArg (fun colour => [colour]) (he u a ha)
      | cons b rest =>
          have hstep := List.isChain_cons_cons.mp h
          simp only [List.map_cons, pathColours]
          rw [← he u a hstep.1, ← hv a]
          exact congrArg
            (fun colours => d.arc (f u) (f a) (harc u a hstep.1) :: d.vertex (f a) :: colours)
            (ih a hstep.2)

private def liftPath {m : ℕ} (i : Fin (m + 1)) (hbase : IsTournament arc)
    {u v : Vertex} (p : DirectedPath arc u v) : DirectedPath familyArc (embed i u) (embed i v) :=
  mapPath (embed i) (show Function.LeftInverse project (embed i) from project_embed i).injective
    (embedArc i hbase) p

@[simp] private theorem liftPath_length {m : ℕ} (i : Fin (m + 1)) (hbase : IsTournament arc)
    {u v : Vertex} (p : DirectedPath arc u v) : (liftPath i hbase p).val.length = p.val.length :=
  List.length_map (as := p.val) (embed i)

private theorem liftGeodesic {m : ℕ} (i : Fin (m + 1)) (hbase : IsTournament arc)
    {u v : Vertex} {p : DirectedPath arc u v} (hp : IsGeodesic p) :
    IsGeodesic (liftPath i hbase p) := by
  intro q
  obtain ⟨r, hsub⟩ := projectPathAt q (project_embed i u) (project_embed i v)
  rw [liftPath_length]
  exact (hp r).trans (by simpa only [List.length_map, List.length_cons, Nat.add_le_add_iff_right]
    using hsub.length_le)

private def extendColouring {m k : ℕ} (c : TotalColouring arc k) (inside : Fin k) :
    TotalColouring (familyArc (m := m)) k where
  vertex x := c.vertex (project x)
  arc x y h :=
    if hne : project x ≠ project y then
      c.arc (project x) (project y) ((projectStep x y h).resolve_left hne)
    else inside

private theorem liftColours {m k : ℕ} (i : Fin (m + 1)) (hbase : IsTournament arc)
    (c : TotalColouring arc k) (inside : Fin k)
    {u v : Vertex} (p : DirectedPath arc u v) :
    pathColours (extendColouring c inside) (embed i u) (liftPath i hbase p).val
        (liftPath i hbase p).property.1 = pathColours c u p.val p.property.1 := by
  apply pathColours_map c (extendColouring c inside) (embed i) (embedArc i hbase)
  · intro a
    simp [extendColouring]
  · intro a b hab
    have hne : a ≠ b := by
      intro heq
      subst b
      exact hbase.1 a hab
    have hproj : project (embed i a) ≠ project (embed i b) := by
      simpa only [project_embed] using hne
    have htransport (a' b' : Vertex) (ha' : a' = a) (hb' : b' = b) (h' : arc a' b') :
        c.arc a' b' h' = c.arc a b hab := by
      subst a'
      subst b'
      rfl
    simp only [extendColouring, dite_eq_left hproj]
    exact htransport _ _ (project_embed i a) (project_embed i b) _

private def zeroPath {V : Type*} (R : V → V → Prop) (u : V) : DirectedPath R u u :=
  ⟨[], List.IsChain.singleton _, by simp, rfl⟩

private def oneArc {V : Type*} {R : V → V → Prop} {u v : V} (hne : u ≠ v) (h : R u v) :
    DirectedPath R u v :=
  ⟨[v], List.isChain_pair.mpr h, by simp [hne], rfl⟩

private theorem getLast_of_tail_nil {V : Type*} {R : V → V → Prop} {u v : V}
    {p : DirectedPath R u v} (h : p.val = []) : u = v := by
  have hp := p.property.2.2
  rw [h] at hp
  simpa using hp

private def descendingPath {m : ℕ} {i j : Fin (m + 1)} (hij : j < i)
    (h72 : arc 7 2) (h25 : arc 2 5) (h57 : arc 5 7) :
    DirectedPath familyArc (Sum.inr i) (Sum.inr j) :=
  ⟨[.inl 2, .inl 5, .inr j],
    List.isChain_cons_cons.mpr ⟨h72, List.isChain_cons_cons.mpr ⟨h25,
      List.isChain_pair.mpr h57⟩⟩,
    by
      have hne : (2 : Fin 7) ≠ 5 := by decide
      simp [List.nodup_cons, ne_of_gt hij, hne], rfl⟩

private theorem descendingGeodesic {m : ℕ} {i j : Fin (m + 1)} (hij : j < i)
    (hbase : IsTournament arc) (h72 : arc 7 2) (h25 : arc 2 5) (h57 : arc 5 7) :
    IsGeodesic (descendingPath hij h72 h25 h57) := by
  intro q
  rcases ht : q.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · exact ((ne_of_gt hij) (Sum.inr.inj (getLast_of_tail_nil (p := q) ht))).elim
  · have hp := q.property
    change ValidPath familyArc (Sum.inr i) (Sum.inr j) q.val at hp
    rw [ht] at hp
    have ha : a = Sum.inr j := by simpa using hp.2.2
    subst a
    have hstep : familyArc (Sum.inr i : FamilyVertex m) (Sum.inr j) :=
      List.isChain_pair.mp hp.1
    exact (lt_asymm hij hstep).elim
  · have hp := q.property
    change ValidPath familyArc (Sum.inr i) (Sum.inr j) q.val at hp
    rw [ht] at hp
    have hb : b = Sum.inr j := by simpa using hp.2.2
    subst b
    obtain ⟨ha, hab⟩ := List.isChain_cons_cons.mp hp.1
    have hj := List.isChain_pair.mp hab
    cases a with
    | inl a =>
        exact (((xor_iff_or_and_not_and _ _).mp
          (hbase.2 7 (baseVertex a) (baseVertex_ne_seven a).symm)).2 ⟨ha, hj⟩).elim
    | inr a => exact ((lt_asymm hij) (lt_trans (show i < a from ha) (show a < j from hj))).elim
  · simp [descendingPath]

/-- Lift base rainbow geodesics and handle the remaining pairs inside the fibre. -/
private theorem geodesicRange (m : ℕ) (hbase : IsTournament arc)
    (c : TotalColouring arc 6) (witness : ∀ u v, DirectedPath arc u v)
    (h72 : arc 7 2) (h25 : arc 2 5) (h57 : arc 5 7)
    (hdesc : [c.arc 7 2 h72, c.vertex 2, c.arc 2 5 h25, c.vertex 5, c.arc 5 7 h57].Nodup)
    (hrainbow : ∀ u v, IsTotalRainbow c (witness u v))
    (hgeo : ∀ u v, IsGeodesic (witness u v)) :
    StronglyTotalRainbowConnected (extendColouring (m := m) c 0) := by
  have hlift (i : Fin (m + 1)) (u v : Vertex) {x y : FamilyVertex m}
      (hx : embed i u = x) (hy : embed i v = y) :
      ∃ p : DirectedPath familyArc x y,
        IsTotalRainbow (extendColouring c 0) p ∧ IsGeodesic p := by
    subst x
    subst y
    refine ⟨liftPath i hbase (witness u v), ?_, liftGeodesic i hbase (hgeo u v)⟩
    unfold IsTotalRainbow
    rw [liftColours i hbase]
    exact hrainbow u v
  intro x y
  cases x with
  | inl a =>
      cases y with
      | inl b => exact hlift 0 (baseVertex a) (baseVertex b) (embed_baseVertex 0 a) (embed_baseVertex 0 b)
      | inr j => exact hlift j (baseVertex a) 7 (embed_baseVertex j a) (embed_seven j)
  | inr i =>
      cases y with
      | inl b =>
          exact hlift i 7 (baseVertex b) (embed_seven i) (embed_baseVertex i b)
      | inr j =>
          rcases lt_trichotomy i j with hij | heq | hji
          · have hne : (Sum.inr i : FamilyVertex m) ≠ Sum.inr j :=
              fun e => (ne_of_lt hij) (Sum.inr.inj e)
            refine ⟨oneArc hne hij, ?_, ?_⟩
            · simp [IsTotalRainbow, oneArc, pathColours]
            · intro q
              change 1 ≤ q.val.length
              cases ht : q.val with
              | nil => exact (hne (getLast_of_tail_nil (p := q) ht)).elim
              | cons a rest => simp
          · subst j
            exact ⟨zeroPath familyArc (Sum.inr i), by simp [IsTotalRainbow, zeroPath, pathColours],
              fun _ => Nat.zero_le _⟩
          · exact ⟨descendingPath hji h72 h25 h57, hdesc,
              descendingGeodesic hji hbase h72 h25 h57⟩

private def restrictColouring {m k : ℕ} (i : Fin (m + 1)) (hbase : IsTournament arc)
    (c : TotalColouring (familyArc (m := m)) k) : TotalColouring arc k where
  vertex a := c.vertex (embed i a)
  arc a b h := c.arc (embed i a) (embed i b) (embedArc i hbase a b h)

/-- An at-most-five-colour rainbow path for a forced pair must be its lifted
three-arc witness, provided that both interior vertices are outside the fibre. -/
private theorem forcedFamilyRainbow {m k : ℕ} (i : Fin (m + 1)) (hbase : IsTournament arc)
    {c : TotalColouring (familyArc (m := m)) k} (hk : k ≤ 5) (hc : TotalRainbowConnected c)
    {u v a b : Vertex} (w : DirectedPath arc u v) (hw : w.val = [a, b, v])
    (hgeo : IsGeodesic w) (ha : a ≠ 7) (hb : b ≠ 7)
    (hunique : ∀ x y, arc u x → arc x y → arc y v → x = a ∧ y = b) :
    IsTotalRainbow (restrictColouring i hbase c) w := by
  obtain ⟨p, hp⟩ := hc (embed i u) (embed i v)
  obtain ⟨q, hsub⟩ := projectPathAt p (project_embed i u) (project_embed i v)
  have hmin := hgeo q
  change w.val.length ≤ q.val.length at hmin
  rw [hw] at hmin
  have hle : q.val.length ≤ p.val.length := by
    simpa only [List.length_map, List.length_cons, Nat.add_le_add_iff_right] using hsub.length_le
  have hplen : p.val.length ≤ 3 := rainbow_length_le_three hk hp
  have hqlen : q.val.length = 3 := by
    simp only [List.length_cons, List.length_nil] at hmin
    omega
  have hqtail := unique_three q.property hqlen hunique
  have hfull : u :: q.val = ((embed i u) :: p.val).map project := by
    apply hsub.eq_of_length
    simp only [List.length_map, List.length_cons]
    omega
  have hmap : p.val.map project = [a, b, v] := by
    simpa only [List.map_cons, project_embed, List.cons_inj_right, hqtail] using hfull.symm
  obtain ⟨x, xs, htail, hx, hxs⟩ := List.map_eq_cons_iff.mp hmap
  obtain ⟨y, ys, hxs', hy, hys⟩ := List.map_eq_cons_iff.mp hxs
  obtain ⟨z, hys', _⟩ := List.map_eq_singleton_iff.mp hys
  have hz : z = embed i v := by
    have h := p.property.2.2
    rw [htail, hxs', hys'] at h
    simpa using h
  have hxe : x = embed i a := by
    have hxne : project x ≠ 7 := fun h => ha (hx.symm.trans h)
    simpa only [hx] using (embed_project_of_ne_seven i hxne).symm
  have hye : y = embed i b := by
    have hyne : project y ≠ 7 := fun h => hb (hy.symm.trans h)
    simpa only [hy] using (embed_project_of_ne_seven i hyne).symm
  have heq : p = liftPath i hbase w := by
    apply Subtype.ext
    change p.val = w.val.map (embed i)
    rw [htail, hxs', hys', hxe, hye, hz, hw]
    rfl
  subst p
  change (pathColours c (embed i u) _ _).Nodup at hp
  change (pathColours (restrictColouring i hbase c) u _ _).Nodup
  rw [← pathColours_map (restrictColouring i hbase c) c (embed i) (embedArc i hbase)
    (fun _ => rfl) (fun _ _ _ => rfl) u w.val w.property.1]
  exact hp

/-- The replacement at order seven plus the clone count attains both minima. -/
private theorem familySix (m : ℕ) :
    IsTournament (familyArc (m := m)) ∧
      (∀ x y : FamilyVertex m, Nonempty (DirectedPath familyArc x y)) ∧
      totalRainbowConnectionNumber (familyArc (m := m)) = 6 ∧
      strongTotalRainbowConnectionNumber (familyArc (m := m)) = 6 := by
  let matrixBound : ∀ a b, arcMatrix a b ≤ 6 := by
    intro a
    fin_cases a <;> decide
  let sixColouring : TotalColouring arc 6 :=
    { vertex := ![2, 3, 1, 5, 1, 2, 1, 0]
      arc := fun u v h => ⟨arcMatrix u v - 1, by
        have hupper := matrixBound u v
        change arcMatrix u v ≠ 0 at h
        omega⟩ }
  let witnessValid : ∀ u v, ValidPath arc u v (witnessTail u v) := by
    intro u
    fin_cases u <;> decide
  let witness (u v : Vertex) : DirectedPath arc u v := ⟨witnessTail u v, witnessValid u v⟩
  have tournament : IsTournament arc := by
    unfold IsTournament
    constructor
    · decide
    · intro u
      fin_cases u <;> decide
  have witnessRainbow : ∀ u v, IsTotalRainbow sixColouring (witness u v) := by
    unfold IsTotalRainbow
    intro u
    fin_cases u <;> decide
  have witnessNoShorter : ∀ u v,
      (witnessTail u v).length ≤ 3 ∧ ¬ Shorter u v (witnessTail u v).length := by
    intro u
    fin_cases u <;> decide
  have witnessShortest (u v : Vertex) : IsGeodesic (witness u v) :=
    witnessGeodesic (p := witness u v) (witnessNoShorter u v)
  have h72 : arc 7 2 := by decide
  have h25 : arc 2 5 := by decide
  have h57 : arc 5 7 := by decide
  have hdesc : [sixColouring.arc 7 2 h72, sixColouring.vertex 2, sixColouring.arc 2 5 h25,
      sixColouring.vertex 5, sixColouring.arc 5 7 h57].Nodup := by
    change ([0, 1, 3, 2, 5] : List (Fin 6)).Nodup
    decide
  have hstrong : StronglyTotalRainbowConnected (extendColouring (m := m) sixColouring 0) :=
    geodesicRange m tournament sixColouring witness h72 h25 h57 hdesc witnessRainbow witnessShortest
  have hlower (k : ℕ) (c : TotalColouring (familyArc (m := m)) k)
      (hc : TotalRainbowConnected c) : 6 ≤ k := by
    by_contra h
    have hk : k ≤ 5 := by omega
    let i : Fin (m + 1) := 0
    let d := restrictColouring i tournament c
    have p0214 := forcedFamilyRainbow i tournament hk hc (u := 0) (v := 4) (a := 2) (b := 1)
      (witness 0 4) rfl (witnessShortest 0 4) (by decide) (by decide) (by decide)
    have p0236 := forcedFamilyRainbow i tournament hk hc (u := 0) (v := 6) (a := 2) (b := 3)
      (witness 0 6) rfl (witnessShortest 0 6) (by decide) (by decide) (by decide)
    have p0257 := forcedFamilyRainbow i tournament hk hc (u := 0) (v := 7) (a := 2) (b := 5)
      (witness 0 7) rfl (witnessShortest 0 7) (by decide) (by decide) (by decide)
    have p1436 := forcedFamilyRainbow i tournament hk hc (u := 1) (v := 6) (a := 4) (b := 3)
      (witness 1 6) rfl (witnessShortest 1 6) (by decide) (by decide) (by decide)
    have p1457 := forcedFamilyRainbow i tournament hk hc (u := 1) (v := 7) (a := 4) (b := 5)
      (witness 1 7) rfl (witnessShortest 1 7) (by decide) (by decide) (by decide)
    have p3657 := forcedFamilyRainbow i tournament hk hc (u := 3) (v := 7) (a := 6) (b := 5)
      (witness 3 7) rfl (witnessShortest 3 7) (by decide) (by decide) (by decide)
    let a := d.arc 0 2 (by decide)
    let b := d.vertex 2
    let x := d.arc 1 4 (by decide)
    let s := d.vertex 3
    let t := d.arc 3 6 (by decide)
    let u := d.vertex 5
    let v := d.arc 5 7 h57
    change [a, b, d.arc 2 1 (by decide), d.vertex 1, x].Nodup at p0214
    change [a, b, d.arc 2 3 (by decide), s, t].Nodup at p0236
    change [a, b, d.arc 2 5 h25, u, v].Nodup at p0257
    change [x, d.vertex 4, d.arc 4 3 (by decide), s, t].Nodup at p1436
    change [x, d.vertex 4, d.arc 4 5 (by decide), u, v].Nodup at p1457
    change [t, d.vertex 6, d.arc 6 5 (by decide), u, v].Nodup at p3657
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
  have hordinaryMin :
      IsLeast {k | ∃ c : TotalColouring (familyArc (m := m)) k, TotalRainbowConnected c} 6 := by
    refine ⟨⟨_, ordinary_of_strong hstrong⟩, ?_⟩
    rintro k ⟨c, hc⟩
    exact hlower k c hc
  have hstrongMin :
      IsLeast {k | ∃ c : TotalColouring (familyArc (m := m)) k, StronglyTotalRainbowConnected c} 6 := by
    refine ⟨⟨_, hstrong⟩, ?_⟩
    rintro k ⟨c, hc⟩
    exact hlower k c (ordinary_of_strong hc)
  exact ⟨familyTournament m tournament, fun x y => (hstrong x y).nonempty,
    hordinaryMin.csInf_eq, hstrongMin.csInf_eq⟩

/-- A strongly connected tournament of each order at least eight, with both minima six. -/
theorem familyAtOrder :
    ∀ (n : ℕ), 8 ≤ n →
      ∃ R : FamilyVertex (n - 8) → FamilyVertex (n - 8) → Prop,
        Fintype.card (FamilyVertex (n - 8)) = n ∧
          IsTournament R ∧
          (∀ x y : FamilyVertex (n - 8), Nonempty (DirectedPath R x y)) ∧
          totalRainbowConnectionNumber R = 6 ∧
          strongTotalRainbowConnectionNumber R = 6 := by
  intro n hn
  refine ⟨familyArc (m := n - 8), ?_, familySix (n - 8)⟩
  simp only [FamilyVertex, Fintype.card_sum, Fintype.card_fin]
  omega

end TransitiveReplacement

end D5.S3.Combinatorics.Graph.Walks.Tournaments.TotalRainbowConnectionSix
