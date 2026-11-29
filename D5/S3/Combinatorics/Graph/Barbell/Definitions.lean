/- GID: D5/S3/Combinatorics/Graph/Barbell/Definitions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Barbell/Definitions
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Native graph and finite candidate definitions for equal-clique barbells. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
import OmegaBuild.Commands

/-! Native barbells and the finite family of arithmetic label sets. -/

compile_only_with_mathlib

@[expose] public section

namespace AlsinaiAhmed.Barbell

open SimpleGraph SimpleGraph.Walk

/-- The nonattachment vertices of the left clique, the bridge, and the nonattachment vertices
of the right clique, respectively. -/
abbrev Vertex (d L : ℕ) := Fin d ⊕ (Fin (L + 1) ⊕ Fin d)

/-- The two cliques have order `d + 1` and are joined by a bridge of `L` edges. -/
def barbell (d L : ℕ) : SimpleGraph (Vertex d L) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl _, .inr (.inl j) | .inr (.inl j), .inl _ => j.val = 0
    | .inr (.inl i), .inr (.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inr (.inr _), .inr (.inl j) | .inr (.inl j), .inr (.inr _) => j.val = L
    | .inr (.inr a), .inr (.inr b) => a ≠ b
    | _, _ => False
  symm.symm := by
    rintro (a | a | a) (b | b | b) <;>
      first | exact fun h => h | exact Ne.symm | exact Or.symm
  loopless.irrefl := by
    rintro (a | a | a)
    · exact fun h => h rfl
    · change ¬ (a.val + 1 = a.val ∨ a.val + 1 = a.val)
      omega
    · exact fun h => h rfl

/-- Edge lengths of native simple walks between the two vertices. -/
def pathLengths {d L : ℕ} (x y : Vertex d L) : Set ℕ :=
  {r | ∃ p : (barbell d L).Walk x y, p.IsPath ∧ p.length = r}

/-- The greatest native simple-walk length between the two vertices. -/
noncomputable def detourDistance {d L : ℕ} (x y : Vertex d L) : ℕ :=
  sSup (pathLengths x y)

/-- A nonempty proper set whose distinct vertices have different detour distances
from every outside vertex. -/
def IsDDD {d L : ℕ} (S : Finset (Vertex d L)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      detourDistance w x ≠ detourDistance w y

/-- The orders of detour different-distance sets maximal under inclusion. -/
def maximalOrders (d L : ℕ) : Set ℕ :=
  {r | ∃ S : Finset (Vertex d L), Maximal IsDDD S ∧ S.card = r}

/-- The bridge index, with left and right nonattachment vertices clamped to the attachments. -/
def position {d L : ℕ} : Vertex d L → Fin (L + 1)
  | .inl _ => 0
  | .inr (.inl i) => i
  | .inr (.inr _) => Fin.last L

/-- Whether the vertex is a nonattachment vertex of the left clique. -/
def onLeft {d L : ℕ} : Vertex d L → Bool
  | .inl _ => true
  | .inr _ => false

/-- Whether the vertex is a nonattachment vertex of the right clique. -/
def onRight {d L : ℕ} : Vertex d L → Bool
  | .inr (.inr _) => true
  | _ => false

/-- The five distance cases are given by the clamped bridge displacement and a contribution
of `d` from each clique having a nonattachment endpoint. -/
def detourFormula {d L : ℕ} (x y : Vertex d L) : ℕ :=
  if x = y then 0 else
    (max (position x) (position y)).val - (min (position x) (position y)).val +
      (if onLeft x || onLeft y then d else 0) + (if onRight x || onRight y then d else 0)

/-- The empty set, singletons, and positive odd-step progressions in the bridge interval. -/
def bridgePointSets (L : ℕ) : Finset (Finset ℕ) :=
  let starts := Finset.range (L + 1)
  let indices := starts.product (starts.product starts)
  insert ∅ ((starts.image fun a => {a}) ∪
    ((indices.filter fun t =>
        t.2.1 % 2 = 1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 * t.2.2 ≤ L).image
      fun t => (Finset.range (t.2.2 + 1)).image fun i => t.1 + t.2.1 * i))

/-- A bridge set with the selected side labels adjoined. -/
def withSides (d L : ℕ) (T : Finset ℕ) (left right : Bool) : Finset ℤ :=
  (T.image fun i : ℕ => (i : ℤ)) ∪
    (if left then {-(d : ℤ)} else ∅) ∪
    (if right then {(L : ℤ) + d} else ∅)

/-- The two side labels and all integer bridge coordinates. -/
def labels (d L : ℕ) : Finset ℤ :=
  insert (-(d : ℤ)) (insert ((L : ℤ) + d) (Finset.Icc 0 (L : ℤ)))

/-- Nonemptiness, the two endpoint exclusions, and closure under integral bridge midpoints. -/
def admissible (d L : ℕ) (S : Finset ℤ) : Prop :=
  S.Nonempty ∧
  (-(d : ℤ) ∈ S → 0 ∉ S) ∧
  ((L : ℤ) + d ∈ S → (L : ℤ) ∉ S) ∧
  ∀ x ∈ labels d L, ∀ y ∈ labels d L,
    x ∈ S → y ∈ S → ∀ k ∈ Finset.Icc (0 : ℤ) L, 2 * k = x + y → k ∈ S

/-- The arithmetic tests quantify over finite sets of labels and midpoints. -/
instance admissibleDecidable (d L : ℕ) : DecidablePred (admissible d L) := by
  intro S
  unfold admissible
  infer_instance

/-- All generated label sets satisfying the arithmetic admissibility conditions. -/
def candidates (d L : ℕ) : Finset (Finset ℤ) :=
  ((bridgePointSets L).biUnion fun T =>
    {withSides d L T false false, withSides d L T false true,
     withSides d L T true false, withSides d L T true true}).filter (admissible d L)

/-- The admissible candidates with no strict candidate superset. -/
def maximalCandidates (d L : ℕ) : Finset (Finset ℤ) :=
  (candidates d L).filter fun S =>
    ((candidates d L).filter fun T => S ⊆ T ∧ S ≠ T) = ∅

/-- Cardinalities of inclusion-maximal arithmetic candidates. -/
def candidateOrders (d L : ℕ) : Finset ℕ :=
  (maximalCandidates d L).image Finset.card

/-- Minimum of the finite order set, with zero as the default for an empty order set. -/
def arithmeticNumber (d L : ℕ) : ℕ :=
  if h : (candidateOrders d L).Nonempty then (candidateOrders d L).min' h else 0

/-- Bridge coordinates and the two integer labels for nonattachment clique vertices. -/
def label {d L : ℕ} : Vertex d L → ℤ
  | .inl _ => -(d : ℤ)
  | .inr (.inl i) => (i.val : ℤ)
  | .inr (.inr _) => (L : ℤ) + d

end AlsinaiAhmed.Barbell
