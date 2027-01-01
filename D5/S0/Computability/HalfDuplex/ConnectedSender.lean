/- GID: D5/S0/Computability/HalfDuplex/ConnectedSender
   generality: G
   mirror-B: D5/B/S0/Computability/HalfDuplex/ConnectedSender
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly one sender on reachable pairs gives independent Boolean choices on active connected components. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.HalfDuplex.ConnectedSender

variable {X Y : Type} (R : X → Y → Prop)

/-- Only views that occur in some admissible pair are counted. -/
def LeftView := {x : X // ∃ y : Y, R x y}
def RightView := {y : Y // ∃ x : X, R x y}
abbrev View := LeftView R ⊕ RightView R

/-- Edge relation of simultaneous reachability between active views. -/
def across : View R → View R → Prop
  | .inl x, .inr y => R x.val y.val
  | _, _ => False

/-- The bipartite graph of jointly reachable private views. -/
def graph : SimpleGraph (View R) := SimpleGraph.fromRel (across R)

abbrev Component := (graph R).ConnectedComponent

/-- Each Boolean denotes a common direction, true for Alice and false for Bob.
The local send bit is complemented on the Bob side. -/
def send (d : View R → Bool) : View R → Bool
  | .inl x => d (.inl x)
  | .inr y => !(d (.inr y))

/-- Exactly one actual send bit is true for every jointly reachable pair. -/
def OneSender (d : View R → Bool) : Prop :=
  ∀ (x : LeftView R) (y : RightView R), R x.val y.val →
    send R d (.inl x) ≠ send R d (.inr y)

abbrev Valid := {d : View R → Bool // OneSender R d}

private theorem edge_iff (u v : View R) :
    (graph R).Adj u v ↔ across R u v ∨ across R v u := by
  rw [graph, SimpleGraph.fromRel_adj]
  refine ⟨And.right, ?_⟩
  intro h
  refine ⟨?_, h⟩
  intro he
  subst v
  cases u <;> simp [across] at h

private theorem neq_not_iff_eq (a b : Bool) : (a ≠ !b) ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem edge_eq_iff (d : View R → Bool) :
    OneSender R d ↔ ∀ u v : View R, (graph R).Adj u v → d u = d v := by
  constructor
  · intro h u v e
    have he := (edge_iff R u v).mp e
    cases u with
    | inl x =>
      cases v with
      | inl y => simp [across] at he
      | inr y =>
        have r : R x.val y.val := by simpa [across] using he
        exact (neq_not_iff_eq _ _).mp (h x y r)
    | inr y =>
      cases v with
      | inl x =>
        have r : R x.val y.val := by simpa [across] using he
        exact ((neq_not_iff_eq _ _).mp (h x y r)).symm
      | inr z => simp [across] at he
  · intro h x y r
    have e : (graph R).Adj (.inl x) (.inr y) :=
      (edge_iff R _ _).mpr (Or.inl r)
    exact (neq_not_iff_eq _ _).mpr (h _ _ e)

private theorem same_on_walk (d : View R → Bool) (h : OneSender R d)
    {u v : View R} (w : (graph R).Walk u v) : d u = d v := by
  induction w with
  | nil => rfl
  | cons e _ ih => exact ((edge_eq_iff R d).mp h _ _ e).trans ih

/-- Valid one-sender assignments are exactly arbitrary Boolean choices for
each connected component of the active bipartite graph. -/
private def validEquiv : Valid R ≃ (Component R → Bool) where
  toFun d := Quot.lift d.val (fun _ _ ⟨w⟩ => same_on_walk R d.val d.property w)
  invFun f := ⟨fun v => f ((graph R).connectedComponentMk v),
    (edge_eq_iff R _).mpr fun _ _ e =>
      congrArg f (SimpleGraph.ConnectedComponent.sound e.reachable)⟩
  left_inv _d := Subtype.ext (funext fun _ => rfl)
  right_inv _f := funext fun c => Quot.inductionOn c (fun _ => rfl)

/-- Two active views must agree in every valid assignment exactly when they
are connected. The converse constructs a separating component choice. -/
theorem forced_same_iff (u v : View R) :
    (∀ d : Valid R, d.val u = d.val v) ↔ (graph R).Reachable u v := by
  constructor
  · intro h
    by_contra hn
    classical
    let f : Component R → Bool := fun c =>
      if c = (graph R).connectedComponentMk u then true else false
    have neq : (graph R).connectedComponentMk v ≠ (graph R).connectedComponentMk u := by
      intro he
      exact hn (SimpleGraph.ConnectedComponent.exact he.symm)
    have hh := h ((validEquiv R).symm f)
    change f ((graph R).connectedComponentMk u) =
      f ((graph R).connectedComponentMk v) at hh
    simp [f, neq] at hh
  · intro h d
    obtain ⟨w⟩ := h
    exact same_on_walk R d.val d.property w

/-- Literal pairs of local Boolean send functions, without direction relabeling. -/
def LocalActions := {ab : (LeftView R → Bool) × (RightView R → Bool) //
  ∀ x y, R x.val y.val → ab.1 x ≠ ab.2 y}

private def actionsRelabel : LocalActions R ≃ Valid R where
  toFun ab := ⟨Sum.elim ab.val.1 (fun y => !(ab.val.2 y)), by
    intro x y h
    simpa [send] using ab.property x y h⟩
  invFun d := ⟨(fun x => send R d.val (.inl x), fun y => send R d.val (.inr y)),
    d.property⟩
  left_inv ab := by
    apply Subtype.ext
    apply Prod.ext
    · funext x
      rfl
    · funext y
      simp [send]
  right_inv d := by
    apply Subtype.ext
    funext v
    cases v <;> simp [send]

/-- A component choice bijectively determines the actual local send functions. -/
def localActionsEquiv : LocalActions R ≃ (Component R → Bool) :=
  (actionsRelabel R).trans (validEquiv R)

/-- Counting assignments on active views, with the empty graph included. -/
private theorem card_valid [Finite X] [Finite Y] :
    Nat.card (Valid R) = 2 ^ Nat.card (Component R) := by
  classical
  let _ : Finite (LeftView R) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Finite (RightView R) := Finite.of_injective Subtype.val Subtype.val_injective
  let _ : Fintype (LeftView R) := Fintype.ofFinite _
  let _ : Fintype (RightView R) := Fintype.ofFinite _
  let _ : Fintype (View R) := by
    change Fintype (LeftView R ⊕ RightView R)
    infer_instance
  let _ : Fintype (Component R) := Fintype.ofFinite _
  let _ : Fintype (Valid R) := Fintype.ofEquiv _ (validEquiv R).symm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr (validEquiv R), Fintype.card_fun]
  rfl

/-- The number of actual exactly-one-sender action pairs is two to the
number of nonempty reachability components. -/
theorem card_localActions [Finite X] [Finite Y] :
    Nat.card (LocalActions R) = 2 ^ Nat.card (Component R) :=
  (Nat.card_congr (actionsRelabel R)).trans (card_valid R)

/-- Three of the four possible pairs, forming a connected path. -/
def threePairs (x y : Bool) : Prop := x = false ∨ y = true

/-- Deleting the bridge leaves two disconnected edges. -/
def diagonalPairs (x y : Bool) : Prop := x = y

private def threeLeft (x : Bool) : LeftView threePairs :=
  ⟨x, ⟨true, Or.inr rfl⟩⟩

private def threeRight (y : Bool) : RightView threePairs :=
  ⟨y, ⟨false, Or.inl rfl⟩⟩

private def diagLeft (x : Bool) : LeftView diagonalPairs :=
  ⟨x, ⟨x, rfl⟩⟩

private def diagRight (y : Bool) : RightView diagonalPairs :=
  ⟨y, ⟨y, rfl⟩⟩

/-- On the three-edge support every two active views agree, although the
fourth pair is missing. -/
theorem three_pairs_uniform (d : Valid threePairs) (u v : View threePairs) :
    d.val u = d.val v := by
  have he := (edge_eq_iff threePairs d.val).mp d.property
  have hL : ∀ x : LeftView threePairs,
      d.val (.inl x) = d.val (.inl (threeLeft false)) := by
    intro x
    have h₁ := he (.inl x) (.inr (threeRight true))
      ((edge_iff threePairs _ _).mpr (Or.inl (Or.inr rfl)))
    have h₂ := he (.inl (threeLeft false)) (.inr (threeRight true))
      ((edge_iff threePairs _ _).mpr (Or.inl (Or.inr rfl)))
    exact h₁.trans h₂.symm
  have hR : ∀ y : RightView threePairs,
      d.val (.inr y) = d.val (.inl (threeLeft false)) := by
    intro y
    exact (he (.inl (threeLeft false)) (.inr y)
      ((edge_iff threePairs _ _).mpr (Or.inl (Or.inl rfl)))).symm
  have hall : ∀ w : View threePairs,
      d.val w = d.val (.inl (threeLeft false)) := by
    intro w
    cases w with
    | inl x => exact hL x
    | inr y => exact hR y
  exact (hall u).trans (hall v).symm

/-- Removing just the cross edge permits opposite speakers on two pairs. -/
theorem diagonal_pairs_nonuniform :
    ∃ d : Valid diagonalPairs,
      d.val (.inl (diagLeft false)) ≠ d.val (.inl (diagLeft true)) := by
  let d : View diagonalPairs → Bool
    | .inl x => x.val
    | .inr y => y.val
  have hd : OneSender diagonalPairs d := by
    intro x y r
    apply (neq_not_iff_eq _ _).mpr
    exact r
  refine ⟨⟨d, hd⟩, ?_⟩
  change false ≠ true
  decide

#print axioms three_pairs_uniform
#print axioms diagonal_pairs_nonuniform

#print axioms localActionsEquiv
#print axioms card_localActions
#print axioms validEquiv
#print axioms forced_same_iff
#print axioms card_valid

end D5.S0.Computability.HalfDuplex.ConnectedSender
