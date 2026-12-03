/- GID: D5/S3/Topology/StableCategory/AlternatingApexObstruction
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/AlternatingApexObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Alternating exterior contacts obstruct relative point covers of a cone. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.RelativeCoverNecessity
import D5.S3.Topology.SubdivisionCategoricalCover

/-!
# Alternating exterior contacts and relative point covers

Omega original. An exterior path with contacts in two old components must
be split by a relative point cover. Two separated paths of each colour
force such a path to lie entirely on one side, regardless of assignments.
-/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.AlternatingApexObstruction

open Relation (EqvGen)
open RelativeCoverNecessity (RelativeOrderFence)
open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover

variable {P : Type*} [PartialOrder P]

/-- A path of exterior points above the apex, with contacts in one component of
its colour and endpoint contacts in two components of the opposite colour. -/
structure ExteriorPath (E : Bool → Set P) (apex : P) (i : Bool) where
  region : Set P
  contactComponent : E i
  start : region
  finish : region
  path : EqvGen (· ≤ ·) start finish
  leftContact : E (!i)
  rightContact : E (!i)
  left_le : leftContact.val ≤ start.val
  right_le : rightContact.val ≤ finish.val
  separated : ¬ EqvGen (· ≤ ·) leftContact rightContact
  contacts : ∀ x : region, apex ≤ x.val ∧
    ∃ q : E i, q.val ≤ x.val ∧ EqvGen (· ≤ ·) contactComponent q

/-- The apex chooses at most one of two distinct contact components of its
colour. The other exterior path then joins opposite-colour components. -/
theorem no_relative_point_cover (E : Bool → Set P) (apex : P)
    (paths : ∀ i, Fin 2 → ExteriorPath E apex i)
    (separated : ∀ i, ¬ EqvGen (· ≤ ·)
      (paths i 0).contactComponent (paths i 1).contactComponent) :
    ¬ ∃ W : Bool → Set P,
      (∀ x, ∃ i, x ∈ W i) ∧ (∀ i, E i ⊆ W i) ∧
        ∀ i, RelativeOrderFence (W i) (E i) := by
  rintro ⟨W, cover, old, fences⟩
  choose last _ lands using fences
  let retract (i : Bool) : W i →o E i :=
    ⟨fun x => ⟨(last i).val x, lands i x⟩, (last i).val.monotone⟩
  let original (i : Bool) (x : E i) : W i := ⟨x.val, old i x.property⟩
  have fixes (i : Bool) (x : E i) : retract i (original i x) = x :=
    Subtype.ext ((last i).property (original i x) x.property)
  obtain ⟨i, ha⟩ := cover apex
  let tip := retract i ⟨apex, ha⟩
  have contact (k : Fin 2) (x : (paths i k).region) (hx : x.val ∈ W i) :
      EqvGen (· ≤ ·) (paths i k).contactComponent tip := by
    obtain ⟨hapex, q, hq, hpath⟩ := (paths i k).contacts x
    let y : W i := ⟨x.val, hx⟩
    have ht : tip ≤ retract i y := (retract i).monotone hapex
    have hq' : q ≤ retract i y := by
      rw [← fixes i q]
      exact (retract i).monotone (show original i q ≤ y from hq)
    exact .trans _ _ _ hpath (.trans _ _ _ (.rel _ _ hq') (.symm _ _ (.rel _ _ ht)))
  have avoids : ∃ k : Fin 2, ∀ x : (paths i k).region, x.val ∉ W i := by
    classical
    by_cases h : ∃ x : (paths i 0).region, x.val ∈ W i
    · obtain ⟨x, hx⟩ := h
      exact ⟨1, fun y hy => separated i
        (.trans _ _ _ (contact 0 x hx) (.symm _ _ (contact 1 y hy)))⟩
    · exact ⟨0, fun x hx => h ⟨x, hx⟩⟩
  obtain ⟨k, avoid⟩ := avoids
  let B := paths i k
  have lies (x : B.region) : x.val ∈ W (!i) := by
    obtain ⟨j, hj⟩ := cover x.val
    cases i <;> cases j
    · exact (avoid x hj).elim
    · exact hj
    · exact hj
    · exact (avoid x hj).elim
  let endpoint : B.region → E (!i) := fun x => retract (!i) ⟨x.val, lies x⟩
  have joined : EqvGen (· ≤ ·) (endpoint B.start) (endpoint B.finish) :=
    map_fence endpoint (fun x y h => .rel _ _ ((retract (!i)).monotone
      (show (⟨x.val, lies x⟩ : W (!i)) ≤ ⟨y.val, lies y⟩ from h))) B.path
  have left : B.leftContact ≤ endpoint B.start := by
    rw [← fixes (!i) B.leftContact]
    exact (retract (!i)).monotone B.left_le
  have right : B.rightContact ≤ endpoint B.finish := by
    rw [← fixes (!i) B.rightContact]
    exact (retract (!i)).monotone B.right_le
  exact B.separated
    (.trans _ _ _ (.rel _ _ left) (.trans _ _ _ joined (.symm _ _ (.rel _ _ right))))


section PathCone

/-- Codes for the nonempty faces of the cone on the six-edge path.
The blocks are old vertices, old edges, coned vertices, coned edges,
and the cone vertex. -/
structure PathConeFace where
  code : Fin 27
deriving DecidableEq

private def support (x : PathConeFace) : Finset (Fin 8) :=
  let k := x.code.val
  if h₁ : k < 7 then {⟨k, by omega⟩}
  else if h₂ : k < 13 then {⟨k - 7, by omega⟩, ⟨k - 6, by omega⟩}
  else if h₃ : k < 20 then {7, ⟨k - 13, by omega⟩}
  else if h₄ : k < 26 then {7, ⟨k - 20, by omega⟩, ⟨k - 19, by omega⟩}
  else {7}

private theorem support_injective : Function.Injective support := by
  have h : ∀ a b : Fin 27, support ⟨a⟩ = support ⟨b⟩ → a = b := by decide
  rintro ⟨a⟩ ⟨b⟩ hab
  cases h a b hab
  rfl

instance : PartialOrder PathConeFace := PartialOrder.lift support support_injective
instance : DecidableLE PathConeFace := fun a b =>
  inferInstanceAs (Decidable (support a ⊆ support b))

private def F (k : Fin 27) : PathConeFace := ⟨k⟩

/-- The three alternating edges assigned to a colour, with their endpoints. -/
def pathOldColour (i : Bool) : Set PathConeFace :=
  if i then {F 1, F 2, F 3, F 4, F 5, F 6, F 8, F 10, F 12}
  else {F 0, F 1, F 2, F 3, F 4, F 5, F 7, F 9, F 11}

private instance (i : Bool) : DecidablePred (· ∈ pathOldColour i) := by
  cases i <;> unfold pathOldColour <;> dsimp <;> infer_instance

private def componentNumber (i : Bool) (x : PathConeFace) : ℕ :=
  if i then
    if x = F 1 ∨ x = F 2 ∨ x = F 8 then 0
    else if x = F 3 ∨ x = F 4 ∨ x = F 10 then 1 else 2
  else
    if x = F 0 ∨ x = F 1 ∨ x = F 7 then 0
    else if x = F 2 ∨ x = F 3 ∨ x = F 9 then 1 else 2

private theorem componentNumber_eq {i : Bool} {x y : pathOldColour i}
    (h : EqvGen (· ≤ ·) x y) : componentNumber i x.val = componentNumber i y.val := by
  have preserves : ∀ (i : Bool) (a b : Fin 27), F a ∈ pathOldColour i →
      F b ∈ pathOldColour i → F a ≤ F b → componentNumber i (F a) = componentNumber i (F b) := by
    decide
  induction h with
  | rel x y h =>
      exact preserves i x.val.code y.val.code x.property y.property h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

private def pathWitness (i : Bool) (j : Fin 2) :
    ExteriorPath pathOldColour (F 26) i := by
  let k : Fin 6 := if i then if j = 0 then 1 else 3 else if j = 0 then 2 else 4
  let a : PathConeFace := F ⟨k.val, by omega⟩
  let b : PathConeFace := F ⟨k.val + 1, by omega⟩
  let e : PathConeFace := F ⟨k.val + 7, by omega⟩
  let x : PathConeFace := F ⟨k.val + 13, by omega⟩
  let y : PathConeFace := F ⟨k.val + 14, by omega⟩
  let z : PathConeFace := F ⟨k.val + 20, by omega⟩
  have ha : a ∈ pathOldColour (!i) := by cases i <;> fin_cases j <;> decide
  have hb : b ∈ pathOldColour (!i) := by cases i <;> fin_cases j <;> decide
  have he : e ∈ pathOldColour i := by cases i <;> fin_cases j <;> decide
  have ha' : a ∈ pathOldColour i := by cases i <;> fin_cases j <;> decide
  have hb' : b ∈ pathOldColour i := by cases i <;> fin_cases j <;> decide
  let R : Set PathConeFace := {u | u = x ∨ u = y ∨ u = z}
  let start : R := ⟨x, Or.inl rfl⟩
  let finish : R := ⟨y, Or.inr (Or.inl rfl)⟩
  let middle : R := ⟨z, Or.inr (Or.inr rfl)⟩
  have hxz : start ≤ middle := by
    change x ≤ z
    cases i <;> fin_cases j <;> decide
  have hyz : finish ≤ middle := by
    change y ≤ z
    cases i <;> fin_cases j <;> decide
  have hax : a ≤ x := by cases i <;> fin_cases j <;> decide
  have hby : b ≤ y := by cases i <;> fin_cases j <;> decide
  refine ⟨R, ⟨e, he⟩, start, finish, .trans _ _ _ (.rel _ _ hxz) (.symm _ _ (.rel _ _ hyz)),
    ⟨a, ha⟩, ⟨b, hb⟩, hax, hby, ?_, ?_⟩
  · intro h
    exact (show componentNumber (!i) a ≠ componentNumber (!i) b by
      cases i <;> fin_cases j <;> decide) (componentNumber_eq h)
  · rintro ⟨u, hu⟩
    rcases hu with h | h | h
    · subst u
      have hz : F 26 ≤ x := by cases i <;> fin_cases j <;> decide
      have hae : a ≤ e := by cases i <;> fin_cases j <;> decide
      exact ⟨hz, ⟨a, ha'⟩, hax, .symm _ _ (.rel _ _ hae)⟩
    · subst u
      have hz : F 26 ≤ y := by cases i <;> fin_cases j <;> decide
      have hbe : b ≤ e := by cases i <;> fin_cases j <;> decide
      exact ⟨hz, ⟨b, hb'⟩, hby, .symm _ _ (.rel _ _ hbe)⟩
    · subst u
      have hz : F 26 ≤ z := by cases i <;> fin_cases j <;> decide
      have hez : e ≤ z := by cases i <;> fin_cases j <;> decide
      exact ⟨hz, ⟨e, he⟩, hez, .refl _⟩

/-- The alternating regions are lower and cover the old path exactly. -/
theorem pathOldColour_cover :
    (∀ i, IsLowerSet (pathOldColour i)) ∧
      ∀ x : PathConeFace, x.code.val < 13 ↔ ∃ i, x ∈ pathOldColour i := by
  have lower : ∀ (i : Bool) (a b : Fin 27),
      F a ≤ F b → F b ∈ pathOldColour i → F a ∈ pathOldColour i := by decide
  have cover : ∀ a : Fin 27, a.val < 13 ↔ ∃ i, F a ∈ pathOldColour i := by decide
  exact ⟨fun i a b h hb => lower i b.code a.code h hb, fun x => cover x.code⟩

/-- Alternating the colours of six consecutive edges yields a concrete
connected cone whose prescribed path cover admits no relative two-cover
of its points, even with arbitrary assignments of the exterior faces. -/
theorem six_edge_path_cone_has_no_relative_point_cover :
    ¬ ∃ W : Bool → Set PathConeFace,
      (∀ x, ∃ i, x ∈ W i) ∧ (∀ i, pathOldColour i ⊆ W i) ∧
        ∀ i, RelativeOrderFence (W i) (pathOldColour i) := by
  apply no_relative_point_cover pathOldColour (F 26) pathWitness
  intro i h
  have hne : componentNumber i (pathWitness i 0).contactComponent.val ≠
      componentNumber i (pathWitness i 1).contactComponent.val := by cases i <;> decide
  exact hne (componentNumber_eq h)

end PathCone

end D5.S3.Topology.StableCategory.AlternatingApexObstruction
