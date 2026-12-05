/- GID: D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Group gains are vertex coboundaries iff every closed zigzag has trivial holonomy. -/

import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.Combinatorics.Quiver.Path.Weight

/-! # Zigzag holonomy and coboundaries of group gains

A gain assigns an element of a group to every arrow of a quiver. A zigzag path traverses
arrows forward or backward; a forward arrow contributes its gain and a backward arrow the
inverse gain, and the holonomy of the path is the ordered product, first arrow leftmost.
Against a vertex potential `f`, every zigzag from `a` to `b` has holonomy `(f a)⁻¹ * f b`.
The gain is a vertex coboundary, `gain e = (f a)⁻¹ * f b` for every arrow `e : a ⟶ b`,
exactly when every closed zigzag has holonomy one, and it suffices to test the closed
zigzags at one vertex of each weakly connected component. The potentials then form a single
free orbit under left multiplication by functions on the weakly connected components. Loops,
parallel and antiparallel arrows are allowed; no connectivity, finiteness or commutativity is
assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion

open Quiver

universe u v w

variable {V : Type u} [Quiver.{w} V] {G : Type v} [Group G]

/-- The gain of an arrow of the symmetrized quiver: a forward arrow carries its gain and a
reversed arrow the inverse of its gain. -/
def signedGain (gain : ∀ {a b : V}, (a ⟶ b) → G) :
    ∀ {a b : Symmetrify V}, (a ⟶ b) → G
  | _, _, Sum.inl e => gain e
  | _, _, Sum.inr e => (gain e)⁻¹

private theorem signedGain_reverse (gain : ∀ {a b : V}, (a ⟶ b) → G)
    {a b : Symmetrify V} (e : a ⟶ b) :
    signedGain gain (Quiver.reverse e) = (signedGain gain e)⁻¹ := by
  rcases e with e | e
  · rfl
  · exact (inv_inv (gain e)).symm

/-- The holonomy of a reversed zigzag is the inverse holonomy. -/
private theorem weight_reverse (gain : ∀ {a b : V}, (a ⟶ b) → G)
    {a b : Symmetrify V} (p : Path a b) :
    p.reverse.weight (signedGain gain) = (p.weight (signedGain gain))⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change ((Path.nil.cons (Quiver.reverse e)).comp p.reverse).weight (signedGain gain) = _
    simp only [Path.weight_comp, ih, Path.weight_cons, Path.weight_nil, signedGain_reverse,
      one_mul, mul_inv_rev]

/-- Against a vertex potential `f`, the holonomy of every zigzag path from `a` to `b`, closed
or not, telescopes to `(f a)⁻¹ * f b`. -/
theorem weight_eq_inv_mul_of_potential (gain : ∀ {a b : V}, (a ⟶ b) → G) (f : V → G)
    (hf : ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b)
    {a b : V} (p : @Path (Symmetrify V) _ a b) :
    p.weight (signedGain gain) = (f a)⁻¹ * f b := by
  suffices h : ∀ {a b : Symmetrify V} (p : Path a b),
      p.weight (signedGain gain) = (f a)⁻¹ * f b from h p
  intro a b p
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Path.weight_cons, ih]
    rcases e with e | e
    · change (f a)⁻¹ * f _ * gain e = _
      rw [hf e]
      simp [mul_assoc]
    · change (f a)⁻¹ * f _ * (gain e)⁻¹ = _
      rw [hf e]
      simp [mul_assoc]

/-- An arrow of the symmetrized quiver between the ends of two zigzags from a common base has
the signed gain read off the closed zigzag through it. -/
private theorem signedGain_eq_of_closed_holonomy (gain : ∀ {a b : V}, (a ⟶ b) → G)
    (hloop : ∀ (a : V) (p : @Path (Symmetrify V) _ a a), p.weight (signedGain gain) = 1)
    {r r' a b : Symmetrify V} (hr : r = r') (p : Path r a) (q : Path r' b) (s : a ⟶ b) :
    signedGain gain s = (p.weight (signedGain gain))⁻¹ * q.weight (signedGain gain) := by
  subst hr
  have hl := hloop _ ((p.cons s).comp q.reverse)
  rw [Path.weight_comp, weight_reverse, Path.weight_cons] at hl
  exact eq_inv_mul_of_mul_eq (mul_inv_eq_one.mp hl)

/-- A closed zigzag whose conjugate by a zigzag `q` has holonomy one has holonomy one. -/
private theorem weight_eq_one_of_conj (gain : ∀ {a b : V}, (a ⟶ b) → G)
    {r a : Symmetrify V} (q : Path r a) (p : Path a a)
    (h : ((q.comp p).comp q.reverse).weight (signedGain gain) = 1) :
    p.weight (signedGain gain) = 1 := by
  rw [Path.weight_comp, Path.weight_comp, weight_reverse, mul_inv_eq_one] at h
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- The base point of the weakly connected component of a vertex. -/
private noncomputable def base (a : V) : V :=
  (WeaklyConnectedComponent.mk a : WeaklyConnectedComponent V).out

private theorem nonempty_path_from_base (a : V) :
    Nonempty (@Path (Symmetrify V) _ (base (V := V) a) a) :=
  (WeaklyConnectedComponent.eq (base (V := V) a) a).mp (Quotient.out_eq _)

private theorem base_eq_of_hom {a b : V} (e : a ⟶ b) : base (V := V) a = base b :=
  congrArg Quotient.out
    ((WeaklyConnectedComponent.eq a b).mpr ⟨(Hom.toPos e).toPath⟩)

/-- A group gain on an arbitrary quiver is a vertex coboundary exactly when every closed
zigzag path has holonomy one. -/
theorem exists_potential_iff_closed_zigzag_holonomy_eq_one
    (gain : ∀ {a b : V}, (a ⟶ b) → G) :
    (∃ f : V → G, ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) ↔
      ∀ (a : V) (p : @Path (Symmetrify V) _ a a), p.weight (signedGain gain) = 1 := by
  constructor
  · rintro ⟨f, hf⟩ a p
    rw [weight_eq_inv_mul_of_potential gain f hf p, inv_mul_cancel]
  · intro hloop
    let path : ∀ a : V, @Path (Symmetrify V) _ (base (V := V) a) a := fun a =>
      Classical.choice (nonempty_path_from_base a)
    refine ⟨fun a => (path a).weight (signedGain gain), ?_⟩
    intro a b e
    exact signedGain_eq_of_closed_holonomy gain hloop (base_eq_of_hom (V := V) e) (path a) (path b)
      (Hom.toPos e)

/-- A group gain on an arbitrary quiver is a vertex coboundary exactly when every weakly
connected component has a vertex at which every closed zigzag path has holonomy one. -/
theorem exists_potential_iff_component_base_holonomy_eq_one
    (gain : ∀ {a b : V}, (a ⟶ b) → G) :
    (∃ f : V → G, ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) ↔
      ∀ K : WeaklyConnectedComponent V, ∃ r : V, WeaklyConnectedComponent.mk r = K ∧
        ∀ p : @Path (Symmetrify V) _ r r, p.weight (signedGain gain) = 1 := by
  constructor
  · rintro ⟨f, hf⟩ K
    obtain ⟨r, rfl⟩ := Quotient.exists_rep K
    exact ⟨r, rfl, fun p => by rw [weight_eq_inv_mul_of_potential gain f hf p, inv_mul_cancel]⟩
  · intro hbase
    refine (exists_potential_iff_closed_zigzag_holonomy_eq_one gain).mpr fun a p => ?_
    obtain ⟨r, hr, hloop⟩ := hbase (WeaklyConnectedComponent.mk a)
    obtain ⟨q⟩ := (WeaklyConnectedComponent.eq r a).mp hr
    exact weight_eq_one_of_conj gain q p (hloop _)

/-- Given one vertex potential of a group gain, the vertex potentials are exactly its left
translates by factors constant on weakly connected components, and the factor is unique. -/
theorem potential_iff_eq_component_mul
    (gain : ∀ {a b : V}, (a ⟶ b) → G) (f : V → G)
    (hf : ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) (f' : V → G) :
    (∀ {a b : V} (e : a ⟶ b), gain e = (f' a)⁻¹ * f' b) ↔
      ∃! c : WeaklyConnectedComponent V → G,
        ∀ a, f' a = c (WeaklyConnectedComponent.mk a) * f a := by
  constructor
  · intro hf'
    let c : WeaklyConnectedComponent V → G := fun K => f' K.out * (f K.out)⁻¹
    have hc : ∀ a, f' a = c (WeaklyConnectedComponent.mk a) * f a := by
      intro a
      obtain ⟨p⟩ := nonempty_path_from_base a
      have h := (weight_eq_inv_mul_of_potential gain f' hf' p).symm.trans
        (weight_eq_inv_mul_of_potential gain f hf p)
      rw [inv_mul_eq_iff_eq_mul] at h
      change f' a = f' (base a) * (f (base a))⁻¹ * f a
      rw [mul_assoc]
      exact h
    refine ⟨c, hc, fun d hd => ?_⟩
    funext K
    induction K using Quotient.inductionOn with
    | h a => exact mul_right_cancel ((hd a).symm.trans (hc a))
  · rintro ⟨c, hc, -⟩ a b e
    have hab : (WeaklyConnectedComponent.mk a : WeaklyConnectedComponent V) =
        WeaklyConnectedComponent.mk b :=
      (WeaklyConnectedComponent.eq a b).mpr ⟨(Hom.toPos e).toPath⟩
    rw [hc a, hc b, hab, hf e, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

section Examples

/-- A relation `adj` with transition values `t` is the quiver whose arrows are proofs of `adj`;
the criterion then reads in the transition convention `t u v = (f u)⁻¹ * f v`. -/
example {W : Type u} {H : Type v} [Group H] (adj : W → W → Prop) (t : W → W → H) :
    letI : Quiver.{0} W := ⟨fun a b => PLift (adj a b)⟩
    (∃ f : W → H, ∀ u v, adj u v → t u v = (f u)⁻¹ * f v) ↔
      ∀ (a : W) (p : @Path (Symmetrify W) _ a a),
        p.weight (signedGain fun {a b} (_ : a ⟶ b) => t a b) = 1 := by
  let _ : Quiver.{0} W := ⟨fun a b => PLift (adj a b)⟩
  refine Iff.trans ?_ (exists_potential_iff_closed_zigzag_holonomy_eq_one _)
  exact exists_congr fun f =>
    ⟨fun h {a b} e => h a b (PLift.down e), fun h u v huv => h (a := u) (b := v) ⟨huv⟩⟩

/-- Two parallel arrows from `false` to `true` with gains `g` and `1`: every directed closed
path is empty and has weight one, yet some closed zigzag has holonomy different from one, since
the two arrows force `g = (f false)⁻¹ * f true = 1` for any potential `f`. -/
example {H : Type v} [Group H] (g : H) (hg : g ≠ 1) :
    letI : Quiver.{0} Bool := ⟨fun a b => {_x : Bool // a = false ∧ b = true}⟩
    (∀ (a : Bool) (p : Path a a),
        p.weight (fun {a b} (e : a ⟶ b) => if Subtype.val e then g else 1) = 1) ∧
      ¬ ∀ (a : Bool) (p : @Path (Symmetrify Bool) _ a a),
        p.weight (signedGain fun {a b} (e : a ⟶ b) => if Subtype.val e then g else 1) = 1 := by
  let _ : Quiver.{0} Bool := ⟨fun a b => {_x : Bool // a = false ∧ b = true}⟩
  constructor
  · have key : ∀ {x y : Bool} (p : Path x y),
        (p.weight (fun {a b} (e : a ⟶ b) => if Subtype.val e then g else 1) = 1 ∧ x = y) ∨
          (x = false ∧ y = true) := by
      intro x y p
      induction p with
      | nil => exact Or.inl ⟨Path.weight_nil _ _, rfl⟩
      | cons p e ih =>
        obtain ⟨_, hb, hc⟩ := e
        rcases ih with ⟨-, hxb⟩ | ⟨-, hb'⟩
        · exact Or.inr ⟨hxb.trans hb, hc⟩
        · exact absurd (hb'.symm.trans hb) (by decide)
    intro a p
    rcases key p with ⟨h, -⟩ | ⟨h₁, h₂⟩
    · exact h
    · exact absurd (h₁.symm.trans h₂) (by decide)
  rw [← exists_potential_iff_closed_zigzag_holonomy_eq_one]
  rintro ⟨f, hf⟩
  have h₁ : g = (f false)⁻¹ * f true := hf (a := false) (b := true) ⟨true, rfl, rfl⟩
  have h₀ : (1 : H) = (f false)⁻¹ * f true := hf (a := false) (b := true) ⟨false, rfl, rfl⟩
  exact hg (h₁.trans h₀.symm)

/-- A loop arrow with gain `g ≠ 1` admits no potential. -/
example {H : Type v} [Group H] (g : H) (hg : g ≠ 1) :
    letI : Quiver.{0} Unit := ⟨fun _ _ => Unit⟩
    ¬ ∃ f : Unit → H, ∀ {a b : Unit} (_ : a ⟶ b), g = (f a)⁻¹ * f b := by
  let _ : Quiver.{0} Unit := ⟨fun _ _ => Unit⟩
  rintro ⟨f, hf⟩
  have h := hf (a := ()) (b := ()) ()
  rw [inv_mul_cancel] at h
  exact hg h

/-- Antiparallel arrows `false ⟶ true` with gain `g₁` and `true ⟶ false` with gain `g₂` admit
no potential when `g₁ * g₂ ≠ 1`: a potential `f` forces
`g₁ * g₂ = (f false)⁻¹ * f true * ((f true)⁻¹ * f false) = 1`. -/
example {H : Type v} [Group H] (g₁ g₂ : H) (hg : g₁ * g₂ ≠ 1) :
    letI : Quiver.{0} Bool := ⟨fun a b => PLift (a ≠ b)⟩
    ¬ ∀ (a : Bool) (p : @Path (Symmetrify Bool) _ a a),
        p.weight (signedGain fun {a b} (_ : a ⟶ b) => if a then g₂ else g₁) = 1 := by
  let _ : Quiver.{0} Bool := ⟨fun a b => PLift (a ≠ b)⟩
  rw [← exists_potential_iff_closed_zigzag_holonomy_eq_one]
  rintro ⟨f, hf⟩
  have h₁ : g₁ = (f false)⁻¹ * f true := hf (a := false) (b := true) ⟨by decide⟩
  have h₂ : g₂ = (f true)⁻¹ * f false := hf (a := true) (b := false) ⟨by decide⟩
  apply hg
  rw [h₁, h₂, mul_assoc, mul_inv_cancel_left, inv_mul_cancel]

/-- On any quiver the trivial gain has a potential, so every closed zigzag has holonomy one. -/
example {W : Type u} [Quiver.{w} W] {H : Type v} [Group H] :
    ∀ (a : W) (p : @Path (Symmetrify W) _ a a),
      p.weight (signedGain fun {a b} (_ : a ⟶ b) => (1 : H)) = 1 :=
  (exists_potential_iff_closed_zigzag_holonomy_eq_one _).mp ⟨fun _ => 1, fun _ => by simp⟩

/-- The hypothesis of the classification is satisfiable on every quiver: every function is a
potential of its own coboundary gain. -/
example {W : Type u} [Quiver.{w} W] {H : Type v} [Group H] (f f' : W → H) :
    (∀ {a b : W} (_ : a ⟶ b), (f a)⁻¹ * f b = (f' a)⁻¹ * f' b) ↔
      ∃! c : WeaklyConnectedComponent W → H,
        ∀ a, f' a = c (WeaklyConnectedComponent.mk a) * f a :=
  potential_iff_eq_component_mul (fun {a b} _ => (f a)⁻¹ * f b) f (fun _ => rfl) f'

/-- Two isolated vertices: the potential `if a then g else 1` of the empty gain is a left
translate of the potential `1` by a unique factor constant on components, but not by a single
element of the group. -/
example {H : Type v} [Group H] (g : H) (hg : g ≠ 1) :
    letI : Quiver.{0} Bool := ⟨fun _ _ => PEmpty⟩
    (∃! c : WeaklyConnectedComponent Bool → H, ∀ a,
      (if a then g else 1) = c (WeaklyConnectedComponent.mk a) * 1) ∧
      ¬ ∃ c : H, ∀ a : Bool, (if a then g else 1) = c * 1 := by
  let _ : Quiver.{0} Bool := ⟨fun _ _ => PEmpty⟩
  refine ⟨(potential_iff_eq_component_mul (fun e => PEmpty.elim e) (fun _ => 1)
    (fun e => PEmpty.elim e) _).mp (fun e => PEmpty.elim e), ?_⟩
  rintro ⟨c, hc⟩
  have h₁ : g = c * 1 := hc true
  have h₀ : (1 : H) = c * 1 := hc false
  exact hg (h₁.trans h₀.symm)

end Examples

end D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
