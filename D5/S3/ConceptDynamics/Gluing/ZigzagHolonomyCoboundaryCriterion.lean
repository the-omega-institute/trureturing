/- GID: D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Group gains are vertex coboundaries iff every closed zigzag has trivial holonomy. -/

import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Algebra.Group.End

/-! # Zigzag holonomy and coboundaries of group gains

A gain assigns an element of a group to every arrow of a quiver. A zigzag path traverses
arrows forward or backward; a forward arrow contributes its gain and a backward arrow the
inverse gain, and the holonomy of the path is the ordered product, first arrow leftmost.
A function `f` is a vertex potential, `gain e = (f a)⁻¹ * f b` for every arrow `e : a ⟶ b`,
exactly when every zigzag from `a` to `b` has holonomy `(f a)⁻¹ * f b`. A potential exists
exactly when every closed zigzag has holonomy one, and it suffices to test the closed zigzags
at one vertex of each weakly connected component. Given one potential `f`, the potentials are
exactly the functions `a ↦ c (mk a) * f a` for `c` on the weakly connected components, and
distinct `c` give distinct potentials. Loops, parallel and antiparallel arrows are allowed; no
connectivity, finiteness or commutativity is assumed.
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

/-- A function `f` is a vertex potential of a group gain exactly when the holonomy of every
zigzag path from `a` to `b`, closed or not, telescopes to `(f a)⁻¹ * f b`. -/
theorem potential_iff_forall_weight_eq_inv_mul (gain : ∀ {a b : V}, (a ⟶ b) → G)
    (f : V → G) :
    (∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) ↔
      ∀ {a b : V} (p : @Path (Symmetrify V) _ a b),
        p.weight (signedGain gain) = (f a)⁻¹ * f b := by
  constructor
  · intro hf
    suffices h : ∀ {a b : Symmetrify V} (p : Path a b),
        p.weight (signedGain gain) = (f a)⁻¹ * f b from fun {_ _} p => h p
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
  · intro h a b e
    have single : ∀ {x y : Symmetrify V} (s : x ⟶ y),
        (Path.nil.cons s).weight (signedGain gain) = signedGain gain s := by
      intro x y s
      rw [Path.weight_cons, Path.weight_nil, one_mul]
    exact (single (x := a) (y := b) (Sum.inl e)).symm.trans (h _)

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

/-- The two ends of an arrow lie in one weakly connected component. -/
private theorem mk_eq_of_hom {a b : V} (e : a ⟶ b) :
    (WeaklyConnectedComponent.mk a : WeaklyConnectedComponent V) =
      WeaklyConnectedComponent.mk b :=
  (WeaklyConnectedComponent.eq a b).mpr ⟨(Hom.toPos e).toPath⟩

/-- The base point of the weakly connected component of a vertex. -/
private noncomputable def base (a : V) : V :=
  (WeaklyConnectedComponent.mk a : WeaklyConnectedComponent V).out

private theorem nonempty_path_from_base (a : V) :
    Nonempty (@Path (Symmetrify V) _ (base (V := V) a) a) :=
  (WeaklyConnectedComponent.eq (base (V := V) a) a).mp (Quotient.out_eq _)

private theorem base_eq_of_hom {a b : V} (e : a ⟶ b) : base (V := V) a = base b :=
  congrArg Quotient.out (mk_eq_of_hom e)

/-- A group gain on an arbitrary quiver is a vertex coboundary exactly when every closed
zigzag path has holonomy one. -/
theorem exists_potential_iff_closed_zigzag_holonomy_eq_one
    (gain : ∀ {a b : V}, (a ⟶ b) → G) :
    (∃ f : V → G, ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) ↔
      ∀ (a : V) (p : @Path (Symmetrify V) _ a a), p.weight (signedGain gain) = 1 := by
  constructor
  · rintro ⟨f, hf⟩ a p
    rw [(potential_iff_forall_weight_eq_inv_mul gain f).mp hf p, inv_mul_cancel]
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
    exact ⟨r, rfl, fun p => by
      rw [(potential_iff_forall_weight_eq_inv_mul gain f).mp hf p, inv_mul_cancel]⟩
  · intro hbase
    refine (exists_potential_iff_closed_zigzag_holonomy_eq_one gain).mpr fun a p => ?_
    obtain ⟨r, hr, hloop⟩ := hbase (WeaklyConnectedComponent.mk a)
    obtain ⟨q⟩ := (WeaklyConnectedComponent.eq r a).mp hr
    exact weight_eq_one_of_conj gain q p (hloop _)

/-- Given one vertex potential `f` of a group gain, the vertex potentials are exactly the left
translates `a ↦ c (mk a) * f a` of `f` by functions `c` on the weakly connected components, and
distinct functions `c` give distinct potentials. -/
theorem potentials_eq_range_component_mul_and_injective
    (gain : ∀ {a b : V}, (a ⟶ b) → G) (f : V → G)
    (hf : ∀ {a b : V} (e : a ⟶ b), gain e = (f a)⁻¹ * f b) :
    {f' : V → G | ∀ {a b : V} (e : a ⟶ b), gain e = (f' a)⁻¹ * f' b} =
        Set.range (fun (c : WeaklyConnectedComponent V → G) (a : V) =>
          c (WeaklyConnectedComponent.mk a) * f a) ∧
      Function.Injective (fun (c : WeaklyConnectedComponent V → G) (a : V) =>
        c (WeaklyConnectedComponent.mk a) * f a) := by
  refine ⟨Set.ext fun f' => ⟨fun hf' => ?_, ?_⟩, fun c d hcd => ?_⟩
  · refine ⟨fun K => f' K.out * (f K.out)⁻¹, funext fun a => ?_⟩
    obtain ⟨p⟩ := nonempty_path_from_base a
    have h := ((potential_iff_forall_weight_eq_inv_mul gain f').mp hf' p).symm.trans
      ((potential_iff_forall_weight_eq_inv_mul gain f).mp hf p)
    rw [inv_mul_eq_iff_eq_mul] at h
    change f' (base a) * (f (base a))⁻¹ * f a = f' a
    rw [mul_assoc]
    exact h.symm
  · rintro ⟨c, rfl⟩ a b e
    change gain e = (c (WeaklyConnectedComponent.mk a) * f a)⁻¹ *
      (c (WeaklyConnectedComponent.mk b) * f b)
    rw [mk_eq_of_hom e, hf e, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · funext K
    induction K using Quotient.inductionOn with
    | h a => exact mul_right_cancel (congrFun hcd a)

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

/-- A forward arrow followed by its reversal is a closed zigzag of holonomy
`gain e * (gain e)⁻¹ = 1`. -/
example {W : Type u} [Quiver.{w} W] {H : Type v} [Group H] (gain : ∀ {a b : W}, (a ⟶ b) → H)
    {a b : Symmetrify W} (e : @Quiver.Hom W _ a b) :
    ((Path.nil.cons (Sum.inl e : a ⟶ b)).cons (Sum.inr e : b ⟶ a)).weight
      (signedGain gain) = 1 := by
  rw [Path.weight_cons, Path.weight_cons, Path.weight_nil, one_mul]
  exact mul_inv_cancel (gain e)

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

/-- A loop arrow with gain `g ≠ 1` is a closed zigzag of holonomy `g`, so not every closed
zigzag has holonomy one. -/
example {H : Type v} [Group H] (g : H) (hg : g ≠ 1) :
    letI : Quiver.{0} Unit := ⟨fun _ _ => Unit⟩
    ¬ ∀ (a : Unit) (p : @Path (Symmetrify Unit) _ a a),
        p.weight (signedGain fun {a b} (_ : a ⟶ b) => g) = 1 := by
  let _ : Quiver.{0} Unit := ⟨fun _ _ => Unit⟩
  rw [← exists_potential_iff_closed_zigzag_holonomy_eq_one]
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

/-- The order of multiplication matters. On the triangle `0 ⟶ 1 ⟶ 2 ⟶ 0` in
`Equiv.Perm (Fin 3)` with gains `swap 0 1`, `swap 1 2` and `(swap 0 1 * swap 1 2)⁻¹`, the
potential `1, swap 0 1, swap 0 1 * swap 1 2` shows that every closed zigzag has holonomy one,
while the product of the three gains in the reverse order moves `0` and is not one. -/
example :
    letI : Quiver.{0} (Fin 3) :=
      ⟨fun a b => PLift ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0))⟩
    (∀ (a : Fin 3) (p : @Path (Symmetrify (Fin 3)) _ a a),
        p.weight (signedGain fun {a b} (_ : a ⟶ b) =>
          if a = 0 then Equiv.swap 0 1 else if a = 1 then Equiv.swap 1 2
          else (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹) = 1) ∧
      (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ * Equiv.swap 1 2 * Equiv.swap (0 : Fin 3) 1 ≠ 1 := by
  let _ : Quiver.{0} (Fin 3) :=
    ⟨fun a b => PLift ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0))⟩
  refine ⟨(exists_potential_iff_closed_zigzag_holonomy_eq_one _).mp
    ⟨fun a => if a = 0 then 1 else if a = 1 then Equiv.swap 0 1
      else Equiv.swap 0 1 * Equiv.swap 1 2, ?_⟩, ?_⟩
  · rintro a b ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  · intro h
    exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h) (by decide)

/-- On any quiver the trivial gain has a potential, so every closed zigzag has holonomy one. -/
example {W : Type u} [Quiver.{w} W] {H : Type v} [Group H] :
    ∀ (a : W) (p : @Path (Symmetrify W) _ a a),
      p.weight (signedGain fun {a b} (_ : a ⟶ b) => (1 : H)) = 1 :=
  (exists_potential_iff_closed_zigzag_holonomy_eq_one _).mp ⟨fun _ => 1, fun _ => by simp⟩

/-- An isolated vertex `false` and a loop arrow at `true` with gain `g ≠ 1`: every closed zigzag
at `false` is empty and has holonomy one, yet not every weakly connected component has a base
point with trivial closed zigzags, since the loop at `true` would force `g = 1`. -/
example {H : Type v} [Group H] (g : H) (hg : g ≠ 1) :
    letI : Quiver.{0} Bool := ⟨fun a b => PLift (a = true ∧ b = true)⟩
    (∀ p : @Path (Symmetrify Bool) _ false false,
        p.weight (signedGain fun {a b} (_ : a ⟶ b) => g) = 1) ∧
      ¬ ∀ K : WeaklyConnectedComponent Bool, ∃ r : Bool, WeaklyConnectedComponent.mk r = K ∧
        ∀ p : @Path (Symmetrify Bool) _ r r,
          p.weight (signedGain fun {a b} (_ : a ⟶ b) => g) = 1 := by
  let _ : Quiver.{0} Bool := ⟨fun a b => PLift (a = true ∧ b = true)⟩
  constructor
  · have key : ∀ {x y : Symmetrify Bool} (p : Path x y), y = false →
        p.weight (signedGain fun {a b} (_ : a ⟶ b) => g) = 1 := by
      intro x y p
      induction p with
      | nil => exact fun _ => Path.weight_nil _ _
      | cons p e _ =>
        intro hc
        rcases e with ⟨⟨-, he⟩⟩ | ⟨⟨he, -⟩⟩
        · exact absurd (hc.symm.trans he) Bool.false_ne_true
        · exact absurd (hc.symm.trans he) Bool.false_ne_true
    exact fun p => key p rfl
  · rw [← exists_potential_iff_component_base_holonomy_eq_one]
    rintro ⟨f, hf⟩
    have h := hf (a := true) (b := true) ⟨⟨rfl, rfl⟩⟩
    rw [inv_mul_cancel] at h
    exact hg h

/-- The hypothesis of the classification is satisfiable on every quiver: every function is a
potential of its own coboundary gain. -/
example {W : Type u} [Quiver.{w} W] {H : Type v} [Group H] (f : W → H) :
    {f' : W → H | ∀ {a b : W} (_ : a ⟶ b), (f a)⁻¹ * f b = (f' a)⁻¹ * f' b} =
        Set.range (fun (c : WeaklyConnectedComponent W → H) (a : W) =>
          c (WeaklyConnectedComponent.mk a) * f a) ∧
      Function.Injective (fun (c : WeaklyConnectedComponent W → H) (a : W) =>
        c (WeaklyConnectedComponent.mk a) * f a) :=
  potentials_eq_range_component_mul_and_injective (fun {a b} _ => (f a)⁻¹ * f b) f
    (fun _ => rfl)

/-- Two isolated vertices: the potential `if a then g else 1` of the empty gain is the left
translate of the potential `1` by a unique factor on the components, but not by a single
element of the group. -/
example {H : Type v} [Group H] (g : H) (hg : g ≠ 1) :
    letI : Quiver.{0} Bool := ⟨fun _ _ => PEmpty⟩
    (∃! c : WeaklyConnectedComponent Bool → H, ∀ a,
      (if a then g else 1) = c (WeaklyConnectedComponent.mk a) * 1) ∧
      ¬ ∃ c : H, ∀ a : Bool, (if a then g else 1) = c * 1 := by
  let _ : Quiver.{0} Bool := ⟨fun _ _ => PEmpty⟩
  obtain ⟨hrange, hinj⟩ := potentials_eq_range_component_mul_and_injective
    (fun e => PEmpty.elim e) (fun _ : Bool => (1 : H)) (fun e => PEmpty.elim e)
  have hmem : (fun a : Bool => if a then g else 1) ∈
      Set.range (fun (c : WeaklyConnectedComponent Bool → H) (a : Bool) =>
        c (WeaklyConnectedComponent.mk a) * (fun _ : Bool => (1 : H)) a) :=
    hrange ▸ fun e => PEmpty.elim e
  obtain ⟨c, hc⟩ := hmem
  refine ⟨⟨c, fun a => (congrFun hc a).symm,
    fun d hd => hinj (funext fun a => (hd a).symm.trans (congrFun hc a).symm)⟩, ?_⟩
  rintro ⟨c, hc⟩
  have h₁ : g = c * 1 := hc true
  have h₀ : (1 : H) = c * 1 := hc false
  exact hg (h₁.trans h₀.symm)

end Examples

end D5.S3.ConceptDynamics.Gluing.ZigzagHolonomyCoboundaryCriterion
