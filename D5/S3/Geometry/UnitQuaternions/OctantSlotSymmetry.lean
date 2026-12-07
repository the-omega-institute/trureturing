/- GID: D5/S3/Geometry/UnitQuaternions/OctantSlotSymmetry
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OctantSlotSymmetry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Type, mathlib/module/Mathlib.Data.Fintype.Pi]
   utility: none
   digest: Pairs of octant digits admit an equivariant matrix-unit encoding, while the object count and a literal transpose impose obstructions. -/

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
namespace D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry

/-- The central subtriangle is labeled by none, and the corners by their cyclic coordinate. -/
abbrev Digit := Option (Fin 3)

/-- The involution interchanging central-corner pairs with pairs of distinct corners. -/
def encode : Digit × Digit → Digit × Digit
  | (none, none) => (none, none)
  | (none, some i) => (some (i + 1), some (i + 2))
  | (some i, none) => (some (i + 2), some (i + 1))
  | (some i, some j) =>
    if i = j then (some i, some j)
    else if j = i + 1 then (none, some (j + 1)) else (some (i + 1), none)

private def blockEquiv : (Digit × Digit) ≃ (Digit × Digit) where
  toFun := encode
  invFun := encode
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Relabel both arrow endpoints, reversing their order exactly for an orientation reversal. -/
def actSlot {X Y : Type*} (f : X → Y) (reverse : Bool) (slot : X × X) : Y × Y :=
  if reverse then (f slot.2, f slot.1) else (f slot.1, f slot.2)

private theorem block_natural :
    ∀ (f : Fin 3 → Fin 3), Function.Injective f → ∀ (p : Digit × Digit),
    encode (Prod.map (Option.map f) (Option.map f) p) =
      actSlot (Option.map f) (decide (f 1 ≠ f 0 + 1)) (encode p) := by
  decide +kernel

/-- Block concatenation records the source and target strings of the matrix unit independently. -/
def evenEncoder (I : Type*) : (I → Digit × Digit) ≃ ((I → Digit) × (I → Digit)) :=
  (Equiv.piCongrRight fun _ => blockEquiv).trans (Equiv.arrowProdEquivProdArrow _ _ _)

/-- A permutation of three labels reverses the cyclic order if the successor of its
first image differs from its second image. -/
def reverses (g : Equiv.Perm (Fin 3)) : Bool := decide (g 1 ≠ g 0 + 1)

/-- Any permutation of the corner labels simultaneously relabels the endpoint strings,
and exactly the three order-reversing permutations transpose the arrow. -/
theorem evenEncoder_natural (I : Type*) (g : Equiv.Perm (Fin 3)) (w : I → Digit × Digit) :
    evenEncoder I (fun i => Prod.map (Option.map g) (Option.map g) (w i)) =
    actSlot (fun v i => Option.map g (v i)) (reverses g) (evenEncoder I w) := by
  by_cases h : g 1 = g 0 + 1 <;> apply Prod.ext <;> funext i
  all_goals first
    | simpa [reverses, actSlot, h, evenEncoder, blockEquiv] using
        congrArg Prod.fst (block_natural g g.injective (w i))
    | simpa [reverses, actSlot, h, evenEncoder, blockEquiv] using
        congrArg Prod.snd (block_natural g g.injective (w i))

/-- The cyclic coordinate rotation fixes the central child. -/
def rotate : Digit → Digit := Option.map (· + 1)

private theorem rotate_fixed : ∀ d : Digit, rotate d = d → d = none := by decide +kernel
private theorem rotate_cube : ∀ d : Digit, rotate (rotate (rotate d)) = d := by decide +kernel

/-- Any square addressing intertwining rotation with simultaneous endpoint relabeling
forces the number of objects to be one modulo three. -/
theorem card_objects_mod_three (I Y : Type*) [Fintype Y]
    (s : Function.End Y) (e : (I → Digit) ≃ (Y × Y))
    (he : ∀ w, e (fun i => rotate (w i)) = Prod.map s s (e w)) :
    Fintype.card Y ≡ 1 [MOD 3] := by
  classical
  let center : I → Digit := fun _ => none
  have hcenter : e center = Prod.map s s (e center) := (he center)
  have hpre (x : Y) (hx : s x = x) : e center = (x, x) := by
    obtain ⟨w, hw⟩ := e.surjective (x, x)
    have fixed : (fun i => rotate (w i)) = w := by
      apply e.injective
      rw [he, hw]
      exact Prod.ext hx hx
    have only : w = center := funext fun i => rotate_fixed _ (congrFun fixed i)
    rwa [only] at hw
  have one : Fintype.card (Function.fixedPoints s) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨(e center).1, (congrArg Prod.fst hcenter).symm⟩, ?_⟩
    intro x
    apply Subtype.ext
    exact (congrArg Prod.fst (hpre x.val x.property)).symm
  have cube (x : Y × Y) : Prod.map s s (Prod.map s s (Prod.map s s x)) = x := by
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [← he, ← he, ← he]
    exact congrArg e (funext fun i => rotate_cube (w i))
  have power : (s : Function.End Y) ^ 3 ^ 1 = 1 :=
    funext fun x => congrArg Prod.fst (cube (x, x))
  rw [← one]
  exact Equiv.Perm.card_fixedPoints_modEq (p := 3) (n := 1) power

/-- Reflection fixing corner zero and interchanging its two neighbors. -/
def reflect : Digit → Digit := Option.map Neg.neg

/-- A fixed literal transpose cannot coexist with the cyclic rotation on any
nonempty collection of digit positions. -/
theorem literal_transpose_obstruction (I Y : Type*) [Nonempty I]
    (e : (I → Digit) ≃ (Y × Y)) (s : Y → Y) (b : Bool)
    (mirror : ∀ w, e (fun i => reflect (w i)) = (e w).swap) :
    ¬ ∀ w, e (fun i => rotate (w i)) = actSlot s b (e w) := by
  intro rotation
  have commute (p : Y × Y) : (actSlot s b p).swap = actSlot s b p.swap := by
    cases b <;> rfl
  let w : I → Digit := fun _ => some 0
  have h : (fun i => reflect (rotate (w i))) = fun i => rotate (reflect (w i)) := by
    apply e.injective
    rw [mirror, rotation, rotation, mirror, commute]
  exact (by decide : reflect (rotate (some 0)) ≠ rotate (reflect (some 0)))
    (congrFun h (Classical.choice ‹Nonempty I›))

end D5.S3.Geometry.UnitQuaternions.OctantSlotSymmetry
