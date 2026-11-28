/- GID: D5/S3/Arith/ResidueRings/MesyanConstantSums
   generality: I
   mirror-B: D5/B/S3/Arith/ResidueRings/MesyanConstantSums
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The categorical classification of constant-nonzero-sum semirings with a product unit. -/

import D5.S3.Arith.ResidueRings.MesyanCancellative
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import OmegaBuild.Commands

/-!
# Constant sums in Mesyan's Question 36

For a possibly nonunital associative semiring, use the ordered additive-submonoid
product of Definition 4 in Zachary Mesyan, *Quantales Arising From Rings*,
[arXiv:2611.31109v1](https://arxiv.org/html/2611.31109v1#Thmtheorem4).
The subclass in [Question 36](https://arxiv.org/html/2611.31109v1#Thmtheorem36)
considered here has a fixed nonzero sum of any two nonzero elements.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Pointwise
open CategoryTheory CategoryTheory.Limits

namespace D5.S3.Arith.ResidueRings.MesyanConstantSums

open MesyanCancellative (cyclicPreservingMultipliers
  product_unit_iff_eq_cyclicPreservingMultipliers)

universe u

section Reconstruction

variable {R : Type u} [NonUnitalSemiring R] {t : R}

/-- The potential objects are the cyclic-preserving multipliers other than zero and the common sum. -/
private def Objects (t : R) := {e : R // e ∈ cyclicPreservingMultipliers R ∧ e ≠ 0 ∧ e ≠ t}

private theorem addHom_behavior
    (ht : t ≠ 0) (hs : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y = t)
    (f : R →+ R) {a : R} (ha : a ≠ 0) (hfa : f a ≠ 0) :
    f t = t ∧ ∀ {x : R}, x ≠ 0 → f x ≠ 0 := by
  have hft : f t = t := calc
    f t = f (a + a) := congrArg f (hs ha ha).symm
    _ = t := (map_add f a a).trans (hs hfa hfa)
  refine ⟨hft, fun {x} hx hfx => ht ?_⟩
  rw [← hft, ← hs hx hx, map_add, hfx, zero_add]

private theorem multiples_iff
    (hs : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y = t)
    (ht : t ≠ 0) {x y : R} (hx : x ≠ 0) :
    y ∈ AddSubmonoid.multiples x ↔ y = 0 ∨ y = x ∨ y = t := by
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    induction n with
    | zero => exact Or.inl (zero_nsmul _)
    | succ n ih =>
      rw [AddMonoid.nsmul_succ]
      rcases ih with h | h | h
      · exact Or.inr (Or.inl (by rw [h, zero_add]))
      · exact Or.inr (Or.inr (by rw [h, hs hx hx]))
      · exact Or.inr (Or.inr (by rw [h, hs ht hx]))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, zero_nsmul _⟩
    · exact ⟨1, one_nsmul _⟩
    · exact ⟨2, (two_nsmul _).trans (hs hx hx)⟩

private structure LocalData (t : R) : Prop where
  nonzero_mul : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x * y ≠ 0
  top_mul : ∀ {x : R}, x ≠ 0 → t * x = t
  mul_top : ∀ {x : R}, x ≠ 0 → x * t = t
  orthogonal : ∀ {e f : Objects t}, e ≠ f → e.val * f.val = t
  idem : ∀ e : Objects t, e.val * e.val = e.val
  left : ∀ {x : R}, x ≠ 0 → x ≠ t → ∃! e : Objects t, e.val * x = x
  right : ∀ {x : R}, x ≠ 0 → x ≠ t → ∃! e : Objects t, x * e.val = x

private theorem localData
    (ht : t ≠ 0) (hs : ∀ {x y : R}, x ≠ 0 → y ≠ 0 → x + y = t)
    {E : AddSubmonoid R} (hE : ∀ M : AddSubmonoid R, E * M = M ∧ M * E = M) :
    LocalData t := by
  obtain ⟨_, hfix⟩ := (product_unit_iff_eq_cyclicPreservingMultipliers E).1 hE
  obtain ⟨a, _, hat⟩ := (hfix t).1
  have ha : a ≠ 0 := fun h => ht (by simpa [h] using hat.symm)
  have hne (x y : R) (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
    have hay : a * y ≠ 0 :=
      (addHom_behavior ht hs (AddMonoidHom.mulLeft a) ht (fun h => ht (hat.symm.trans h))).2 hy
    exact (addHom_behavior ht hs (AddMonoidHom.mulRight y) ha hay).2 hx
  have htopL (x : R) (hx : x ≠ 0) : t * x = t :=
    (addHom_behavior ht hs (AddMonoidHom.mulRight x) ht (hne t x ht hx)).1
  have htopR (x : R) (hx : x ≠ 0) : x * t = t :=
    (addHom_behavior ht hs (AddMonoidHom.mulLeft x) ht (hne x t hx ht)).1
  have hort (e f : Objects t) (hef : e ≠ f) : e.val * f.val = t := by
    have he := (multiples_iff hs ht f.property.2.1).1 (e.property.1 f.val).1
    have hf := (multiples_iff hs ht e.property.2.1).1 (f.property.1 e.val).2
    rcases he with h | h | h
    · exact (hne _ _ e.property.2.1 f.property.2.1 h).elim
    · rcases hf with k | k | k
      · exact (f.property.2.1 (h.symm.trans k)).elim
      · exact (hef (Subtype.ext (k.symm.trans h))).elim
      · exact k
    · exact h
  have left (x : R) (hx : x ≠ 0) (hxt : x ≠ t) :
      ∃! e : Objects t, e.val * x = x := by
    obtain ⟨e, he, hex⟩ := (hfix x).1
    have he0 : e ≠ 0 := fun h => hx (by simpa [h] using hex.symm)
    have het : e ≠ t := fun h => hxt (hex.symm.trans (h ▸ htopL x hx))
    refine ⟨⟨e, he, he0, het⟩, hex, fun f hfx => ?_⟩
    by_contra h
    have hfe := hort f ⟨e, he, he0, het⟩ h
    exact hxt (calc
      x = (f.val * e) * x := by rw [mul_assoc, hex, hfx]
      _ = t := by rw [hfe, htopL x hx])
  have right (x : R) (hx : x ≠ 0) (hxt : x ≠ t) :
      ∃! e : Objects t, x * e.val = x := by
    obtain ⟨e, he, hxe⟩ := (hfix x).2
    have he0 : e ≠ 0 := fun h => hx (by simpa [h] using hxe.symm)
    have het : e ≠ t := fun h => hxt (hxe.symm.trans (h ▸ htopR x hx))
    refine ⟨⟨e, he, he0, het⟩, hxe, fun f hxf => ?_⟩
    by_contra h
    have hef := hort ⟨e, he, he0, het⟩ f (Ne.symm h)
    exact hxt (calc
      x = x * (e * f.val) := by rw [← mul_assoc, hxe, hxf]
      _ = t := by rw [hef, htopR x hx])
  refine ⟨hne _ _, htopL _, htopR _, hort _ _, ?_, left _, right _⟩
  intro e
  obtain ⟨f, hf, _⟩ := left e.val e.property.2.1 e.property.2.2
  have hfe : f = e := by
    by_contra h
    exact e.property.2.2 (hf.symm.trans (hort f e h))
  simpa only [hfe] using hf

end Reconstruction

end D5.S3.Arith.ResidueRings.MesyanConstantSums
