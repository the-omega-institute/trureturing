/- GID: D5/S3/Quantum/AURICOmega/Klein64SignedNormalFrames
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64SignedNormalFrames
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normal forms and simultaneous frame changes for signed marked Klein relations. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts

/-! Normalization of the signed Klein relation on real unit quaternions, the even
and odd changes of a marked normal frame, and the axial sign reversal in the
finite native group. -/

namespace D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames

open Klein64KleinLoopLifts
open scoped Quaternion

open private coords pos negSign pos_unit neg_unit neg_correct anticommutation_iff nonzero
  from D5.S3.Quantum.AURICOmega.Klein64KleinLoopLifts

private theorem conjugate_A (a b x y : U) :
    B a b ∘ A x y ∘ Binv a b = A (a * x * b⁻¹) (b * y * a⁻¹) := by
  funext q
  simp only [Function.comp_apply, A, B, Binv]
  group

private theorem conjugate_B (a b u v : U) :
    B a b ∘ B u v ∘ Binv a b = B (a * u * a⁻¹) (b * v * b⁻¹) := by
  funext q
  simp only [Function.comp_apply, B, Binv]
  group

/-- The single frame `B 1 x` puts every signed solution into commuting normal
form and exhibits the horizontal sign. -/
theorem normalize_loop (x y u v : U) :
    (∀ q, loopWord x y u v q = q) ↔
      Commute (x * y) u ∧ ∃ s : Bool,
        (B 1 x ∘ A x y ∘ Binv 1 x = A 1 (x * y)) ∧
        x * v * x⁻¹ = liftSign s u⁻¹ ∧
        B 1 x ∘ B u v ∘ Binv 1 x = B u (liftSign s u⁻¹) := by
  have word := loop_iff false x y u v
  simp only [liftSign, Bool.false_eq_true, ↓reduceIte] at word
  have throat : B 1 x ∘ A x y ∘ Binv 1 x = A 1 (x * y) := by
    rw [conjugate_A]
    simp
  have horizontal : B 1 x ∘ B u v ∘ Binv 1 x = B u (x * v * x⁻¹) := by
    rw [conjugate_B]
    simp
  rw [word]
  have comm : (x * y) * u * (x * y)⁻¹ * u⁻¹ = 1 ↔ Commute (x * y) u := by
    change _ ↔ (x * y) * u = u * (x * y)
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
  constructor
  · rintro ⟨(hp | hn), hc⟩
    · exact ⟨comm.mp hc, false, throat, hp, horizontal.trans (congrArg (B u) hp)⟩
    · exact ⟨comm.mp hc, true, throat, hn, horizontal.trans (congrArg (B u) hn)⟩
  · rintro ⟨hc, s, _, eqn, _⟩
    refine ⟨?_, comm.mpr hc⟩
    cases s
    · exact Or.inl eqn
    · exact Or.inr eqn

private theorem b_eq (a b c d : U) :
    B a b = B c d ↔ (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) := by
  rw [funext_iff]
  change (∀ q, a * q * b⁻¹ = c * q * d⁻¹) ↔ _
  rw [QuaternionModelAutomorphism.mul_mul_eq_mul_mul_iff]
  constructor <;> rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
  · exact Or.inl ⟨rfl, inv_injective h⟩
  · exact Or.inr ⟨rfl, inv_injective (by simpa using h)⟩
  · exact Or.inl ⟨rfl, congrArg Inv.inv h⟩
  · exact Or.inr ⟨rfl, by simp [h]⟩

private theorem a_eq (a b c d : U) :
    A a b = A c d ↔ (c = a ∧ d = b) ∨ (c = -a ∧ d = -b) := by
  rw [← b_eq]
  constructor <;> intro h <;> funext q
  · simpa [A, B] using congrFun h q⁻¹
  · exact congrFun h q⁻¹

private theorem throat_conjugacy (a b h h' : U) :
    B a b ∘ A 1 h ∘ Binv a b = A 1 h' ↔
      (b = a ∨ b = -a) ∧ h' = a * h * a⁻¹ := by
  rw [conjugate_A, mul_one, a_eq]
  constructor
  · rintro (⟨e, f⟩ | ⟨e, f⟩)
    · have ab : a = b := mul_inv_eq_one.mp e.symm
      subst b
      exact ⟨Or.inl rfl, f⟩
    · have ab : -a = b := mul_inv_eq_one.mp (by simpa only [neg_mul] using e.symm)
      subst b
      exact ⟨Or.inr rfl, by simpa only [neg_mul, neg_neg] using f⟩
  · rintro ⟨rfl | rfl, rfl⟩
    · exact Or.inl ⟨by group, rfl⟩
    · exact Or.inr ⟨by simp, by simp⟩

private theorem not_neg_eq (q : U) : -q ≠ q := by
  intro he
  have hone : -(1 : U) = 1 := by
    have := congrArg (fun x : U => x * q⁻¹) he
    simpa only [neg_mul, mul_inv_cancel] using this
  have re := congrArg (fun a : U => a.val.re) hone
  change (-1 : ℝ) = 1 at re
  norm_num at re

private theorem signed_B_eq (u u' : U) (s t : Bool) :
    B u (liftSign s u⁻¹) = B u' (liftSign t u'⁻¹) ↔
      SameClass u' u ∧ t = s := by
  rw [b_eq]
  constructor
  · rintro (⟨rfl, eq⟩ | ⟨rfl, eq⟩)
    · refine ⟨Or.inl rfl, ?_⟩
      by_contra hh
      cases s <;> cases t <;> simp_all [liftSign] <;>
        first | exact not_neg_eq _ eq | exact not_neg_eq _ eq.symm
    · refine ⟨Or.inr rfl, ?_⟩
      by_contra hh
      cases s <;> cases t <;> simp_all [liftSign] <;>
        first | exact not_neg_eq _ eq | exact not_neg_eq _ eq.symm
  · rintro ⟨(e | e), rfl⟩
    · exact Or.inl ⟨e, by rw [e]⟩
    · exact Or.inr ⟨e, by cases t <;> simp [liftSign, e]⟩

/-- An even change of frame conjugates both labels by its left factor and
preserves the horizontal sign. The throat label is a signed unit quaternion. -/
theorem normal_even_iff (a b h u h' u' : U) (s t : Bool) :
    (B a b ∘ A 1 h ∘ Binv a b = A 1 h' ∧
      B a b ∘ B u (liftSign s u⁻¹) ∘ Binv a b = B u' (liftSign t u'⁻¹)) ↔
    (b = a ∨ b = -a) ∧ h' = a * h * a⁻¹ ∧ SameClass u' (a * u * a⁻¹) ∧ t = s := by
  rw [throat_conjugacy, conjugate_B]
  by_cases hab : b = a ∨ b = -a
  · have hB : b * liftSign s u⁻¹ * b⁻¹ = liftSign s (a * u * a⁻¹)⁻¹ := by
      rcases hab with rfl | rfl <;> cases s <;> simp [liftSign, mul_assoc]
    rw [hB, signed_B_eq]
    tauto
  · tauto

private theorem odd_normal_frame (h u : U) (s : Bool) (hc : Commute h u) :
    (A 1 h ∘ A 1 h ∘ Ainv 1 h = A 1 h) ∧
      (A 1 h ∘ B u (liftSign s u⁻¹) ∘ Ainv 1 h =
        B u⁻¹ (liftSign s (u⁻¹)⁻¹)) := by
  have hconj : h * u * h⁻¹ = u := by rw [hc.eq]; group
  have hi : h * u⁻¹ * h⁻¹ = u⁻¹ := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hconj
  constructor
  · funext q
    simp only [Function.comp_apply, A, Ainv]
    group
  · funext q
    cases s <;> simp only [Function.comp_apply, A, Ainv, B, liftSign, Bool.false_eq_true,
      ↓reduceIte, one_mul, mul_one, mul_inv_rev, inv_inv, inv_neg, mul_neg, neg_mul]
    all_goals simp only [mul_assoc] at hi ⊢
    all_goals rw [hi]

/-- An odd change of frame additionally inverts the commuting horizontal label.
The signed throat and the horizontal sign transform as for an even frame. -/
theorem normal_odd_iff (a b h u h' u' : U) (s t : Bool) (hc : Commute h u) :
    (A a b ∘ A 1 h ∘ Ainv a b = A 1 h' ∧
      A a b ∘ B u (liftSign s u⁻¹) ∘ Ainv a b = B u' (liftSign t u'⁻¹)) ↔
    (b * h⁻¹ = a ∨ b * h⁻¹ = -a) ∧ h' = a * h * a⁻¹ ∧
      SameClass u' (a * u⁻¹ * a⁻¹) ∧ t = s := by
  let k := b * h⁻¹
  have decomp : A a b = B a k ∘ A 1 h := by
    funext q
    simp only [Function.comp_apply, A, B, k]
    group
  have invDecomp : Ainv a b = Ainv 1 h ∘ Binv a k := by
    funext q
    simp only [Function.comp_apply, Ainv, Binv, k]
    group
  have via (F : U → U) : A a b ∘ F ∘ Ainv a b =
      B a k ∘ (A 1 h ∘ F ∘ Ainv 1 h) ∘ Binv a k := by
    rw [decomp, invDecomp]
    rfl
  obtain ⟨throat, horiz⟩ := odd_normal_frame h u s hc
  rw [via, via (B u (liftSign s u⁻¹)), throat, horiz]
  exact normal_even_iff a k h u⁻¹ h' u' s t

private abbrev axial (h : Label) : Prop := h = 1 ∨ h = 2 ∨ h = 3

private def transverse (h : Label) : Label := if h = 1 then 2 else 1

private theorem real_axes (h : Label) : (native h).re = 0 ↔ axial h := by
  fin_cases h <;> decide +kernel

private theorem axial_centralizer (h u : Label) (ha : axial h)
    (c : Commute (unit h) (unit u)) : u = 0 ∨ u = h := by
  have check : ∀ i j : Label, axial i → pos (coords i) (coords j) = true →
      j = 0 ∨ j = i := by decide +kernel
  exact check h u ha ((pos_unit h u).mpr c.eq)

private theorem flip_axis (h : Label) (ha : axial h) :
    unit (transverse h) * unit h * (unit (transverse h))⁻¹ = -unit h := by
  have check : ∀ i : Label, axial i → negSign (coords (transverse i)) (coords i) = true := by
    decide +kernel
  have anti := (neg_unit (transverse h) h).mp (check h ha)
  rw [anti, neg_mul, mul_assoc, mul_inv_cancel, mul_one]

/-- An even native frame reverses the signed throat while fixing the commuting
horizontal class exactly when the throat is a coordinate axis. -/
theorem native_reversal_iff (h u : Label) (c : Commute (unit h) (unit u)) :
    (∃ k : Label, unit k * unit h * (unit k)⁻¹ = -unit h ∧
      SameClass (unit k * unit u * (unit k)⁻¹) (unit u)) ↔ h = 1 ∨ h = 2 ∨ h = 3 := by
  constructor
  · rintro ⟨k, flip, _⟩
    have anti : unit k * unit h = -(unit h * unit k) := by
      rw [← neg_mul]
      exact mul_inv_eq_iff_eq_mul.mp flip
    have rat := (neg_correct k h).mp ((neg_unit k h).mpr anti)
    exact (real_axes h).mp
      ((anticommutation_iff _ _ (nonzero k) (nonzero h)).mp rat).2.1
  · intro ha
    have flip := flip_axis h ha
    refine ⟨transverse h, flip, ?_⟩
    rcases axial_centralizer h u ha c with rfl | rfl
    · have e : unit 0 = 1 := by
        apply Subtype.ext
        change realify (native 0) = 1
        have idRat : native 0 = 1 := by decide +kernel
        rw [idRat]
        ext <;> simp [realify]
      exact Or.inl (by rw [e, mul_one, mul_inv_cancel])
    · exact Or.inr flip

end D5.S3.Quantum.AURICOmega.Klein64SignedNormalFrames
