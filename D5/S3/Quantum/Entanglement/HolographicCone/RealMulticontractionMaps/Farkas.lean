/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Farkas
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Affine probability constraints and explicit dual graph capacities. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Model


/-! Finite affine probability and contraction constraints with zero-output consistency. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {A I J V E : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype E]
variable {X : I → Type} {Y : J → Type}
variable [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
variable [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)]

variable (s : Spec K A X Y)
public abbrev Pair (X : I → Type) := Cube X × Cube X
public abbrev Col := Σ j, Part s j
public abbrev Row := Pair X ⊕ (Col s ⊕ (J ⊕ J))
public def unpack (f : Col s → K) : Law s := fun j p => f ⟨j, p⟩
public def row : Row s → (Col s → K) → K :=
  Sum.elim (fun e f => (∑ j, s.β j * sep s (unpack s f) j e.1 e.2) - dist s e.1 e.2)
    (Sum.elim (fun c f => -f c) (Sum.elim
      (fun j f => (∑ p, unpack s f j p) - 1)
      (fun j f => 1 - ∑ p, unpack s f j p)))

omit [IsStrictOrderedRing K] [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)] [Fintype A] in
public theorem row_affine (i : Row s) (f g : Col s → K) (t : K) :
    row s i (fun x => f x + t * g x) = row s i f + t * (row s i g - row s i 0) := by
  rcases i with e|c|j|j
  · simp only [row, sep, unpack, Sum.elim_inl, add_mul, mul_assoc, sum_add_distrib,
      ← mul_sum, mul_add, Pi.zero_apply, zero_mul, sum_const_zero, mul_zero, zero_sub,
      sub_neg_eq_add, sub_add_cancel]
    rw [show (∑ j, s.β j * (t * ∑ p : Part s j, g ⟨j, p⟩ * δ (p.val e.1) (p.val e.2))) =
        t * ∑ j, s.β j * ∑ p : Part s j, g ⟨j, p⟩ * δ (p.val e.1) (p.val e.2) by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _]
    ring
  · simp only [row, sep, unpack, Sum.elim_inr, Sum.elim_inl, neg_add_rev, Pi.zero_apply,
      neg_zero, sub_zero, mul_neg]
    ring
  · simp only [row, sep, unpack, Sum.elim_inr, Sum.elim_inl, sum_add_distrib,
      ← mul_sum, Pi.zero_apply, sum_const_zero, zero_sub, sub_neg_eq_add, sub_add_cancel]
    ring
  · simp only [row, sep, unpack, Sum.elim_inr, sum_add_distrib, ← mul_sum,
      Pi.zero_apply, sum_const_zero, sub_zero, sub_sub_cancel_left, mul_neg]
    ring

public def ZeroConsistent := ∀ j, s.β j = 0 → Nonempty (Part s j)

omit [Fintype A] [Fintype J] [∀ j, Fintype (Y j)]
    [∀ i, Nonempty (X i)] [∀ j, Nonempty (Y j)] in
public theorem dual_budget_nonneg (w : Pair X → K) (hw : ∀ e, 0 ≤ w e) :
    0 ≤ ∑ e : Pair X, w e * dist s e.1 e.2 :=
  sum_nonneg fun e _ => mul_nonneg (hw e) (dist_nonneg s _ _)

public def dualGraph (w : Pair X → K) (hw : ∀ e, 0 ≤ w e) :
    Graph K A (A ⊕ Cube X) (Pair X ⊕ A) :=
  let D := ∑ e : Pair X, w e * dist s e.1 e.2
  let M := ∑ j, (D + 1) / s.β j
  have dn : 0 ≤ D := dual_budget_nonneg s w hw
  have mp : 0 ≤ M := sum_nonneg fun j _ =>
    div_nonneg (by linarith) (s.hb j)
  ⟨Sum.inl, Sum.elim (fun e => .inr e.1) Sum.inl,
    Sum.elim (fun e => .inr e.2) (fun a => .inr (s.x a)),
    Sum.elim w (fun _ => M), by
      rintro (e|a)
      · exact hw e
      · exact mp⟩

end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
