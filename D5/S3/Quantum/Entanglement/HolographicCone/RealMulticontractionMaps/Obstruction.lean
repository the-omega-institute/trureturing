/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Obstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Obstruction
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Obstruction.SimplexMulticontractionSoundTernary; result=D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Obstruction.simplex_soundness_refutation; claim=D5/S3/Quantum/Entanglement/HolographicCone/RealMulticontractionMaps/Obstruction.SimplexMulticontractionSoundTernary
   digest: A ternary simplex certificate coexists with a strict graph inequality failure. -/


import D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps.Gap



/-! A ternary simplex certificate coexists with a strict graph inequality failure. -/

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

public abbrev Tri := fun _ : T => T
public def labels : Six → Cube Tri :=
  ![![0, 1, 0], ![0, 0, 1], ![1, 2, 0], ![1, 0, 2], ![2, 0, 2], ![2, 1, 0]]
public def badSpec : Spec ℚ Six Tri (fun _ : Unit => T) :=
  ⟨labels, fun a _ => lab a, fun _ => 1, fun _ => 2, by simp, by simp⟩
public def point : Six → T → ℚ :=
  ![mid 0 0, mid 1 1, mid 2 2, mid 0 1, mid 1 2, mid 0 2]
public def code : T → T → T → Six :=
  ![![![3, 1, 4], ![0, 3, 3], ![3, 3, 3]],
    ![![4, 4, 2], ![3, 3, 5], ![1, 3, 4]],
    ![![5, 4, 2], ![0, 3, 5], ![3, 3, 5]]]
public def gapD : Six → Six → ℕ :=
  ![![0, 2, 2, 1, 2, 1], ![2, 0, 2, 1, 1, 2], ![2, 2, 0, 2, 1, 1],
    ![1, 1, 2, 0, 1, 1], ![2, 1, 1, 1, 0, 1], ![1, 2, 1, 1, 1, 0]]

public def neq (i j : T) : ℕ := if i = j then 0 else 1

set_option maxHeartbeats 4000000 in
-- Finite color enumeration expands the stated coordinate and edge sums.
set_option maxRecDepth 8000 in
private theorem table : ∀ a b c d e f : T, gapD (code a b c) (code d e f) ≤
    neq a d + (neq b e + neq c f) := by decide +kernel

set_option maxHeartbeats 3000000 in
-- Finite color enumeration expands the stated coordinate and edge sums.
private theorem metric (i j : Six) : 2 * tv (point i) (point j) = (gapD i j : ℚ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [tv, Fin.sum_univ_succ, point, mid, atom, gapD, abs_of_neg, abs_of_pos]

public def witness (u : Cube Tri) (_ : Unit) := point (code (u 0) (u 1) (u 2))

private theorem eqD (x y : T) : (neq x y : ℚ) = δ x y := by
  by_cases h : x = y <;> simp [h, neq, δ]

public theorem simplex_certificate : IsSimplexMulticontractionMap badSpec witness := by
  refine ⟨fun u _ => ?_, fun a _ => ?_, fun u v => ?_⟩
  · unfold witness
    generalize code _ _ _ = i
    fin_cases i <;> exact mid_simplex _ _
  · fin_cases a <;> funext i <;> fin_cases i <;>
      norm_num [witness, badSpec, labels, lab, code, point, mid, atom]
  · have t := Nat.cast_le (α := ℚ) |>.mpr (table (u 0) (u 1) (u 2) (v 0) (v 1) (v 2))
    simp only [Nat.cast_add, eqD] at t
    simpa [badSpec, witness, metric, dist, Fin.sum_univ_succ] using t

public def input : Six ⊕ T → Cube Tri := Sum.elim labels (fun i => ![i, 0, 0])

set_option maxHeartbeats 2000000 in
-- Finite color enumeration expands the stated coordinate and edge sums.
public theorem simplex_multicontraction_unsound :
    IsSimplexMulticontractionMap badSpec witness ∧
    (∑ i, badSpec.α i * S (wheel id) (fun a => badSpec.x a i)) ≤ 15 ∧
    (∑ j, badSpec.β j * S (wheel id) (fun a => badSpec.y a j)) = 16 ∧ ¬ Valid badSpec := by
  have up : (∑ i, badSpec.α i * S (wheel id) (fun a => badSpec.x a i)) ≤ 15 := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((minimum (wheel id) Sum.inl_injective (fun a => badSpec.x a i)).2
        (fun v => input v i) (fun _ => rfl)) (badSpec.ha i)).trans ?_
    rw [exchange]
    norm_num [dist, Fin.sum_univ_succ, wheel, input, badSpec, labels, δ]
  have low : (∑ j, badSpec.β j * S (wheel id) (fun a => badSpec.y a j)) = 16 := by
    simp only [badSpec, Fintype.sum_unique]
    rw [wheel_exact id lab (fun _ => rfl)]
    norm_num
  refine ⟨simplex_certificate, up, low, fun hv => ?_⟩
  have h := (hv (wheel id) Sum.inl_injective).trans up
  rw [low] at h
  norm_num at h

public def SimplexMulticontractionSoundTernary : Prop :=
  ∀ (A I J : Type) [Fintype A] [Fintype I] [Fintype J]
    (s : Spec ℚ A (fun _ : I => T) (fun _ : J => T))
    (f : Cube (fun _ : I => T) → (j : J) → T → ℚ),
    IsSimplexMulticontractionMap s f → Valid s

public theorem simplex_soundness_refutation : ¬ SimplexMulticontractionSoundTernary := by
  intro h
  exact simplex_multicontraction_unsound.2.2.2 (h Six T Unit badSpec witness simplex_certificate)
end D5.S3.Quantum.Entanglement.HolographicCone.RealMulticontractionMaps
-- The utility header binds the complete qualified claim and result selectors.
set_option linter.style.longLine.maxLineLength 440
