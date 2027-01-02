/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Boundary
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Boundary consistency at positive output coefficients. -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Coarea


/-! Boundary consistency at positive output coefficients. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

variable (s : Spec K P L R)
@[expose] public def singleEdge (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b : Fin P) : Graph K P (Fin P) :=
  ⟨fun e => if e = (a, b) then 1 else 0, fun e => by
    by_cases h : e = (a, b) <;> simp [h], id⟩

public theorem edge_entropy (a b : Fin P) (A : SetP P) :
    entropy (singleEdge K a b) A =
    |(bit (decide (a ∈ A)) : K) - bit (decide (b ∈ A))| := by
  let g := singleEdge K a b
  have h (i) : optimal g A i = decide (i ∈ A) :=
    (minimum_cut g (feasible_inj g Function.injective_id A)).1 i
  change cost g (optimal g A) = _
  unfold cost TV
  simp only [h]
  simp [g, singleEdge, ite_mul]

public theorem positive_boundary (hv : Valid s) {a b} (he : occ s.I a = occ s.I b)
    (j) (hj : 0 < s.β j) : occ s.J a j = occ s.J b j := by
  have h := hv (singleEdge K a b) Function.injective_id
  unfold Holds at h
  have e (i) : decide (a ∈ s.I i) = decide (b ∈ s.I i) := congrFun he i
  simp only [edge_entropy, e, sub_self, abs_zero, mul_zero, sum_const_zero] at h
  have q := (single_le_sum (f := fun k => s.β k *
    |(bit (decide (a ∈ s.J k)) : K) - bit (decide (b ∈ s.J k))|)
    (fun k _ => mul_nonneg (s.hb k) (abs_nonneg _)) (mem_univ j)).trans h
  change s.β j * |(bit (occ s.J a j) : K) - bit (occ s.J b j)| ≤ 0 at q
  cases ha : occ s.J a j <;> cases hb : occ s.J b j <;> first
    | rfl
    | simp only [ha, hb] at q
      norm_num [bit] at q
      exact (not_le.mpr hj q).elim

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
