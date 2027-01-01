/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Finite
   mirror-E: none(waiver:finite-mathematical-argument)
   anchors: []
   utility: none
   digest: Hamming distances and unit-weight certificates. -/

module

public import Mathlib.Data.Fin.VecNotation
public import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Basic


/-! Hamming distances and unit-weight certificates. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

@[expose] public def countD (x y : Cube L) : ℕ := ∑ i, if x i = y i then 0 else 1

public theorem unit_dist (x y : Cube L) :
    dist (fun _ => (1 : K)) (bits x) (bits y) = (countD x y : K) := by
  unfold dist countD
  rw [Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [bits]
  cases x i <;> cases y i <;> simp [bit]

@[expose] public def setsOf (x : Fin P → Cube L) (i : Fin L) : SetP P :=
  univ.filter fun a => x a i

public theorem occ_sets (x : Fin P → Cube L) (a : Fin P) : occ (setsOf x) a = x a := by
  funext i
  simp [occ, setsOf]

@[expose] public def units (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : Fin P → Cube L) (y : Fin P → Cube R) : Spec K P L R :=
  ⟨setsOf x, setsOf y, fun _ => 1, fun _ => 1, fun _ => zero_le_one, fun _ => zero_le_one⟩

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
