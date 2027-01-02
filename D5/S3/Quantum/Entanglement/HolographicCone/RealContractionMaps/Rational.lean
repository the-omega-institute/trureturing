/- GID: D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Rational
   mirror-E: none(waiver:finite-mathematical-argument)
   anchors: []
   utility: none
   digest: Exact rational certificates for real-valid inequalities. -/


import Mathlib.Data.Rat.BigOperators
import D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps.Duality


/-! Exact rational certificates for real-valid inequalities. -/

set_option autoImplicit false

open Finset
attribute [local instance 10] Classical.propDecidable
noncomputable section
namespace D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {P L R : ℕ} {V : Type} [Fintype V]

variable (s : Spec ℚ P L R) (g : Graph ℚ P V)

public def realSpec : Spec ℝ P L R :=
  ⟨s.I, s.J, fun i => s.α i, fun j => s.β j,
    fun i => by exact_mod_cast s.ha i, fun j => by exact_mod_cast s.hb j⟩
public def realGraph : Graph ℝ P V :=
  ⟨fun e => g.w e, fun e => by exact_mod_cast g.hw e, g.b⟩

public theorem cast_bit (b : Bool) : ((bit b : ℚ) : ℝ) = bit b := by
  cases b <;> simp [bit]

private theorem cast_cost (c : V → Bool) :
    ((cost g c : ℚ) : ℝ) = cost (realGraph g) c := by
  simp [cost, TV, cast_bit, realGraph]

public theorem cast_entropy (A : SetP P) (hb : Function.Injective g.b) :
    ((entropy g A : ℚ) : ℝ) = entropy (realGraph g) A := by
  have q := minimum_cut g (feasible_inj g hb A)
  have r := minimum_cut (realGraph g) (feasible_inj _ hb A)
  apply le_antisymm
  · have h := q.2 _ r.1
    rw [show entropy (realGraph g) A = _ from (cast_cost g (optimal (realGraph g) A)).symm]
    exact_mod_cast h
  · exact (r.2 _ q.1).trans_eq (cast_cost g (optimal g A)).symm

end D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps
