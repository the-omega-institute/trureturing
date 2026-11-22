/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relative C2 for an odd twisted module of a norm-four axis. -/

import D5.S3.VertexAlgebra.Lattice.NormFourVacuumC2Algebra
import D5.S3.VertexAlgebra.Lattice.NormFourZhuAlgebra.Core
import D5.S3.VertexAlgebra.TwistedGround.Orbifold.OriginalOrbifoldTranslation

/-! Relative C₂ of the actual fixed norm-four axis acting on the negative twisted sector.
The fixed-source integer mode law comes from `OriginalOrbifoldField.fixedParitySlice_borcherds`.
The mode reductions follow Dong–Li–Mason, arXiv:q-alg/9703016v2, §12. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

open LatticeGeneratingFieldLocality (LatticeData Charge bilinear)
open LatticeInvolution (FixedCarrier fixedMode)
open HalfFock.LatticeHalfFockParityField (paritySpace fixedParitySlice)
open Lattice.NormFourVacuumIrreducible (vacuumDescendants)
open Lattice.NormFourZhuAlgebra.Core (descendants_fixed)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators VertexOperator

open private translation_closed
  from D5.S3.VertexAlgebra.Lattice.NormFourVacuumVertexAlgebra

variable {D : LatticeData} {hu : IsUnit D.G.det} {a : Charge D} {s : ℂ}

abbrev Odd (D : LatticeData) (hu : IsUnit D.G.det) := ↥(paritySpace D hu (-1))

abbrev Axis (D : LatticeData) (a : Charge D) (s : ℂ) := ↥(vacuumDescendants D a s)

private def fixedInclusion (u : Axis D a s) : FixedCarrier D :=
  ⟨u.val, descendants_fixed D a s u.property⟩

/-- Literal integer mode of a fixed source on the negative twisted sector. -/
def ρ (u : FixedCarrier D) (n : ℤ) : Module.End ℂ (Odd D hu) :=
  (fixedParitySlice D hu (-1) u)[[n]]

/-- Relative C₂ for the axis vacuum algebra inside the actual fixed lattice. -/
def relativeC2 (D : LatticeData) (hu : IsUnit D.G.det) (a : Charge D) (s : ℂ) :
    Submodule ℂ (Odd D hu) :=
  Submodule.span ℂ {z | ∃ (u : Axis D a s) (m : Odd D hu), z = ρ (fixedInclusion u) (-2) m}

local notation "C" => relativeC2 D hu a s
local notation "π" => Submodule.mkQ (relativeC2 D hu a s)

private theorem source_iterate (u v : FixedCarrier D) (m : Odd D hu) (r q : ℤ) :
    ρ (fixedMode D u r v) q m =
      ∑ᶠ i : ℕ, (((-1 : ℂ)^i) * integerBinomial r i) •
        (ρ u (r-i) (ρ v (q+i) m) - epsilon r • ρ v (q+r-i) (ρ u i m)) := by
  have h := (OriginalOrbifoldField.fixedParitySlice_borcherds D hu u v m 0 q r).2.2.2
  dsimp only at h
  rw [finsum_eq_single _ 0] at h
  · simpa only [Nat.cast_zero, add_zero, zero_add, sub_zero, integerBinomial,
      Ring.choose_zero_right, Int.cast_one, one_smul, ρ] using h
  · intro i hi
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hi)]

private def axisTranslation (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u : Axis D a s) : Axis D a s :=
  ⟨LatticeSugawaraConformal.translation D u.val, translation_closed D a ha s hs u.val u.property⟩

theorem higher_mode_mem (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u : Axis D a s) (m : Odd D hu) (n : ℤ) (hn : n ≤ -2) :
    ρ (fixedInclusion u) n m ∈ C := by
  suffices h : ∀ (k : ℕ) (u : Axis D a s),
      ρ (fixedInclusion u) (-(k : ℤ) - 2) m ∈ C by
    simpa only [show -(((-n - 2).toNat : ℕ) : ℤ) - 2 = n by omega] using h (-n - 2).toNat u
  intro k
  induction k with
  | zero =>
    intro u
    exact Submodule.subset_span ⟨u, m, by simp⟩
  | succ k ih =>
    intro u
    have mem := ih (axisTranslation ha hs u)
    have derivative := OriginalOrbifoldTranslation.vm_translation D hu
      (-(k : ℤ) - 2) (fixedInclusion u) m
    change ρ (fixedInclusion (axisTranslation ha hs u)) (-(k : ℤ) - 2) m =
      -((-(k : ℤ) - 2 : ℤ) : ℂ) • ρ (fixedInclusion u) (-(k : ℤ) - 2 - 1) m at derivative
    rw [derivative] at mem
    have hnz : -((-(k : ℤ) - 2 : ℤ) : ℂ) ≠ 0 := by
      apply neg_ne_zero.mpr
      exact_mod_cast (show -(k : ℤ) - 2 ≠ 0 by omega)
    rw [Nat.cast_succ, show -((k : ℤ) + 1) - 2 = -(k : ℤ) - 2 - 1 by omega]
    exact (Submodule.smul_mem_iff C hnz).mp mem

private theorem finsum_mem {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (P : Submodule ℂ V) (f : ℕ → V) (h : ∀ i, f i ∈ P) : (∑ᶠ i, f i) ∈ P := by
  classical
  by_cases hf : Function.HasFiniteSupport f
  · rw [finsum_eq_sum f hf]
    exact P.sum_mem fun i _ => h i
  · rw [finsum_of_infinite_support hf]
    exact P.zero_mem

/-- An actual vacuum C₂ generator has zero (-1)-mode on the relative quotient. -/
theorem minus_two_iterate_mem (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u v : Axis D a s) (m : Odd D hu) :
    ρ (fixedMode D (fixedInclusion u) (-2) (fixedInclusion v)) (-1) m ∈ C := by
  rw [source_iterate]
  refine finsum_mem C _ ?_
  intro i
  apply (C).smul_mem
  have h₁ := higher_mode_mem ha hs u (ρ (fixedInclusion v) (-1+i) m) (-2-i) (by omega)
  have h₂ := higher_mode_mem ha hs v (ρ (fixedInclusion u) i m) (-1 + -2 - i) (by omega)
  exact @Submodule.sub_mem ℂ (Odd D hu) _ (paritySpace D hu (-1)).addCommGroup
    (paritySpace D hu (-1)).module C _ _ h₁ ((C).smul_mem (epsilon (-2)) h₂)

#print axioms higher_mode_mem
#print axioms minus_two_iterate_mem

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2
