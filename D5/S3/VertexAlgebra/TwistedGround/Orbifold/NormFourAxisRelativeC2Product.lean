/- GID: D5/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/TwistedGround/Orbifold/NormFourAxisRelativeC2Product
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Iterates of minus-one products modulo the relative C2 subspace. -/

import D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

/-! Relative C₂ of the actual fixed norm-four axis acting on the negative twisted sector.
The fixed-source integer mode law comes from `OriginalOrbifoldField.fixedParitySlice_borcherds`.
The mode reductions follow Dong–Li–Mason, arXiv:q-alg/9703016v2, §12. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

namespace D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

open LatticeGeneratingFieldLocality (LatticeData Charge bilinear)
open LatticeInvolution (fixedMode)
open HalfFock.LatticeHalfFockParityField (paritySpace)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open scoped BigOperators

open private fixedInclusion source_iterate from D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2

variable {D : LatticeData} {hu : IsUnit D.G.det} {a : Charge D} {s : ℂ}

local notation "C" => relativeC2 D hu a s
local notation "π" => Submodule.mkQ (relativeC2 D hu a s)

private theorem quotient_finsum_sub {V : Type*} [AddCommGroup V] [Module ℂ V]
    (P : Submodule ℂ V) (f g : ℕ → V)
    (hf : Function.HasFiniteSupport f) (hg : Function.HasFiniteSupport g)
    (hfirst : ∀ i : ℕ, i ≠ 0 → f i ∈ P) (hsecond : ∀ i, g i ∈ P) :
    P.mkQ (∑ᶠ i : ℕ, (f i - g i)) = P.mkQ (f 0) := by
  classical
  rw [finsum_sub_distrib hf hg, map_sub, map_finsum P.mkQ hf, map_finsum P.mkQ hg]
  have hz (i : ℕ) : P.mkQ (g i) = 0 := (Submodule.Quotient.mk_eq_zero P).mpr (hsecond i)
  simp only [hz, finsum_zero, sub_zero]
  apply finsum_eq_single _ 0
  intro i hi
  exact (Submodule.Quotient.mk_eq_zero P).mpr (hfirst i hi)

set_option maxHeartbeats 500000 in
/-- The actual (-1)-iterate acts by composition modulo the literal relative C₂. -/
theorem minus_one_iterate_mod (ha : bilinear D a a = 4) (hs : s ^ 2 = 1)
    (u v : Axis D a s) (m : Odd D hu) :
    π (ρ (fixedMode D (fixedInclusion u) (-1) (fixedInclusion v)) (-1) m) =
      π (ρ (fixedInclusion u) (-1) (ρ (fixedInclusion v) (-1) m)) := by
  let coeff (i : ℕ) := ((-1 : ℂ)^i) * integerBinomial (-1) i
  let f (i : ℕ) : Odd D hu :=
    coeff i • ρ (fixedInclusion u) (-1-i) (ρ (fixedInclusion v) (-1+i) m)
  let g (i : ℕ) : Odd D hu :=
    coeff i • (epsilon (-1) • ρ (fixedInclusion v) (-1 + -1-i) (ρ (fixedInclusion u) i m))
  have split (i : ℕ) :
      coeff i • (ρ (fixedInclusion u) (-1-i) (ρ (fixedInclusion v) (-1+i) m) -
        epsilon (-1) • ρ (fixedInclusion v) (-1 + -1-i) (ρ (fixedInclusion u) i m)) =
          f i - g i := by
    apply Subtype.ext
    simp only [f, g, Submodule.coe_smul, Submodule.coe_sub, smul_sub]
  have h := OriginalOrbifoldField.fixedParitySlice_borcherds D hu
    (fixedInclusion u) (fixedInclusion v) m 0 (-1) (-1)
  have hf : Function.HasFiniteSupport f := by simpa only [f, coeff, ρ, zero_add] using h.2.1
  have hg : Function.HasFiniteSupport g := by simpa only [g, coeff, ρ, zero_add] using h.2.2.1
  have reduce := @quotient_finsum_sub (Odd D hu)
    (paritySpace D hu (-1)).addCommGroup (paritySpace D hu (-1)).module C f g hf hg
    (fun i hi => (C).smul_mem (coeff i) (higher_mode_mem ha hs u
      (ρ (fixedInclusion v) (-1+i) m) (-1-i) (by omega)))
    (fun i => (C).smul_mem (coeff i) ((C).smul_mem (epsilon (-1))
      (higher_mode_mem ha hs v (ρ (fixedInclusion u) i m) (-1 + -1-i) (by omega))))
  have hzero : f 0 = ρ (fixedInclusion u) (-1) (ρ (fixedInclusion v) (-1) m) := by
    simp only [f, coeff, pow_zero, integerBinomial, Ring.choose_zero_right, Int.cast_one,
      mul_one, one_smul, Nat.cast_zero, sub_zero, add_zero]
  have it := source_iterate (fixedInclusion u) (fixedInclusion v) m (-1) (-1)
  let q : _ := fun (x : Odd D hu) => π x
  change q _ = q _
  let term (i : ℕ) : Odd D hu :=
    coeff i • (ρ (fixedInclusion u) (-1-i) (ρ (fixedInclusion v) (-1+i) m) -
      epsilon (-1) • ρ (fixedInclusion v) (-1 + -1-i) (ρ (fixedInclusion u) i m))
  have h1 : q (ρ (fixedMode D (fixedInclusion u) (-1) (fixedInclusion v)) (-1) m) =
      q (∑ᶠ i : ℕ, term i) := congrArg q it
  have s12 : (∑ᶠ i : ℕ, term i) = ∑ᶠ i : ℕ, (f i - g i) :=
    @finsum_congr (Odd D hu) ℕ (paritySpace D hu (-1)).addCommMonoid term
      (fun i => f i - g i) split
  have h2 : q (∑ᶠ i : ℕ, term i) = q (∑ᶠ i : ℕ, (f i - g i)) := congrArg q s12
  have h3 : q (∑ᶠ i : ℕ, (f i - g i)) = q (f 0) := reduce
  exact h1.trans (h2.trans (h3.trans (congrArg q hzero)))

#print axioms minus_one_iterate_mod

end D5.S3.VertexAlgebra.TwistedGround.Orbifold.NormFourAxisRelativeC2
