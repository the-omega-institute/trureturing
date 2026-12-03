/- GID: D5/S3/VertexAlgebra/Moonshine/WeightSixChargeCorrection
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Conditional higher mixed-product identity from actual modes and Ward projection. -/

import D5.S3.VertexAlgebra.Moonshine.WeightFourChargeCorrection
import Mathlib.Data.Fin.VecNotation

/-! Omega original.

For the ordinary weight-three modes, let `Aᵢ = (aᵢ)₀|P₄`, with its full
weight-six target, `Uᵢ = π₅(aᵢ)₁|P₄`, and `Xᵢ = π₆ Aᵢ`. The supplied
weight-six coordinates are finite Hilbert spaces; the primary-six inclusion
is isometric, and its adjoint is the orthogonal primary projection.

The (0,4) commutator is extracted from the actual Borcherds identity.
The analytic inputs are explicit: the lower `WardBlocks`, radial adjointness,
vanishing fourth modes on P₄, and the
antisymmetric opposite state. `WardProjection` supplies the orthogonal
descendant resolution (with no vacuum component), its actual c=72 Gram
entries and Ward overlaps. It supplies arbitrary P₃ descendant coordinates,
not their inverse-Gram values or the resulting norm identity. No existence,
unitarity or completeness theorem for an extremal VOA is asserted here.

The three P₃ coordinates are solved from the full 3 by 3 Gram system and
used to compute `Aᵢ†Aᵢ`. Subtracting the opposite raw commutators and using
`compressed_commutator` eliminates the neutral P₅ action. All primary
targets are the supplied full spaces; in particular `Xᵢ†Xᵢ` is retained.

Mathematical source: higher_ope/proof.txt, sections 1--5, in the order-23
Moonshine programme, and its exact-rational verifier.py. Ordinary modes and
radial signs follow Borcherds' vertex algebra convention. This is a
conditional necessary compatibility condition, not a construction or an
obstruction to the whole order-23 branch, and makes no literature-priority
claim.

proof_shape: content for the live inverse-Gram projection and raw-mode
compression; the private linear-algebra helpers are consumed by the final
operator identity. admission_basis: escape-witness, the solved P₃ Ward
projection on the live norm calculation. utility: none, a symbolic operator
identity on arbitrary finite-dimensional primary spaces, not an enumerated
instance, checker or numerical reduction of an existence problem.
Source-bound registration is unfinished; owner issue:
https://github.com/the-omega-institute/trureturing-requests/issues/1240#issuecomment-7357011360
-/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Moonshine.WeightSixChargeCorrection

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open StateField.BorcherdsPermutations (modesOfStateField)
open WeightFourChargeCorrection (WeightFourData)

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {P Q H K : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

/-- `H` and `K` are the full weight-six and weight-five spaces. The retraction
and `raw_lands` below identify the actual mode-zero state in these coordinates.
The primary submodules carry their inherited inner products, so their
inclusion adjoints are the orthogonal primary projections. -/
structure WeightSixData {F : StateFieldVertexAlgebra V} (B : WeightFourData F P Q)
    (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] where
  incl : H →ₗ[ℂ] V
  proj : V →ₗ[ℂ] H
  retract : proj.comp incl = LinearMap.id
  fiveIncl : K →ₗ[ℂ] V
  fiveProj : V →ₗ[ℂ] K
  five_retract : fiveProj.comp fiveIncl = LinearMap.id
  primaryFive : Submodule ℂ K
  primarySix : Submodule ℂ H
  omega : V

namespace WeightSixData

variable {F : StateFieldVertexAlgebra V} {B : WeightFourData F P Q}
  (C : WeightSixData B H K)

local notation "μ" => modesOfStateField F.stateField

/-- The full actual mixed product, with no primary truncation. -/
def raw0 (i : ZMod 23) : Q →ₗ[ℂ] H :=
  (C.proj.comp (μ 0 (B.a i))).comp B.primaryIncl

/-- Actual P₅ raising channel. -/
def raisingFive (i : ZMod 23) : Q →ₗ[ℂ] C.primaryFive :=
  C.primaryFive.subtypeₗᵢ.toLinearMap.adjoint.comp
    ((C.fiveProj.comp (μ 1 (B.a i))).comp B.primaryIncl)

/-- Orthogonal projection of the actual zero-mode product to all of P₆. -/
def raisingSix (i : ZMod 23) : Q →ₗ[ℂ] C.primarySix :=
  C.primarySix.subtypeₗᵢ.toLinearMap.adjoint.comp (C.raw0 i)

/-- Actual translation of a P₅ primary. -/
def descendantFive : C.primaryFive →ₗ[ℂ] H :=
  C.proj.comp (F.translation.comp (C.fiveIncl.comp C.primaryFive.subtype))

/-- Actual level-two P₄ descendants, ordered as L₋₂ and L₋₁². -/
def descendantFour : Fin 2 → Q →ₗ[ℂ] H :=
  ![(C.proj.comp (μ (-1) C.omega)).comp B.primaryIncl,
    (C.proj.comp (F.translation.comp F.translation)).comp B.primaryIncl]

/-- Actual level-three P₃ descendants: L₋₃, L₋₂L₋₁, L₋₁³. -/
def descendantThree : Fin 3 → P →ₗ[ℂ] H :=
  ![(C.proj.comp (μ (-2) C.omega)).comp B.weightThreeIncl,
    (C.proj.comp ((μ (-1) C.omega).comp F.translation)).comp B.weightThreeIncl,
    (C.proj.comp (F.translation.comp (F.translation.comp F.translation))).comp
      B.weightThreeIncl]

/-- The signed P₃ block fixed by radial adjointness. -/
def loweringThree (i : ZMod 23) : Q →ₗ[ℂ] P := -(B.raisingProduct (-i)).adjoint

def primaryDifference (i : ZMod 23) : Module.End ℂ Q :=
  B.primaryGram i - B.primaryGram (-i)

def chargedCommutator (i : ZMod 23) : Module.End ℂ Q :=
  (B.primaryMode i).comp (B.primaryMode (-i)) -
    (B.primaryMode (-i)).comp (B.primaryMode i)

def fluxFive (i : ZMod 23) : Module.End ℂ Q :=
  (C.raisingFive (-i)).adjoint.comp (C.raisingFive (-i)) -
    (C.raisingFive i).adjoint.comp (C.raisingFive i)

def fluxSix (i : ZMod 23) : Module.End ℂ Q :=
  (C.raisingSix (-i)).adjoint.comp (C.raisingSix (-i)) -
    (C.raisingSix i).adjoint.comp (C.raisingSix i)

/-- Exact c=72, h=3, level-three descendant Gram matrix. -/
def gramThree : Fin 3 → Fin 3 → ℂ := ![![162, 30, 72], ![30, 312, 360], ![72, 360, 2016]]

def overlapThree : Fin 3 → ℂ := ![8, 12, 24]

/-- Analytic adjoint/weight inputs for the raw (0,4) identity. None is a
compressed Gram difference or the final higher-channel identity. -/
structure RawOpposite : Prop where
  raw_lands : ∀ i q, C.incl (C.raw0 i q) = μ 0 (B.a i) (B.primaryIncl q)
  fourth_killed : ∀ i q, μ 4 (B.a i) (B.primaryIncl q) = 0
  adjoint_zero : ∀ i h, (C.raw0 i).adjoint h =
    -B.primaryProj (μ 4 (B.a (-i)) (C.incl h))
  opposite_state : ∀ i,
    μ 0 (B.a (-i)) (B.a i) - μ 0 (B.a i) (B.a (-i)) = (2 : ℂ) • B.w i
  primary_adjoint : ∀ i, (B.primaryMode i).adjoint = -B.primaryMode (-i)

/-- Orthogonal Ward projection inputs. The P₅ and P₄ coefficients are the
one- and two-dimensional Ward projections (2/5), (1/12,5/72). The P₃
coordinates are unknown maps. Their Gram equations are derived using
`gram`, the cross-family orthogonality and `ward_three`, then solved below.
`resolution` includes every P₆ component and asserts zero vacuum projection;
it is not inferred merely from the ungraded state-field axioms. -/
structure WardProjection where
  coordinate : ZMod 23 → Fin 3 → Q →ₗ[ℂ] P
  resolution : ∀ i q, C.raw0 i q =
    C.primarySix.subtype (C.raisingSix i q) +
    (2 / 5 : ℂ) • C.descendantFive (C.raisingFive i q) +
    (1 / 12 : ℂ) • C.descendantFour 0 (B.primaryMode i q) +
    (5 / 72 : ℂ) • C.descendantFour 1 (B.primaryMode i q) +
    C.descendantThree 0 (coordinate i 0 q) +
    C.descendantThree 1 (coordinate i 1 q) +
    C.descendantThree 2 (coordinate i 2 q)
  gram : ∀ r s p, (C.descendantThree r).adjoint (C.descendantThree s p) =
    gramThree r s • p
  orthogonal_six : ∀ r x,
    (C.descendantThree r).adjoint (C.primarySix.subtype x) = 0
  orthogonal_five : ∀ r x, (C.descendantThree r).adjoint (C.descendantFive x) = 0
  orthogonal_four : ∀ r s x,
    (C.descendantThree r).adjoint (C.descendantFour s x) = 0
  ward_three : ∀ i r q, (C.descendantThree r).adjoint (C.raw0 i q) =
    overlapThree r • loweringThree (B := B) i q
  ward_five : ∀ i q, C.descendantFive.adjoint (C.raw0 i q) =
    (4 : ℂ) • C.raisingFive i q
  ward_four : ∀ i q,
    (C.descendantFour 0).adjoint (C.raw0 i q) = (6 : ℂ) • B.primaryMode i q
  ward_four_twice : ∀ i q,
    (C.descendantFour 1).adjoint (C.raw0 i q) = (12 : ℂ) • B.primaryMode i q

private theorem gram_three_inverse {E : Type*} [AddCommGroup E] [Module ℂ E]
    (v₀ v₁ v₂ z : E)
    (h₀ : (162 : ℂ) • v₀ + (30 : ℂ) • v₁ + (72 : ℂ) • v₂ = (8 : ℂ) • z)
    (h₁ : (30 : ℂ) • v₀ + (312 : ℂ) • v₁ + (360 : ℂ) • v₂ = (12 : ℂ) • z)
    (h₂ : (72 : ℂ) • v₀ + (360 : ℂ) • v₁ + (2016 : ℂ) • v₂ = (24 : ℂ) • z) :
    v₀ = (955 / 22866 : ℂ) • z ∧ v₁ = (323 / 11433 : ℂ) • z ∧
      v₂ = (491 / 91464 : ℂ) • z := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (norm := module)
      (289 / 45732 : ℂ) • h₀ - (5 / 11433 : ℂ) • h₁ - (9 / 60976 : ℂ) • h₂
  · linear_combination (norm := module)
      -(5 / 11433 : ℂ) • h₀ + (31 / 7622 : ℂ) • h₁ - (65 / 91464 : ℂ) • h₂
  · linear_combination (norm := module)
      -(9 / 60976 : ℂ) • h₀ - (65 / 91464 : ℂ) • h₁ + (1379 / 2195136 : ℂ) • h₂

private theorem solved_coordinates (W : C.WardProjection) (i : ZMod 23) (q : Q) :
    W.coordinate i 0 q = (955 / 22866 : ℂ) • loweringThree (B := B) i q ∧
    W.coordinate i 1 q = (323 / 11433 : ℂ) • loweringThree (B := B) i q ∧
    W.coordinate i 2 q = (491 / 91464 : ℂ) • loweringThree (B := B) i q := by
  have row (r : Fin 3) :
      gramThree r 0 • W.coordinate i 0 q + gramThree r 1 • W.coordinate i 1 q +
        gramThree r 2 • W.coordinate i 2 q = overlapThree r • loweringThree (B := B) i q := by
    have h := congrArg (C.descendantThree r).adjoint (W.resolution i q)
    rw [W.ward_three] at h
    simpa only [map_add, map_smul, W.orthogonal_six, W.orthogonal_five,
      W.orthogonal_four, W.gram, smul_zero, zero_add, add_zero] using h.symm
  exact gram_three_inverse _ _ _ _ (by simpa [gramThree, overlapThree] using row 0)
    (by simpa [gramThree, overlapThree] using row 1)
    (by simpa [gramThree, overlapThree] using row 2)

private theorem raw_gram (W : C.WardProjection) (i : ZMod 23) :
    (C.raw0 i).adjoint.comp (C.raw0 i) =
      (C.raisingSix i).adjoint.comp (C.raisingSix i) +
      (8 / 5 : ℂ) • (C.raisingFive i).adjoint.comp (C.raisingFive i) +
      (4 / 3 : ℂ) • (B.primaryMode i).adjoint.comp (B.primaryMode i) +
      (9169 / 11433 : ℂ) • B.primaryGram (-i) := by
  have resolution : C.raw0 i =
      C.primarySix.subtype.comp (C.raisingSix i) +
      (2 / 5 : ℂ) • C.descendantFive.comp (C.raisingFive i) +
      (1 / 12 : ℂ) • (C.descendantFour 0).comp (B.primaryMode i) +
      (5 / 72 : ℂ) • (C.descendantFour 1).comp (B.primaryMode i) +
      (955 / 22866 : ℂ) • (C.descendantThree 0).comp (loweringThree (B := B) i) +
      (323 / 11433 : ℂ) • (C.descendantThree 1).comp (loweringThree (B := B) i) +
      (491 / 91464 : ℂ) • (C.descendantThree 2).comp (loweringThree (B := B) i) := by
    ext q
    have c := C.solved_coordinates W i q
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      c.1, c.2.1, c.2.2, map_smul] using W.resolution i q
  have w₃ (r : Fin 3) : (C.descendantThree r).adjoint.comp (C.raw0 i) =
      overlapThree r • loweringThree (B := B) i := LinearMap.ext (W.ward_three i r)
  have w₅ : C.descendantFive.adjoint.comp (C.raw0 i) =
      (4 : ℂ) • C.raisingFive i := LinearMap.ext (W.ward_five i)
  have w₄ : (C.descendantFour 0).adjoint.comp (C.raw0 i) =
      (6 : ℂ) • B.primaryMode i := LinearMap.ext (W.ward_four i)
  have w₄' : (C.descendantFour 1).adjoint.comp (C.raw0 i) =
      (12 : ℂ) • B.primaryMode i := LinearMap.ext (W.ward_four_twice i)
  have h := congrArg (fun A : Q →ₗ[ℂ] H => A.adjoint.comp (C.raw0 i)) resolution
  simp only [map_add, map_smulₛₗ, LinearMap.adjoint_comp, LinearMap.add_comp,
    LinearMap.smul_comp, LinearMap.comp_assoc] at h
  rw [w₅, w₄, w₄', w₃ 0, w₃ 1, w₃ 2] at h
  have zgram : (loweringThree (B := B) i).adjoint.comp (loweringThree (B := B) i) =
      B.primaryGram (-i) := by simp [loweringThree, WeightFourData.primaryGram]
  change (C.raw0 i).adjoint.comp (C.raw0 i) = _ at h
  simp only [LinearMap.comp_smul, smul_smul, zgram] at h
  change (C.raw0 i).adjoint.comp (C.raw0 i) =
    (C.raisingSix i).adjoint.comp (C.raisingSix i) + _ + _ + _ + _ + _ + _ at h
  norm_num [overlapThree, map_ofNat] at h
  linear_combination (norm := module) h

private theorem zero_four_commutator (a b x : V) :
    μ 0 a (μ 4 b x) - μ 4 b (μ 0 a x) = μ 4 (μ 0 a b) x := by
  classical
  have h := (F.borcherds a b x 0 4 0).2.2.2
  change (∑ᶠ j : ℕ, StateFieldResidueReconstruction.integerBinomial 0 j •
      μ (0 + 4 - j) (μ (0 + j) a b) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * StateFieldResidueReconstruction.integerBinomial 0 j) •
      (μ (0 + 0 - j) a (μ (4 + j) b x) -
        StateFieldResidueReconstruction.epsilon 0 • μ (4 + 0 - j) b (μ (0 + j) a x)) at h
  rw [finsum_eq_single _ 0, finsum_eq_single _ 0] at h
  · simpa [StateFieldResidueReconstruction.integerBinomial,
      StateFieldResidueReconstruction.epsilon] using h.symm
  all_goals
    intro j hj
    simp [StateFieldResidueReconstruction.integerBinomial,
      Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]

private theorem raw_difference (R : C.RawOpposite) (i : ZMod 23) :
    (C.raw0 (-i)).adjoint.comp (C.raw0 (-i)) -
      (C.raw0 i).adjoint.comp (C.raw0 i) = (2 : ℂ) • B.neutralMode i := by
  have gram (j : ZMod 23) (q : Q) :
      (C.raw0 j).adjoint (C.raw0 j q) =
        B.primaryProj (μ 4 (μ 0 (B.a j) (B.a (-j))) (B.primaryIncl q)) := by
    rw [R.adjoint_zero, R.raw_lands]
    have h := congrArg B.primaryProj
      (zero_four_commutator (F := F) (B.a j) (B.a (-j)) (B.primaryIncl q))
    simpa only [R.fourth_killed, map_zero, map_sub, zero_sub, map_neg] using h
  ext q
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [gram (-i), gram i]
  simp only [neg_neg]
  rw [← map_sub, ← LinearMap.sub_apply, ← map_sub, R.opposite_state]
  simp only [map_smul, LinearMap.smul_apply]
  rfl

/-- The conditional P₆ compatibility identity on the entire P₄ space.
The actual raising maps and their opposite Gram differences remain visible. -/
theorem weight_six_charge_correction (lower : B.WardBlocks) (R : C.RawOpposite)
    (W : C.WardProjection) (i : ZMod 23) :
    C.fluxSix i + (8 / 5 : ℂ) • C.fluxFive i +
      (2 / 3 : ℂ) • chargedCommutator (B := B) i =
        (2025 / 3811 : ℂ) • primaryDifference (B := B) i := by
  have higher := C.raw_difference R i
  rw [C.raw_gram W (-i), C.raw_gram W i] at higher
  simp only [neg_neg, R.primary_adjoint, LinearMap.neg_comp] at higher
  have lower_block := B.compressed_commutator lower i
  change B.neutralMode i + chargedCommutator (B := B) i =
    (2 / 3 : ℂ) • primaryDifference (B := B) i at lower_block
  simp only [fluxSix, fluxFive, chargedCommutator, primaryDifference] at lower_block ⊢
  linear_combination (norm := module) (2 : ℂ) • lower_block + higher

#print axioms weight_six_charge_correction

end WeightSixData

end

end D5.S3.VertexAlgebra.Moonshine.WeightSixChargeCorrection
