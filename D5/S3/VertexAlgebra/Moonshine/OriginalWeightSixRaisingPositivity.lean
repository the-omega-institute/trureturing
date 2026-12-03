/- GID: D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixRaisingPositivity
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Positive adjacent raising operator from actual modes and raw c=72 Ward rows. -/

import D5.S3.VertexAlgebra.Moonshine.WeightSevenMixedPrimaryGram

/-! Omega original.

The source is the supplied original weight-four primary subspace. The
full weight-four, five and six spaces are finite dimensional subspaces of
the ambient Hermitian state space; all projections are orthogonal. The
transfers S, R, Q are defined from the actual modes 3, 2, 1, respectively.
The vacuum map is the conjugate-field pairing, without norm division.

The two full raising Grams are derived using `WardResolution.mixed_gram`
from unsolved orthogonal resolutions into actual projected Virasoro words.
The same S, R and vacuum map occur in both resolutions. Radial compression
identifies opposite modes with adjoints, and the two actual downward
products have the common value (4/9) times the opposite rank-one map.
Neither a solved Gram decomposition nor the final operator is an input.

At r=0, Borcherds with p=5 and p=4 has finite binomial support, independently
of OPE truncation. Subtraction leaves the five actual singular insertions
with coefficients 1,4,6,4,1. Their compressed operator is a positive sum
of primary Grams and the vacuum pairing Gram. Reduction of these singular
states to primary neutral zero modes is not asserted here.

This is a conditional finite-algebra theorem. The supplied grades,
primary subspaces, c=72 Ward rows and radial identities are analytic
inputs, not a construction of a unitary extremal VOA. The label `abar`
is tied to `a` by the radial identities and the explicit conjugate-field
vacuum overlaps, rather than by a constructed ambient conjugation.

proof_shape: content. Finite Borcherds cancellation and exact contraction
of the raw Ward rows eliminate the two full-target Grams.
admission_basis: escape-witness. The five singular states remain on the
left of the derived operator identity; its positive right side is proved.
Source and unfinished source-bound escape registration:
https://github.com/the-omega-institute/trureturing-requests/issues/1240#issuecomment-7363628453.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.Moonshine.OriginalWeightSixRaisingPositivity

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open StateField.BorcherdsPermutations (modesOfStateField)
open StateFieldResidueReconstruction (integerBinomial epsilon)
open WeightSevenMixedPrimaryGram (WardResolution)
open scoped BigOperators

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {F : StateFieldVertexAlgebra V}

local notation "μ" => modesOfStateField F.stateField

private def commutator (p : ℤ) (a abar x : V) : V :=
  μ p abar (μ (6 - p) a x) - μ (6 - p) a (μ p abar x)

private theorem borcherds_split (p : ℕ) (a abar x : V) :
    commutator (F := F) p a abar x =
      ∑ j ∈ Finset.range (p + 1),
        integerBinomial p j • μ (6 - (j : ℤ)) (μ j abar a) x := by
  classical
  have h := (F.borcherds abar a x p (6 - p) 0).2.2.2
  change (∑ᶠ j : ℕ, integerBinomial p j •
      μ ((p : ℤ) + (6 - p) - j) (μ (0 + j) abar a) x) =
    ∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * integerBinomial 0 j) •
      (μ ((p : ℤ) + 0 - j) abar (μ (6 - p + j) a x) -
        epsilon 0 • μ (6 - p + 0 - j) a (μ ((p : ℤ) + j) abar x)) at h
  rw [finsum_eq_sum_of_support_subset (s := Finset.range (p + 1)),
    finsum_eq_single _ 0] at h
  · simpa [commutator, integerBinomial, epsilon,
      show (p : ℤ) + (6 - p) = 6 by omega] using h.symm
  · intro j hj
    simp [integerBinomial, Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj)]
  · intro j hj
    refine Finset.mem_range.mpr (Nat.lt_of_not_ge fun hge => hj ?_)
    have hz : Ring.choose (p : ℤ) j = 0 := by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : p < j), Nat.cast_zero]
    simp [integerBinomial, hz]

private theorem adjacent_commutator (a abar x : V) :
    commutator (F := F) 5 a abar x - commutator (F := F) 4 a abar x =
      μ 5 (μ 1 abar a) x + (4 : ℂ) • μ 4 (μ 2 abar a) x +
        (6 : ℂ) • μ 3 (μ 3 abar a) x +
        (4 : ℂ) • μ 2 (μ 4 abar a) x + μ 1 (μ 5 abar a) x := by
  have h5 := borcherds_split (F := F) 5 a abar x
  have h4 := borcherds_split (F := F) 4 a abar x
  have c52 : Ring.choose (5 : ℤ) 2 = 10 := by decide +kernel
  have c53 : Ring.choose (5 : ℤ) 3 = 10 := by decide +kernel
  have c54 : Ring.choose (5 : ℤ) 4 = 5 := by decide +kernel
  have c55 : Ring.choose (5 : ℤ) 5 = 1 := by decide +kernel
  have c42 : Ring.choose (4 : ℤ) 2 = 6 := by decide +kernel
  have c43 : Ring.choose (4 : ℤ) 3 = 4 := by decide +kernel
  have c44 : Ring.choose (4 : ℤ) 4 = 1 := by decide +kernel
  norm_num [Finset.sum_range_succ, integerBinomial, c52, c53, c54, c55, c42, c43, c44]
    at h5 h4
  linear_combination (norm := module) h5 - h4

/-- Full grades 4,5,6 and their primary subspaces. The ambient state space
need not be finite dimensional or complete. -/
structure Geometry (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  grade : Fin 3 → Submodule ℂ V
  finite : ∀ w, FiniteDimensional ℂ (grade w)
  primary : ∀ w, Submodule ℂ (grade w)

attribute [instance] Geometry.finite

namespace Geometry

variable (G : Geometry V)

abbrev primarySpace (w : Fin 3) := G.primary w

def project (w : Fin 3) : V →ₗ[ℂ] G.grade w :=
  (G.grade w).orthogonalProjectionOnto.toLinearMap

def primaryIncl (w : Fin 3) : G.primarySpace w →ₗ[ℂ] V :=
  (G.grade w).subtype.comp (G.primary w).subtype

def primaryProj (w : Fin 3) : V →ₗ[ℂ] G.primarySpace w :=
  (G.primary w).subtypeₗᵢ.toLinearMap.adjoint.comp (G.project w)

/-- Whole-target mode maps: indices 0,1,2 mean actual modes 3,2,1. -/
def raw (w : Fin 3) (a : G.primarySpace 0) :
    G.primarySpace 0 →ₗ[ℂ] G.grade w :=
  ((G.project w).comp (μ (3 - (w : ℤ)) (G.primaryIncl 0 a))).comp (G.primaryIncl 0)

private def fullGram (w : Fin 3) (a : G.primarySpace 0) : Module.End ℂ (G.primarySpace 0) :=
  (G.raw (F := F) w a).adjoint.comp (G.raw (F := F) w a)

/-- S, R, Q are actual lower primary projections, shared by both Ward systems. -/
def transfer (w : Fin 3) (a : G.primarySpace 0) :
    G.primarySpace 0 →ₗ[ℂ] G.primarySpace w :=
  (G.primary w).subtypeₗᵢ.toLinearMap.adjoint.comp (G.raw (F := F) w a)

/-- The vacuum functional is the actual conjugate-field pairing. -/
def vacuumMap (abar : G.primarySpace 0) : G.primarySpace 0 →ₗ[ℂ] ℂ :=
  innerₛₗ ℂ abar

/-- Actual radial identifications. The first equation identifies compressed
opposite modes with the Hilbert adjoint of the whole upward map. The second
keeps both actual downward products, with their common raw Ward value.
These are not hypotheses about a solved upward Gram. -/
structure Radial (a abar : G.primarySpace 0) : Prop where
  adjoint : ∀ (w : Fin 2) (v : V),
    G.primaryProj 0 (μ (4 + (w : ℤ)) (G.primaryIncl 0 abar) v) =
      (G.raw (F := F) w.succ a).adjoint (G.project w.succ v)
  downward : ∀ (w : Fin 2) (x : G.primarySpace 0),
    G.primaryProj 0 (μ (2 - (w : ℤ)) (G.primaryIncl 0 a)
      (μ (4 + (w : ℤ)) (G.primaryIncl 0 abar) (G.primaryIncl 0 x))) =
        (4 / 9 : ℂ) • (inner ℂ a x • a)

private structure HilbertSpace where
  carrier : Type*
  norm : NormedAddCommGroup carrier
  inner : letI := norm; InnerProductSpace ℂ carrier
  finite : letI := norm; letI := inner; FiniteDimensional ℂ carrier

private abbrev bundle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : HilbertSpace :=
  ⟨E, inferInstance, inferInstance, inferInstance⟩

private abbrev family : Fin 4 → HilbertSpace :=
  ![bundle (G.primarySpace 0), bundle (G.primarySpace 1),
    bundle (G.primarySpace 2), bundle ℂ]

/-- Blocks are P4, P5, P6 and the vacuum line, in that order. -/
abbrev blockSpace (h : Fin 4) : Type _ := (G.family h).carrier

@[reducible] instance blockNorm (h : Fin 4) : NormedAddCommGroup (G.blockSpace h) :=
  (G.family h).norm

@[reducible] instance blockInner (h : Fin 4) : InnerProductSpace ℂ (G.blockSpace h) :=
  (G.family h).inner

instance blockFinite (h : Fin 4) : FiniteDimensional ℂ (G.blockSpace h) :=
  (G.family h).finite

def blockMap (a abar : G.primarySpace 0) (h : Fin 4) :
    G.primarySpace 0 →ₗ[ℂ] G.blockSpace h :=
  match h with
  | ⟨0, _⟩ => G.transfer (F := F) 0 a
  | ⟨1, _⟩ => G.transfer (F := F) 1 a
  | ⟨2, _⟩ => G.transfer (F := F) 2 a
  | ⟨3, _⟩ => G.vacuumMap abar
  | ⟨n + 4, hn⟩ => (by omega : False).elim

private def blockGram (a abar : G.primarySpace 0) (h : Fin 4) :
    Module.End ℂ (G.primarySpace 0) :=
  (G.blockMap (F := F) a abar h).adjoint.comp (G.blockMap (F := F) a abar h)

private def blockIncl (h : Fin 4) : G.blockSpace h →ₗ[ℂ] V :=
  match h with
  | ⟨0, _⟩ => G.primaryIncl 0
  | ⟨1, _⟩ => G.primaryIncl 1
  | ⟨2, _⟩ => G.primaryIncl 2
  | ⟨3, _⟩ => LinearMap.toSpanSingleton ℂ V F.vacuum
  | ⟨n + 4, hn⟩ => (by omega : False).elim

/-- Numbers of raw descendant coordinates at target weights five and six. -/
abbrev count : Fin 2 → Fin 4 → ℕ := ![![1, 1, 0, 2], ![2, 1, 1, 4]]

private def word (w : Fin 2) (h : Fin 4) : Fin (count w h) → List ℕ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => ![[1]]
  | ⟨0, _⟩, ⟨1, _⟩ => ![[]]
  | ⟨0, _⟩, ⟨2, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨3, _⟩ => ![[5], [3, 2]]
  | ⟨1, _⟩, ⟨0, _⟩ => ![[2], [1, 1]]
  | ⟨1, _⟩, ⟨1, _⟩ => ![[1]]
  | ⟨1, _⟩, ⟨2, _⟩ => ![[]]
  | ⟨1, _⟩, ⟨3, _⟩ => ![[6], [4, 2], [3, 3], [2, 2, 2]]
  | ⟨n + 2, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 4, hn⟩ => (by omega : False).elim

private def virasoroWord (ω : V) : List ℕ → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | p :: ps => (μ (1 - (p : ℤ)) ω).comp (virasoroWord ω ps)

private def projectedWord (ω : V) (w : Fin 2) (h : Fin 4)
    (r : Fin (count w h)) : G.blockSpace h →ₗ[ℂ] G.grade w.succ :=
  ((G.project w.succ).comp (virasoroWord (F := F) ω (word w h r))).comp
    (G.blockIncl (F := F) h)

/-- Actual projected Virasoro words, with the primary empty words given by
the canonical submodule inclusions. In particular vacuum coordinates are
raw projections of descendants of the actual state-field vacuum. -/
def descendant (ω : V) (w : Fin 2) (h : Fin 4) :
    Fin (count w h) → G.blockSpace h →ₗ[ℂ] G.grade w.succ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => G.projectedWord (F := F) ω 0 0
  | ⟨0, _⟩, ⟨1, _⟩ => fun _ => (G.primary 1).subtype
  | ⟨0, _⟩, ⟨2, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨3, _⟩ => G.projectedWord (F := F) ω 0 3
  | ⟨1, _⟩, ⟨0, _⟩ => G.projectedWord (F := F) ω 1 0
  | ⟨1, _⟩, ⟨1, _⟩ => G.projectedWord (F := F) ω 1 1
  | ⟨1, _⟩, ⟨2, _⟩ => fun _ => (G.primary 2).subtype
  | ⟨1, _⟩, ⟨3, _⟩ => G.projectedWord (F := F) ω 1 3
  | ⟨n + 2, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 4, hn⟩ => (by omega : False).elim

private def gramRat (w : Fin 2) (h : Fin 4) : Fin (count w h) → Fin (count w h) → ℚ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => ![![8]]
  | ⟨0, _⟩, ⟨1, _⟩ => ![![1]]
  | ⟨0, _⟩, ⟨2, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨3, _⟩ => ![![720, 288], ![288, 5616]]
  | ⟨1, _⟩, ⟨0, _⟩ => ![![52, 24], ![24, 144]]
  | ⟨1, _⟩, ⟨1, _⟩ => ![![10]]
  | ⟨1, _⟩, ⟨2, _⟩ => ![![1]]
  | ⟨1, _⟩, ⟨3, _⟩ => ![![1260, 360, 1296, 1728], ![360, 13536, 1008, 25056],
      ![1296, 1008, 44064, 2160], ![1728, 25056, 2160, 380160]]
  | ⟨n + 2, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 4, hn⟩ => (by omega : False).elim

def wardGram (w : Fin 2) (h : Fin 4) (r s : Fin (count w h)) : ℂ := gramRat w h r s

private def overlapRat (w : Fin 2) (h : Fin 4) : Fin (count w h) → ℚ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => ![4]
  | ⟨0, _⟩, ⟨1, _⟩ => ![1]
  | ⟨0, _⟩, ⟨2, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨3, _⟩ => ![16, 40]
  | ⟨1, _⟩, ⟨0, _⟩ => ![8, 20]
  | ⟨1, _⟩, ⟨1, _⟩ => ![5]
  | ⟨1, _⟩, ⟨2, _⟩ => ![1]
  | ⟨1, _⟩, ⟨3, _⟩ => ![20, 56, 88, 192]
  | ⟨n + 2, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 4, hn⟩ => (by omega : False).elim

def wardOverlap (w : Fin 2) (h : Fin 4) (r : Fin (count w h)) : ℂ := overlapRat w h r

/-- Unsolved resolution of the actual upward mode. In the vacuum block
its `ward` field explicitly identifies the raw descendant overlap with
the conjugate-field pairing `inner abar x`. -/
abbrev WardProjection (a abar : G.primarySpace 0) (ω : V) (w : Fin 2) :=
  WardResolution (G.descendant (F := F) ω w)
    (fun h (_ : Unit) => G.blockMap (F := F) a abar h)
    (fun (_ : Unit) => G.raw (F := F) w.succ a) (wardGram w) (wardOverlap w)

private def rowRat (w : Fin 2) (h : Fin 4) : Fin (count w h) → ℚ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => ![1 / 2]
  | ⟨0, _⟩, ⟨1, _⟩ => ![1]
  | ⟨0, _⟩, ⟨2, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨3, _⟩ => ![34 / 1719, 7 / 1146]
  | ⟨1, _⟩, ⟨0, _⟩ => ![7 / 72, 53 / 432]
  | ⟨1, _⟩, ⟨1, _⟩ => ![1 / 2]
  | ⟨1, _⟩, ⟨2, _⟩ => ![1]
  | ⟨1, _⟩, ⟨3, _⟩ => ![459259 / 35151831, 10435 / 3195621,
      53686 / 35151831, 5197 / 23434554]
  | ⟨n + 2, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 4, hn⟩ => (by omega : False).elim

private def coefficientRat : Fin 2 → Fin 4 → ℚ :=
  ![![2, 1, 0, 964 / 1719], ![349 / 108, 5 / 2, 1, 21834244 / 35151831]]

private def row (w : Fin 2) (h : Fin 4) (r : Fin (count w h)) : ℂ := rowRat w h r
private def coefficient (w : Fin 2) (h : Fin 4) : ℂ := coefficientRat w h

private theorem row_certificate (w : Fin 2) (h : Fin 4) (s : Fin (count w h)) :
    ∑ r, row w h r * wardGram w h r s = wardOverlap w h s := by
  have hr : ∑ r, rowRat w h r * gramRat w h r s = overlapRat w h s := by
    fin_cases w <;> fin_cases h <;> fin_cases s <;> decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_mul, row, wardGram, wardOverlap] using
    congrArg (fun x : ℚ => (x : ℂ)) hr

private theorem coefficient_certificate (w : Fin 2) (h : Fin 4) :
    ∑ r, row w h r * wardOverlap w h r = coefficient w h := by
  have hr : ∑ r, rowRat w h r * overlapRat w h r = coefficientRat w h := by
    fin_cases w <;> fin_cases h <;> decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_mul, row, wardOverlap, coefficient] using
    congrArg (fun x : ℚ => (x : ℂ)) hr

private theorem full_gram (a abar : G.primarySpace 0) (ω : V) (w : Fin 2)
    (W : G.WardProjection (F := F) a abar ω w) :
    G.fullGram (F := F) w.succ a =
      ∑ h, coefficient w h • G.blockGram (F := F) a abar h := by
  simpa only [fullGram, blockGram] using
    W.mixed_gram (row w) (coefficient w) (row_certificate w) (coefficient_certificate w)
    (by intros; simp only [wardOverlap, starRingEnd_apply, star_ratCast])
    (by intros; simp only [coefficient, starRingEnd_apply, star_ratCast]) () ()

/-- The five actual singular insertions, before any primary neutral
zero-mode reduction. Their mode indices are 5,4,3,2,1. -/
def singularOperator (a abar : G.primarySpace 0) : Module.End ℂ (G.primarySpace 0) :=
  (G.primaryProj 0).comp
    (μ 5 (μ 1 (G.primaryIncl 0 abar) (G.primaryIncl 0 a)) +
      (4 : ℂ) • μ 4 (μ 2 (G.primaryIncl 0 abar) (G.primaryIncl 0 a)) +
      (6 : ℂ) • μ 3 (μ 3 (G.primaryIncl 0 abar) (G.primaryIncl 0 a)) +
      (4 : ℂ) • μ 2 (μ 4 (G.primaryIncl 0 abar) (G.primaryIncl 0 a)) +
      μ 1 (μ 5 (G.primaryIncl 0 abar) (G.primaryIncl 0 a))) |>.comp (G.primaryIncl 0)

private theorem compressed_difference (a abar : G.primarySpace 0)
    (R : G.Radial (F := F) a abar) :
    G.singularOperator (F := F) a abar =
      G.fullGram (F := F) 2 a - G.fullGram (F := F) 1 a := by
  apply LinearMap.ext
  intro x
  have h := congrArg (G.primaryProj 0)
    (adjacent_commutator (F := F) (G.primaryIncl 0 a) (G.primaryIncl 0 abar) (G.primaryIncl 0 x))
  have up (w : Fin 2) :
      G.primaryProj 0 (μ (4 + (w : ℤ)) (G.primaryIncl 0 abar)
        (μ (2 - (w : ℤ)) (G.primaryIncl 0 a) (G.primaryIncl 0 x))) =
        G.fullGram (F := F) w.succ a x := by
    rw [R.adjoint]
    simp only [fullGram, raw, LinearMap.comp_apply,
      show (3 : ℤ) - (w.succ : ℤ) = 2 - (w : ℤ) by simp; omega]
  have u5 := up 1
  have u4 := up 0
  have d5 := R.downward 1 x
  have d4 := R.downward 0 x
  norm_num at u5 u4 d5 d4
  norm_num [commutator, map_sub, map_add, map_smul] at h
  rw [u5, u4, d5, d4] at h
  simp only [singularOperator, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, map_add, map_smul]
  linear_combination (norm := module) -h

/-- The original weight-four adjacent raising operator is a positive
primary Gram sum. The left side retains all five actual neutral singular
insertions. Every dagger is `LinearMap.adjoint`; the vacuum Gram uses the
unnormalised conjugate-field pairing. -/
theorem positive_primary_gram (a abar : G.primarySpace 0) (ω : V)
    (R : G.Radial (F := F) a abar)
    (W5 : G.WardProjection (F := F) a abar ω 0)
    (W6 : G.WardProjection (F := F) a abar ω 1) :
    G.singularOperator (F := F) a abar =
      (G.transfer (F := F) 2 a).adjoint.comp (G.transfer (F := F) 2 a) +
      (3 / 2 : ℂ) • (G.transfer (F := F) 1 a).adjoint.comp (G.transfer (F := F) 1 a) +
      (133 / 108 : ℂ) • (G.transfer (F := F) 0 a).adjoint.comp (G.transfer (F := F) 0 a) +
      (235712 / 3905759 : ℂ) • (G.vacuumMap abar).adjoint.comp (G.vacuumMap abar) ∧
    ∀ x, 0 ≤ (inner ℂ x (G.singularOperator (F := F) a abar x)).re := by
  have five := G.full_gram (F := F) a abar ω 0 W5
  have six := G.full_gram (F := F) a abar ω 1 W6
  have difference := G.compressed_difference a abar R
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) by decide] at five six
  norm_num [coefficient, coefficientRat, blockGram, blockMap,
    Matrix.cons_val_zero', Matrix.cons_val_succ'] at five six
  have identity : G.singularOperator (F := F) a abar =
      (G.transfer (F := F) 2 a).adjoint.comp (G.transfer (F := F) 2 a) +
      (3 / 2 : ℂ) • (G.transfer (F := F) 1 a).adjoint.comp (G.transfer (F := F) 1 a) +
      (133 / 108 : ℂ) • (G.transfer (F := F) 0 a).adjoint.comp (G.transfer (F := F) 0 a) +
      (235712 / 3905759 : ℂ) • (G.vacuumMap abar).adjoint.comp (G.vacuumMap abar) := by
    rw [difference, six, five]
    module
  refine ⟨identity, fun x => ?_⟩
  rw [identity]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_add_right, inner_smul_right, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_num [Complex.add_re, Complex.mul_re, pow_two]
  positivity

#print axioms positive_primary_gram

end Geometry

end

end D5.S3.VertexAlgebra.Moonshine.OriginalWeightSixRaisingPositivity
