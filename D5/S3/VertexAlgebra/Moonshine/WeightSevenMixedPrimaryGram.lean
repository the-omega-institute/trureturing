/- GID: D5/S3/VertexAlgebra/Moonshine/WeightSevenMixedPrimaryGram
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:registration-audit-pending)
   anchors: []
   utility: none
   digest: Full mixed weight-seven primary Gram identity from unsolved Ward systems. -/

import D5.S3.VertexAlgebra.Moonshine.MixedRaisingGramRecurrence
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Star.Rat
import Mathlib.Tactic.FinCases

/-! Omega original.

The full mode targets at weights five, six and seven have orthogonal
descendant resolutions with unknown coordinate maps. The inputs are the
raw c=72 Gram matrices and Ward overlaps, including every primary summand
and zero vacuum component. No inverse-Gram coordinate, full Gram
decomposition or final primary identity is an input.

A finite Ward projection argument contracts the unsolved row equations
with exact rational coefficients. This determines the weighted sum of the
unknown coordinates needed by the mixed Gram, without constructing an
inverse matrix or discarding off-diagonal field pairs. The weight-six
level-three matrix and overlaps agree with `WeightSixChargeCorrection`.
The other matrices and coefficients are those in
`quartet-frontier/lean-mixed-target/verification.txt`; the mathematical
identity is from `quartet-frontier/beyond-endpoint-ope/proof.txt`, sections
1--3, in the conditional order-23 c=72 Moonshine programme.

The actual-mode theorem `mixed_raising_gram_neg_one` then eliminates the
three full-target Grams. Its crossed contraction and actual cubic primary
action remain in the result. Ward rows are imposed only for the selected
real-convention field pair in the supplied complex P₃; its two labels are
not assumed equal. The higher primary maps are the orthogonal projections
to the full supplied P₅, P₆ and P₇ submodules. The signed radial convention
is the real-field convention of that recurrence; no complex charge line
is silently identified with its conjugate.

proof_shape: content. Contracting raw Ward rows derives the mixed Gram
decompositions on the live path to the weight-seven identity.
admission_basis: escape-witness. Unknown descendant coordinates are
eliminated using their raw Gram equations, rather than supplied already
solved. This is a conditional necessary identity, not a construction of a
unitary graded VOA, CFT or string background. Completeness of the supplied
weight spaces and the analytic Ward/radial data remain explicit inputs.
Source-bound escape registration is unfinished; the owning target is
https://github.com/the-omega-institute/trureturing-requests/issues/1240#issuecomment-7359359575.
-/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.Moonshine.WeightSevenMixedPrimaryGram

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open StateField.BorcherdsPermutations (modesOfStateField)
open WeightFourChargeCorrection (WeightFourData)
open MixedRaisingGramRecurrence (RaisingData LowWard)
open scoped BigOperators

noncomputable section

section FiniteWard

variable {T I Q H : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {E : I → Type*} [∀ h, NormedAddCommGroup (E h)]
  [∀ h, InnerProductSpace ℂ (E h)] [∀ h, FiniteDimensional ℂ (E h)]
  {m : I → ℕ} {d : ∀ h, Fin (m h) → E h →ₗ[ℂ] H}
  {M : ∀ h, T → Q →ₗ[ℂ] E h} {A : T → Q →ₗ[ℂ] H}
  {g : ∀ h, Fin (m h) → Fin (m h) → ℂ} {b : ∀ h, Fin (m h) → ℂ}

/-- An unsolved finite orthogonal descendant resolution. Coordinates are
arbitrary linear maps, and the only overlaps supplied are raw Ward rows. -/
structure WardResolution (d : ∀ h, Fin (m h) → E h →ₗ[ℂ] H)
    (M : ∀ h, T → Q →ₗ[ℂ] E h) (A : T → Q →ₗ[ℂ] H)
    (g : ∀ h, Fin (m h) → Fin (m h) → ℂ) (b : ∀ h, Fin (m h) → ℂ) where
  coordinate : T → ∀ h, Fin (m h) → Q →ₗ[ℂ] E h
  resolution : ∀ a q, A a q = ∑ h, ∑ r, d h r (coordinate a h r q)
  gram : ∀ h r s x, (d h r).adjoint (d h s x) = g h r s • x
  orthogonal : ∀ h k, h ≠ k → ∀ r s x, (d h r).adjoint (d k s x) = 0
  ward : ∀ a h r q, (d h r).adjoint (A a q) = b h r • M h a q

namespace WardResolution

variable (W : WardResolution d M A g b)

private theorem row (a : T) (h : I) (r : Fin (m h)) (q : Q) :
    ∑ s, g h r s • W.coordinate a h s q = b h r • M h a q := by
  have e := congrArg (d h r).adjoint (W.resolution a q)
  rw [W.ward] at e
  simp only [map_sum] at e
  have collapse :
      (∑ k, ∑ s, (d h r).adjoint (d k s (W.coordinate a k s q))) =
        ∑ s, g h r s • W.coordinate a h s q := by
    rw [Finset.sum_eq_single h]
    · simp only [W.gram]
    · intro k _ hk
      exact Finset.sum_eq_zero fun s _ => W.orthogonal h k (Ne.symm hk) r s _
    · simp
  exact collapse.symm.trans e.symm

/-- Only the left row solve is needed: it determines the Ward-weighted
coordinate sum even when individual coordinates have not been solved. -/
private theorem weighted_coordinate (c : ∀ h, Fin (m h) → ℂ) (k : I → ℂ)
    (hc : ∀ h s, ∑ r, c h r * g h r s = b h s)
    (hk : ∀ h, ∑ r, c h r * b h r = k h) (a : T) (h : I) (q : Q) :
    ∑ s, b h s • W.coordinate a h s q = k h • M h a q := by
  calc
    ∑ s, b h s • W.coordinate a h s q =
        ∑ s, (∑ r, c h r * g h r s) • W.coordinate a h s q := by
          simp only [hc]
    _ = ∑ r, c h r • (∑ s, g h r s • W.coordinate a h s q) := by
      simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    _ = ∑ r, (c h r * b h r) • M h a q := by
      simp only [W.row, smul_smul]
    _ = k h • M h a q := by rw [← Finset.sum_smul, hk]

/-- Mixed Gram reconstruction from raw Ward systems. The argument uses
the same resolution on independent labels, so it retains every mixed entry. -/
theorem mixed_gram (W : WardResolution d M A g b) (c : ∀ h, Fin (m h) → ℂ) (k : I → ℂ)
    (hc : ∀ h s, ∑ r, c h r * g h r s = b h s)
    (hk : ∀ h, ∑ r, c h r * b h r = k h)
    (hb : ∀ h r, starRingEnd ℂ (b h r) = b h r)
    (hreal : ∀ h, starRingEnd ℂ (k h) = k h) (a a' : T) :
    (A a).adjoint.comp (A a') =
      ∑ h, k h • (M h a).adjoint.comp (M h a') := by
  ext q
  apply ext_inner_left ℂ
  intro p
  change inner ℂ p ((A a).adjoint (A a' q)) = _
  rw [LinearMap.adjoint_inner_right, W.resolution a p]
  simp only [sum_inner]
  have block (h : I) :
      (∑ r, inner ℂ (d h r (W.coordinate a h r p)) (A a' q)) =
        k h * inner ℂ (M h a p) (M h a' q) := by
    calc
      (∑ r, inner ℂ (d h r (W.coordinate a h r p)) (A a' q)) =
          ∑ r, inner ℂ (b h r • W.coordinate a h r p) (M h a' q) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [← LinearMap.adjoint_inner_right, W.ward,
              inner_smul_right, inner_smul_left, hb]
      _ = inner ℂ (∑ r, b h r • W.coordinate a h r p) (M h a' q) :=
        (sum_inner _ _ _).symm
      _ = k h * inner ℂ (M h a p) (M h a' q) := by
        rw [W.weighted_coordinate c k hc hk, inner_smul_left, hreal]
  simp only [block, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_sum, inner_smul_right, LinearMap.adjoint_inner_right]

end WardResolution

end FiniteWard

universe u

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {P Q : Type u}
  [NormedAddCommGroup P] [InnerProductSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
  {F : StateFieldVertexAlgebra V} {B : WeightFourData F P Q}
  {H : ℤ → Type u}
  [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
  [∀ n, FiniteDimensional ℂ (H n)]

/-- The entire supplied higher primary subspaces, with inherited Hilbert
structures. The ambient full mode coordinates are those of `RaisingData`. -/
structure PrimaryData (C : RaisingData B H) where
  five : Submodule ℂ (H 1)
  six : Submodule ℂ (H 0)
  seven : Submodule ℂ (H (-1))

namespace PrimaryData

variable {C : RaisingData B H} (D : PrimaryData C)

private structure HilbertSpace where
  carrier : Type*
  norm : NormedAddCommGroup carrier
  inner : letI := norm; InnerProductSpace ℂ carrier
  finite : letI := norm; letI := inner; FiniteDimensional ℂ carrier

private abbrev bundle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : HilbertSpace :=
  ⟨E, inferInstance, inferInstance, inferInstance⟩

private abbrev family : Fin 5 → HilbertSpace :=
  ![bundle P, bundle Q, bundle D.five, bundle D.six, bundle D.seven]

/-- Family indices 0,...,4 mean primary weights 3,...,7. -/
abbrev space (h : Fin 5) : Type _ := (D.family h).carrier

@[reducible] instance spaceNorm (h : Fin 5) : NormedAddCommGroup (D.space h) :=
  (D.family h).norm

@[reducible] instance spaceInner (h : Fin 5) : InnerProductSpace ℂ (D.space h) :=
  (D.family h).inner

instance spaceFinite (h : Fin 5) : FiniteDimensional ℂ (D.space h) :=
  (D.family h).finite

/-- Actual inclusions of all five primary families into the state space. -/
def primaryIncl (h : Fin 5) : D.space h →ₗ[ℂ] V :=
  match h with
  | ⟨0, _⟩ => B.weightThreeIncl
  | ⟨1, _⟩ => B.primaryIncl
  | ⟨2, _⟩ => (C.incl 1).comp D.five.subtype
  | ⟨3, _⟩ => (C.incl 0).comp D.six.subtype
  | ⟨4, _⟩ => (C.incl (-1)).comp D.seven.subtype
  | ⟨n + 5, hn⟩ => (by omega : False).elim

/-- The actual primary maps M₃,...,M₇. In particular M₃ is the signed
adjoint product, and M₅,M₆,M₇ are full orthogonal primary projections. -/
def primaryMap (h : Fin 5) (a : P) : Q →ₗ[ℂ] D.space h :=
  match h with
  | ⟨0, _⟩ => -(RaisingData.product B a).adjoint
  | ⟨1, _⟩ => RaisingData.cubic B a
  | ⟨2, _⟩ => D.five.subtypeₗᵢ.toLinearMap.adjoint.comp (C.raw 1 a)
  | ⟨3, _⟩ => D.six.subtypeₗᵢ.toLinearMap.adjoint.comp (C.raw 0 a)
  | ⟨4, _⟩ => D.seven.subtypeₗᵢ.toLinearMap.adjoint.comp (C.raw (-1) a)
  | ⟨n + 5, hn⟩ => (by omega : False).elim

def gram (h : Fin 5) (a b : P) : Module.End ℂ Q :=
  (D.primaryMap h a).adjoint.comp (D.primaryMap h b)

/-- Target indices 0,1,2 mean weights 5,6,7 and actual modes 1,0,-1. -/
abbrev mode : Fin 3 → ℤ := ![1, 0, -1]

abbrev count : Fin 3 → Fin 5 → ℕ :=
  ![![2, 1, 1, 0, 0], ![3, 2, 1, 1, 0], ![5, 3, 2, 1, 1]]

/-- Descending Virasoro partitions, in the raw matrix order. The primary
block is the empty word; absent families have no coordinates. -/
def word (w : Fin 3) (h : Fin 5) : Fin (count w h) → List ℕ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => ![[2], [1, 1]]
  | ⟨0, _⟩, ⟨1, _⟩ => ![[1]]
  | ⟨0, _⟩, ⟨2, _⟩ => ![[]]
  | ⟨0, _⟩, ⟨3, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨1, _⟩, ⟨0, _⟩ => ![[3], [2, 1], [1, 1, 1]]
  | ⟨1, _⟩, ⟨1, _⟩ => ![[2], [1, 1]]
  | ⟨1, _⟩, ⟨2, _⟩ => ![[1]]
  | ⟨1, _⟩, ⟨3, _⟩ => ![[]]
  | ⟨1, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨2, _⟩, ⟨0, _⟩ => ![[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]]
  | ⟨2, _⟩, ⟨1, _⟩ => ![[3], [2, 1], [1, 1, 1]]
  | ⟨2, _⟩, ⟨2, _⟩ => ![[2], [1, 1]]
  | ⟨2, _⟩, ⟨3, _⟩ => ![[1]]
  | ⟨2, _⟩, ⟨4, _⟩ => ![[]]
  | ⟨n + 3, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 5, hn⟩ => (by omega : False).elim

local notation "μ" => modesOfStateField F.stateField

/-- Ordered actual Virasoro modes L₋ₚ = ω_(1-p). -/
def virasoroWord (ω : V) : List ℕ → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | p :: ps => (μ (1 - (p : ℤ)) ω).comp (virasoroWord ω ps)

private def projectedWord (ω : V) (w : Fin 3) (h : Fin 5)
    (r : Fin (count w h)) : D.space h →ₗ[ℂ] H (mode w) :=
  ((C.proj (mode w)).comp (virasoroWord (F := F) ω (word w h r))).comp (D.primaryIncl h)

/-- Nonempty words are actual projected Virasoro descendants. The primary
empty word is the submodule inclusion itself, so no ambient retraction is
silently assumed for `RaisingData.incl` and `RaisingData.proj`. -/
def descendant (ω : V) (w : Fin 3) (h : Fin 5) :
    Fin (count w h) → D.space h →ₗ[ℂ] H (mode w) :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => D.projectedWord ω 0 0
  | ⟨0, _⟩, ⟨1, _⟩ => D.projectedWord ω 0 1
  | ⟨0, _⟩, ⟨2, _⟩ => fun _ => D.five.subtype
  | ⟨0, _⟩, ⟨3, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨1, _⟩, ⟨0, _⟩ => D.projectedWord ω 1 0
  | ⟨1, _⟩, ⟨1, _⟩ => D.projectedWord ω 1 1
  | ⟨1, _⟩, ⟨2, _⟩ => D.projectedWord ω 1 2
  | ⟨1, _⟩, ⟨3, _⟩ => fun _ => D.six.subtype
  | ⟨1, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨2, _⟩, ⟨0, _⟩ => D.projectedWord ω 2 0
  | ⟨2, _⟩, ⟨1, _⟩ => D.projectedWord ω 2 1
  | ⟨2, _⟩, ⟨2, _⟩ => D.projectedWord ω 2 2
  | ⟨2, _⟩, ⟨3, _⟩ => D.projectedWord ω 2 3
  | ⟨2, _⟩, ⟨4, _⟩ => fun _ => D.seven.subtype
  | ⟨n + 3, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 5, hn⟩ => (by omega : False).elim

/-- Raw matrices, before any row solve. -/
private def wardGramRat (w : Fin 3) (h : Fin 5) : Fin (count w h) → Fin (count w h) → ℚ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => ![![48, 18], ![18, 84]]
  | ⟨0, _⟩, ⟨1, _⟩ => ![![8]]
  | ⟨0, _⟩, ⟨2, _⟩ => ![![1]]
  | ⟨0, _⟩, ⟨3, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨1, _⟩, ⟨0, _⟩ => ![![162, 30, 72], ![30, 312, 360], ![72, 360, 2016]]
  | ⟨1, _⟩, ⟨1, _⟩ => ![![52, 24], ![24, 144]]
  | ⟨1, _⟩, ⟨2, _⟩ => ![![10]]
  | ⟨1, _⟩, ⟨3, _⟩ => ![![1]]
  | ⟨1, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨2, _⟩, ⟨0, _⟩ => ![![384, 42, 288, 108, 360], ![42, 1008, 90, 420, 1872],
      ![288, 90, 4992, 1872, 2376], ![108, 420, 1872, 5028, 11088],
      ![360, 1872, 2376, 11088, 72576]]
  | ⟨2, _⟩, ⟨1, _⟩ => ![![168, 40, 96], ![40, 448, 624], ![96, 624, 4320]]
  | ⟨2, _⟩, ⟨2, _⟩ => ![![56, 30], ![30, 220]]
  | ⟨2, _⟩, ⟨3, _⟩ => ![![12]]
  | ⟨2, _⟩, ⟨4, _⟩ => ![![1]]
  | ⟨n + 3, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 5, hn⟩ => (by omega : False).elim

def wardGram (w : Fin 3) (h : Fin 5) (r s : Fin (count w h)) : ℂ :=
  wardGramRat w h r s

private def wardOverlapRat (w : Fin 3) (h : Fin 5) : Fin (count w h) → ℚ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => ![5, 6]
  | ⟨0, _⟩, ⟨1, _⟩ => ![3]
  | ⟨0, _⟩, ⟨2, _⟩ => ![1]
  | ⟨0, _⟩, ⟨3, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨1, _⟩, ⟨0, _⟩ => ![8, 12, 24]
  | ⟨1, _⟩, ⟨1, _⟩ => ![6, 12]
  | ⟨1, _⟩, ⟨2, _⟩ => ![4]
  | ⟨1, _⟩, ⟨3, _⟩ => ![1]
  | ⟨1, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨2, _⟩, ⟨0, _⟩ => ![11, 18, 35, 42, 120]
  | ⟨2, _⟩, ⟨1, _⟩ => ![9, 21, 60]
  | ⟨2, _⟩, ⟨2, _⟩ => ![7, 20]
  | ⟨2, _⟩, ⟨3, _⟩ => ![5]
  | ⟨2, _⟩, ⟨4, _⟩ => ![1]
  | ⟨n + 3, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 5, hn⟩ => (by omega : False).elim

def wardOverlap (w : Fin 3) (h : Fin 5) (r : Fin (count w h)) : ℂ :=
  wardOverlapRat w h r

/-- Unsolved analytic Ward data at one full weight for the selected
real-convention field pair, whose labels are not assumed equal. The
empty-word primary coordinate remains unknown too; its raw overlap
identifies it with M_w. The full resolution explicitly rules out any
omitted vacuum summand. -/
abbrev WardProjection (ω : V) (w : Fin 3) (field : Fin 2 → P) :=
  WardResolution (D.descendant ω w) (fun h t => D.primaryMap h (field t))
    (fun t => C.raw (mode w) (field t))
    (wardGram w) (wardOverlap w)

private def rowCoefficientRat (w : Fin 3) (h : Fin 5) : Fin (count w h) → ℚ :=
  match w, h with
  | ⟨0, _⟩, ⟨0, _⟩ => ![26 / 309, 11 / 206]
  | ⟨0, _⟩, ⟨1, _⟩ => ![3 / 8]
  | ⟨0, _⟩, ⟨2, _⟩ => ![1]
  | ⟨0, _⟩, ⟨3, _⟩ => Fin.elim0
  | ⟨0, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨1, _⟩, ⟨0, _⟩ => ![955 / 22866, 323 / 11433, 491 / 91464]
  | ⟨1, _⟩, ⟨1, _⟩ => ![1 / 12, 5 / 72]
  | ⟨1, _⟩, ⟨2, _⟩ => ![2 / 5]
  | ⟨1, _⟩, ⟨3, _⟩ => ![1]
  | ⟨1, _⟩, ⟨4, _⟩ => Fin.elim0
  | ⟨2, _⟩, ⟨0, _⟩ => ![8823637 / 386664060, 32500751 / 2319984360, 18587 / 5225190,
      5292751 / 1159992180, 10171523 / 27839812320]
  | ⟨2, _⟩, ⟨1, _⟩ => ![1135 / 27504, 865 / 27504, 1391 / 165024]
  | ⟨2, _⟩, ⟨2, _⟩ => ![47 / 571, 91 / 1142]
  | ⟨2, _⟩, ⟨3, _⟩ => ![5 / 12]
  | ⟨2, _⟩, ⟨4, _⟩ => ![1]
  | ⟨n + 3, hn⟩, _ => (by omega : False).elim
  | _, ⟨n + 5, hn⟩ => (by omega : False).elim

private def rowCoefficient (w : Fin 3) (h : Fin 5) (r : Fin (count w h)) : ℂ :=
  rowCoefficientRat w h r

private def gramCoefficientRat : Fin 3 → Fin 5 → ℚ :=
  ![![229 / 309, 9 / 8, 1, 0, 0],
    ![9169 / 11433, 4 / 3, 8 / 5, 1, 0],
    ![1001260927 / 1159992180, 21145 / 13752, 1239 / 571, 25 / 12, 1]]

private def gramCoefficient (w : Fin 3) (h : Fin 5) : ℂ := gramCoefficientRat w h

private theorem row_certificate (w : Fin 3) (h : Fin 5) (s : Fin (count w h)) :
    ∑ r, rowCoefficient w h r * wardGram w h r s = wardOverlap w h s := by
  have hr : ∑ r, rowCoefficientRat w h r * wardGramRat w h r s = wardOverlapRat w h s := by
    fin_cases w <;> fin_cases h <;> fin_cases s <;> decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_mul, rowCoefficient, wardGram, wardOverlap] using
    congrArg (fun x : ℚ => (x : ℂ)) hr

private theorem coefficient_certificate (w : Fin 3) (h : Fin 5) :
    ∑ r, rowCoefficient w h r * wardOverlap w h r = gramCoefficient w h := by
  have hr : ∑ r, rowCoefficientRat w h r * wardOverlapRat w h r = gramCoefficientRat w h := by
    fin_cases w <;> fin_cases h <;> decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_mul, rowCoefficient, wardOverlap, gramCoefficient] using
    congrArg (fun x : ℚ => (x : ℂ)) hr

private theorem overlap_real (w : Fin 3) (h : Fin 5) (r : Fin (count w h)) :
    starRingEnd ℂ (wardOverlap w h r) = wardOverlap w h r := by
  simp only [wardOverlap, starRingEnd_apply, star_ratCast]

private theorem coefficient_real (w : Fin 3) (h : Fin 5) :
    starRingEnd ℂ (gramCoefficient w h) = gramCoefficient w h := by
  simp only [gramCoefficient, starRingEnd_apply, star_ratCast]

private theorem full_gram (ω : V) (w : Fin 3) (field : Fin 2 → P)
    (W : D.WardProjection ω w field) :
    C.gram (mode w) (field 0) (field 1) =
      ∑ h, gramCoefficient w h • D.gram h (field 0) (field 1) :=
  W.mixed_gram (rowCoefficient w) (gramCoefficient w)
    (row_certificate w) (coefficient_certificate w)
    (overlap_real w) (coefficient_real w) 0 1

/-- The explicit operator E₇ before the higher primary Grams are identified. -/
def weightSevenOperator (a b β : P) : Module.End ℂ Q :=
  ((5 / 3 : ℂ) * inner ℂ a b) • LinearMap.id +
    RaisingData.crossed B a b - RaisingData.cubic B β -
    (358027 / 1159992180 : ℂ) • D.gram 0 a b +
    (7 / 1719 : ℂ) • D.gram 1 a b + (86 / 2855 : ℂ) • D.gram 2 a b

/-- E₇ = G₇ + G₆/12 for the selected real-convention field pair, whose
labels are not assumed equal. The full weight-five, six and seven
decompositions are derived from their unsolved Ward systems; the recurrence
is the actual mixed Borcherds theorem, with its lowering path. -/
theorem mixed_weight_seven (a b β : P) (ω : V)
    (L : LowWard B a b β ω) (R : C.Radial a)
    (W5 : D.WardProjection ω 0 ![a, b]) (W6 : D.WardProjection ω 1 ![a, b])
    (W7 : D.WardProjection ω 2 ![a, b]) :
    D.weightSevenOperator a b β = D.gram 4 a b + (1 / 12 : ℂ) • D.gram 3 a b := by
  have five := D.full_gram ω 0 ![a, b] W5
  have six := D.full_gram ω 1 ![a, b] W6
  have seven := D.full_gram ω 2 ![a, b] W7
  have recurrence := C.mixed_raising_gram_neg_one a b β ω L R
  norm_num [mode, gramCoefficient, gramCoefficientRat, Fin.sum_univ_succ,
    Matrix.cons_val_zero', Matrix.cons_val_succ'] at five six seven
  rw [seven, six, five] at recurrence
  dsimp only [weightSevenOperator]
  linear_combination (norm := module) -recurrence

#print axioms mixed_weight_seven

end PrimaryData

end

end D5.S3.VertexAlgebra.Moonshine.WeightSevenMixedPrimaryGram
