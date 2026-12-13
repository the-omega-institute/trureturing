/- GID: D5/S3/VertexAlgebra/Modules/Zhu/ModuleOneModeTopSpan
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/Zhu/ModuleOneModeTopSpan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Top spans for one-mode generated modules. -/

import D5.S3.VertexAlgebra.Modules.Zhu.IntertwinerTopDetection
import D5.S3.VertexAlgebra.Modules.FullJacobiCurrentTransport
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Single acting modes generate from the top

The finite module Borcherds identity closes the single-mode span under
all modes. Applied to a singleton, the same argument proves that projecting
a single mode to a nonzero top detects vectors in an irreducible module.
-/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.IntertwinerZhuTop

open StateFieldResidueReconstruction (integerBinomial)
open scoped BigOperators

noncomputable section

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {GV : ℤ → Submodule ℂ V} {G : ℤ → Submodule ℂ M}
  {μ : Modes V V V} {C : Modes V M M}

/-- Lower truncation for the integer modes of a module. -/
def ModuleModesLowerTruncated (C : Modes V M M) : Prop :=
  ∀ (a : V) (w : M), ∃ N : ℤ, ∀ n ≥ N, C n a w = 0

/-- A linear subspace is stable under every acting state and every signed mode. -/
def ModeStable (C : Modes V M M) (S : Submodule ℂ M) : Prop :=
  ∀ (a : V) (n : ℤ) ⦃x : M⦄, x ∈ S → C n a x ∈ S

/-- The invariant-subspace condition for irreducibility. -/
def NoProperModeStableSubmodule (C : Modes V M M) : Prop :=
  ∀ S : Submodule ℂ M, ModeStable C S → S ≠ ⊥ → S = ⊤

/-- Linear span of one homogeneous acting mode on a vector in the given set. -/
def oneModeSpan (C : Modes V M M) (GV : ℤ → Submodule ℂ V) (s : Set M) :
    Submodule ℂ M :=
  Submodule.span ℂ {v | ∃ (k n : ℤ) (a : GV k) (w : s), C n a w = v}

private theorem mode_mem_oneModeSpan [DirectSum.Decomposition GV] {s : Set M}
    (n : ℤ) (a : V) (w : s) : C n a w ∈ oneModeSpan C GV s := by
  refine DirectSum.Decomposition.inductionOn (ℳ := GV)
    (motive := fun b => C n b w ∈ oneModeSpan C GV s) ?_ ?_ ?_ a
  · simp
  · intro k b
    exact Submodule.subset_span ⟨k, n, b, w, rfl⟩
  · intro b b' hb hb'
    simpa only [map_add, LinearMap.add_apply] using (oneModeSpan C GV s).add_mem hb hb'

/-- Full finite module Jacobi makes the single-mode span stable. Induction on
the deficit from the inner truncation bound is uniform in the outer mode. -/
theorem oneModeSpan_stable [DirectSum.Decomposition GV]
    (jacobi : Borcherds μ C C C) (trunc : ModuleModesLowerTruncated C) (s : Set M) :
    ModeStable C (oneModeSpan C GV s) := by
  classical
  let S := oneModeSpan C GV s
  have product_mem (a b : V) (w : s) (q m : ℤ) : C m a (C q b w) ∈ S := by
    obtain ⟨P, hP⟩ := trunc a w
    obtain ⟨N, hN⟩ := trunc b w
    let p : ℤ := max 0 P
    have hPp : P ≤ p := le_max_right _ _
    have hp (i : ℕ) : C (p + i) a w = 0 :=
      hP _ (by omega)
    have descend (d : ℕ) : ∀ q : ℤ, (N - q).toNat = d →
        ∀ m : ℤ, C m a (C q b w) ∈ S := by
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro q hd m
        by_cases hq : N ≤ q
        · rw [hN q hq, map_zero]
          exact S.zero_mem
        let r : ℤ := m - p
        obtain ⟨hIter, hFirst, _, hLaw⟩ := jacobi a b w p q r
        have hSecond (i : ℕ) : secondTerm C C a b w p q r i = 0 := by
          simp [secondTerm, hp i]
        rw [show (∑ᶠ i, secondTerm C C a b w p q r i) = 0 by
          simp only [hSecond, finsum_zero], sub_zero] at hLaw
        have hIterMem : (∑ᶠ i, iterateTerm μ C a b w p q r i) ∈ S := by
          rw [finsum_eq_sum _ hIter]
          exact S.sum_mem fun i _ => S.smul_mem _
            (mode_mem_oneModeSpan (GV := GV) (p + q - i) (μ (r + i) a b) w)
        let first := firstTerm C C a b w p q r
        let indices := insert 0 hFirst.toFinset
        have hsum : (∑ i ∈ indices, first i) ∈ S := by
          rw [← finsum_eq_sum_of_support_subset first (s := indices) (by
            intro i hi
            exact Finset.mem_insert_of_mem (hFirst.mem_toFinset.mpr hi)), ← hLaw]
          exact hIterMem
        have htail : (∑ i ∈ indices.erase 0, first i) ∈ S := by
          apply S.sum_mem
          intro i hi
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          exact S.smul_mem _ (ih (N - (q + i)).toNat (by omega)
            (q + i) rfl (p + r - i))
        rw [← Finset.sum_erase_add _ _ (Finset.mem_insert_self 0 hFirst.toFinset)] at hsum
        have hlead := S.sub_mem hsum htail
        rw [add_sub_cancel_left] at hlead
        simpa [first, firstTerm, integerBinomial, r] using hlead
    exact descend _ q rfl m
  intro a n x hx
  change x ∈ S at hx
  change C n a x ∈ S
  have hle : S ≤ S.comap (C n a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, q, b, w, rfl⟩
    exact product_mem a b w q n
  exact hle hx

/-- The vacuum mode puts each seed into its own single-mode span. -/
private theorem mem_oneModeSpan_of_vacuum [DirectSum.Decomposition GV]
    (vacuum : ∃ v : V, ∀ w : M, C (-1) v w = w) {s : Set M} (w : s) :
    (w : M) ∈ oneModeSpan C GV s := by
  obtain ⟨v, hv⟩ := vacuum
  simpa only [hv] using mode_mem_oneModeSpan (C := C) (GV := GV) (-1) v w

/-- An irreducible module with a nonzero top is generated by single modes
of homogeneous states on that top. -/
theorem oneModeTopSpan_of_mode_irreducible [DirectSum.Decomposition GV]
    (jacobi : Borcherds μ C C C) (trunc : ModuleModesLowerTruncated C)
    (vacuum : ∃ v : V, ∀ w : M, C (-1) v w = w)
    (irreducible : NoProperModeStableSubmodule C) (top_ne_bot : G 0 ≠ ⊥) :
    OneModeTopSpan C GV G := by
  change oneModeSpan C GV (G 0 : Set M) = ⊤
  apply irreducible _ (oneModeSpan_stable jacobi trunc _)
  intro hbot
  apply top_ne_bot
  apply le_antisymm _ bot_le
  intro w hw
  simpa only [hbot] using
    mem_oneModeSpan_of_vacuum (GV := GV) vacuum (s := (G 0 : Set M)) ⟨w, hw⟩

/-- If all single modes of a vector have zero top projection, its single-mode
span is stable and lies in the kernel of the projection. The nonzero top
makes that kernel proper, so irreducibility forces the vector to vanish. -/
theorem oneModeTopSeparation_of_mode_irreducible
    [DirectSum.Decomposition GV] [DirectSum.Decomposition G]
    (jacobi : Borcherds μ C C C) (trunc : ModuleModesLowerTruncated C)
    (vacuum : ∃ v : V, ∀ w : M, C (-1) v w = w)
    (irreducible : NoProperModeStableSubmodule C) (top_ne_bot : G 0 ≠ ⊥) :
    OneModeTopSeparation C G := by
  intro x hx
  let s : Set M := {x}
  let S := oneModeSpan C GV s
  have hle : S ≤ LinearMap.ker (topProjection G) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨_, n, a, w, rfl⟩
    have hw : (w : M) = x := w.property
    apply LinearMap.mem_ker.mpr
    rw [hw]
    exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (hx a n)
  have hS : S = ⊥ := by
    by_contra hne
    have htop := irreducible S (oneModeSpan_stable jacobi trunc s) hne
    apply top_ne_bot
    apply le_antisymm _ bot_le
    intro w hw
    have hmem : w ∈ S := htop ▸ Submodule.mem_top
    have hzero := LinearMap.mem_ker.mp (hle hmem)
    have hproj : (topProjection G w : M) = w := DirectSum.decompose_of_mem_same G hw
    rw [hzero, Submodule.coe_zero] at hproj
    simpa only [Submodule.mem_bot] using hproj.symm
  have hmem : x ∈ S :=
    mem_oneModeSpan_of_vacuum (GV := GV) vacuum (s := s) ⟨x, rfl⟩
  rw [hS] at hmem
  simpa only [Submodule.mem_bot] using hmem

/-- Top detection for irreducible second-input and output modules with
nonzero tops. Both one-mode premises are supplied by their module laws. -/
theorem eq_zero_of_topMode_eq_zero_of_mode_irreducible
    {U X : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup X] [Module ℂ X]
    {GU : ℤ → Submodule ℂ U} {GX : ℤ → Submodule ℂ X}
    {A : Modes V U U} {B : Modes V X X} {I : Modes U M X}
    [DirectSum.Decomposition GV] [DirectSum.Decomposition GU] [DirectSum.Decomposition GX]
    (jacobi : Borcherds A C B I)
    (jacobiC : Borcherds μ C C C) (jacobiB : Borcherds μ B B B)
    (truncC : ModuleModesLowerTruncated C) (truncB : ModuleModesLowerTruncated B)
    (vacuumC : ∃ v : V, ∀ w : M, C (-1) v w = w)
    (vacuumB : ∃ v : V, ∀ w : X, B (-1) v w = w)
    (irreducibleC : NoProperModeStableSubmodule C)
    (irreducibleB : NoProperModeStableSubmodule B)
    (topC : G 0 ≠ ⊥) (topB : GX 0 ≠ ⊥)
    (hC : Shifts C GV G G) (hB : Shifts B GV GX GX) (hI : Shifts I GU G GX)
    (hG : Nonnegative G) (hX : Nonnegative GX) (hzero : topMode I GU G GX = 0) :
    I = 0 :=
  eq_zero_of_topMode_eq_zero jacobi hC hB hI hG hX
    (oneModeTopSpan_of_mode_irreducible jacobiC truncC vacuumC irreducibleC topC)
    (oneModeTopSeparation_of_mode_irreducible (GV := GV)
      jacobiB truncB vacuumB irreducibleB topB) hzero

section LatticeModule

open LatticeGeneratingFieldLocality (LatticeData Carrier)
open Modules.FullJacobiCurrentTransport
open scoped VertexOperator

variable {D : LatticeData}

/-- The signed acting coefficients of the native full-Jacobi lattice module. -/
abbrev latticeModuleModes (J : FullJacobiLatticeModule D M) : Modes (Carrier D) M M :=
  fun n => (LinearMap.proj n).comp (VertexOperator.ncoeff.comp J.stateField)

/-- The original signed source coefficients of the lattice vertex algebra. -/
abbrev latticeSourceModes (D : LatticeData) : Modes (Carrier D) (Carrier D) (Carrier D) :=
  fun n => (LinearMap.proj n).comp (VertexOperator.ncoeff.comp (LatticeAllStateField.Y D))

/-- The native module law gives the finite sums used by the cyclicity proof,
with the same three supports and the same signed integer indices. -/
theorem latticeModuleModes_borcherds (J : FullJacobiLatticeModule D M) :
    Borcherds (latticeSourceModes D) (latticeModuleModes J) (latticeModuleModes J)
      (latticeModuleModes J) := by
  intro a b w p q r
  obtain ⟨hIter, hFirst, hSecond, hLaw⟩ := J.borcherds a b w p q r
  refine ⟨hIter, hFirst, hSecond, ?_⟩
  simp_rw [smul_sub] at hLaw
  change (∑ᶠ i, jacobiLeft J.stateField a b w p q r i) =
    ∑ᶠ i : ℕ, (jacobiFirst J.stateField a b w p q r i -
      jacobiSecond J.stateField a b w p q r i) at hLaw
  rw [finsum_sub_distrib hFirst hSecond] at hLaw
  exact hLaw

theorem latticeModuleModes_lowerTruncated (J : FullJacobiLatticeModule D M) :
    ModuleModesLowerTruncated (latticeModuleModes J) :=
  module_truncation J

theorem latticeModuleModes_vacuum (J : FullJacobiLatticeModule D M) :
    ∃ v : Carrier D, ∀ w : M, latticeModuleModes J (-1) v w = w := by
  refine ⟨LatticeAllStateField.vacuum D, fun w => ?_⟩
  change mode J (LatticeAllStateField.vacuum D) (-1) w = w
  simp [vacuum_modes]

end LatticeModule

end

end D5.S3.VertexAlgebra.IntertwinerZhuTop

#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.oneModeSpan_stable
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.oneModeTopSpan_of_mode_irreducible
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.oneModeTopSeparation_of_mode_irreducible
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.eq_zero_of_topMode_eq_zero_of_mode_irreducible
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.latticeModuleModes_borcherds
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.latticeModuleModes_lowerTruncated
#print axioms D5.S3.VertexAlgebra.IntertwinerZhuTop.latticeModuleModes_vacuum
