/- GID: D5/S3/QuadraticForms/RowenTotalAxialOrthogonality
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/RowenTotalAxialOrthogonality
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A three-dimensional rational primitive axial algebra has total canonical orthogonality. -/

/- proof_shape: result: content
   admission_basis: open-problem-resolution (issue #35445)
   Live construction: distinct-eigenspace seeds force c into the radical, which then contains the basis.
   Direct frozen D5 dependencies: none. -/

import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import OmegaBuild.Commands
import OmegaMath.Algebra.RationalSpinFactor

compile_only_with_mathlib

set_option autoImplicit false

/-!
A rational witness for Question 5.1(3) of Louis Halle Rowen, *The axial radical*,
arXiv:2611.29405v1 (https://arxiv.org/html/2611.29405v1). The definitions
below follow Definitions and notation 2.1, Remark 2.3 and Definitions 3.4–3.6.
-/

namespace D5.S3.QuadraticForms.RowenTotalAxialOrthogonality

private def a : Fin 3 → ℚ := ![1, 0, 0]
private def b : Fin 3 → ℚ := ![0, 1, 0]
private def c : Fin 3 → ℚ := ![0, 0, 1]

private def axis (i : Fin 3) : Fin 3 → ℚ := ![a, b, c] i
private def axes : Set (Fin 3 → ℚ) := Set.range axis

private def spectrum : Finset ℚ := {0, 1, 2, 3}

private def product (x y : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![x 0 * y 0 + 2 * (x 0 * y 1 + x 1 * y 0 + x 0 * y 2 + x 2 * y 0),
    x 1 * y 1 + 2 * (x 0 * y 1 + x 1 * y 0 + x 1 * y 2 + x 2 * y 1),
    x 2 * y 2 + 2 * (x 0 * y 2 + x 2 * y 0) + 3 * (x 1 * y 2 + x 2 * y 1)]

private def left : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ) := by
  apply LinearMap.mk₂ ℚ product
  all_goals
    intros
    ext i
    fin_cases i <;>
      simp [product, Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem left_comm (x y : Fin 3 → ℚ) : left x y = left y x := by
  change product x y = product y x
  ext i
  fin_cases i <;> simp [product, Fin.reduceFinMk] <;> ring

private theorem products_with_c :
    left a c = (2 : ℚ) • a + (2 : ℚ) • c ∧
    left b c = (2 : ℚ) • b + (3 : ℚ) • c := by
  change product a c = _ ∧ product b c = _
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [product, a, b, c, Fin.reduceFinMk, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]

private def eigenvector (i j : Fin 3) : Fin 3 → ℚ :=
  ![![a, b + (2 : ℚ) • a, c + (2 : ℚ) • a],
    ![b, a + (2 : ℚ) • b, b + c],
    ![c, a + (2 : ℚ) • c, b + (3 : ℚ) • c]] i j

private def eigenvalue (i j : Fin 3) : ℚ :=
  ![![1, 2, 2], ![1, 2, 3], ![1, 2, 2]] i j

private def eigenCoordinates (i : Fin 3) (x : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ![![x 0 - 2 * x 1 - 2 * x 2, x 1, x 2],
    ![x 1 - 2 * x 0 - x 2, x 0, x 2],
    ![x 2 - 2 * x 0 - 3 * x 1, x 0, x 1]] i

private def fromEigen (i : Fin 3) (r : Fin 3 → ℚ) : Fin 3 → ℚ :=
  ∑ j, r j • eigenvector i j

private theorem reconstruct (i : Fin 3) (x : Fin 3 → ℚ) :
    fromEigen i (eigenCoordinates i x) = x := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [fromEigen, eigenCoordinates, eigenvector, Fin.sum_univ_three, a, b, c,
      Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem eigenvector_spec (i j : Fin 3) :
    left (axis i) (eigenvector i j) = eigenvalue i j • eigenvector i j := by
  change product (axis i) (eigenvector i j) = _
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [product, axis, eigenvector, eigenvalue, a, b, c, Fin.reduceFinMk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private theorem coordinates_mul (i : Fin 3) (x : Fin 3 → ℚ) (r : ℚ)
    (h : left (axis i) x = r • x) (j : Fin 3) :
    (eigenvalue i j - r) * eigenCoordinates i x j = 0 := by
  have hleft : eigenCoordinates i (left (axis i) x) j =
      eigenvalue i j * eigenCoordinates i x j := by
    change eigenCoordinates i (product (axis i) x) j = _
    fin_cases i <;> fin_cases j <;>
      simp [product, axis, eigenCoordinates, eigenvalue, a, b, c,
        Fin.reduceFinMk] <;> ring
  have hright : eigenCoordinates i (r • x) j = r * eigenCoordinates i x j := by
    fin_cases i <;> fin_cases j <;>
      simp [eigenCoordinates, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul] <;> ring
  rw [h, hright] at hleft
  rw [sub_mul, ← hleft, sub_self]

/-- Rowen's condition for an axis with respect to the fixed spectrum. -/
def IsAxis (L : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ)) (x : Fin 3 → ℚ) : Prop :=
  x ≠ 0 ∧ L x x = x ∧
    (L x - (0 : ℚ) • 1) * (L x - (1 : ℚ) • 1) *
      (L x - (2 : ℚ) • 1) * (L x - (3 : ℚ) • 1) = 0

private def annihilator (i : Fin 3) : Module.End ℚ (Fin 3 → ℚ) :=
  (left (axis i) - (0 : ℚ) • 1) * (left (axis i) - (1 : ℚ) • 1) *
    (left (axis i) - (2 : ℚ) • 1) * (left (axis i) - (3 : ℚ) • 1)

private theorem factor_eigenvector (i j : Fin 3) (r : ℚ) :
    (left (axis i) - r • 1) (eigenvector i j) =
      (eigenvalue i j - r) • eigenvector i j := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    eigenvector_spec, sub_smul]

private theorem annihilator_eigenvector (i j : Fin 3) :
    annihilator i (eigenvector i j) = 0 := by
  simp only [annihilator, Module.End.mul_apply, map_smul, factor_eigenvector]
  fin_cases i <;> fin_cases j <;> norm_num [eigenvalue, Fin.reduceFinMk]

private theorem axis_isAxis (i : Fin 3) : IsAxis left (axis i) := by
  have hnonzero : axis i ≠ 0 := by
    intro h
    have hi : axis i i = 0 := congrFun h i
    fin_cases i <;> norm_num [axis, a, b, c, Fin.reduceFinMk] at hi
  have hval : eigenvalue i 0 = 1 := by
    fin_cases i <;> rfl
  have hvec : eigenvector i 0 = axis i := by
    fin_cases i <;> rfl
  have hidem : left (axis i) (axis i) = axis i := by
    simpa [hval, hvec] using eigenvector_spec i 0
  refine ⟨hnonzero, hidem, ?_⟩
  change annihilator i = 0
  apply LinearMap.ext
  intro x
  rw [← reconstruct i x]
  simp [fromEigen, map_sum, map_smul, annihilator_eigenvector]

private theorem coeff_zero (i j : Fin 3) (x : Fin 3 → ℚ) (r : ℚ)
    (hx : x ∈ Module.End.eigenspace (left (axis i)) r) (hne : eigenvalue i j ≠ r) :
    eigenCoordinates i x j = 0 :=
  (mul_eq_zero.mp (coordinates_mul i x r (Module.End.mem_eigenspace_iff.mp hx) j)).resolve_left
    (sub_ne_zero.mpr hne)

private theorem eig_zero (i : Fin 3) : Module.End.eigenspace (left (axis i)) 0 = ⊥ := by
  apply bot_unique
  intro x hx
  have hz (j : Fin 3) : eigenCoordinates i x j = 0 := by
    apply coeff_zero i j x 0 hx
    fin_cases i <;> fin_cases j <;> norm_num [eigenvalue, Fin.reduceFinMk]
  rw [← reconstruct i x]
  simp [fromEigen, hz]

private theorem eig_one (i : Fin 3) : Module.End.eigenspace (left (axis i)) 1 = ℚ ∙ axis i := by
  apply le_antisymm
  · intro x hx
    have h1 : eigenCoordinates i x 1 = 0 := by
      apply coeff_zero i 1 x 1 hx
      fin_cases i <;> norm_num [eigenvalue, Fin.reduceFinMk]
    have h2 : eigenCoordinates i x 2 = 0 := by
      apply coeff_zero i 2 x 1 hx
      fin_cases i <;> norm_num [eigenvalue, Fin.reduceFinMk]
    have hvec : eigenvector i 0 = axis i := by
      fin_cases i <;> rfl
    apply Submodule.mem_span_singleton.mpr
    refine ⟨eigenCoordinates i x 0, ?_⟩
    simpa [fromEigen, Fin.sum_univ_three, h1, h2, hvec] using reconstruct i x
  · apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Module.End.mem_eigenspace_iff.mpr (by simpa using (axis_isAxis i).2.1)

/-- The three basic fusion rules in Remark 2.3. The join is the sum of the
zero and one eigenspaces, already a rational subspace. -/
def BasicFusion (S : Finset ℚ) (L : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ)) (x : Fin 3 → ℚ) : Prop :=
  (∀ u ∈ Module.End.eigenspace (L x) 0, ∀ v ∈ Module.End.eigenspace (L x) 0, L u v ∈ Module.End.eigenspace (L x) 0) ∧
  (∀ u ∈ Module.End.eigenspace (L x) 0 ⊔ Module.End.eigenspace (L x) 1, ∀ v ∈ Module.End.eigenspace (L x) 0 ⊔ Module.End.eigenspace (L x) 1,
    L u v ∈ Module.End.eigenspace (L x) 0 ⊔ Module.End.eigenspace (L x) 1) ∧
  (∀ r ∈ S, ∀ u ∈ Module.End.eigenspace (L x) 0 ⊔ Module.End.eigenspace (L x) 1, ∀ v ∈ Module.End.eigenspace (L x) r,
    L u v ∈ Module.End.eigenspace (L x) r)

private theorem axis_basicFusion (i : Fin 3) : BasicFusion spectrum left (axis i) := by
  have hpreserve (r : ℚ) (u : Fin 3 → ℚ) (hu : u ∈ ℚ ∙ axis i)
      (v : Fin 3 → ℚ) (hv : v ∈ Module.End.eigenspace (left (axis i)) r) : left u v ∈ Module.End.eigenspace (left (axis i)) r := by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul, LinearMap.smul_apply, Module.End.mem_eigenspace_iff.mp hv]
    exact (Module.End.eigenspace (left (axis i)) r).smul_mem s ((Module.End.eigenspace (left (axis i)) r).smul_mem r hv)
  unfold BasicFusion
  rw [eig_zero, bot_sup_eq, eig_one]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v _
    rw [(Submodule.mem_bot ℚ).mp hu, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro u hu v hv
    rw [← eig_one i] at hv ⊢
    exact hpreserve 1 u hu v hv
  · intro r _ u hu v hv
    exact hpreserve r u hu v hv

private theorem standard_coordinates (x : Fin 3 → ℚ) :
    x 0 • a + x 1 • b + x 2 • c = x := by
  ext i
  fin_cases i <;> simp [a, b, c, Fin.reduceFinMk, Pi.add_apply, smul_eq_mul]

private theorem top_of_contains_abc (S : Submodule ℚ (Fin 3 → ℚ)) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) : S = ⊤ := by
  apply top_unique
  intro x _
  rw [← standard_coordinates x]
  exact S.add_mem (S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)) (S.smul_mem _ hc)

private theorem axes_generate : OmegaMath.RationalSpinFactor.Generates left axes := by
  intro S hS _
  exact top_of_contains_abc S (hS ⟨0, rfl⟩) (hS ⟨1, rfl⟩) (hS ⟨2, rfl⟩)

/-- Rowen's four orthogonality conditions, with finite linear combinations in the
first argument. The finite index type also permits the empty sum. -/
def Admissible (S : Finset ℚ) (L : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ))
    (X : Set (Fin 3 → ℚ)) (R : (Fin 3 → ℚ) → (Fin 3 → ℚ) → Prop) : Prop :=
  (∀ x ∈ X, ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν →
    ∀ u ∈ Module.End.eigenspace (L x) μ, ∀ v ∈ Module.End.eigenspace (L x) ν, R u v) ∧
  (∀ u v, R u v ↔ R v u) ∧
  (∀ (n : ℕ) (f : Fin n → (Fin 3 → ℚ)) (t : Fin n → ℚ) (w : Fin 3 → ℚ),
    (∀ i, R (f i) w) → R (∑ i, t i • f i) w) ∧
  (∀ u y v, R u (L y v) → R (L y u) v)

private theorem Admissible.symm {S L X R} (hR : Admissible S L X R)
    {u v : Fin 3 → ℚ} (h : R u v) : R v u :=
  (hR.2.1 u v).mp h

private theorem Admissible.add_left {S L X R} (hR : Admissible S L X R)
    {u v w : Fin 3 → ℚ} (hu : R u w) (hv : R v w) : R (u + v) w := by
  have h (i : Fin 2) : R (![u, v] i) w := by
    fin_cases i <;> assumption
  simpa [Fin.sum_univ_two] using hR.2.2.1 2 (![u, v]) (fun _ => 1) w h

private theorem Admissible.smul_left {S L X R} (hR : Admissible S L X R)
    (r : ℚ) {u v : Fin 3 → ℚ} (h : R u v) : R (r • u) v := by
  simpa using hR.2.2.1 1 (fun _ => u) (fun _ => r) v (fun _ => h)

/-- The intersection of all relations satisfying Rowen's orthogonality conditions. -/
def canonical (S : Finset ℚ) (L : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ))
    (X : Set (Fin 3 → ℚ)) (u v : Fin 3 → ℚ) : Prop :=
  ∀ R, Admissible S L X R → R u v

private theorem canonical_admissible (S : Finset ℚ)
    (L : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ)) (X : Set (Fin 3 → ℚ)) :
    Admissible S L X (canonical S L X) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx μ hμ ν hν hne u hu v hv R hR
    exact hR.1 x hx μ hμ ν hν hne u hu v hv
  · intro u v
    exact ⟨fun h R hR => hR.symm (h R hR), fun h R hR => hR.symm (h R hR)⟩
  · intro n f t w h R hR
    exact hR.2.2.1 n f t w (fun i => h i R hR)
  · intro u y v h R hR
    exact hR.2.2.2 u y v (h R hR)

private def orthogonalTo {R : (Fin 3 → ℚ) → (Fin 3 → ℚ) → Prop}
    (hR : Admissible spectrum left axes R) {w : Fin 3 → ℚ}
    (hw : R 0 w) : Submodule ℚ (Fin 3 → ℚ) where
  carrier := {u | R u w}
  zero_mem' := hw
  add_mem' := hR.add_left
  smul_mem' := by
    intro r x hx
    exact hR.smul_left r hx

private def radical {R : (Fin 3 → ℚ) → (Fin 3 → ℚ) → Prop}
    (hR : Admissible spectrum left axes R)
    (hzero : ∀ w, R 0 w) : Submodule ℚ (Fin 3 → ℚ) :=
  ⨅ w : Fin 3 → ℚ, orthogonalTo hR (hzero w)

private theorem mem_radical {R : (Fin 3 → ℚ) → (Fin 3 → ℚ) → Prop}
    {hR : Admissible spectrum left axes R} {hzero : ∀ w, R 0 w} {u : Fin 3 → ℚ} :
    u ∈ radical hR hzero ↔ ∀ v, R u v := by
  simp only [radical, Submodule.mem_iInf]
  rfl

private theorem radical_mul {R : (Fin 3 → ℚ) → (Fin 3 → ℚ) → Prop}
    (hR : Admissible spectrum left axes R)
    {hzero : ∀ w, R 0 w} (x y : Fin 3 → ℚ) (hy : y ∈ radical hR hzero) :
    left x y ∈ radical hR hzero := by
  exact mem_radical.mpr fun v => hR.2.2.2 y x v (mem_radical.mp hy (left x v))

private theorem admissible_total {R : (Fin 3 → ℚ) → (Fin 3 → ℚ) → Prop}
    (hR : Admissible spectrum left axes R) :
    ∀ x y, R x y := by
  let v := eigenvector 1 1
  let w := eigenvector 1 2
  let u := eigenvector 2 1
  let z := eigenvector 2 2
  have eigen_seed (i j k : Fin 3) (hj : eigenvalue i j ∈ spectrum)
      (hk : eigenvalue i k ∈ spectrum) (hne : eigenvalue i j ≠ eigenvalue i k) :
      R (eigenvector i j) (eigenvector i k) :=
    hR.1 (axis i) ⟨i, rfl⟩ _ hj _ hk hne
      _ (Module.End.mem_eigenspace_iff.mpr (eigenvector_spec i j))
      _ (Module.End.mem_eigenspace_iff.mpr (eigenvector_spec i k))
  have hvw : R v w := by
    apply eigen_seed 1 1 2 <;> norm_num [spectrum, eigenvalue]
  have hvb : R v b := by
    change R (eigenvector 1 1) (eigenvector 1 0)
    apply eigen_seed 1 1 0 <;> norm_num [spectrum, eigenvalue]
  have hcu : R c u := by
    change R (eigenvector 2 0) (eigenvector 2 1)
    apply eigen_seed 2 0 1 <;> norm_num [spectrum, eigenvalue]
  have hcz : R c z := by
    change R (eigenvector 2 0) (eigenvector 2 2)
    apply eigen_seed 2 0 2 <;> norm_num [spectrum, eigenvalue]
  have hcv : R c v := by
    have h : w + (-1 : ℚ) • b = c := by
      change (b + c) + (-1 : ℚ) • b = c
      simp
    rw [← h]
    exact hR.add_left (hR.symm hvw) (hR.smul_left (-1) (hR.symm hvb))
  have hcc : R c c := by
    have h : (-1 / 8 : ℚ) • (v + (-1 : ℚ) • u + (-2 : ℚ) • z) = c := by
      ext i
      fin_cases i <;>
        norm_num [v, u, z, eigenvector, a, b, c, Fin.reduceFinMk, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
    have hsum : R (v + (-1 : ℚ) • u + (-2 : ℚ) • z) c :=
      hR.add_left (hR.add_left (hR.symm hcv) (hR.smul_left (-1) (hR.symm hcu)))
        (hR.smul_left (-2) (hR.symm hcz))
    have hscaled := hR.smul_left (-1 / 8) hsum
    rwa [h] at hscaled
  have hc_all (x : Fin 3 → ℚ) : R c x := by
    apply hR.symm
    have hzero : R 0 c := by simpa using hR.smul_left 0 hcc
    let S := orthogonalTo hR hzero
    have hzero : eigenvector 2 0 ∈ S := hcc
    have hone : eigenvector 2 1 ∈ S := hR.symm hcu
    have htwo : eigenvector 2 2 ∈ S := hR.symm hcz
    change x ∈ S
    rw [← reconstruct 2 x]
    apply S.sum_mem
    intro j _
    apply S.smul_mem
    fin_cases j <;> assumption
  have hzero (y : Fin 3 → ℚ) : R 0 y := by simpa using hR.smul_left 0 (hc_all y)
  let I := radical hR hzero
  have hc : c ∈ I := mem_radical.mpr hc_all
  have ha : a ∈ I := by
    have hac := radical_mul hR a c hc
    have h : (1 / 2 : ℚ) • (left a c + (-2 : ℚ) • c) = a := by
      rw [products_with_c.1]
      module
    rw [← h]
    exact I.smul_mem _ (I.add_mem hac (I.smul_mem _ hc))
  have hb : b ∈ I := by
    have hbc := radical_mul hR b c hc
    have h : (1 / 2 : ℚ) • (left b c + (-3 : ℚ) • c) = b := by
      rw [products_with_c.2]
      module
    rw [← h]
    exact I.smul_mem _ (I.add_mem hbc (I.smul_mem _ hc))
  have hI : I = ⊤ := top_of_contains_abc I ha hb hc
  intro x y
  have hx : x ∈ I := hI.symm ▸ Submodule.mem_top
  exact mem_radical.mp hx y

/-- Question 5.1(3) in dimension three over the rationals, with primitive axes
and the three basic fusion rules. -/
def claim : Prop :=
  let S : Finset ℚ := {0, 1, 2, 3}
  ∃ (L : (Fin 3 → ℚ) →ₗ[ℚ] Module.End ℚ (Fin 3 → ℚ)) (X : Set (Fin 3 → ℚ)),
    Nontrivial (Fin 3 → ℚ) ∧ FaithfulSMul ℚ (Fin 3 → ℚ) ∧
    Module.finrank ℚ (Fin 3 → ℚ) = 3 ∧
    0 ∈ S ∧ 1 ∈ S ∧ IsUnit (2 : ℚ) ∧
    (∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → IsUnit (μ - ν)) ∧
    (∀ x y, L x y = L y x) ∧ X.Finite ∧
    OmegaMath.RationalSpinFactor.Generates L X ∧
    (∀ x ∈ X, IsAxis L x ∧ Module.End.eigenspace (L x) 0 = ⊥ ∧
      Module.End.eigenspace (L x) 1 = ℚ ∙ x ∧ BasicFusion S L x) ∧
    Admissible S L X (canonical S L X) ∧
    {x : Fin 3 → ℚ | ∀ y : Fin 3 → ℚ, canonical S L X x y} = Set.univ

theorem result : claim := by
  refine ⟨left, axes, inferInstance, inferInstance, ?_, by simp, by simp, ?_, ?_, left_comm, Set.finite_range _, axes_generate,
    ?_, canonical_admissible spectrum left axes, ?_⟩
  · simp
  · norm_num [isUnit_iff_ne_zero]
  · intro μ _ ν _ hne
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
  · rintro _ ⟨i, rfl⟩
    exact ⟨axis_isAxis i, eig_zero i, eig_one i, axis_basicFusion i⟩
  · exact Set.eq_univ_of_forall (fun x y _ hR => admissible_total hR x y)

end D5.S3.QuadraticForms.RowenTotalAxialOrthogonality
