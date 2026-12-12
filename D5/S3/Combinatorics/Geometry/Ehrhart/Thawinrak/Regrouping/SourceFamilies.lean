/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Regrouping/SourceFamilies
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Source Families for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Regrouping.MagicCoefficients

set_option autoImplicit false

open Finset Polynomial
open scoped BigOperators Pointwise
open D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity (trimmed polytope)
open D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup (ehrhart)
open D5.S3.Combinatorics.Geometry.Ehrhart.ThawinrakMagicPositivity (budget budget_one)

namespace ThawinrakRegroup

variable {n : ℕ}

theorem graphPolytope_sum {A : Type} [Fintype A]
    (N : Fin n ⊕ A → Finset (Fin n)) (v : A → ℕ) :
    graphPolytope N v =
      (∑ i : Fin n, trimmed (N (.inl i))) + ∑ j : A, (v j : ℝ) • trimmed (N (.inr j)) := by
  simpa only [Nat.cast_one, one_smul, Nat.mul_one] using graphPolytope_dilate_sum N v 1

/-- The nonempty upward-closed subsets indexing the auxiliary weights of (3). -/
abbrev SourceFilter (p : Fin n → Fin n → Prop) :=
  {I : Finset (Fin n) // I.Nonempty ∧ ∀ i ∈ I, ∀ j, p i j → j ∈ I}

noncomputable instance (p : Fin n → Fin n → Prop) : Fintype (SourceFilter p) := by
  classical
  exact Subtype.fintype _

open Classical in
noncomputable def filterRows (p : Fin n → Fin n → Prop) :
    Fin n ⊕ SourceFilter p → Finset (Fin n) :=
  preorderRows p Subtype.val

open Classical in
noncomputable def principalRows (p : Fin n → Fin n → Prop) :
    Fin n ⊕ Empty → Finset (Fin n) :=
  preorderRows p Empty.elim

theorem filter_diagonal (p : Fin n → Fin n → Prop)
    (hrefl : ∀ i, p i i) (htrans : ∀ {i j k}, p i j → p j k → p i k) :
    Diagonal (filterRows p) := by
  classical
  exact preorderRows_diagonal p hrefl htrans Subtype.val (fun I i j hi hij => I.prop.2 i hi j hij)

theorem principal_diagonal (p : Fin n → Fin n → Prop)
    (hrefl : ∀ i, p i i) (htrans : ∀ {i j k}, p i j → p j k → p i k) :
    Diagonal (principalRows p) := by
  classical
  exact preorderRows_diagonal p hrefl htrans Empty.elim (fun j => j.elim)

/-- The ambient cube has one closed unit interval in every coordinate. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.Icc 0 1

theorem singletonSimplex_mem {i : Fin n} {x : Fin n → ℝ} :
    x ∈ trimmed {i} ↔ x i ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j ≠ i, x j = 0 := by
  rw [budget_one]
  have hsum (hx : ∀ j ≠ i, x j = 0) : ∑ j, x j = x i :=
    sum_eq_single i (fun j _ h => hx j h) (fun h => (h (mem_univ _)).elim)
  constructor
  · rintro ⟨h₀, hz, h₁⟩
    have hx : ∀ j ≠ i, x j = 0 := fun j hj => hz j (by simpa using hj)
    exact ⟨⟨h₀ i, (hsum hx) ▸ h₁⟩, hx⟩
  · rintro ⟨⟨h₀, h₁⟩, hz⟩
    refine ⟨fun j => ?_, fun j hj => hz j (by simpa using hj), (hsum hz).symm ▸ h₁⟩
    by_cases h : j = i
    · simpa only [h] using h₀
    · simp [hz j h]

theorem sum_singletonSimplex_eq_cube (n : ℕ) :
    (∑ i : Fin n, trimmed {i}) = unitCube n := by
  ext x
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have h (j : Fin n) : x j = z j j := by
      rw [← hzx, Finset.sum_apply]
      exact sum_eq_single j (fun i _ hij => (singletonSimplex_mem.mp (hz i)).2 j hij.symm)
        (fun hj => (hj (mem_univ _)).elim)
    exact ⟨fun j => h j ▸ (singletonSimplex_mem.mp (hz j)).1.1,
      fun j => h j ▸ (singletonSimplex_mem.mp (hz j)).1.2⟩
  · rintro ⟨hx₀, hx₁⟩
    refine ⟨fun i => Pi.single i (x i), fun i => ?_, ?_⟩
    · exact singletonSimplex_mem.mpr ⟨by simpa using And.intro (hx₀ i) (hx₁ i),
        fun j hj => Pi.single_eq_of_ne hj _⟩
    · ext j
      rw [Finset.sum_apply, sum_eq_single j]
      · simp
      · intro i _ hij
        exact Pi.single_eq_of_ne hij.symm _
      · exact fun hj => (hj (mem_univ _)).elim

theorem principalPolytope_eq (p : Fin n → Fin n → Prop) [DecidableRel p] :
    graphPolytope (principalRows p) Empty.elim = ∑ i : Fin n, trimmed (univ.filter (p i)) := by
  rw [graphPolytope_sum]
  have h (i : Fin n) : principalRows p (.inl i) = univ.filter (p i) := by
    ext j
    change j ∈ @Finset.filter _ (p i) (Classical.decPred (p i)) univ ↔ _
    simp only [mem_filter]
  simp [h]

theorem filterPolytope_eq (p : Fin n → Fin n → Prop) [DecidableRel p]
    (v : SourceFilter p → ℕ) :
    graphPolytope (filterRows p) v =
      (∑ i : Fin n, trimmed (univ.filter (p i))) +
        ∑ J : SourceFilter p, (v J : ℝ) • trimmed J.val := by
  rw [graphPolytope_sum]
  have h (i : Fin n) : filterRows p (.inl i) = univ.filter (p i) := by
    ext j
    change j ∈ @Finset.filter _ (p i) (Classical.decPred (p i)) univ ↔ _
    simp only [mem_filter]
  simp only [h]
  rfl

/-- The graph retains every left label and its own weight. -/
theorem graphPolytope_eq_cube_add {A : Type} [Fintype A]
    (G : A → Finset (Fin n)) (v : A → ℕ) :
    graphPolytope (antichainRows G) v =
      (∑ a, (v a : ℝ) • trimmed (G a)) + unitCube n := by
  rw [graphPolytope_sum, add_comm]
  change _ + (∑ i : Fin n, trimmed {i}) = _
  rw [sum_singletonSimplex_eq_cube]
  rfl

/-- The assertion about any Ehrhart polynomial and its magic basis coefficients. -/
def Problem64For {A : Type} [Fintype A] [DecidableEq A]
    (N : Fin n ⊕ A → Finset (Fin n)) (v : A → ℕ) (Q : Set (Fin n → ℝ)) : Prop :=
  (∃ E p : ℚ[X], CountsDilates Q E ∧ p.natDegree ≤ n ∧ E = magicExpansion n p) ∧
  ∀ E p : ℚ[X], CountsDilates Q E → p.natDegree ≤ n → E = magicExpansion n p →
    ∀ i : ℕ, (n.factorial : ℚ) * p.coeff i =
      (Nat.card {d : DecoratedPermutation N v // statistic d = i} : ℚ)

theorem problem64For {A : Type} [Fintype A] [DecidableEq A]
    (N : Fin n ⊕ A → Finset (Fin n)) (hN : Diagonal N) (v : A → ℕ)
    (postnikov14 : Postnikov14) : Problem64For N v (graphPolytope N v) := by
  obtain ⟨hE, hp, hd, _⟩ := problem64 N hN v postnikov14
  exact ⟨⟨ehrhartPolynomial N v, finalMagic N v, hE, hd, hp⟩,
    problem64_coefficients N hN v postnikov14⟩

theorem problem64_preorder (p : Fin n → Fin n → Prop) [DecidableRel p]
    (hrefl : ∀ i, p i i) (htrans : ∀ {i j k}, p i j → p j k → p i k)
    (postnikov14 : Postnikov14) :
    Problem64For (principalRows p) Empty.elim (∑ i : Fin n, trimmed (univ.filter (p i))) := by
  rw [← principalPolytope_eq p]
  exact problem64For _ (principal_diagonal p hrefl htrans) _ postnikov14

theorem problem64_preorder_filter (p : Fin n → Fin n → Prop) [DecidableRel p]
    (hrefl : ∀ i, p i i) (htrans : ∀ {i j k}, p i j → p j k → p i k)
    (v : SourceFilter p → ℕ) (postnikov14 : Postnikov14) :
    Problem64For (filterRows p) v
      ((∑ i : Fin n, trimmed (univ.filter (p i))) +
        ∑ J : SourceFilter p, (v J : ℝ) • trimmed J.val) := by
  rw [← filterPolytope_eq p v]
  exact problem64For _ (filter_diagonal p hrefl htrans) _ postnikov14

theorem problem64_cube_augmented {A : Type} [Fintype A] [DecidableEq A]
    (G : A → Finset (Fin n)) (v : A → ℕ) (postnikov14 : Postnikov14) :
    Problem64For (antichainRows G) v ((∑ a, (v a : ℝ) • trimmed (G a)) + unitCube n) := by
  rw [← graphPolytope_eq_cube_add G v]
  exact problem64For _ (antichain_diagonal G) _ postnikov14

end ThawinrakRegroup
