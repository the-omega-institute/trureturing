/- GID: D5/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/BoundaryPolynomial/K2Factor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The powers of the two-vertex boundary polynomial that divide a graph's boundary polynomial are bounded by the number of its two-vertex components. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # The two-vertex factor of the boundary polynomial

For a finite simple graph, the highest dividing power of the boundary polynomial
of the complete graph on two vertices is the number of components isomorphic to
that graph. The coefficient ring is initially ℤ, with x in the coefficient
polynomial and y in the outer polynomial. Monic division gives the same power
criterion after extension to every characteristic-zero commutative ring.

Carballosa, Masip and Reyes, *On the boundary polynomial of a graph*,
Discrete Mathematics 350(1), 115380, DOI 10.1016/j.disc.2026.115380.
Their arXiv v1 Theorems 2.1 and 2.2(vii) give component multiplicativity and
recovery of the component count from two coefficients. The factor criterion
gives the witness K₂ for the reported existential formulation of journal
Problem 4.3.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.BoundaryPolynomial.K2Factor

open Finset Polynomial
open scoped BigOperators Classical

noncomputable section

/-- The two-vertex boundary factor `1 + 2xy + y²`. -/
def factor (R : Type*) [CommRing R] : Polynomial (Polynomial R) :=
  X ^ 2 + (C (2 * X) * X + 1)

private theorem factor_monic (R : Type*) [CommRing R] [Nontrivial R] : (factor R).Monic := by
  apply monic_X_pow_add
  have h : (C (2 * X) * X + 1 : Polynomial (Polynomial R)).degree ≤ 1 :=
    degree_add_le_of_degree_le (degree_C_mul_X_le _) (by simp)
  exact h.trans_lt (by norm_num)

private theorem factor_natDegree (R : Type*) [CommRing R] [Nontrivial R] :
    (factor R).natDegree = 2 := by
  simpa [factor, add_assoc] using
    (natDegree_quadratic (b := 2 * X) (c := 1) (one_ne_zero : (1 : Polynomial R) ≠ 0))

/-- A monic quadratic factorization would specialize at x = 0 to one of
`1 + y²` over the rationals. -/
private theorem factor_prime_rat : Prime (factor ℚ) := by
  apply Irreducible.prime
  by_contra hn
  obtain ⟨a, b, hab, hs⟩ :=
    ((factor_monic ℚ).not_irreducible_iff_exists_add_mul_eq_coeff (factor_natDegree ℚ)).mp hn
  have hp : (1 : ℚ) = constantCoeff a * constantCoeff b := by
    simpa [factor, coeff_C_mul_X] using congrArg (constantCoeff (R := ℚ)) hab
  have hz : (0 : ℚ) = constantCoeff a + constantCoeff b := by
    simpa [factor, coeff_C_mul_X, coeff_one] using congrArg (constantCoeff (R := ℚ)) hs
  have hb : constantCoeff b = -constantCoeff a := eq_neg_of_add_eq_zero_right hz.symm
  rw [hb, mul_neg, eq_neg_iff_add_eq_zero] at hp
  exact (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg _))) hp

/-- Extend the base ring of the bivariate polynomial from the integers. -/
def extendCoeffs (K : Type*) [CommRing K] :
    Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial K) :=
  mapRingHom (mapRingHom (Int.castRingHom K))

@[simp]
private theorem extendCoeffs_factor (K : Type*) [CommRing K] :
    extendCoeffs K (factor ℤ) = factor K := by
  simp [extendCoeffs, factor]

/-- Monic division descends divisibility through the characteristic-zero base change. -/
private theorem factor_dvd_extendCoeffs_iff (K : Type*) [CommRing K] [CharZero K]
    (B : Polynomial (Polynomial ℤ)) :
    factor K ∣ extendCoeffs K B ↔ factor ℤ ∣ B := by
  simpa [extendCoeffs, factor] using
    (Polynomial.map_dvd_map (mapRingHom (Int.castRingHom K))
      (Polynomial.map_injective _ Int.cast_injective) (y := B) (factor_monic ℤ))

private theorem factor_prime_int : Prime (factor ℤ) := by
  refine ⟨(factor_monic ℤ).ne_zero, ?_, ?_⟩
  · intro hu
    exact factor_prime_rat.not_isUnit (by simpa using hu.map (extendCoeffs ℚ))
  · intro A B hab
    have h : factor ℚ ∣ extendCoeffs ℚ A * extendCoeffs ℚ B := by
      simpa using map_dvd (extendCoeffs ℚ) hab
    simpa only [factor_dvd_extendCoeffs_iff] using factor_prime_rat.dvd_or_dvd h

/-- Specialize the inner indeterminate x to zero, keeping y. -/
private def atXZero : Polynomial (Polynomial ℤ) →+* Polynomial ℤ :=
  mapRingHom (constantCoeff (R := ℤ))

/-- Specialize the outer indeterminate y to one, keeping x. -/
private def atYOne : Polynomial (Polynomial ℤ) →+* Polynomial ℤ :=
  evalRingHom 1

@[simp]
private theorem atXZero_factor : atXZero (factor ℤ) = 1 + X ^ 2 := by
  simp [atXZero, factor, add_comm]

private theorem atYOne_factor : atYOne (factor ℤ) = 2 * (X + 1) := by
  change eval 1 (factor ℤ) = _
  simp [factor]
  ring

private theorem atYOne_derivative_factor :
    atYOne (derivative (factor ℤ)) = 2 * (X + 1) := by
  change eval 1 (derivative (factor ℤ)) = _
  simp [factor, derivative_mul]
  ring

/-- Every x-coefficient of both specializations is even. -/
private theorem even_coeffs_of_factor_dvd {B : Polynomial (Polynomial ℤ)} (h : factor ℤ ∣ B)
    (k : ℕ) : (2 : ℤ) ∣ (atYOne B).coeff k ∧
      (2 : ℤ) ∣ (atYOne (derivative B)).coeff k := by
  obtain ⟨Q, rfl⟩ := h
  constructor
  · rw [map_mul, atYOne_factor, mul_assoc, coeff_ofNat_mul]
    exact dvd_mul_right _ _
  · rw [derivative_mul, map_add, map_mul, map_mul, atYOne_derivative_factor, atYOne_factor,
      ← mul_add, mul_assoc, coeff_ofNat_mul]
    exact dvd_mul_right _ _

/-- The primitive fourth root i detects which exponents give the indicated divisibility. -/
private theorem mod_four_of_one_add_sq_dvd {n : ℕ}
    (hd : (1 + X ^ 2 : Polynomial ℤ) ∣ 1 + X ^ n) : n % 4 = 2 := by
  let ev : Polynomial ℤ →+* ℂ := eval₂RingHom (Int.castRingHom ℂ) Complex.I
  have hi : (1 : ℂ) + Complex.I ^ n = 0 := by
    have he := map_dvd ev hd
    simp [ev, Complex.I_sq] at he
    exact he
  have hp : Complex.I ^ n = Complex.I ^ 2 := by
    rw [Complex.I_sq]
    exact eq_neg_of_add_eq_zero_right hi
  rw [pow_eq_pow_mod n Complex.isPrimitiveRoot_I.pow_eq_one] at hp
  exact Complex.isPrimitiveRoot_I.pow_inj (Nat.mod_lt _ (by decide)) (by decide) hp

/-- Specialization at x = 0 forces the order to be 2 modulo 4. -/
private theorem order_mod_four_of_factor_dvd {B : Polynomial (Polynomial ℤ)} {n : ℕ}
    (hB : atXZero B = 1 + X ^ n) (h : factor ℤ ∣ B) : n % 4 = 2 := by
  apply mod_four_of_one_add_sq_dvd
  simpa [hB] using map_dvd atXZero h

private theorem choose_two_not_even {n : ℕ} (hn : n % 4 = 2) :
    ¬ (2 : ℤ) ∣ (n.choose 2 : ℤ) := by
  let k := n / 4
  have hn' : n = 4 * k + 2 := by omega
  have hsub : n - 1 = 4 * k + 1 := by omega
  have hmul : n * (n - 1) = 2 * ((2 * k + 1) * (4 * k + 1)) := by
    rw [hsub, hn']
    ring
  rw [Nat.choose_two_right, hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  intro h
  have hodd : (2 * (k : ℤ) + 1) * (4 * (k : ℤ) + 1) =
      2 * (4 * (k : ℤ) ^ 2 + 3 * (k : ℤ)) + 1 := by ring
  rw [hodd] at h
  omega

/-- The two graph inputs are the zero-x specialization and a parity identity.
The weighted singleton-boundary count uses the derivative, and the doubleton
count uses the undifferentiated polynomial. -/
private theorem factor_not_dvd_of_counting {B : Polynomial (Polynomial ℤ)} {n : ℕ}
    (hB : atXZero B = 1 + X ^ n)
    (hcount : (2 : ℤ) ∣ (atYOne (derivative B)).coeff 1 + (atYOne B).coeff 2 -
      (n.choose 2 : ℤ)) :
    ¬ factor ℤ ∣ B := by
  intro hd
  have ha := (even_coeffs_of_factor_dvd hd 1).2
  have hb := (even_coeffs_of_factor_dvd hd 2).1
  have hchoose : (2 : ℤ) ∣ (n.choose 2 : ℤ) := by
    have h := dvd_sub (dvd_add ha hb) hcount
    simpa only [sub_sub_cancel] using h
  exact choose_two_not_even (order_mod_four_of_factor_dvd hB hd) hchoose

/-- If graph counting supplies the parity identity for orders above two,
a polynomial divisible by the factor must have order two. -/
private theorem order_eq_two_of_factor_dvd_of_counting {B : Polynomial (Polynomial ℤ)} {n : ℕ}
    (hB : atXZero B = 1 + X ^ n)
    (hcount : 2 < n → (2 : ℤ) ∣ (atYOne (derivative B)).coeff 1 + (atYOne B).coeff 2 -
      (n.choose 2 : ℤ))
    (hd : factor ℤ ∣ B) : n = 2 := by
  have hn := order_mod_four_of_factor_dvd hB hd
  have hle : ¬ 2 < n := fun h => factor_not_dvd_of_counting hB (hcount h) hd
  omega

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices outside `S` adjacent to at least one vertex of `S`. -/
noncomputable def outerBoundary (G : SimpleGraph V) (S : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => v ∉ S ∧ ∃ u ∈ S, G.Adj u v

@[simp] private theorem mem_outerBoundary {G : SimpleGraph V} {S : Finset V} {v : V} :
    v ∈ outerBoundary G S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v := by
  classical
  simp [outerBoundary]

/-- The sum of the sizes of vertex sets with singleton outer boundary. -/
private noncomputable def singletonBoundaryWeight (G : SimpleGraph V) : ℕ :=
  ∑ S ∈ univ.filter (fun S : Finset V => (outerBoundary G S).card = 1), S.card

/-- The number of vertex sets with two-element outer boundary. -/
private noncomputable def doubletonBoundaryCount (G : SimpleGraph V) : ℕ :=
  (univ.filter fun S : Finset V => (outerBoundary G S).card = 2).card

private noncomputable def singletonBoundaryCount (G : SimpleGraph V) : ℕ :=
  (univ.filter fun S : Finset V => (outerBoundary G S).card = 1).card

private theorem boundary_subset_compl (G : SimpleGraph V) (S : Finset V) :
    outerBoundary G S ⊆ Sᶜ := by
  intro v hv
  exact mem_compl.mpr (mem_outerBoundary.mp hv).1

@[simp] private theorem boundary_empty (G : SimpleGraph V) :
    outerBoundary G ∅ = ∅ := by
  ext v
  simp

private theorem eq_empty_or_univ_of_boundary_empty {G : SimpleGraph V} (hconn : G.Connected)
    {S : Finset V} (hS : outerBoundary G S = ∅) : S = ∅ ∨ S = univ := by
  obtain rfl | ⟨u, hu⟩ := S.eq_empty_or_nonempty
  · exact Or.inl rfl
  have closed : ∀ {x y}, x ∈ S → G.Adj x y → y ∈ S := by
    intro x y hx hxy
    by_contra hy
    have hy' := (mem_outerBoundary (G := G)).mpr ⟨hy, x, hx, hxy⟩
    simp [hS] at hy'
  right
  apply eq_univ_of_forall
  intro v
  have huv := (G.reachable_iff_reflTransGen u v).mp (hconn.preconnected u v)
  induction huv with
  | refl => exact hu
  | tail _ hxy ih => exact closed ih hxy

private noncomputable def fiber (G : SimpleGraph V) (T : Finset V) : Finset (Finset V) :=
  univ.filter fun S => Disjoint S T ∧ outerBoundary G S ⊆ T

private theorem mem_fiber {G : SimpleGraph V} {S T : Finset V} :
    S ∈ fiber G T ↔ Disjoint S T ∧ outerBoundary G S ⊆ T := by
  simp [fiber]

private theorem relative_compl_mem_fiber {G : SimpleGraph V} {S T : Finset V}
    (hS : S ∈ fiber G T) : Tᶜ \ S ∈ fiber G T := by
  obtain ⟨hdisj, hbd⟩ := mem_fiber.mp hS
  apply mem_fiber.mpr
  refine ⟨disjoint_left.mpr ?_, ?_⟩
  · intro v hv hvT
    exact mem_compl.mp (mem_sdiff.mp hv).1 hvT
  · intro v hv
    obtain ⟨hv, u, hu, huv⟩ := mem_outerBoundary.mp hv
    by_contra hvT
    have hvS : v ∈ S := by
      by_contra hvS
      exact hv (mem_sdiff.mpr ⟨mem_compl.mpr hvT, hvS⟩)
    obtain ⟨huT, huS⟩ := mem_sdiff.mp hu
    exact mem_compl.mp huT (hbd (mem_outerBoundary.mpr ⟨huS, v, hvS, huv.symm⟩))

private theorem fiber_card_zmod_two {G : SimpleGraph V} {T : Finset V}
    (hT : T.card < Fintype.card V) : ((fiber G T).card : ZMod 2) = 0 := by
  obtain ⟨v, hv⟩ : (Tᶜ : Finset V).Nonempty := by
    rw [← card_pos, card_compl]
    omega
  have hsum : ∑ _S ∈ fiber G T, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun S _ => Tᶜ \ S) (fun _ _ => ?_)
      (fun S _ _ h => ?_) (fun _ hS => relative_compl_mem_fiber hS) ?_
    · decide
    · by_cases hvS : v ∈ S
      · exact (mem_sdiff.mp (h.symm ▸ hvS : v ∈ Tᶜ \ S)).2 hvS
      · exact hvS (h ▸ (mem_sdiff.mpr ⟨hv, hvS⟩) : v ∈ S)
    · intro S hS
      have hsub : S ⊆ Tᶜ := by
        intro w hw
        exact mem_compl.mpr (disjoint_left.mp (mem_fiber.mp hS).1 hw)
      exact Finset.sdiff_sdiff_eq_self hsub
  simpa using hsum

private noncomputable def choices (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    Finset (Finset V) :=
  ((univ : Finset V).powersetCard k).filter
    fun T => Disjoint S T ∧ outerBoundary G S ⊆ T

private theorem sum_fibers_eq_sum_choices (G : SimpleGraph V) (k : ℕ) :
    ∑ T ∈ (univ : Finset V).powersetCard k, (fiber G T).card =
      ∑ S : Finset V, (choices G k S).card := by
  simp only [fiber, choices, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

private theorem card_choices (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    (choices G k S).card =
      if (outerBoundary G S).card ≤ k then
        (Fintype.card V - S.card - (outerBoundary G S).card).choose
          (k - (outerBoundary G S).card)
      else 0 := by
  by_cases h : (outerBoundary G S).card ≤ k
  · rw [ite_eq_left h]
    have heq : choices G k S = (Sᶜ.powersetCard k).filter (outerBoundary G S ⊆ ·) := by
      ext T
      simp only [choices, mem_filter, mem_powersetCard, subset_univ, true_and]
      rw [← subset_compl_iff_disjoint_left]
      tauto
    rw [heq, card_filter_powersetCard_subset _ _ _ (boundary_subset_compl G S) h, card_compl]
  · rw [ite_eq_right h]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro T hT
    obtain ⟨hTk, _, hBT⟩ := mem_filter.mp hT
    exact h ((card_le_card hBT).trans_eq (mem_powersetCard.mp hTk).2)

private theorem card_choices_one {G : SimpleGraph V} (hconn : G.Connected) (S : Finset V) :
    (choices G 1 S).card =
      (if S = ∅ then Fintype.card V else 0) + (if (outerBoundary G S).card = 1 then 1 else 0) := by
  by_cases hempty : S = ∅
  · subst S
    simp [card_choices]
  by_cases hzero : (outerBoundary G S).card = 0
  · have hfull := (eq_empty_or_univ_of_boundary_empty hconn (card_eq_zero.mp hzero))
    rcases hfull.resolve_left hempty with rfl
    simp [card_choices, hempty, hzero]
  by_cases hone : (outerBoundary G S).card = 1
  · simp [card_choices, hempty, hone]
  · have hlarge : ¬ (outerBoundary G S).card ≤ 1 := by omega
    simp [card_choices, hempty, hone, hlarge]

private theorem card_choices_two_add {G : SimpleGraph V} (hconn : G.Connected) (S : Finset V) :
    (choices G 2 S).card + (if (outerBoundary G S).card = 1 then S.card else 0) =
      (if S = ∅ then (Fintype.card V).choose 2 else 0) +
        (if (outerBoundary G S).card = 1 then Fintype.card V - 1 else 0) +
        (if (outerBoundary G S).card = 2 then 1 else 0) := by
  by_cases hempty : S = ∅
  · subst S
    simp [card_choices]
  by_cases hzero : (outerBoundary G S).card = 0
  · have hfull := (eq_empty_or_univ_of_boundary_empty hconn (card_eq_zero.mp hzero))
    rcases hfull.resolve_left hempty with rfl
    simp [card_choices, hempty, hzero]
  by_cases hone : (outerBoundary G S).card = 1
  · have hbound := card_le_card (boundary_subset_compl G S)
    rw [card_compl, hone] at hbound
    simp [card_choices, hempty, hone]
    have hcard := card_le_univ S
    omega
  by_cases htwo : (outerBoundary G S).card = 2
  · simp [card_choices, hempty, htwo]
  · have hlarge : ¬ (outerBoundary G S).card ≤ 2 := by omega
    simp [card_choices, hempty, hone, htwo, hlarge]

private theorem sum_choices_one {G : SimpleGraph V} (hconn : G.Connected) :
    ∑ S : Finset V, (choices G 1 S).card = Fintype.card V + singletonBoundaryCount G := by
  simp_rw [card_choices_one hconn, sum_add_distrib]
  congr 1
  · simp
  · rw [← sum_filter]
    simp [singletonBoundaryCount]

private theorem sum_choices_two_add {G : SimpleGraph V} (hconn : G.Connected) :
    (∑ S : Finset V, (choices G 2 S).card) + singletonBoundaryWeight G =
      (Fintype.card V).choose 2 + singletonBoundaryCount G * (Fintype.card V - 1) + doubletonBoundaryCount G := by
  unfold singletonBoundaryWeight
  rw [sum_filter, ← sum_add_distrib]
  simp_rw [card_choices_two_add hconn, sum_add_distrib]
  congr 1
  · congr 1
    · simp
    · rw [← sum_filter]
      simp [singletonBoundaryCount, Nat.mul_comm]
  · rw [← sum_filter]
    simp [doubletonBoundaryCount]

private theorem choices_sum_zmod_two (G : SimpleGraph V) (k : ℕ) (hk : k < Fintype.card V) :
    ((∑ S : Finset V, (choices G k S).card : ℕ) : ZMod 2) = 0 := by
  rw [← sum_fibers_eq_sum_choices, Nat.cast_sum]
  refine sum_eq_zero fun T hT => fiber_card_zmod_two ?_
  rwa [(mem_powersetCard.mp hT).2]

/-- For a finite connected graph on more than two vertices, the sum of the two
boundary counts has the parity of the number of vertex pairs. -/
private theorem a_add_b_modEq_choose (G : SimpleGraph V) (hconn : G.Connected)
    (hn : 2 < Fintype.card V) : singletonBoundaryWeight G + doubletonBoundaryCount G ≡ (Fintype.card V).choose 2 [MOD 2] := by
  have hc := choices_sum_zmod_two G 1 (by omega)
  rw [sum_choices_one hconn, Nat.cast_add] at hc
  have hc' : (singletonBoundaryCount G : ZMod 2) = (Fintype.card V : ZMod 2) := by
    have hneg (x : ZMod 2) : -x = x := by decide +revert
    rw [← hneg (Fintype.card V : ZMod 2)]
    exact eq_neg_of_add_eq_zero_right hc
  have hprod : (singletonBoundaryCount G : ZMod 2) * ((Fintype.card V - 1 : ℕ) : ZMod 2) = 0 := by
    rw [hc', ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one (Fintype.card V) with h | h
    · simp [h]
    · have h' : (Fintype.card V - 1) % 2 = 0 := by omega
      simp [h']
  have h := congrArg (fun x : ℕ => (x : ZMod 2)) (sum_choices_two_add hconn)
  simp only [Nat.cast_add, Nat.cast_mul] at h
  rw [choices_sum_zmod_two G 2 hn, zero_add, hprod, add_zero] at h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [h, add_assoc]
  have hb : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [hb, add_zero]

/-- The sum of x^|∂S| y^|S| over all vertex subsets S. -/
noncomputable def boundaryPolynomial (G : SimpleGraph V) : Polynomial (Polynomial ℤ) :=
  ∑ S : Finset V, C (X ^ (outerBoundary G S).card) * X ^ S.card

/-- The x^k coefficient after setting y to one counts subsets with boundary size k. -/
private theorem atYOne_boundaryPolynomial_coeff (G : SimpleGraph V) (k : ℕ) :
    (atYOne (boundaryPolynomial G)).coeff k =
      ((univ.filter fun S : Finset V => (outerBoundary G S).card = k).card : ℤ) := by
  rw [boundaryPolynomial, map_sum, finsetSum_coeff, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  change (eval 1 (C (X ^ (outerBoundary G S).card) * X ^ S.card)).coeff k = _
  simp [eval_mul, eval_pow, coeff_X_pow, eq_comm]

/-- The x^k coefficient of the y-derivative at y = 1 weights each subset by its size. -/
private theorem atYOne_derivative_boundaryPolynomial_coeff (G : SimpleGraph V) (k : ℕ) :
    (atYOne (derivative (boundaryPolynomial G))).coeff k =
      (↑(∑ S ∈ univ.filter (fun S : Finset V => (outerBoundary G S).card = k), S.card) : ℤ) := by
  rw [boundaryPolynomial, map_sum, map_sum, finsetSum_coeff, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  change (eval 1 (derivative (C (X ^ (outerBoundary G S).card) * X ^ S.card))).coeff k = _
  rw [derivative_C_mul_X_pow]
  simp [eval_mul, eval_pow, coeff_X_pow, ite_mul, eq_comm]

@[simp] private theorem outerBoundary_univ (G : SimpleGraph V) :
    outerBoundary G univ = ∅ := by
  ext v
  simp

/-- Setting x to zero in a connected graph leaves the empty and full vertex subsets. -/
private theorem atXZero_boundaryPolynomial (G : SimpleGraph V) (hG : G.Connected) :
    atXZero (boundaryPolynomial G) = 1 + X ^ Fintype.card V := by
  have := hG.nonempty
  have hne : (∅ : Finset V) ≠ univ := univ_nonempty.ne_empty.symm
  rw [boundaryPolynomial, map_sum]
  calc
    _ = ∑ S ∈ ({∅, univ} : Finset (Finset V)),
          atXZero (C (X ^ (outerBoundary G S).card) * X ^ S.card) := by
      symm
      apply sum_subset (subset_univ _)
      intro S _ hS
      have hcard : (outerBoundary G S).card ≠ 0 := by
        intro hzero
        exact hS (by simpa using eq_empty_or_univ_of_boundary_empty hG (card_eq_zero.mp hzero))
      simp [atXZero, map_mul, map_pow, hcard]
    _ = _ := by
      simp [sum_insert, hne, atXZero]

/-- The derivative and ordinary coefficients satisfy the parity input of the factor obstruction. -/
private theorem boundaryPolynomial_counting_parity (G : SimpleGraph V) (hG : G.Connected)
    (hn : 2 < Fintype.card V) :
    (2 : ℤ) ∣ (atYOne (derivative (boundaryPolynomial G))).coeff 1 +
      (atYOne (boundaryPolynomial G)).coeff 2 - ((Fintype.card V).choose 2 : ℤ) := by
  rw [atYOne_derivative_boundaryPolynomial_coeff, atYOne_boundaryPolynomial_coeff]
  change (2 : ℤ) ∣ (singletonBoundaryWeight G : ℤ) + (doubletonBoundaryCount G : ℤ) -
    ((Fintype.card V).choose 2 : ℤ)
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr (a_add_b_modEq_choose G hG hn)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast at hmod ⊢
  exact sub_eq_zero.mpr hmod

private theorem order_eq_two_of_factor_dvd_boundaryPolynomial (G : SimpleGraph V) (hG : G.Connected)
    (hd : factor ℤ ∣ boundaryPolynomial G) : Fintype.card V = 2 :=
  order_eq_two_of_factor_dvd_of_counting (atXZero_boundaryPolynomial G hG)
    (boundaryPolynomial_counting_parity G hG) hd

/-- A connected graph on two vertices has the polynomial 1 + 2xy + y². -/
private theorem boundaryPolynomial_eq_factor_of_card_eq_two (G : SimpleGraph V) (hG : G.Connected)
    (hn : Fintype.card V = 2) : boundaryPolynomial G = factor ℤ := by
  classical
  obtain ⟨u, v, huv, hpair⟩ := card_eq_two.mp (by simpa using hn : (univ : Finset V).card = 2)
  have all_vertices (w : V) : w = u ∨ w = v := by
    have hmem : w ∈ ({u, v} : Finset V) := hpair ▸ mem_univ w
    simpa using hmem
  have : Nontrivial V := nontrivial_of_ne u v huv
  have hadj : G.Adj u v := by
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial u
    rcases all_vertices w with rfl | rfl
    · exact (G.loopless.irrefl _ hw).elim
    · exact hw
  have boundary_u : outerBoundary G {u} = {v} := by
    ext w
    rcases all_vertices w with rfl | rfl
    · simp [mem_outerBoundary, huv]
    · simp [mem_outerBoundary, huv.symm, hadj]
  have boundary_v : outerBoundary G {v} = {u} := by
    ext w
    rcases all_vertices w with rfl | rfl
    · simp [mem_outerBoundary, huv, hadj.symm]
    · simp [mem_outerBoundary, huv.symm]
  have subsets : (univ : Finset (Finset V)) = {∅, {u}, {v}, univ} := by
    have hsingle : ({v} : Finset V).powerset = {∅, {v}} := by
      simpa [singleton_union] using powerset_insert (∅ : Finset V) v
    rw [← powerset_univ, hpair, powerset_insert, hsingle]
    ext S
    simp [or_left_comm]
  have hu : ({u} : Finset V) ≠ univ := by
    intro he
    have hv : v ∈ ({u} : Finset V) := he ▸ mem_univ v
    simp [huv.symm] at hv
  have hv : ({v} : Finset V) ≠ univ := by
    intro he
    have hu' : u ∈ ({v} : Finset V) := he ▸ mem_univ u
    simp [huv] at hu'
  have hne : (∅ : Finset V) ≠ univ := univ_nonempty.ne_empty.symm
  simp [boundaryPolynomial, subsets, sum_insert, hu, hv, hne, huv, boundary_u, boundary_v, hn,
    factor, map_ofNat]
  ring

/-- Among connected finite graphs, divisibility by the two-vertex factor characterizes order two. -/
private theorem factor_dvd_boundaryPolynomial_iff (G : SimpleGraph V) (hG : G.Connected) :
    factor ℤ ∣ boundaryPolynomial G ↔ Fintype.card V = 2 := by
  refine ⟨order_eq_two_of_factor_dvd_boundaryPolynomial G hG, fun hn => ?_⟩
  rw [boundaryPolynomial_eq_factor_of_card_eq_two G hG hn]

local instance componentFintype (G : SimpleGraph V) : Fintype G.ConnectedComponent :=
  Fintype.ofFinite _

private def weight {R : Type*} [CommSemiring R] (boundarySize subsetSize : ℕ) :
    Polynomial (Polynomial R) :=
  C (X ^ boundarySize) * X ^ subsetSize

private theorem weight_add {R : Type*} [CommSemiring R] (a b c d : ℕ) :
    weight (R := R) (a + b) (c + d) = weight a c * weight b d := by
  simp only [weight, pow_add, map_mul]
  ac_rfl

private theorem weight_sum {R I : Type*} [CommSemiring R] [Fintype I] (a b : I → ℕ) :
    weight (R := R) (∑ i, a i) (∑ i, b i) = ∏ i, weight (a i) (b i) := by
  simp only [weight]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]

section ConnectedComponents

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private def componentPart (S : Finset V) (c : G.ConnectedComponent) : Finset c :=
  S.subtype (· ∈ c.supp)

omit [Fintype V] [DecidableEq V] in
@[simp] private theorem mem_componentPart {S : Finset V} {c : G.ConnectedComponent} (x : c) :
    x ∈ componentPart G S c ↔ x.val ∈ S :=
  Finset.mem_subtype

private def componentSubsets : Finset V ≃ ((c : G.ConnectedComponent) → Finset c) where
  toFun S := componentPart G S
  invFun parts := univ.biUnion fun c => (parts c).map (Function.Embedding.subtype (· ∈ c.supp))
  left_inv S := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨c, y, hy, rfl⟩
      exact (mem_componentPart G y).mp hy
    · intro hx
      let y : G.connectedComponentMk x := ⟨x, rfl⟩
      exact ⟨G.connectedComponentMk x, y, (mem_componentPart G y).mpr hx, rfl⟩
  right_inv parts := by
    funext c
    ext x
    simp only [mem_componentPart, mem_biUnion, mem_univ, true_and,
      mem_map, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨d, y, hy, hyx⟩
      have e : d = c :=
        SimpleGraph.ConnectedComponent.eq_of_common_vertex (hyx ▸ y.property) x.property
      subst d
      rwa [Subtype.ext hyx] at hy
    · intro hx
      exact ⟨c, x, hx, rfl⟩

omit [DecidableEq V] in
private theorem card_eq_sum_parts (S : Finset V) :
    S.card = ∑ c : G.ConnectedComponent, (componentPart G S c).card := by
  simpa only [componentPart, card_subtype, SimpleGraph.ConnectedComponent.mem_supp_iff] using
    (Finset.card_eq_sum_card_fiberwise (s := S) (t := univ) (f := G.connectedComponentMk)
      (fun _ _ => mem_univ _))

private theorem boundary_componentPart (S : Finset V) (c : G.ConnectedComponent) :
    componentPart G (outerBoundary G S) c = outerBoundary c.toSimpleGraph (componentPart G S c) := by
  ext x
  simp only [mem_componentPart, mem_outerBoundary]
  constructor
  · rintro ⟨hx, y, hy, hadj⟩
    have hyc := c.mem_supp_of_adj_mem_supp x.property hadj.symm
    exact ⟨hx, ⟨y, hyc⟩, hy, hadj⟩
  · rintro ⟨hx, y, hy, hadj⟩
    exact ⟨hx, y.val, hy, hadj⟩

/-- The boundary polynomial factors over the induced graphs of the actual connected
components. The product is empty on an empty vertex type. -/
private theorem boundaryPolynomial_prod_connectedComponents :
    boundaryPolynomial G = ∏ c : G.ConnectedComponent, boundaryPolynomial c.toSimpleGraph := by
  unfold boundaryPolynomial
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (componentSubsets G) _ _ fun S => ?_
  change weight (R := ℤ) (outerBoundary G S).card S.card =
    ∏ c : G.ConnectedComponent,
      weight (outerBoundary c.toSimpleGraph (componentPart G S c)).card (componentPart G S c).card
  rw [card_eq_sum_parts G (outerBoundary G S), card_eq_sum_parts G S]
  simp only [boundary_componentPart]
  exact weight_sum _ _

end ConnectedComponents

/-- The number of actual connected components isomorphic to K₂. -/
noncomputable def k₂ComponentCount (G : SimpleGraph V) : ℕ :=
  (univ.filter fun c : G.ConnectedComponent =>
    Nonempty (c.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2))).card

omit [DecidableEq V] in
private theorem connected_iso_K₂_iff_card (G : SimpleGraph V) (hG : G.Connected) :
    Nonempty (G ≃g SimpleGraph.completeGraph (Fin 2)) ↔ Fintype.card V = 2 := by
  constructor
  · rintro ⟨e⟩
    simpa using Fintype.card_congr e.toEquiv
  · intro hn
    let e := Fintype.equivFinOfCardEq hn
    have hne : e.symm 0 ≠ e.symm 1 := e.symm.injective.ne (by decide)
    have : Nontrivial V := nontrivial_of_ne _ _ hne
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial (e.symm 0)
    have hw₁ : e w = 1 := by
      have hw₀ : e w ≠ 0 := by
        intro he
        have hwe : w = e.symm 0 := e.injective (by simpa using he)
        exact G.loopless.irrefl _ (hwe ▸ hw)
      exact Fin.eq_one_of_ne_zero (e w) hw₀
    have h01 : G.Adj (e.symm 0) (e.symm 1) := by
      have hwe : w = e.symm 1 := e.injective (by simpa using hw₁)
      exact hwe ▸ hw
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro u v
    change (e u ≠ e v) ↔ G.Adj u v
    constructor
    · have h (i j : Fin 2) (hij : i ≠ j) : G.Adj (e.symm i) (e.symm j) := by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact h01
        · exact h01.symm
        · exact (hij rfl).elim
      intro huv
      simpa using h (e u) (e v) huv
    · intro hadj
      exact e.injective.ne hadj.ne

private theorem component_emultiplicity (G : SimpleGraph V) (c : G.ConnectedComponent) :
    emultiplicity (factor ℤ) (boundaryPolynomial c.toSimpleGraph) =
      if Nonempty (c.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) then 1 else 0 := by
  have hconn := c.connected_toSimpleGraph
  by_cases h : Nonempty (c.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2))
  · have hcard := (connected_iso_K₂_iff_card _ hconn).mp h
    rw [ite_eq_left h, boundaryPolynomial_eq_factor_of_card_eq_two _ hconn hcard]
    simpa using emultiplicity_pow_self_of_prime factor_prime_int 1
  · rw [ite_eq_right h, emultiplicity_eq_zero]
    exact fun hd => h ((connected_iso_K₂_iff_card _ hconn).mpr
      ((factor_dvd_boundaryPolynomial_iff _ hconn).mp hd))

/-- Extended multiplicity is finite and equals the number of K₂ components. -/
private theorem emultiplicity_factor_boundaryPolynomial (G : SimpleGraph V) :
    emultiplicity (factor ℤ) (boundaryPolynomial G) = (k₂ComponentCount G : ℕ∞) := by
  rw [boundaryPolynomial_prod_connectedComponents G,
    Finset.emultiplicity_prod factor_prime_int]
  simp_rw [component_emultiplicity G]
  rw [k₂ComponentCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- Over the integers, exactly the powers up to the number of K₂ components divide. -/
private theorem factor_pow_dvd_boundaryPolynomial_iff (G : SimpleGraph V) (r : ℕ) :
    factor ℤ ^ r ∣ boundaryPolynomial G ↔ r ≤ k₂ComponentCount G := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_factor_boundaryPolynomial]
  exact_mod_cast Iff.rfl

/-- The boundary polynomial of the complete graph on two vertices detects its components. -/
theorem factor_dvd_boundaryPolynomial_iff_exists_K2_component (G : SimpleGraph V) :
    boundaryPolynomial (SimpleGraph.completeGraph (Fin 2)) ∣ boundaryPolynomial G ↔
      ∃ c : G.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g SimpleGraph.completeGraph (Fin 2)) := by
  rw [boundaryPolynomial_eq_factor_of_card_eq_two _ SimpleGraph.connected_top (by simp),
    ← pow_one (factor ℤ), factor_pow_dvd_boundaryPolynomial_iff, ← Nat.lt_iff_add_one_le,
    k₂ComponentCount, Finset.card_pos]
  simp [Finset.Nonempty]

/-- The exact bound on the dividing powers persists under characteristic-zero base change. -/
theorem factor_pow_dvd_extendCoeffs_boundaryPolynomial_iff
    (K : Type*) [CommRing K] [CharZero K] (G : SimpleGraph V) (r : ℕ) :
    factor K ^ r ∣ extendCoeffs K (boundaryPolynomial G) ↔ r ≤ k₂ComponentCount G := by
  refine Iff.trans ?_ (factor_pow_dvd_boundaryPolynomial_iff G r)
  have h := Polynomial.map_dvd_map (mapRingHom (Int.castRingHom K))
    (Polynomial.map_injective _ Int.cast_injective)
    (y := boundaryPolynomial G) ((factor_monic ℤ).pow r)
  change extendCoeffs K (factor ℤ ^ r) ∣ extendCoeffs K (boundaryPolynomial G) ↔
    factor ℤ ^ r ∣ boundaryPolynomial G at h
  simpa only [map_pow, extendCoeffs_factor] using h

end Graph

end

end D5.S3.Combinatorics.Graph.BoundaryPolynomial.K2Factor
