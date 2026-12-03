/- GID: D5/S3/Combinatorics/Graph/SecondZagreb/CompetitorLocalization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SecondZagreb/CompetitorLocalization
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Star.Real, mathlib/module/Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Algebra.Order.BigOperators.Ring.Finset]
   utility: none
   digest: A balanced-book Rayleigh bound localizes the two large degrees of a competitor. -/

import D5.S3.Combinatorics.Graph.SecondZagreb.BookModel
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A balanced-book Rayleigh bound localizes the two large degrees of a competitor. -/

namespace WangNewtonWang

section Spectrum

open Matrix Finset
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem weightedAdj_hermitian (G : SimpleGraph V) (x : V → ℝ) :
    (weightedAdj G x).IsHermitian := by
  classical
  ext i j
  rw [Matrix.conjTranspose_apply, star_trivial]
  by_cases h : G.Adj i j
  · simp [weightedAdj, h, h.symm, mul_comm]
  · have h' : ¬ G.Adj j i := fun hh => h hh.symm
    simp [weightedAdj, h, h']

private theorem sub_smul_one_posSemidef_of_eigenvalues_le {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {r : ℝ} (hr : ∀ i, hA.eigenvalues i ≤ r) :
    (r • (1 : Matrix V V ℝ) - A).PosSemidef := by
  let U := hA.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U
  have hD : (diagonal (fun i => r - hA.eigenvalues i)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hr i))
  have hA' : A = φ (diagonal hA.eigenvalues) := by
    simpa [φ, U] using hA.spectral_theorem
  have hshift : r • (1 : Matrix V V ℝ) - A =
      φ (diagonal (fun i => r - hA.eigenvalues i)) := by
    have he : diagonal (fun i => r - hA.eigenvalues i) =
        r • 1 - diagonal hA.eigenvalues := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [he, map_sub, map_smul, map_one]
    exact congrArg (fun M : Matrix V V ℝ => r • 1 - M) hA'
  rw [hshift]
  simpa only [φ, Unitary.conjStarAlgAut_apply] using
    (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff.mpr hD :
      ((U : Matrix V V ℝ) * diagonal (fun i => r - hA.eigenvalues i) *
        star (U : Matrix V V ℝ)).PosSemidef)

private theorem rayleigh_le_of_eigenvalues_le {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {r : ℝ} (hr : ∀ i, hA.eigenvalues i ≤ r) (z : V → ℝ) :
    z ⬝ᵥ (A *ᵥ z) ≤ r * (z ⬝ᵥ z) := by
  have h := (sub_smul_one_posSemidef_of_eigenvalues_le hA hr).dotProduct_mulVec_nonneg z
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at h
  exact sub_nonneg.mp h

omit [DecidableEq V] in
theorem dotProduct_self_pos {z : V → ℝ} (hz : z ≠ 0) : 0 < z ⬝ᵥ z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact (mul_self_pos.mpr hi).trans_le
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (z j)) (Finset.mem_univ i))

omit [DecidableEq V] in
private theorem abs_rayleigh_le_rayleigh_abs {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (z : V → ℝ) :
    |z ⬝ᵥ (A *ᵥ z)| ≤ (fun i => |z i|) ⬝ᵥ (A *ᵥ (fun i => |z i|)) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [abs_mul, abs_mul, abs_of_nonneg (hA i j)]

private theorem exists_greatest_eigenvalue [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (hn : ∀ i j, 0 ≤ A i j) :
    ∃ i, 0 ≤ hA.eigenvalues i ∧ ∀ j, |hA.eigenvalues j| ≤ hA.eigenvalues i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues Finset.univ_nonempty
  have hbound (j : V) : |hA.eigenvalues j| ≤ hA.eigenvalues i := by
    let z : V → ℝ := hA.eigenvectorBasis j
    have hz : z ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero j)
    have hpos := dotProduct_self_pos hz
    have he : A *ᵥ z = hA.eigenvalues j • z := hA.mulVec_eigenvectorBasis j
    let w : V → ℝ := fun k => |z k|
    have hw : w ⬝ᵥ w = z ⬝ᵥ z := by simp [w, dotProduct, ← pow_two, sq_abs]
    refine le_of_mul_le_mul_right ?_ hpos
    calc
      |hA.eigenvalues j| * (z ⬝ᵥ z) = |z ⬝ᵥ (A *ᵥ z)| := by
        rw [he, dotProduct_smul, smul_eq_mul, abs_mul, abs_of_nonneg hpos.le]
      _ ≤ w ⬝ᵥ (A *ᵥ w) := abs_rayleigh_le_rayleigh_abs hn z
      _ ≤ hA.eigenvalues i * (z ⬝ᵥ z) := by
        rw [← hw]
        exact rayleigh_le_of_eigenvalues_le hA (fun j => hi j (mem_univ j)) w
  exact ⟨i, (abs_nonneg _).trans (hbound i), hbound⟩

/-- The radius of a real symmetric nonnegative matrix is attained at an
actual nonnegative eigenvalue and bounds all of its Rayleigh quotients. -/
theorem spectralRadius_exists_rayleigh [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (hn : ∀ i j, 0 ≤ A i j) :
    ∃ (r : ℝ) (z : V → ℝ), 0 ≤ r ∧ z ≠ 0 ∧ A *ᵥ z = r • z ∧
      spectralRadius ℂ (A.map (algebraMap ℝ ℂ)) = ENNReal.ofReal r ∧
      ∀ x : V → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ r * (x ⬝ᵥ x) := by
  obtain ⟨i, hi, hmax⟩ := exists_greatest_eigenvalue hA hn
  let r := hA.eigenvalues i
  let z : V → ℝ := hA.eigenvectorBasis i
  have heigs : ∀ μ : ℂ, μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      ∃ j, μ = (hA.eigenvalues j : ℂ) := by
    intro μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map, hA.charpoly_eq,
      Polynomial.map_prod, Polynomial.IsRoot, Polynomial.eval_prod]
    simp [Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ⟨r, z, hi, (WithLp.ofLp_eq_zero 2).ne.2
    (hA.eigenvectorBasis.orthonormal.ne_zero i), hA.mulVec_eigenvectorBasis i, ?_, ?_⟩
  · rw [spectralRadius_eq_of_unital, ← sSup_image]
    have hgreatest : IsGreatest
        ((fun μ : ℂ => (‖μ‖₊ : ℝ≥0∞)) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)))
        (ENNReal.ofReal r) := by
      refine ⟨⟨(r : ℂ), (heigs _).2 ⟨i, rfl⟩, ?_⟩, ?_⟩
      · change (↑‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r
        rw [Complex.nnnorm_real, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
          Real.norm_eq_abs, abs_of_nonneg hi]
      · rintro _ ⟨μ, hμ, rfl⟩
        obtain ⟨j, rfl⟩ := (heigs μ).1 hμ
        have hb := ENNReal.ofReal_le_ofReal (hmax j)
        change (↑‖(hA.eigenvalues j : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r
        rw [Complex.nnnorm_real, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
          Real.norm_eq_abs]
        exact hb
    exact hgreatest.isLUB.sSup_eq
  · exact rayleigh_le_of_eigenvalues_le hA (fun j => (le_abs_self _).trans (hmax j))

end Spectrum

section HubProduct

private theorem hub_product_identity {a b s : ℤ} (hs : a+b = s) :
    s^2 = 4*(a*b) + (a-b)^2 := by
  rw [← hs]
  ring

/-- With fixed integer degree sum, the product is at most the rounded
quarter-square. -/
private theorem int_hub_product_le {a b s : ℤ} (hs : a+b = s) :
    a*b ≤ s^2/4 := by
  have he := hub_product_identity hs
  have hn := sq_nonneg (a-b)
  omega

/-- The integer product attains the rounded quarter-square exactly at the
two splits obtained by rounding the halves and swapping the hubs. -/
private theorem int_hub_product_eq_iff {a b s : ℤ} (hs : a+b = s) :
    a*b = s^2/4 ↔
      (a = (s+1)/2 ∧ b = s/2) ∨ (a = s/2 ∧ b = (s+1)/2) := by
  rw [show ((a = (s+1)/2 ∧ b = s/2) ∨ (a = s/2 ∧ b = (s+1)/2)) ↔
    (a ≤ b+1 ∧ b ≤ a+1) by constructor <;> intro h <;> omega]
  have he := hub_product_identity hs
  constructor
  · intro hp
    have hsq : (a-b)^2 ≤ 3 := by omega
    constructor
    · by_contra! hn
      have hx : 2 ≤ a-b := by omega
      have hy : 0 ≤ a-b+2 := by omega
      nlinarith only [hsq, mul_nonneg (sub_nonneg.mpr hx) hy]
    · by_contra! hn
      have hx : 2 ≤ b-a := by omega
      have hy : 0 ≤ b-a+2 := by omega
      nlinarith only [hsq, mul_nonneg (sub_nonneg.mpr hx) hy]
  · rintro ⟨hab, hba⟩
    have hsq : (a-b)^2 ≤ 1 := by
      rcases (show a-b = 0 ∨ a-b = 1 ∨ a-b = -1 by omega) with h | h | h
      all_goals rw [h]; norm_num
    have hn := sq_nonneg (a-b)
    omega

theorem nat_hub_product_le {a b s : ℕ} (hs : a+b = s) :
    a*b ≤ s^2/4 := by
  exact_mod_cast int_hub_product_le (show (a : ℤ)+b = s by exact_mod_cast hs)

theorem nat_hub_product_eq_iff {a b s : ℕ} (hs : a+b = s) :
    a*b = s^2/4 ↔
      (a = (s+1)/2 ∧ b = s/2) ∨ (a = s/2 ∧ b = (s+1)/2) := by
  exact_mod_cast int_hub_product_eq_iff (show (a : ℤ)+b = s by exact_mod_cast hs)

/-- The product of the two integers nearest to half the degree sum. -/
private theorem half_product_eq_div_four (s : ℕ) : (s+1)/2 * (s/2) = s^2/4 :=
  (nat_hub_product_eq_iff (by omega)).mpr (Or.inl ⟨rfl, rfl⟩)

end HubProduct

section BalancedRayleigh

open Matrix Finset

section Rayleigh

variable (q a b : ℕ)

private abbrev leftDegree : ℝ := (q : ℝ) + a + 1
private abbrev rightDegree : ℝ := (q : ℝ) + b + 1
private abbrev hubProduct : ℝ := leftDegree q a * rightDegree q b

/-- Twice the squared norm of the outside block applied to the normalized
constant hub vector. The constant hub vector `(1,1)` is used below. -/
private def outsideMass : ℝ :=
  (q : ℝ) * (2 * (leftDegree q a + rightDegree q b))^2 +
    a * (leftDegree q a)^2 + b * (rightDegree q b)^2

/-- The normalized block Rayleigh test vector multiplied by `√2`. The outside coordinates
are the weighted row sums to the hubs divided by the hub edge weight. -/
private noncomputable def hubTest : HubVertex q a b → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 2 * (leftDegree q a + rightDegree q b) / hubProduct q a b
  | .inr (.inr (.inl _)) => leftDegree q a / hubProduct q a b
  | .inr (.inr (.inr _)) => rightDegree q b / hubProduct q a b

private theorem hubTest_normSq :
    hubTest q a b ⬝ᵥ hubTest q a b =
      2 + outsideMass q a b / (hubProduct q a b)^2 := by
  simp only [dotProduct, Fintype.sum_sum_type, hubTest,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold outsideMass
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private theorem hubTest_energy :
    hubTest q a b ⬝ᵥ (zagreb (hubGraph q a b) *ᵥ hubTest q a b) =
      2 * hubProduct q a b + 2 * outsideMass q a b / hubProduct q a b := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
    zagreb, weightedAdj, hubGraph_degree_zero, hubGraph_degree_one, hubGraph_degree_common,
    hubGraph_degree_left, hubGraph_degree_right]
  simp [hubGraph, hubTest, outsideMass, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Rayleigh inequality for the real-valued complex spectral radius used by
the conjecture endpoint. -/
theorem zagreb_rayleigh_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (zagreb G *ᵥ x) ≤ zagrebRadius G * (x ⬝ᵥ x) := by
  obtain ⟨r, _, hr, _, _, hrad, hRayleigh⟩ := spectralRadius_exists_rayleigh
    (weightedAdj_hermitian G (degree G))
    (weightedAdj_nonneg G (fun i => by unfold degree; positivity))
  have heq : zagrebRadius G = r := by
    unfold zagrebRadius zagreb
    rw [hrad, ENNReal.toReal_ofReal hr]
  rw [heq]
  exact hRayleigh x

private theorem hubTest_rayleigh :
    2 * hubProduct q a b + 2 * outsideMass q a b / hubProduct q a b ≤
      zagrebRadius (hubGraph q a b) *
        (2 + outsideMass q a b / (hubProduct q a b)^2) := by
  have : Nonempty (HubVertex q a b) := ⟨Sum.inl 0⟩
  simpa only [hubTest_energy, hubTest_normSq] using
    zagreb_rayleigh_le (hubGraph q a b) (hubTest q a b)

end Rayleigh

theorem balancedHubGraph_degree_product {n q : ℕ} (hn : q+2 ≤ n) :
    degree (balancedHubGraph n q) (Sum.inl 0) * degree (balancedHubGraph n q) (Sum.inl 1) =
      (((n+q)^2/4 : ℕ) : ℝ) := by
  have ha : q + upperLeaves n q + 1 = (n+q+1)/2 := by
    dsimp [upperLeaves]
    omega
  have hb : q + lowerLeaves n q + 1 = (n+q)/2 := by
    dsimp [lowerLeaves]
    omega
  simp only [balancedHubGraph, hubGraph_degree_zero, hubGraph_degree_one]
  exact_mod_cast (show (q + upperLeaves n q + 1) * (q + lowerLeaves n q + 1) = (n+q)^2/4 by
    rw [ha, hb, half_product_eq_div_four])

/-- The balanced book's spectral correction exceeds `2*n/5` once its
private leaves comprise at least 99 percent of the vertices. -/
private theorem balancedHubGraph_rayleigh_lower_of_mul_le {n q : ℕ} (hq : 3 ≤ q)
    (hn : 100 * (q+2) ≤ n) :
    (((n+q)^2/4 : ℕ) : ℝ) + 2*(n : ℝ)/5 < zagrebRadius (balancedHubGraph n q) := by
  have horder : q+2 ≤ n := by omega
  let a := upperLeaves n q
  let b := lowerLeaves n q
  let A := leftDegree q a
  let B := rightDegree q b
  let P := hubProduct q a b
  let T := outsideMass q a b
  let N : ℝ := n
  change (((n+q)^2/4 : ℕ) : ℝ) + 2*N/5 < zagrebRadius (hubGraph q a b)
  have heq : P = (((n+q)^2/4 : ℕ) : ℝ) := by
    simpa only [balancedHubGraph, hubGraph_degree_zero, hubGraph_degree_one] using
      balancedHubGraph_degree_product horder
  rw [← heq]
  have hab : a+b = n-q-2 := by
    dsimp [a, b, upperLeaves, lowerLeaves]
    omega
  have hab' : (a : ℝ) + b + q + 2 = N := by
    have h : a+b+q+2 = n := by omega
    dsimp [N]
    exact_mod_cast h
  have hqn : (100 : ℝ) * ((q : ℝ)+2) ≤ N := by
    dsimp [N]
    exact_mod_cast hn
  have hN100 : 100 ≤ N := by
    have h : 100 ≤ n := by omega
    dsimp [N]
    exact_mod_cast h
  have hN : 0 < N := by linarith only [hN100]
  have hA : N/2 ≤ A := by
    have h : n ≤ 2 * (q+a+1) := by
      dsimp [a, upperLeaves]
      omega
    have h' : N ≤ 2 * A := by
      dsimp [N, A, leftDegree]
      exact_mod_cast h
    linarith only [h']
  have hB : N/2 ≤ B := by
    have h : n ≤ 2 * (q+b+1) := by
      dsimp [b, lowerLeaves]
      omega
    have h' : N ≤ 2 * B := by
      dsimp [N, B, rightDegree]
      exact_mod_cast h
    linarith only [h']
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ N/2).trans hA
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ N/2).trans hB
  have hPlo : N^2/4 ≤ P := by
    change N^2/4 ≤ A*B
    nlinarith only [mul_le_mul hA hB (by positivity : 0 ≤ N/2) hA0]
  have hP : 0 < P := (by positivity : 0 < N^2/4).trans_le hPlo
  have hsum : A+B ≤ 101*N/100 := by
    have h : A+B = (a : ℝ) + b + q + 2 + q := by dsimp [A, B]; ring
    linarith only [h, hab', hqn]
  have hPup : P ≤ 13*N^2/50 := by
    have hs := mul_le_mul hsum hsum (add_nonneg hA0 hB0) (by positivity : 0 ≤ 101*N/100)
    change A*B ≤ 13*N^2/50
    nlinarith only [hs, sq_nonneg (A-B), sq_nonneg N]
  have hLeaves : 99*N/100 ≤ (a : ℝ) + b := by
    linarith only [hab', hqn]
  have hT : 6*N^3/25 ≤ T := by
    have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ N/2) hA 2)
      (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ N/2) hB 2)
      (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
    have hl := mul_le_mul_of_nonneg_right hLeaves (sq_nonneg (N/2))
    have hc : 0 ≤ (q : ℝ) * (2*(A+B))^2 := by positivity
    change 6*N^3/25 ≤ (q : ℝ) * (2*(A+B))^2 + a*A^2 + b*B^2
    nlinarith only [ha, hb, hl, hc, pow_nonneg hN.le 3]
  have hcoef : 19*P/20 ≤ P - 2*N/5 := by
    nlinarith only [hPlo, mul_nonneg hN.le (sub_nonneg.mpr hN100)]
  have hcross : (2*N/5) * (2*P^2+T) < P*T := by
    have hl := mul_le_mul hcoef hT (by positivity : 0 ≤ 6*N^3/25)
      (show 0 ≤ P - 2*N/5 from (by positivity : 0 ≤ 19*P/20).trans hcoef)
    have hu := mul_le_mul_of_nonneg_left hPup (by positivity : 0 ≤ 4*N/5*P)
    nlinarith only [hl, hu, mul_pos hP (pow_pos hN 3)]
  let R := zagrebRadius (hubGraph q a b)
  have hRay : 2*P+2*T/P ≤ R * (2+T/P^2) := hubTest_rayleigh q a b
  have hscaled : 2*P^3+2*T*P ≤ R * (2*P^2+T) := by
    have hh := mul_le_mul_of_nonneg_right hRay (sq_nonneg P)
    convert hh using 1 <;> field_simp [ne_of_gt hP]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*P^2+T by
    have hT0 : 0 ≤ T := (by positivity : 0 ≤ 6*N^3/25).trans hT
    positivity)
  change (P + 2*N/5) * (2*P^2+T) < R * (2*P^2+T)
  nlinarith only [hscaled, hcross]

theorem balancedHubGraph_rayleigh_lower {n q : ℕ} (hq : 3 ≤ q)
    (hn : 10^14 * (q+1)^2 ≤ n) :
    (((n+q)^2/4 : ℕ) : ℝ) + 2*(n : ℝ)/5 < zagrebRadius (balancedHubGraph n q) := by
  apply balancedHubGraph_rayleigh_lower_of_mul_le hq
  have h : 100 * (q+2) ≤ 10^14 * (q+1)^2 := by
    nlinarith only [hq, Nat.zero_le (q^2)]
  exact h.trans hn

end BalancedRayleigh

section CompetitorLocalization

open Matrix Finset
open scoped ENNReal

variable {V : Type*} [Fintype V]

/-- The degree excess normalized by the total excess `T`. -/
private noncomputable def degreeExcessMass (G : SimpleGraph V) (T : ℝ) (i : V) : ℝ :=
  (degree G i - 1) / T

/-- The part of the Zagreb matrix left after subtracting the rescaled
degree-excess matrix. -/
private noncomputable def degreeExcessResidual (G : SimpleGraph V) (T : ℝ) : Matrix V V ℝ :=
  zagreb G - T^2 • weightedAdj G (degreeExcessMass G T)

private theorem degreeExcessResidual_apply (G : SimpleGraph V) {T : ℝ} (hT : T ≠ 0)
    (i j : V) :
    letI := Classical.decRel G.Adj
    degreeExcessResidual G T i j = if G.Adj i j then degree G i + degree G j - 1 else 0 := by
  classical
  by_cases h : G.Adj i j
  · simp [degreeExcessResidual, zagreb, weightedAdj, degreeExcessMass, h]
    field_simp [hT]
    ring
  · simp [degreeExcessResidual, zagreb, weightedAdj, h]

private theorem sum_degree (G : SimpleGraph V) :
    ∑ i, degree G i = 2 * (letI := Classical.decRel G.Adj; (G.edgeFinset.card : ℝ)) := by
  classical
  unfold degree
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The squared Frobenius norm of the degree-excess residual is at most
`16 n³` when there are at most `2 n` edges. -/
private theorem degreeExcessResidual_frobenius_sq_le (G : SimpleGraph V) {T : ℝ} (hT : T ≠ 0)
    (hm : letI := Classical.decRel G.Adj; G.edgeFinset.card ≤ 2 * Fintype.card V) :
    ∑ i, ∑ j, (degreeExcessResidual G T i j)^2 ≤ 16 * (Fintype.card V : ℝ)^3 := by
  classical
  let N : ℝ := Fintype.card V
  have hdeg (i : V) : degree G i ≤ N := by
    dsimp [degree, N]
    exact_mod_cast (G.degree_lt_card_verts i).le
  have hdeg0 (i : V) : 0 ≤ degree G i := by unfold degree; positivity
  have hrow (i : V) : ∑ j, (degreeExcessResidual G T i j)^2 ≤ (2*N)^2 * degree G i := by
    have hf : (Finset.univ.filter (G.Adj i)) = G.neighborFinset i := by
      ext j
      simp
    calc
      _ ≤ ∑ j, if G.Adj i j then (2*N)^2 else 0 := by
        apply Finset.sum_le_sum
        intro j _
        rw [degreeExcessResidual_apply G hT]
        by_cases h : G.Adj i j
        · simp only [ite_eq_left h]
          have hi : 1 ≤ degree G i := by
            unfold degree
            exact_mod_cast (G.degree_pos_iff_exists_adj i).mpr ⟨j, h⟩
          exact pow_le_pow_left₀ (by linarith only [hi, hdeg0 j])
            (by linarith only [hdeg i, hdeg j]) 2
        · simp [h]
      _ = (2*N)^2 * degree G i := by
        rw [← Finset.sum_filter, hf]
        simp [Finset.sum_const, nsmul_eq_mul, degree, mul_comm]
  calc
    _ ≤ ∑ i, (2*N)^2 * degree G i := Finset.sum_le_sum (fun i _ => hrow i)
    _ = (2*N)^2 * (2 * (G.edgeFinset.card : ℝ)) := by rw [← Finset.mul_sum, sum_degree]
    _ ≤ (2*N)^2 * (2 * (2*N)) := by
      have hm' : (G.edgeFinset.card : ℝ) ≤ 2 * N := by
        dsimp [N]
        exact_mod_cast hm
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm' (by norm_num)) (sq_nonneg _)
    _ = 16 * N^3 := by ring

/-- Squared Cauchy–Schwarz controls the residual quadratic form for every
test vector, with its squared norm retained as a factor. -/
private theorem degreeExcessResidual_quadratic_sq_le (G : SimpleGraph V) {T : ℝ} (hT : T ≠ 0)
    (hm : letI := Classical.decRel G.Adj; G.edgeFinset.card ≤ 2 * Fintype.card V)
    (z : V → ℝ) :
    (z ⬝ᵥ (degreeExcessResidual G T *ᵥ z))^2 ≤
      (16 * (Fintype.card V : ℝ)^3) * (z ⬝ᵥ z)^2 := by
  classical
  let E := degreeExcessResidual G T
  have hform : z ⬝ᵥ (E *ᵥ z) = ∑ p : V × V, E p.1 p.2 * (z p.1 * z p.2) := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have hz : (∑ p : V × V, (z p.1 * z p.2)^2) = (z ⬝ᵥ z)^2 := by
    rw [Fintype.sum_prod_type, pow_two (z ⬝ᵥ z)]
    simp only [mul_pow, dotProduct]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, pow_two]
  rw [hform]
  calc
    _ ≤ (∑ p : V × V, (E p.1 p.2)^2) * ∑ p : V × V, (z p.1 * z p.2)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : V × V => E p.1 p.2)
        (fun p => z p.1 * z p.2)
    _ ≤ (16 * (Fintype.card V : ℝ)^3) * (z ⬝ᵥ z)^2 := by
      rw [hz, Fintype.sum_prod_type]
      exact mul_le_mul_of_nonneg_right (degreeExcessResidual_frobenius_sq_le G hT hm)
        (sq_nonneg _)

/-- At the orders used for localization, the absolute residual quadratic
form is at most `n²/10⁶` times the squared norm of the test vector. -/
private theorem abs_degreeExcessResidual_quadratic_le (G : SimpleGraph V) {T : ℝ} (hT : T ≠ 0)
    (hm : letI := Classical.decRel G.Adj; G.edgeFinset.card ≤ 2 * Fintype.card V)
    (hn : 16 * 10^12 ≤ Fintype.card V) (z : V → ℝ) :
    |z ⬝ᵥ (degreeExcessResidual G T *ᵥ z)| ≤
      ((Fintype.card V : ℝ)^2/10^6) * (z ⬝ᵥ z) := by
  let N : ℝ := Fintype.card V
  have hN : 0 ≤ N := by positivity
  have hn' : 16 * 10^12 ≤ N := by
    dsimp [N]
    exact_mod_cast hn
  have hfactor : 16*N^3 ≤ (N^2/10^6)^2 := by
    nlinarith only [mul_nonneg (pow_nonneg hN 3) (sub_nonneg.mpr hn')]
  have hnorm : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
  change |z ⬝ᵥ (degreeExcessResidual G T *ᵥ z)| ≤ (N^2/10^6) * (z ⬝ᵥ z)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow]
  exact (degreeExcessResidual_quadratic_sq_le G hT hm z).trans
    (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _))

private theorem quarter_order_sq_le_balanced_product {n q : ℕ} (hq : 3 ≤ q) :
    (n : ℝ)^2/4 ≤ (((n+q)^2/4 : ℕ) : ℝ) := by
  have hdiv : (n+q)^2 ≤ 4 * ((n+q)^2/4) + 3 := by omega
  have hdiv' : ((n : ℝ)+(q : ℝ))^2 ≤ 4 * (((n+q)^2/4 : ℕ) : ℝ) + 3 := by
    exact_mod_cast hdiv
  have hq' : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith only [hdiv', hq', sq_nonneg ((q : ℝ)-3),
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg q)]

private theorem degreeExcessMass_total (G : SimpleGraph V) {T : ℝ}
    (hT : T ≠ 0)
    (hs : ∑ i, degree G i = T + (Fintype.card V : ℝ)) :
    ∑ i, degreeExcessMass G T i = 1 := by
  rw [show (∑ i, degreeExcessMass G T i) = (∑ i, (degree G i - 1)) / T by
    simp only [degreeExcessMass, Finset.sum_div]]
  simp [Finset.sum_sub_distrib, hs, hT]

private theorem degree_bounds_of_mass {G : SimpleGraph V} {T N : ℝ} {i : V}
    (hN : 1000 ≤ N) (hTlo : N ≤ T) (hThi : T ≤ (1 + 1/10^6)*N)
    (hi : (degreeExcessMass G T i - 1/2)^2 < (1/200)^2) :
    49*N/100 ≤ degree G i ∧ degree G i ≤ 51*N/100 := by
  have hT : 0 < T := by linarith only [hN, hTlo]
  have habs : |degreeExcessMass G T i - 1/2| < 1/200 := by
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
    rwa [sq_abs]
  have ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hmasslo : 99/200 < degreeExcessMass G T i := by linarith only [hlo]
  have hmasshi : degreeExcessMass G T i < 101/200 := by linarith only [hhi]
  unfold degreeExcessMass at hmasslo hmasshi
  have hdlo := (lt_div_iff₀ hT).mp hmasslo
  have hdhi := (div_lt_iff₀ hT).mp hmasshi
  constructor <;> linarith only [hN, hTlo, hThi, hdlo, hdhi]

/-- Any connected competitor at least as good as the balanced graph has
adjacent vertices whose degrees both lie in the indicated interval. -/
theorem exists_adj_degree_bounds_of_balanced_radius_le {n q : ℕ}
    (hq : 3 ≤ q) (hn : 10^14 * (q+1)^2 ≤ n)
    (G : SimpleGraph (Fin n)) (hc : G.Connected) (he : graphExcess G = (q : ℤ))
    (hcompare : zagrebRadius (balancedHubGraph n q) ≤ zagrebRadius G) :
    ∃ u v, G.Adj u v ∧
      (49*(n : ℝ)/100 ≤ degree G u ∧ degree G u ≤ 51*(n : ℝ)/100) ∧
      (49*(n : ℝ)/100 ≤ degree G v ∧ degree G v ≤ 51*(n : ℝ)/100) := by
  classical
  let N : ℝ := n
  let Q : ℝ := q
  let T : ℝ := N + 2*Q - 2
  have hqR : 3 ≤ Q := by
    dsimp [Q]
    exact_mod_cast hq
  have hnR : 10^14 * (Q+1)^2 ≤ N := by
    dsimp [Q, N]
    exact_mod_cast hn
  have hNbig : (16*10^12 : ℝ) ≤ N := by nlinarith only [hnR, hqR, sq_nonneg Q]
  have hN1000 : 1000 ≤ N := by linarith only [hNbig]
  have hN : 0 < N := by linarith only [hN1000]
  have hQN : 2*Q ≤ N/10^6 := by nlinarith only [hnR, hqR, sq_nonneg Q]
  have hTlo : N ≤ T := by dsimp [T]; linarith only [hqR]
  have hThi : T ≤ (1 + 1/10^6)*N := by dsimp [T]; linarith only [hQN]
  have hT : 0 < T := hN.trans_le hTlo
  have hsize : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by change (2 : ℝ) ≤ N; linarith only [hN1000]
    exact_mod_cast this
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hsize
  have hcount : (G.edgeFinset.card : ℝ) + 1 = N + Q := by
    unfold graphExcess at he
    have hcountInt : (G.edgeFinset.card : ℤ) + 1 = (n : ℤ) + (q : ℤ) := by
      simp only [Fintype.card_fin] at he
      omega
    dsimp [N, Q]
    exact_mod_cast hcountInt
  have hm : G.edgeFinset.card ≤ 2 * Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]
    have : (G.edgeFinset.card : ℝ) ≤ 2 * (n : ℝ) := by
      change (G.edgeFinset.card : ℝ) ≤ 2*N
      linarith only [hcount, hQN, hN]
    exact_mod_cast this
  have hdeg (i : Fin n) : 1 ≤ degree G i := by
    unfold degree
    exact_mod_cast hc.preconnected.degree_pos_of_nontrivial i
  have hmass (i : Fin n) : 0 ≤ degreeExcessMass G T i :=
    div_nonneg (sub_nonneg.mpr (hdeg i)) hT.le
  have hsum : ∑ i, degreeExcessMass G T i = 1 := by
    apply degreeExcessMass_total G hT.ne'
    rw [sum_degree, Fintype.card_fin]
    change 2 * (G.edgeFinset.card : ℝ) = T + N
    dsimp [T]
    linarith only [hcount]
  obtain ⟨L, z, hL, hz, hZ, hrad, _⟩ := spectralRadius_exists_rayleigh
    (weightedAdj_hermitian G (degree G))
    (weightedAdj_nonneg G (fun i => (by norm_num : (0 : ℝ) ≤ 1).trans (hdeg i)))
  have hLeq : zagrebRadius G = L := by
    unfold zagrebRadius zagreb
    rw [hrad, ENNReal.toReal_ofReal hL]
  have hLlo : N^2/4 < L := by
    have h := (balancedHubGraph_rayleigh_lower hq hn).trans_le hcompare
    rw [hLeq] at h
    exact (quarter_order_sq_le_balanced_product hq).trans_lt
      ((lt_add_of_pos_right _ (by positivity : 0 < 2*N/5)).trans h)
  let M := weightedAdj G (degreeExcessMass G T)
  obtain ⟨r, w, _, hw, hM, _, hRayleigh⟩ :=
    spectralRadius_exists_rayleigh (weightedAdj_hermitian G (degreeExcessMass G T))
      (weightedAdj_nonneg G hmass)
  have hnorm := dotProduct_self_pos hz
  have hNbig_nat : 16 * 10^12 ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    dsimp [N] at hNbig
    exact_mod_cast hNbig
  have herror : z ⬝ᵥ (degreeExcessResidual G T *ᵥ z) ≤ (N^2/10^6) * (z ⬝ᵥ z) := by
    exact (le_abs_self _).trans (by simpa only [Fintype.card_fin] using
      abs_degreeExcessResidual_quadratic_le G hT.ne' hm hNbig_nat z)
  have hZ' : zagreb G *ᵥ z = L • z := hZ
  rw [degreeExcessResidual, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, hZ', dotProduct_smul, smul_eq_mul] at herror
  change L * (z ⬝ᵥ z) - T^2 * (z ⬝ᵥ (M *ᵥ z)) ≤ (N^2/10^6) * (z ⬝ᵥ z) at herror
  have hRay : z ⬝ᵥ (M *ᵥ z) ≤ r * (z ⬝ᵥ z) := hRayleigh z
  have hLup : L ≤ T^2*r + N^2/10^6 := by
    apply le_of_mul_le_mul_right _ hnorm
    nlinarith only [herror, mul_le_mul_of_nonneg_left hRay (sq_nonneg T)]
  have hrlo : (24999/100000 : ℝ) < r := by
    by_contra! h
    have hTup := pow_le_pow_left₀ hT.le hThi 2
    have hbound := mul_le_mul h hTup (sq_nonneg T) (by norm_num : (0 : ℝ) ≤ 24999/100000)
    nlinarith only [hLlo, hLup, hbound, sq_pos_of_pos hN]
  have hrloc : 1/4 - 4*r^2 < (1/200 : ℝ)^2 := by
    have hrsq := pow_lt_pow_left₀ hrlo (by norm_num : (0 : ℝ) ≤ 24999/100000) (by decide : 2 ≠ 0)
    nlinarith only [hrsq]
  obtain ⟨u, v, huv, hu, hv⟩ := exists_adj_sq_sub_half_le G hmass hsum hw
    (by linarith only [hrlo] : r ≠ 0) hM
  exact ⟨u, v, huv, degree_bounds_of_mass hN1000 hTlo hThi (hu.trans_lt hrloc),
    degree_bounds_of_mass hN1000 hTlo hThi (hv.trans_lt hrloc)⟩

end CompetitorLocalization

end WangNewtonWang
