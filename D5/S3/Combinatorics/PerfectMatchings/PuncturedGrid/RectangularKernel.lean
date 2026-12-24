/- GID: D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/PuncturedGrid/RectangularKernel
   mirror-E: none(waiver:no-numeric-experiment-declared)
   anchors: []
   utility: none
   digest: Path recurrences determine the binary adjacency kernel of a rectangle when the side gcd is two. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.Commute.Hom
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Nat.Init
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

section ChebyshevEvaluation

/-!
# Chebyshev evaluation kernels

The rescaled Chebyshev recurrence and Cassini identity give a Euclidean algorithm
for simultaneous vanishing on a vector. This is the algebraic step for the
path-operator argument in Byun–Goddard #41617.
-/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The path recurrence evaluated at an endomorphism, with indices starting at zero. -/
private noncomputable def pathEval (T : Module.End R M) (n : ℕ) : Module.End R M :=
  Polynomial.aeval T (Polynomial.Chebyshev.S R ((n : ℤ) - 1))

@[simp] private theorem pathEval_zero (T : Module.End R M) : pathEval T 0 = 0 := by
  change Polynomial.aeval T (Polynomial.Chebyshev.S R (-1)) = 0
  rw [Polynomial.Chebyshev.S_neg_one, map_zero]

@[simp] private theorem pathEval_one (T : Module.End R M) : pathEval T 1 = 1 := by
  change Polynomial.aeval T (Polynomial.Chebyshev.S R 0) = 1
  rw [Polynomial.Chebyshev.S_zero, map_one]

@[simp] private theorem pathEval_two (T : Module.End R M) : pathEval T 2 = T := by
  change Polynomial.aeval T (Polynomial.Chebyshev.S R 1) = T
  rw [Polynomial.Chebyshev.S_one, Polynomial.aeval_X]

private theorem pathEval_add_two (T : Module.End R M) (n : ℕ) :
    pathEval T (n + 2) = T * pathEval T (n + 1) - pathEval T n := by
  have h₁ : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  have h₂ : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by omega
  unfold pathEval
  rw [h₂, h₁, Polynomial.Chebyshev.S_add_one R (n : ℤ), map_sub, map_mul,
    Polynomial.aeval_X]

private theorem pathEval_commute (T : Module.End R M) (m n : ℕ) :
    Commute (pathEval T m) (pathEval T n) :=
  (Commute.all (Polynomial.Chebyshev.S R ((m : ℤ) - 1))
    (Polynomial.Chebyshev.S R ((n : ℤ) - 1))).map (Polynomial.aeval (R := R) T)

private theorem pathEval_add_apply_of_eq_zero (T : Module.End R M) (v : M)
    (m : ℕ) (hm : pathEval T m v = 0) (k : ℕ) :
    pathEval T (m + k) v = pathEval T k (pathEval T (m + 1) v) := by
  induction k using Nat.twoStepInduction with
  | zero => simpa only [Nat.add_zero, pathEval_zero, LinearMap.zero_apply] using hm
  | one => simp only [pathEval_one, Module.End.one_apply]
  | more k ih₀ ih₁ =>
      rw [← Nat.add_assoc m k 2, pathEval_add_two T (m + k), pathEval_add_two T k]
      simp only [LinearMap.sub_apply, Module.End.mul_apply, Nat.add_assoc, ih₀, ih₁]

/-- Cassini makes the next evaluation an involution on vectors killed by the current one. -/
private theorem pathEval_succ_apply_twice_of_eq_zero (T : Module.End R M) (v : M)
    (m : ℕ) (hm : pathEval T m v = 0) :
    pathEval T (m + 1) (pathEval T (m + 1) v) = v := by
  have h := congrArg (Polynomial.aeval (R := R) T)
    (Polynomial.Chebyshev.S_sq_add_S_sq R ((m : ℤ) - 1))
  simp only [map_sub, map_add, map_pow, map_mul, map_one, Polynomial.aeval_X] at h
  have hindex : (m : ℤ) - 1 + 1 = ((m + 1 : ℕ) : ℤ) - 1 := by omega
  rw [hindex] at h
  change pathEval T m ^ 2 + pathEval T (m + 1) ^ 2 -
    T * pathEval T m * pathEval T (m + 1) = 1 at h
  -- Put the factor that kills v on the right of the mixed term.
  rw [mul_assoc T, (pathEval_commute T m (m + 1)).eq, ← mul_assoc T] at h
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, pow_two, Module.End.mul_apply,
    Module.End.one_apply, hm, map_zero, zero_add, sub_zero] using LinearMap.congr_fun h v

private theorem pathEval_add_apply_eq_zero_iff (T : Module.End R M) (v : M)
    (m : ℕ) (hm : pathEval T m v = 0) (k : ℕ) :
    pathEval T (m + k) v = 0 ↔ pathEval T k v = 0 := by
  have hcomm (w : M) :
      pathEval T k (pathEval T (m + 1) w) = pathEval T (m + 1) (pathEval T k w) :=
    LinearMap.congr_fun (pathEval_commute T k (m + 1)).eq w
  rw [pathEval_add_apply_of_eq_zero T v m hm k]
  constructor
  · intro hz
    rw [← pathEval_succ_apply_twice_of_eq_zero T v m hm, hcomm, hz, map_zero]
  · intro hz
    rw [hcomm, hz, map_zero]

private theorem pathEval_mod_apply_eq_zero_iff (T : Module.End R M) (v : M)
    (m : ℕ) (hm : pathEval T m v = 0) (n : ℕ) :
    pathEval T (n % m) v = 0 ↔ pathEval T n v = 0 := by
  have hrepeat (k : ℕ) :
      pathEval T (n % m + k * m) v = 0 ↔ pathEval T (n % m) v = 0 := by
    induction k with
    | zero => simp only [Nat.zero_mul, Nat.add_zero]
    | succ k ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc (n % m) (k * m) m,
          Nat.add_comm (n % m + k * m) m,
          pathEval_add_apply_eq_zero_iff T v m hm, ih]
  simpa only [Nat.mod_add_div'] using (hrepeat (n / m)).symm

/-- The evaluation at the gcd kills a vector exactly when both evaluations kill it. -/
private theorem pathEval_gcd_apply_eq_zero_iff (T : Module.End R M) (v : M) (m n : ℕ) :
    pathEval T (Nat.gcd m n) v = 0 ↔
      pathEval T m v = 0 ∧ pathEval T n v = 0 := by
  induction m, n using Nat.gcd.induction with
  | H0 => simp
  | H1 m n _ ih =>
      rw [Nat.gcd_rec m n, ih]
      constructor
      · intro h
        exact ⟨h.2, (pathEval_mod_apply_eq_zero_iff T v m h.2 n).mp h.1⟩
      · intro h
        exact ⟨(pathEval_mod_apply_eq_zero_iff T v m h.1 n).mpr h.2, h.1⟩

end ChebyshevEvaluation

section PathBoundary

open scoped BigOperators

/-- Adjacency of the path on `q` vertices, acting on column vectors. -/
noncomputable def pathEnd (q : ℕ) : Module.End (ZMod 2) (Fin q → ZMod 2) :=
  ((SimpleGraph.pathGraph q).adjMatrix (ZMod 2)).mulVecLin

/-- Read a one-based slot of a path vector, with zero outside the path. -/
def pathPad {q : ℕ} (v : Fin q → ZMod 2) (b : ℕ) : ZMod 2 :=
  if h : 0 < b ∧ b ≤ q then v ⟨b - 1, by omega⟩ else 0

@[simp] theorem pathPad_zero {q : ℕ} (v : Fin q → ZMod 2) : pathPad v 0 = 0 := by
  simp [pathPad]

@[simp] theorem pathPad_succ {q : ℕ} (v : Fin q → ZMod 2) (i : Fin q) :
    pathPad v (i.val + 1) = v i := by
  have hi : 0 < i.val + 1 ∧ i.val + 1 ≤ q := ⟨by omega, i.isLt⟩
  simp only [pathPad, dite_eq_left hi, Nat.add_sub_cancel]

@[simp] theorem pathPad_boundary {q : ℕ} (v : Fin q → ZMod 2) : pathPad v (q + 1) = 0 := by
  have h : ¬ (0 < q + 1 ∧ q + 1 ≤ q) := by omega
  simp only [pathPad, dite_eq_right h]

private theorem sum_pathSlot {q : ℕ} (v : Fin q → ZMod 2) (b : ℕ) :
    (∑ j : Fin q, if j.val + 1 = b then v j else 0) = pathPad v b := by
  by_cases hb : 0 < b ∧ b ≤ q
  · let j₀ : Fin q := ⟨b - 1, by omega⟩
    have hj₀ : j₀.val + 1 = b := by
      change b - 1 + 1 = b
      omega
    have hindex (j : Fin q) : j.val + 1 = b ↔ j = j₀ := by
      constructor
      · intro hj
        apply Fin.ext
        omega
      · rintro rfl
        exact hj₀
    rw [pathPad, dite_eq_left hb]
    change _ = v j₀
    simp only [hindex, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · have hindex (j : Fin q) : ¬ j.val + 1 = b := by
      have := j.isLt
      omega
    simp only [hindex, ite_false, Finset.sum_const_zero, pathPad, dite_eq_right hb]

/-- The neighbors of the one-based slot `i.val + 1` are read with zero padding. -/
theorem pathEnd_apply {q : ℕ} (v : Fin q → ZMod 2) (i : Fin q) :
    pathEnd q v i = pathPad v i.val + pathPad v (i.val + 2) := by
  rw [pathEnd, Matrix.mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply,
    SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [← sum_pathSlot v i.val, ← sum_pathSlot v (i.val + 2), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hleft : j.val + 1 = i.val
  · have hadj : (SimpleGraph.pathGraph q).Adj i j :=
      SimpleGraph.pathGraph_adj.mpr (Or.inr hleft)
    have hnext : ¬ j.val + 1 = i.val + 2 := by omega
    simp only [ite_eq_left hadj, ite_eq_left hleft, ite_eq_right hnext, add_zero]
  · have hadj : (SimpleGraph.pathGraph q).Adj i j ↔ j.val + 1 = i.val + 2 := by
      rw [SimpleGraph.pathGraph_adj]
      omega
    simp only [hadj, ite_eq_right hleft, zero_add]

private def pathBasis (q b : ℕ) : Fin q → ZMod 2 :=
  fun i => if i.val + 1 = b then 1 else 0

private theorem pathBasis_at {q : ℕ} (i : Fin q) :
    pathBasis q (i.val + 1) = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [pathBasis]
  · have hval : ¬ j.val + 1 = i.val + 1 := by
      intro hj
      apply h
      apply Fin.ext
      omega
    simp only [pathBasis, hval, ite_false, Pi.single_eq_of_ne h]

private theorem pathBasis_of_outside {q b : ℕ} (hb : ¬ (0 < b ∧ b ≤ q)) :
    pathBasis q b = 0 := by
  funext i
  have hi : i.val + 1 ≠ b := by
    have := i.isLt
    omega
  simp [pathBasis, hi]

private theorem pathPad_basis {q b : ℕ} (hb : 0 < b ∧ b ≤ q) (a : ℕ) :
    pathPad (pathBasis q b) a = if a = b then 1 else 0 := by
  by_cases ha : 0 < a ∧ a ≤ q
  · have hindex : a - 1 + 1 = a := by omega
    simp only [pathPad, dite_eq_left ha, pathBasis, hindex]
  · have hab : a ≠ b := by
      intro h
      exact ha (h.symm ▸ hb)
    simp only [pathPad, dite_eq_right ha, hab, ite_false]

private theorem pathEnd_basis_step {q : ℕ} (b : ℕ) (hb : b < q) :
    pathEnd q (pathBasis q (b + 1)) = pathBasis q b + pathBasis q (b + 2) := by
  have h : 0 < b + 1 ∧ b + 1 ≤ q := ⟨by omega, hb⟩
  funext i
  rw [pathEnd_apply, pathPad_basis h i.val, pathPad_basis h (i.val + 2)]
  have hleft : i.val + 2 = b + 1 ↔ i.val + 1 = b := by omega
  have hright : i.val = b + 1 ↔ i.val + 1 = b + 2 := by omega
  simp only [Pi.add_apply, pathBasis, hleft, hright, add_comm]

private theorem pathEval_first_basis (q b : ℕ) :
    b ≤ q + 1 → pathEval (pathEnd q) b (pathBasis q 1) = pathBasis q b := by
  induction b using Nat.twoStepInduction with
  | zero =>
      intro _
      simp only [pathEval_zero, LinearMap.zero_apply,
        pathBasis_of_outside (q := q) (b := 0) (by omega)]
  | one =>
      intro _
      rw [pathEval_one, Module.End.one_apply]
  | more b ih₀ ih₁ =>
      intro hb
      rw [pathEval_add_two, LinearMap.sub_apply, Module.End.mul_apply,
        ih₀ (by omega), ih₁ (by omega), pathEnd_basis_step b (by omega),
        add_sub_cancel_left]

/-- The Chebyshev recurrence vanishes at the first slot beyond the path. -/
private theorem pathEval_pathEnd_boundary (q : ℕ) : pathEval (pathEnd q) (q + 1) = 0 := by
  have hboundary : pathEval (pathEnd q) (q + 1) (pathBasis q 1) = 0 :=
    (pathEval_first_basis q (q + 1) le_rfl).trans
      (pathBasis_of_outside (q := q) (b := q + 1) (by omega))
  -- On the empty path there are no basis vectors to test.
  apply LinearMap.pi_ext
  intro i c
  have hi : i.val + 1 ≤ q + 1 := by
    have := i.isLt
    omega
  have hbasis : pathEval (pathEnd q) (q + 1) (pathBasis q (i.val + 1)) = 0 := by
    rw [← pathEval_first_basis q (i.val + 1) hi]
    have hcomm := LinearMap.congr_fun (pathEval_commute (pathEnd q) (q + 1) (i.val + 1)).eq
      (pathBasis q 1)
    simpa only [Module.End.mul_apply, hboundary, map_zero] using hcomm
  have hsingle : Pi.single i c = c • (Pi.single i 1 : Fin q → ZMod 2) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [hsingle, ← pathBasis_at i, map_smul, hbasis, smul_zero, LinearMap.zero_apply]

/-- The indicator of odd one-based slots, represented by the cast to `ZMod 2`. -/
private def pathOdd {q : ℕ} (i : Fin q) : ZMod 2 :=
  ((i.val + 1 : ℕ) : ZMod 2)

private theorem pathCast_add_two (b : ℕ) :
    ((b + 2 : ℕ) : ZMod 2) = (b : ZMod 2) := by
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- On an odd path the kernel is generated by the one-based odd-slot indicator. -/
private theorem pathEnd_apply_eq_zero_iff {q : ℕ} (hq : Odd q) (v : Fin q → ZMod 2) :
    pathEnd q v = 0 ↔ ∃ c : ZMod 2, v = c • pathOdd := by
  constructor
  · intro hv
    let c := pathPad v 1
    have hrec (b : ℕ) (hb : b < q) : pathPad v (b + 2) = pathPad v b := by
      have h := congrFun hv (⟨b, hb⟩ : Fin q)
      change pathEnd q v ⟨b, hb⟩ = 0 at h
      rw [pathEnd_apply] at h
      exact (CharTwo.add_eq_zero.mp h).symm
    have hpad (b : ℕ) : b ≤ q + 1 → pathPad v b = c * (b : ZMod 2) := by
      induction b using Nat.twoStepInduction with
      | zero =>
          intro _
          simp
      | one =>
          intro _
          simp [c]
      | more b ih₀ _ =>
          intro hb
          rw [hrec b (by omega), pathCast_add_two, ih₀ (by omega)]
    refine ⟨c, ?_⟩
    funext i
    have hi : i.val + 1 ≤ q + 1 := by
      have := i.isLt
      omega
    simpa only [pathPad_succ, Pi.smul_apply, smul_eq_mul, pathOdd] using hpad (i.val + 1) hi
  · rintro ⟨c, rfl⟩
    have hpad (b : ℕ) (hb : b ≤ q + 1) :
        pathPad (c • (pathOdd : Fin q → ZMod 2)) b = c * (b : ZMod 2) := by
      by_cases hb₀ : b = 0
      · subst b
        simp
      by_cases hq₁ : b = q + 1
      · subst b
        rw [pathPad_boundary, ZMod.natCast_eq_zero_iff_even.mpr hq.add_one, mul_zero]
      have h : 0 < b ∧ b ≤ q := by omega
      have hindex : b - 1 + 1 = b := by omega
      simp only [pathPad, dite_eq_left h, Pi.smul_apply, smul_eq_mul, pathOdd, hindex]
    funext i
    have hi := i.isLt
    rw [pathEnd_apply, hpad i.val (by omega), hpad (i.val + 2) (by omega),
      pathCast_add_two]
    exact CharTwo.add_eq_zero.mpr rfl

end PathBoundary

/-!
# The full rectangular grid kernel

The two zero boundary rows turn the grid kernel equation into a Chebyshev
recurrence. When `gcd (p + 1) (q + 1) = 2`, the first row belongs to the
kernel of the column path adjacency and determines the whole grid vector.
-/

namespace ByunRectangularKernel

local instance boxPathDecidable (p q : ℕ) :
    DecidableRel ((SimpleGraph.pathGraph p).boxProd (SimpleGraph.pathGraph q)).Adj :=
  fun x y => inferInstanceAs (Decidable
    (((SimpleGraph.pathGraph p).Adj x.1 y.1 ∧ x.2 = y.2) ∨
      ((SimpleGraph.pathGraph q).Adj x.2 y.2 ∧ x.1 = y.1)))

/-- The adjacency operator of the full box product of the two paths. -/
noncomputable def gridEnd (p q : ℕ) :
    Module.End (ZMod 2) (Fin p × Fin q → ZMod 2) :=
  (((SimpleGraph.pathGraph p).boxProd (SimpleGraph.pathGraph q)).adjMatrix (ZMod 2)).mulVecLin

/-- Read row `b` in one-based coordinates, with zero rows outside the grid. -/
private def gridRowPad {p q : ℕ} (v : Fin p × Fin q → ZMod 2) (b : ℕ) : Fin q → ZMod 2 :=
  fun j => pathPad (fun i => v (i, j)) b

@[simp] private theorem gridRowPad_zero {p q : ℕ} (v : Fin p × Fin q → ZMod 2) :
    gridRowPad v 0 = 0 := by
  funext j
  exact pathPad_zero (fun i => v (i, j))

@[simp] private theorem gridRowPad_succ {p q : ℕ} (v : Fin p × Fin q → ZMod 2) (i : Fin p) :
    gridRowPad v (i.val + 1) = fun j => v (i, j) := by
  funext j
  exact pathPad_succ (fun k => v (k, j)) i

@[simp] private theorem gridRowPad_boundary {p q : ℕ} (v : Fin p × Fin q → ZMod 2) :
    gridRowPad v (p + 1) = 0 := by
  funext j
  exact pathPad_boundary (fun i => v (i, j))

/-- Each cell receives one path adjacency contribution in each coordinate. -/
theorem gridEnd_apply {p q : ℕ} (v : Fin p × Fin q → ZMod 2) (i : Fin p) (j : Fin q) :
    gridEnd p q v (i, j) =
      pathEnd p (fun k => v (k, j)) i + pathEnd q (fun l => v (i, l)) j := by
  rw [gridEnd, Matrix.mulVecLin_apply, SimpleGraph.adjMatrix_mulVec_apply,
    SimpleGraph.neighborFinset_boxProd, Finset.sum_disjUnion]
  simp only [Finset.sum_product, Finset.sum_singleton, pathEnd, Matrix.mulVecLin_apply,
    SimpleGraph.adjMatrix_mulVec_apply]

/-- The output row is horizontal adjacency plus the two padded vertical neighbors. -/
private theorem gridEnd_row {p q : ℕ} (v : Fin p × Fin q → ZMod 2) (i : Fin p) :
    gridRowPad (gridEnd p q v) (i.val + 1) =
      pathEnd q (gridRowPad v (i.val + 1)) + (gridRowPad v i.val + gridRowPad v (i.val + 2)) := by
  funext j
  simp only [gridRowPad_succ, Pi.add_apply]
  rw [gridEnd_apply, pathEnd_apply (fun k => v (k, j)) i]
  exact add_comm _ _

/-- A grid kernel vector obeys the second-order recurrence up to the last boundary row. -/
private theorem gridRowPad_recurrence {p q : ℕ} (v : Fin p × Fin q → ZMod 2)
    (hv : gridEnd p q v = 0) (b : ℕ) (hb : b < p) :
    gridRowPad v (b + 2) = pathEnd q (gridRowPad v (b + 1)) - gridRowPad v b := by
  have h := gridEnd_row v (⟨b, hb⟩ : Fin p)
  rw [hv, gridRowPad_succ (0 : Fin p × Fin q → ZMod 2) (⟨b, hb⟩ : Fin p)] at h
  funext j
  have hj := congrFun h j
  change 0 = pathEnd q (gridRowPad v (b + 1)) j +
    (gridRowPad v b j + gridRowPad v (b + 2) j) at hj
  rw [Pi.sub_apply, CharTwo.sub_eq_add]
  rw [add_comm (gridRowPad v b j) (gridRowPad v (b + 2) j)] at hj
  exact (CharTwo.eq_add_iff_add_eq.mp (CharTwo.add_eq_zero.mp hj.symm)).symm

/-- Every padded row through the far boundary is an evaluation on the first row. -/
private theorem gridRowPad_eq_pathEval_of_gridEnd_eq_zero {p q : ℕ} (v : Fin p × Fin q → ZMod 2)
    (hv : gridEnd p q v = 0) (b : ℕ) :
    b ≤ p + 1 → gridRowPad v b = pathEval (pathEnd q) b (gridRowPad v 1) := by
  induction b using Nat.twoStepInduction with
  | zero =>
      intro _
      simp only [gridRowPad_zero, pathEval_zero, LinearMap.zero_apply]
  | one =>
      intro _
      simp only [pathEval_one, Module.End.one_apply]
  | more b ih₀ ih₁ =>
      intro hb
      rw [gridRowPad_recurrence v hv b (by omega), pathEval_add_two, LinearMap.sub_apply,
        Module.End.mul_apply, ih₀ (by omega), ih₁ (by omega)]

/-- The indicator of cells with both one-based coordinates odd. -/
def gridOddOdd (p q : ℕ) : Fin p × Fin q → ZMod 2 :=
  fun u => pathOdd u.1 * pathOdd u.2

theorem gridOddOdd_apply {p q : ℕ} (i : Fin p) (j : Fin q) :
    gridOddOdd p q (i, j) =
      if Odd (i.val + 1) ∧ Odd (j.val + 1) then 1 else 0 := by
  simp only [gridOddOdd, pathOdd, CharTwo.natCast_eq_ite, ← Nat.not_even_iff_odd]
  by_cases hi : Even (i.val + 1) <;> by_cases hj : Even (j.val + 1) <;> simp [hi, hj]

private theorem pathOdd_first {n : ℕ} (hn : 0 < n) :
    pathOdd (⟨0, hn⟩ : Fin n) = 1 := by
  change ((1 : ℕ) : ZMod 2) = 1
  exact Nat.cast_one

theorem gridOddOdd_ne_zero {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : gridOddOdd p q ≠ 0 := by
  intro h
  have hcorner := congrFun h ((⟨0, hp⟩ : Fin p), (⟨0, hq⟩ : Fin q))
  change pathOdd (⟨0, hp⟩ : Fin p) * pathOdd (⟨0, hq⟩ : Fin q) = 0 at hcorner
  rw [pathOdd_first hp, pathOdd_first hq, one_mul] at hcorner
  exact one_ne_zero hcorner

theorem gridEnd_oddOdd {p q : ℕ} (hp : Odd p) (hq : Odd q) :
    gridEnd p q (gridOddOdd p q) = 0 := by
  have hp₀ : pathEnd p (pathOdd : Fin p → ZMod 2) = 0 :=
    (pathEnd_apply_eq_zero_iff hp _).mpr ⟨1, (one_smul _ _).symm⟩
  have hq₀ : pathEnd q (pathOdd : Fin q → ZMod 2) = 0 :=
    (pathEnd_apply_eq_zero_iff hq _).mpr ⟨1, (one_smul _ _).symm⟩
  funext u
  rcases u with ⟨i, j⟩
  have hvertical : (fun k : Fin p => gridOddOdd p q (k, j)) =
      pathOdd j • (pathOdd : Fin p → ZMod 2) := by
    funext k
    change pathOdd k * pathOdd j = pathOdd j * pathOdd k
    exact mul_comm _ _
  have hhorizontal : (fun l : Fin q => gridOddOdd p q (i, l)) =
      pathOdd i • (pathOdd : Fin q → ZMod 2) := by
    funext l
    simp only [gridOddOdd, Pi.smul_apply, smul_eq_mul]
  rw [gridEnd_apply, hvertical, hhorizontal]
  simp only [map_smul, hp₀, hq₀, smul_zero, Pi.zero_apply, zero_add]

private theorem gridRowPad_smul_oddOdd_first {p q : ℕ} (hp : 0 < p) (c : ZMod 2) :
    gridRowPad (c • gridOddOdd p q) 1 = c • pathOdd := by
  calc
    gridRowPad (c • gridOddOdd p q) 1 =
        (fun j => (c • gridOddOdd p q) ((⟨0, hp⟩ : Fin p), j)) :=
      gridRowPad_succ _ ⟨0, hp⟩
    _ = c • pathOdd := by
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, gridOddOdd, pathOdd_first hp, one_mul]

private theorem odd_of_two_dvd_succ {n : ℕ} (h : 2 ∣ n + 1) : Odd n := by
  rw [Nat.odd_iff]
  obtain ⟨k, hk⟩ := h
  omega

private theorem gridDimensions_odd {p q : ℕ} (hgcd : Nat.gcd (p + 1) (q + 1) = 2) :
    Odd p ∧ Odd q := by
  have hp := Nat.gcd_dvd_left (p + 1) (q + 1)
  have hq := Nat.gcd_dvd_right (p + 1) (q + 1)
  rw [hgcd] at hp hq
  exact ⟨odd_of_two_dvd_succ hp, odd_of_two_dvd_succ hq⟩

/-- Every vector in the full grid kernel is a scalar multiple of the odd-odd indicator. -/
theorem gridEnd_apply_eq_zero_iff {p q : ℕ} (hgcd : Nat.gcd (p + 1) (q + 1) = 2)
    (v : Fin p × Fin q → ZMod 2) :
    gridEnd p q v = 0 ↔ ∃ c : ZMod 2, v = c • gridOddOdd p q := by
  obtain ⟨hp, hq⟩ := gridDimensions_odd hgcd
  have hp_pos : 0 < p := by
    have := Nat.odd_iff.mp hp
    omega
  have hgen (c : ZMod 2) : gridEnd p q (c • gridOddOdd p q) = 0 := by
    rw [map_smul, gridEnd_oddOdd hp hq, smul_zero]
  constructor
  · intro hv
    have hrowBoundary : pathEval (pathEnd q) (p + 1) (gridRowPad v 1) = 0 := by
      rw [← gridRowPad_eq_pathEval_of_gridEnd_eq_zero v hv (p + 1) le_rfl, gridRowPad_boundary]
    have hcolBoundary : pathEval (pathEnd q) (q + 1) (gridRowPad v 1) = 0 := by
      rw [pathEval_pathEnd_boundary, LinearMap.zero_apply]
    have hfirst : pathEnd q (gridRowPad v 1) = 0 := by
      have h := (pathEval_gcd_apply_eq_zero_iff (pathEnd q) (gridRowPad v 1)
        (p + 1) (q + 1)).mpr ⟨hrowBoundary, hcolBoundary⟩
      simpa only [hgcd, pathEval_two] using h
    obtain ⟨c, hc⟩ := (pathEnd_apply_eq_zero_iff hq (gridRowPad v 1)).mp hfirst
    refine ⟨c, ?_⟩
    funext u
    rcases u with ⟨i, j⟩
    have hi : i.val + 1 ≤ p + 1 := Nat.succ_le_succ (Nat.le_of_lt i.isLt)
    have hrows : gridRowPad v (i.val + 1) = gridRowPad (c • gridOddOdd p q) (i.val + 1) := by
      rw [gridRowPad_eq_pathEval_of_gridEnd_eq_zero v hv _ hi,
        gridRowPad_eq_pathEval_of_gridEnd_eq_zero _ (hgen c) _ hi,
        hc, gridRowPad_smul_oddOdd_first hp_pos c]
    rw [gridRowPad_succ v i, gridRowPad_succ (c • gridOddOdd p q) i] at hrows
    exact congrFun hrows j
  · rintro ⟨c, rfl⟩
    exact hgen c

end ByunRectangularKernel
