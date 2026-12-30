/- GID: D5/S3/Combinatorics/Probability/CategoricalPrimitiveFacetDescent
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalPrimitiveFacetDescent
   mirror-E: none(waiver:integral-grid-facet-descent)
   anchors: []
   utility: none
   digest: Exact unit-stripe integer grid transport, determinant preservation and literal marginal lift. -/
import D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
open Matrix
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open scoped BigOperators

variable {I : Type*} {j : ℕ}

/-- Integer numerator of a scale-m unit stripe chamber. -/
def StripeGrid {k : ℕ} (g : I → Fin k → ℤ) (l : I → ℤ) (m : ℤ)
    (q : Fin k → ℤ) : Prop :=
  ∀ i, m*l i ≤ g i ⬝ᵥ q ∧ g i ⬝ᵥ q ≤ m*(l i+1)

/-- Transform rows by an integral change of coordinates. -/
def transformed (g : I → Fin (j+1) → ℤ)
    (T : Matrix (Fin (j+1)) (Fin (j+1)) ℤ) (i : I) : Fin (j+1) → ℤ :=
  g i ᵥ* T

/-- Restrict the transformed row to the remaining coordinates. -/
def projected (g : I → Fin (j+1) → ℤ)
    (T : Matrix (Fin (j+1)) (Fin (j+1)) ℤ) (i : I) (c : Fin j) : ℤ :=
  transformed g T i c.succ

/-- Integral lower endpoint after fixing the facet coordinate. -/
def restrictedLower (g : I → Fin (j+1) → ℤ)
    (T : Matrix (Fin (j+1)) (Fin (j+1)) ℤ) (l : I → ℤ) (b : ℤ) (i : I) : ℤ :=
  l i - transformed g T i 0 * b

/-- Integral affine lift of a projected numerator at any scale. -/
def liftGrid (T : Matrix (Fin (j+1)) (Fin (j+1)) ℤ)
    (m b : ℤ) (q : Fin j → ℤ) : Fin (j+1) → ℤ :=
  T *ᵥ Fin.cons (m*b) q

private theorem eval_lift (g : I → Fin (j+1) → ℤ)
    (T : Matrix (Fin (j+1)) (Fin (j+1)) ℤ) (m b : ℤ) (q : Fin j → ℤ) (i : I) :
    g i ⬝ᵥ liftGrid T m b q =
      transformed g T i 0*(m*b) + projected g T i ⬝ᵥ q := by
  unfold liftGrid
  rw [dotProduct_mulVec]
  simp [transformed, projected, dotProduct, Fin.sum_univ_succ]

/-- Exact equality of every original stripe and its projected unit stripe at scale m.
Zero projected rows are retained, so constant redundant inequalities are not silently dropped. -/
theorem stripe_grid_lift_iff (g : I → Fin (j+1) → ℤ)
    (T : Matrix (Fin (j+1)) (Fin (j+1)) ℤ) (l : I → ℤ) (m b : ℤ) (q : Fin j → ℤ) :
    StripeGrid g l m (liftGrid T m b q) ↔
      StripeGrid (projected g T) (restrictedLower g T l b) m q := by
  constructor <;> intro h i
  · have h' := h i
    rw [eval_lift] at h'
    unfold restrictedLower
    constructor <;> nlinarith [h'.1, h'.2]
  · have h' := h i
    unfold restrictedLower at h'
    rw [eval_lift]
    constructor <;> nlinarith [h'.1, h'.2]

/-- A primitive supporting row, once extended to a unimodular coordinate system,
gives exact all-scale grid equivalence on its facet, not just a one-way rounding. -/
theorem primitive_facet_grid_iff (g : I → Fin (j+1) → ℤ)
    (T S : Matrix (Fin (j+1)) (Fin (j+1)) ℤ) (hTS : T*S=1)
    (pivot : I) (hp : transformed g T pivot = Fin.cons 1 (fun _ => 0))
    (l : I → ℤ) (m b : ℤ) :
    (∃ q : Fin (j+1) → ℤ, StripeGrid g l m q ∧ g pivot ⬝ᵥ q = m*b) ↔
      ∃ q : Fin j → ℤ, StripeGrid (projected g T) (restrictedLower g T l b) m q := by
  constructor
  · rintro ⟨q,hq,hface⟩
    let u := S *ᵥ q
    have hu : T *ᵥ u = q := by
      unfold u
      rw [mulVec_mulVec, hTS, one_mulVec]
    have h0 : u 0 = m*b := by
      calc
        u 0 = transformed g T pivot ⬝ᵥ u := by
          rw [hp]
          simp [dotProduct, Fin.sum_univ_succ]
        _ = g pivot ⬝ᵥ (T *ᵥ u) := (dotProduct_mulVec (g pivot) T u).symm
        _ = m*b := by rw [hu,hface]
    have hLift : liftGrid T m b (Fin.tail u) = q := by
      unfold liftGrid
      rw [← h0, Fin.cons_self_tail, hu]
    exact ⟨Fin.tail u, (stripe_grid_lift_iff g T l m b _).1 (hLift ▸ hq)⟩
  · rintro ⟨q,hq⟩
    refine ⟨liftGrid T m b q, (stripe_grid_lift_iff g T l m b q).2 hq,?_⟩
    rw [eval_lift]
    have hp0 : transformed g T pivot 0=1 := by rw [hp]; simp
    have hpR : projected g T pivot = 0 := by
      funext i
      unfold projected
      rw [hp]
      simp
    rw [hp0,hpR,zero_dotProduct,one_mul,add_zero]

/-- The full-minor bound survives the restriction, including the zero-dimensional case.
Every projected minor is the determinant of the original selected rows with the
primitive supporting row prepended, times the unimodular determinant. -/
theorem projected_full_minor_bound (g : I → Fin (j+1) → ℤ)
    (T S : Matrix (Fin (j+1)) (Fin (j+1)) ℤ) (hTS : T*S=1)
    (pivot : I) (hp : transformed g T pivot = Fin.cons 1 (fun _ => 0))
    (D : ℕ)
    (hD : ∀ f : Fin (j+1) → I, (Matrix.of (fun a b => g (f a) b) :
        Matrix (Fin (j+1)) (Fin (j+1)) ℤ).det.natAbs ≤ D) :
    ∀ f : Fin j → I, (Matrix.of (fun a b => projected g T (f a) b) :
        Matrix (Fin j) (Fin j) ℤ).det.natAbs ≤ D := by
  intro f
  let pick : Fin (j+1) → I := Fin.cons pivot f
  let A : Matrix (Fin (j+1)) (Fin (j+1)) ℤ := Matrix.of (fun a b => g (pick a) b)
  let B := A*T
  have hB (a b : Fin (j+1)) : B a b = transformed g T (pick a) b := by
    rfl
  have hB0 : ∀ c : Fin (j+1), B 0 c = if c=0 then 1 else 0 := by
    intro c
    rw [hB, show pick 0=pivot by simp [pick], hp]
    cases c using Fin.cases <;> simp
  have hsub : B.submatrix Fin.succ (0 : Fin (j+1)).succAbove =
      (Matrix.of (fun a b => projected g T (f a) b) : Matrix (Fin j) (Fin j) ℤ) := by
    ext a b
    simp [Matrix.submatrix_apply, hB, pick, projected, Fin.succAbove_zero]
  have hdetB : B.det =
      (Matrix.of (fun a b => projected g T (f a) b) : Matrix (Fin j) (Fin j) ℤ).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    simp [hB0]
    simpa using congrArg Matrix.det hsub
  have hunit : T.det.natAbs * S.det.natAbs = 1 := by
    rw [← Int.natAbs_mul, ← det_mul, hTS, det_one]
    rfl
  have hT : T.det.natAbs=1 := Nat.dvd_one.mp ⟨S.det.natAbs, hunit.symm⟩
  rw [← hdetB]
  change (A*T).det.natAbs ≤ D
  rw [det_mul, Int.natAbs_mul, hT, mul_one]
  exact hD pick

/-- Exact intrinsic row lattice generation survives projection through the integral inverse. -/
theorem projected_row_lattice_generation [Fintype I] (g : I → Fin (j+1) → ℤ)
    (T S : Matrix (Fin (j+1)) (Fin (j+1)) ℤ) (hST : S*T=1)
    (hspan : ∀ v : Fin (j+1) → ℤ, ∃ w : I → ℤ,
      ∀ c, (∑ i, w i*g i c)=v c) :
    ∀ v : Fin j → ℤ, ∃ w : I → ℤ, ∀ c, (∑ i, w i*projected g T i c)=v c := by
  intro v
  let u : Fin (j+1) → ℤ := Fin.cons 0 v
  obtain ⟨w,hw⟩ := hspan (u ᵥ* S)
  have huv : (u ᵥ* S) ᵥ* T = u := by rw [vecMul_vecMul,hST,vecMul_one]
  refine ⟨w, fun c => ?_⟩
  calc
    (∑ i, w i*projected g T i c) = ∑ i, ∑ k, w i*g i k*T k c.succ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [projected,transformed,vecMul,dotProduct, Finset.mul_sum, mul_assoc]
    _ = ((u ᵥ* S) ᵥ* T) c.succ := by
      rw [Finset.sum_comm]
      simp only [vecMul, dotProduct]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_mul, hw]
      rfl
    _ = v c := by rw [huv]; simp [u]

/-- Arithmetic terminal dimension bound: independent rows with integral content at
least two force a determinant of magnitude at least 2^j. The geometric choice of
independent genuine facets is the separate polytope step. -/
theorem terminal_nonprimitive_dimension_bound
    (A : Matrix (Fin j) (Fin j) ℤ) (c : Fin j → ℤ) (D : ℕ)
    (hc : ∀ i, 2 ≤ (c i).natAbs) (hA : A.det ≠ 0)
    (hD : (Matrix.of (fun i k => c i*A i k) : Matrix (Fin j) (Fin j) ℤ).det.natAbs ≤ D) :
    2^j ≤ D := by
  have hprod : 2^j ≤ ∏ i, (c i).natAbs := by
    calc
      _ = ∏ _i : Fin j, (2 : ℕ) := by simp
      _ ≤ _ := Finset.prod_le_prod (fun i _ => hc i)
  have habs : (∏ i, c i).natAbs = ∏ i, (c i).natAbs := by
    exact map_prod Int.natAbsHom _ _
  rw [det_mul_column, Int.natAbs_mul, habs] at hD
  have hpos : 1 ≤ A.det.natAbs := Nat.succ_le_iff.mpr (Int.natAbs_pos.mpr hA)
  exact hprod.trans ((Nat.le_mul_of_pos_right (∏ i, (c i).natAbs) (by omega)).trans hD)

/-- The actual categorical count table, starting from a signed integral target witness. -/
def actualGridTable {k : ℕ} (g : I → Fin k → ℤ) (z₀ : I → ℤ)
    (m : ℤ) (q : Fin k → ℤ) (i : I) : ℤ :=
  m*z₀ i + g i ⬝ᵥ q

/-- Actual finite marginal equality through an integral kernel chart. -/
theorem actualGridTable_marginal {k : ℕ} [Fintype I] {A : Type*} [DecidableEq A]
    (lab : I → A) (g : I → Fin k → ℤ) (z₀ : I → ℤ)
    (m : ℤ) (q : Fin k → ℤ) (v : A)
    (hker : ∀ c, marginal lab (fun i => g i c) v = 0) :
    marginal lab (actualGridTable g z₀ m q) v = m*marginal lab z₀ v := by
  classical
  have hk : (∑ i, if lab i=v then g i ⬝ᵥ q else 0) = 0 := by
    calc
      _ = ∑ i, ∑ c, (if lab i=v then g i c else 0)*q c := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : lab i=v <;> simp [h, dotProduct]
      _ = ∑ c, marginal lab (fun i => g i c) v * q c := by
        rw [Finset.sum_comm]
        unfold marginal
        simp_rw [Finset.sum_mul]
      _ = _ := by simp [hker]
  unfold marginal actualGridTable
  calc
    _ = (∑ i, if lab i=v then m*z₀ i else 0) +
        ∑ i, if lab i=v then g i ⬝ᵥ q else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : lab i=v <;> simp [h]
    _ = _ := by
      rw [hk,add_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : lab i=v <;> simp [h]

/-- Actual integer capped-table realization from one projected grid point.
The signed target, literal owner marginal kernel and stripe-within-box certificates
are explicit hypotheses; the theorem does not assume the global conductor bound. -/
theorem actual_capped_marginal_facet_lift [Fintype I] {C : Type*}
    {A : C → Type*} [∀ c, DecidableEq (A c)] (lab : ∀ c, I → A c)
    (g : I → Fin (j+1) → ℤ) (T : Matrix (Fin (j+1)) (Fin (j+1)) ℤ)
    (z₀ l U : I → ℤ) (m b : ℤ) (hm : 0 ≤ m)
    (hlo : ∀ i, 0 ≤ z₀ i + l i) (hhi : ∀ i, z₀ i+l i+1 ≤ U i)
    (hker : ∀ c a v, marginal (lab c) (fun i => g i a) v = 0)
    (q : Fin j → ℤ)
    (hq : StripeGrid (projected g T) (restrictedLower g T l b) m q) :
    ∃ z : I → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ m*U i) ∧
      ∀ c v, marginal (lab c) z v = m*marginal (lab c) z₀ v := by
  let p := liftGrid T m b q
  have hp := (stripe_grid_lift_iff g T l m b q).2 hq
  refine ⟨actualGridTable g z₀ m p, ?_, ?_⟩
  · intro i
    have hgi := hp i
    unfold actualGridTable
    constructor
    · nlinarith [mul_nonneg hm (hlo i), hgi.1]
    · nlinarith [mul_le_mul_of_nonneg_left (hhi i) hm, hgi.2]
  · intro c v
    exact actualGridTable_marginal (lab c) g z₀ m p v (fun a => hker c a v)

#print axioms primitive_facet_grid_iff
#print axioms projected_full_minor_bound
#print axioms projected_row_lattice_generation
#print axioms terminal_nonprimitive_dimension_bound
#print axioms actual_capped_marginal_facet_lift
end D5.S3.Combinatorics.Probability.CategoricalPrimitiveFacetDescent
