/- GID: D5/S3/Midline/Cayley/CyclicPortTwoSampleRefutation
   generality: I
   mirror-B: D5/B/S3/Midline/Cayley/CyclicPortTwoSampleRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Midline/Cayley/CyclicPortTwoSampleRefutation.claim; result=D5/S3/Midline/Cayley/CyclicPortTwoSampleRefutation.result; claim=D5/S3/Midline/Cayley/CyclicPortTwoSampleRefutation.claim
   digest: Trace, probe mass, first moment and two cyclic port samples do not fix the inverse reading. -/

module

public import OmegaBuild.Commands
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Two samples of a fully visible spectral port

Two positive simple diagonal spectra have the same ordinary trace, positive
probe mass and probe first moment, and the same port resolvent readings at
shifts one and two. Their inverse port readings differ by `1/160`.
The probe has nonzero coordinates at every eigenvalue. The resolvents below
are actual nonsingular matrix inverses, not formal coordinate reciprocals.
No Riemann-hypothesis assumption or arithmetic spectral identification is used.
-/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace D5.S3.Midline.Cayley.CyclicPortTwoSampleRefutation

/-- A real probe specified by its nonnegative squared coordinates. -/
def probe (p : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => Real.sqrt (p i)

/-- The port expectation of the shifted inverse of a diagonal operator. -/
def portReading (x p : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  dotProduct (probe p)
    (((Matrix.diagonal x + t • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹) *ᵥ probe p)

/-- Proposed reconstruction from two port samples, even when the ordinary
trace, probe norm and first moment are also known. Positive weights and simple
spectra ensure that every spectral coordinate is visible to the probe. -/
def claim : Prop :=
  ∀ x y p q : Fin 3 → ℝ,
    (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    Function.Injective x → Function.Injective y →
    (∀ i, 0 < p i) → (∀ i, 0 < q i) →
    Matrix.trace (Matrix.diagonal x) = Matrix.trace (Matrix.diagonal y) →
    dotProduct (probe p) (probe p) = dotProduct (probe q) (probe q) →
    dotProduct (probe p) (Matrix.diagonal x *ᵥ probe p) =
      dotProduct (probe q) (Matrix.diagonal y *ᵥ probe q) →
    portReading x p 1 = portReading y q 1 →
    portReading x p 2 = portReading y q 2 →
    portReading x p 0 = portReading y q 0

private theorem probe_mass (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    dotProduct (probe p) (probe p) = ∑ i, p i := by
  apply Finset.sum_congr rfl
  intro i _
  exact Real.mul_self_sqrt (hp i)

private theorem probe_first_moment (x p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    dotProduct (probe p) (Matrix.diagonal x *ᵥ probe p) = ∑ i, p i * x i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  change Real.sqrt (p i) * (x i * Real.sqrt (p i)) = p i * x i
  calc
    _ = (Real.sqrt (p i) * Real.sqrt (p i)) * x i := by ring
    _ = _ := by rw [Real.mul_self_sqrt (hp i)]

private theorem port_reading_eq (x p : Fin 3 → ℝ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, x i + t ≠ 0) :
    portReading x p t = ∑ i, p i / (x i + t) := by
  have hshift : Matrix.diagonal x + t • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i => x i + t) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  have hinv : (Matrix.diagonal (fun i => x i + t))⁻¹ =
      Matrix.diagonal (fun i => (x i + t)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun i => (x i + t)⁻¹ * (x i + t)) = (1 : Fin 3 → ℝ) := by
      funext i
      exact inv_mul_cancel₀ (hx i)
    rw [hf, Matrix.diagonal_one']
  rw [portReading, hshift, hinv]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  change Real.sqrt (p i) * ((x i + t)⁻¹ * Real.sqrt (p i)) = p i / (x i + t)
  calc
    _ = (Real.sqrt (p i) * Real.sqrt (p i)) / (x i + t) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (hp i)]

/-- Even fully visible positive simple spectra can share all five readings
while their inverse port readings differ. -/
theorem result : ¬ claim := by
  intro h
  let x : Fin 3 → ℝ := ![1, 3, 5]
  let y : Fin 3 → ℝ := ![2, 3, 4]
  let p : Fin 3 → ℝ := ![3/32, 9/4, 21/32]
  let q : Fin 3 → ℝ := ![3/4, 3/8, 15/8]
  have hx : ∀ i, 0 < x i := by intro i; fin_cases i <;> norm_num [x]
  have hy : ∀ i, 0 < y i := by intro i; fin_cases i <;> norm_num [y]
  have hp : ∀ i, 0 < p i := by intro i; fin_cases i <;> norm_num [p]
  have hq : ∀ i, 0 < q i := by intro i; fin_cases i <;> norm_num [q]
  have hxi : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [x] at *
  have hyi : Function.Injective y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [y] at *
  have hmass : dotProduct (probe p) (probe p) = dotProduct (probe q) (probe q) := by
    rw [probe_mass p (fun i => (hp i).le), probe_mass q (fun i => (hq i).le)]
    norm_num [Fin.sum_univ_succ, p, q]
  have hfirst : dotProduct (probe p) (Matrix.diagonal x *ᵥ probe p) =
      dotProduct (probe q) (Matrix.diagonal y *ᵥ probe q) := by
    rw [probe_first_moment x p (fun i => (hp i).le),
      probe_first_moment y q (fun i => (hq i).le)]
    norm_num [Fin.sum_univ_succ, x, y, p, q]
  have hread (t : ℝ) (ht : 0 ≤ t) :
      portReading x p t = ∑ i, p i / (x i + t) :=
    port_reading_eq x p t (fun i => (hp i).le)
      (fun i => (add_pos_of_pos_of_nonneg (hx i) ht).ne')
  have hread' (t : ℝ) (ht : 0 ≤ t) :
      portReading y q t = ∑ i, q i / (y i + t) :=
    port_reading_eq y q t (fun i => (hq i).le)
      (fun i => (add_pos_of_pos_of_nonneg (hy i) ht).ne')
  have hbad := h x y p q hx hy hxi hyi hp hq
    (by norm_num [Matrix.trace_diagonal, Fin.sum_univ_succ, x, y]) hmass hfirst
    (by rw [hread 1 (by norm_num), hread' 1 (by norm_num)]
        norm_num [Fin.sum_univ_succ, x, y, p, q])
    (by rw [hread 2 (by norm_num), hread' 2 (by norm_num)]
        norm_num [Fin.sum_univ_succ, x, y, p, q])
  rw [hread 0 le_rfl, hread' 0 le_rfl] at hbad
  norm_num [Fin.sum_univ_succ, x, y, p, q] at hbad

end D5.S3.Midline.Cayley.CyclicPortTwoSampleRefutation
