/- GID: D5/S3/Geometry/UnitQuaternions/RationalRelativeSpinShell
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/RationalRelativeSpinShell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Detect a common rational quaternion norm shell from every normalized relative spin. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell
open scoped Quaternion
open Quaternion
noncomputable section

/-- A nonzero Hamilton quaternion with rational coefficients. -/
abbrev Spin := {q : ℍ[ℚ] // q ≠ 0}

/-- A finite family is measured against one rational reference representative. -/
structure Setup where
  count : ℕ
  reference : Spin

def coordinates (q : ℍ[ℚ]) : Fin 4 → ℚ := ![q.re,q.imI,q.imJ,q.imK]

/-- All four coordinates of the positively normalized product q times the conjugate of b. -/
def relativeCoordinates (b q : Spin) (j : Fin 4) : ℝ :=
  (coordinates (q.val * star b.val) j : ℝ) /
    Real.sqrt (((normSq q.val : ℚ) : ℝ) * ((normSq b.val : ℚ) : ℝ))

def familyRead (P : Setup) (family : Fin P.count → Spin) : Fin P.count → Fin 4 → ℝ :=
  fun i => relativeCoordinates P.reference (family i)

def RationalTable {n : ℕ} (values : Fin n → Fin 4 → ℝ) : Prop :=
  ∀ i j, ∃ r : ℚ, (r : ℝ) = values i j

private lemma positiveNorm (q : Spin) : 0 < normSq q.val :=
  lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr q.property).symm

private lemma nonzeroCoordinate (q : ℍ[ℚ]) (hq : q ≠ 0) : ∃ j, coordinates q j ≠ 0 := by
  by_contra! h
  apply hq
  exact Quaternion.ext _ _ (h 0) (h 1) (h 2) (h 3)

def OneNonzeroPerRow {n : ℕ} (table : Fin n → Fin 4 → ℝ) : Prop :=
  ∀ i, ∃ j, ∃ r : ℚ, r ≠ 0 ∧ (r : ℝ) = table i j

/-- Each readout criterion separately detects the same positive rational rescalings. -/
def ShellCriteria {n : ℕ} (table : Fin n → Fin 4 → ℝ) (shell : Prop) : Prop :=
  (RationalTable table ↔ shell) ∧ (OneNonzeroPerRow table ↔ shell)

private lemma scale_of_entry (b q : Spin) (j : Fin 4) (r : ℚ) (hr₀ : r ≠ 0)
    (hr : (r : ℝ) = relativeCoordinates b q j) :
    ∃ t : ℚ, 0 < t ∧ normSq (t • q.val) = normSq b.val := by
  let D := Real.sqrt (((normSq q.val : ℚ) : ℝ) * ((normSq b.val : ℚ) : ℝ))
  have hq : (0:ℝ) < normSq q.val := by exact_mod_cast positiveNorm q
  have hb : (0:ℝ) < normSq b.val := by exact_mod_cast positiveNorm b
  have hd : 0 < D := Real.sqrt_pos.2 (mul_pos hq hb)
  have hd2 : D^2 = ((normSq q.val : ℚ) : ℝ) * ((normSq b.val : ℚ) : ℝ) :=
    Real.sq_sqrt (mul_pos hq hb).le
  let c := coordinates (q.val * star b.val) j
  change (r : ℝ) = (c : ℝ) / D at hr
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr₀
  have hD : ((c / r : ℚ) : ℝ) = D := by
    push_cast
    apply (div_eq_iff hr0).2
    linarith [(eq_div_iff hd.ne').mp hr]
  refine ⟨(c/r)/normSq q.val, ?_, ?_⟩
  · have : (0:ℝ) < ((c/r : ℚ) : ℝ) := hD.symm ▸ hd
    exact div_pos (by exact_mod_cast this) (positiveNorm q)
  · rw [Quaternion.normSq_smul]
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [show (c:ℝ)/(r:ℝ)=D by exact_mod_cast hD]
    field_simp
    nlinarith

private lemma all_of_scale (b q : Spin) (t : ℚ) (ht : 0 < t)
    (hn : normSq (t • q.val) = normSq b.val) (j : Fin 4) :
    ∃ r : ℚ, (r : ℝ) = relativeCoordinates b q j := by
  let D := Real.sqrt (((normSq q.val : ℚ) : ℝ) * ((normSq b.val : ℚ) : ℝ))
  have hq : (0:ℝ) < normSq q.val := by exact_mod_cast positiveNorm q
  have hb : (0:ℝ) < normSq b.val := by exact_mod_cast positiveNorm b
  have hd : 0 < D := Real.sqrt_pos.2 (mul_pos hq hb)
  have hd2 : D^2 = ((normSq q.val : ℚ) : ℝ) * ((normSq b.val : ℚ) : ℝ) :=
    Real.sq_sqrt (mul_pos hq hb).le
  rw [Quaternion.normSq_smul] at hn
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hn' : (t:ℝ)^2 * ((normSq q.val : ℚ) : ℝ) = normSq b.val := by exact_mod_cast hn
  have hp : 0 < (t:ℝ)*((normSq q.val : ℚ) : ℝ) := mul_pos ht' hq
  have heq : D=(t:ℝ)*((normSq q.val : ℚ) : ℝ) := by
    apply (sq_eq_sq₀ hd.le hp.le).mp
    rw [hd2, ← hn']; ring
  refine ⟨coordinates (q.val * star b.val) j / (t * normSq q.val), ?_⟩
  simp only [Rat.cast_div, Rat.cast_mul, relativeCoordinates]
  change _ = _ / D
  rw [heq]

private lemma entry_of_all (b q : Spin) (h : ∀ j, ∃ r : ℚ, (r : ℝ) = relativeCoordinates b q j) :
    ∃ j, ∃ r : ℚ, r ≠ 0 ∧ (r : ℝ) = relativeCoordinates b q j := by
  have hs : star b.val ≠ 0 := fun e => b.property (by simpa using congrArg star e)
  obtain ⟨j,hj⟩ := nonzeroCoordinate _ (mul_ne_zero q.property hs)
  obtain ⟨r,hr⟩ := h j
  refine ⟨j,r,?_,hr⟩
  have hd : 0 < Real.sqrt (((normSq q.val : ℚ) : ℝ) * ((normSq b.val : ℚ) : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos (by exact_mod_cast positiveNorm q)
      (by exact_mod_cast positiveNorm b))
  intro zero
  have c : ((coordinates (q.val * star b.val) j : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hj
  apply div_ne_zero c hd.ne'
  simpa [zero,relativeCoordinates] using hr.symm

/-- For every nonzero rational reference and finite family, each of two conditions
is equivalent to a single family of positive rational rescalings onto its reference
shell: every relative coordinate is rational, or each row has a nonzero rational
coordinate. A coordinate may be chosen separately in each row. -/
theorem family_shell_iff (P : Setup) (family : Fin P.count → Spin) :
    ShellCriteria (familyRead P family) (∃ scales : Fin P.count → ℚ, ∀ i, 0 < scales i ∧
      normSq (scales i • (family i).val) = normSq P.reference.val) := by
  have witness (h : RationalTable (familyRead P family)) :
      OneNonzeroPerRow (familyRead P family) :=
    fun i => entry_of_all P.reference (family i) (h i)
  have scales (h : OneNonzeroPerRow (familyRead P family)) :
      ∃ t : Fin P.count → ℚ, ∀ i, 0 < t i ∧ normSq (t i • (family i).val) = normSq P.reference.val := by
    have each (i : Fin P.count) :
        ∃ t : ℚ, 0 < t ∧ normSq (t • (family i).val) = normSq P.reference.val := by
      obtain ⟨j,r,hr₀,hr⟩ := h i
      exact scale_of_entry P.reference (family i) j r hr₀ hr
    exact Exists.intro (fun i => (each i).choose) (fun i => (each i).choose_spec)
  have allEntries (t : Fin P.count → ℚ) (h : ∀ i, 0 < t i ∧
      normSq (t i • (family i).val) = normSq P.reference.val) :
      RationalTable (familyRead P family) :=
    fun i j => all_of_scale P.reference (family i) (t i) (h i).1 (h i).2 j
  exact ⟨⟨fun h => scales (witness h),fun ⟨t,h⟩ => allEntries t h⟩,
    ⟨scales,fun ⟨t,h⟩ => witness (allEntries t h)⟩⟩

end
end D5.S3.Geometry.UnitQuaternions.RationalRelativeSpinShell
