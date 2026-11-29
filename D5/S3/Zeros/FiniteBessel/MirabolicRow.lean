/- GID: D5/S3/Zeros/FiniteBessel/MirabolicRow
   generality: G
   mirror-B: D5/B/S3/Zeros/FiniteBessel/MirabolicRow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The concrete finite mirabolic row step and its next stabilizer invariant. -/
import OmegaBuild.Commands
import D5.S3.Zeros.FiniteBessel.TwoAverage
import D5.S3.Zeros.GRH.Lib.Adelic.Witt.SpaceOperations
import D5.S3.Zeros.GRH.Lib.General.LinearAlgebra.ExtendColumns
import D5.S3.Zeros.GRH.Lib.General.LinearAlgebra.ColumnLattices
import Mathlib.Algebra.Group.TypeTags.Finite

compile_only_with_mathlib

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
open Matrix Finset Classical

namespace FiniteBesselMirabolic

variable {F : Type} [Field F] {d : ℕ}

/-- The concrete first row radical. -/
def rowShear (r : Fin d → F) : GL (Unit ⊕ Fin d) F := by
  refine ⟨fromBlocks 1 (fun _ i ↦ r i) 0 1,
    fromBlocks 1 (fun _ i ↦ -r i) 0 1, ?_, ?_⟩
  all_goals
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks_multiply]

@[simp] theorem rowShear_zero : rowShear (0 : Fin d → F) = 1 := by
  apply Units.ext
  ext (i | i) (j | j) <;> simp [rowShear]

theorem rowShear_add (r s : Fin d → F) : rowShear (r + s) = rowShear r * rowShear s := by
  apply Units.ext
  ext (i | i) (j | j) <;> simp [rowShear, Matrix.fromBlocks_multiply]

def rowHom : Multiplicative (Fin d → F) →* GL (Unit ⊕ Fin d) F where
  toFun r := rowShear r.toAdd
  map_one' := rowShear_zero
  map_mul' r s := rowShear_add r.toAdd s.toAdd

/-- The same additive character defines the actual first row character. -/
def rowCharacter (hd : 0 < d) (theta : AddChar F ℂ) (c : F) :
    Multiplicative (Fin d → F) →* ℂ where
  toFun r := theta (c * r.toAdd ⟨0, hd⟩)
  map_one' := by simp
  map_mul' r s := by
    change theta (c * (r.toAdd ⟨0, hd⟩ + s.toAdd ⟨0, hd⟩)) = _
    rw [mul_add, AddChar.map_add_eq_mul]

private theorem exists_first_column (hd : 0 < d) (v : Fin d → F) (hv : v ≠ 0) :
    ∃ A : GL (Fin d) F, ∀ i, A i ⟨0, hd⟩ = v i := by
  letI : NeZero d := ⟨by omega⟩
  let incl : Fin 1 ↪ Fin d := ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let B : Matrix (Fin d) (Fin 1) F := fun i _ ↦ v i
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    apply hv
    funext i
    exact not_not.mp (fun hi ↦ h ⟨i, hi⟩)
  have hB : Function.Injective B.mulVecLin := by
    intro a b hab
    funext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    apply mul_left_cancel₀ hi
    simpa [B, Matrix.mulVecLin_apply, Matrix.mulVec] using congrFun hab i
  obtain ⟨A, hA⟩ := exists_GL_mul_inclMatrix (ι := incl) hB
  refine ⟨A, fun i ↦ ?_⟩
  simpa [inclMatrix, incl, B, Matrix.mul_apply] using congrFun₂ hA i 0

/-- The inverse diagonal conjugation acts by right multiplication on the actual row. -/
theorem block_conjugate_rowShear (h : GL (Fin d) F) (r : Fin d → F) :
    (blockGL (1, h))⁻¹ * rowShear r * blockGL (1, h) =
      rowShear (r ᵥ* h.val) := by
  apply Units.ext
  change (fromBlocks 1 0 0 h⁻¹.val *
    fromBlocks 1 (fun _ i ↦ r i) 0 1 * fromBlocks 1 0 0 h.val) = _
  simp only [Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add,
    one_mul, mul_one]
  ext (i | i) (j | j) <;> simp [rowShear, Matrix.mul_apply, Matrix.vecMul,
    dotProduct, ← Units.val_mul]

/-- A concrete diagonal-block conjugator sends the standard nonzero row to any supplied
nonzero row. The inverse transpose is needed because rows transform contragrediently. -/
theorem exists_standard_row_conjugator (hd : 0 < d) (r : Fin d → F) (hr : r ≠ 0) :
    ∃ h : GL (Fin d) F,
      blockGL (1, h) * rowShear (Pi.single ⟨0, hd⟩ 1) * (blockGL (1, h))⁻¹ =
        rowShear r := by
  obtain ⟨A, hA⟩ := exists_first_column hd r hr
  let h : GL (Fin d) F := invTransposeGL A
  have h_inv : h⁻¹.val = A.valᵀ := by
    rfl
  have hrow : (Pi.single ⟨0, hd⟩ (1 : F)) ᵥ* h⁻¹.val = r := by
    rw [h_inv]
    ext i
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, Matrix.transpose_apply] using hA i
  refine ⟨h, ?_⟩
  have hc := block_conjugate_rowShear h⁻¹ (Pi.single ⟨0, hd⟩ (1 : F))
  have hdiag : blockGL (1, h⁻¹) = (blockGL (1, h))⁻¹ := by
    simpa only [Prod.inv_mk, inv_one] using (map_inv
      (blockGL : GL Unit F × GL (Fin d) F →* GL (Unit ⊕ Fin d) F) (1, h)).symm
  simpa only [hdiag, inv_inv, hrow] using hc

theorem rowCharacter_ne_one (hd : 0 < d) (theta : AddChar F ℂ) (htheta : theta ≠ 1)
    (c : F) (hc : c ≠ 0) : rowCharacter hd theta c ≠ 1 := by
  obtain ⟨a, ha⟩ : ∃ a : F, theta a ≠ 1 := by
    by_contra h
    apply htheta
    ext a
    exact not_not.mp (fun ha ↦ h ⟨a, ha⟩)
  intro h
  have hh := congrArg (fun χ : Multiplicative (Fin d → F) →* ℂ ↦
    χ (Multiplicative.ofAdd (Pi.single ⟨0, hd⟩ (a / c)))) h
  have hcancel : c * (a / c) = a := by field_simp [hc] <;> ring
  apply ha
  simpa [rowCharacter, hcancel] using hh

section Ambient

variable {G : Type} [Group G] [Fintype G]

private theorem coeff_mul_single_conjugate (y : MonoidAlgebra ℂ G) (p a : G)
    (hp : Commute y (MonoidAlgebra.single p 1)) :
    (y * MonoidAlgebra.single (p * a * p⁻¹) 1).coeff 1 =
      (y * MonoidAlgebra.single a 1).coeff 1 := by
  have h := congrArg (fun z : MonoidAlgebra ℂ G ↦ z.coeff (p * a⁻¹)) hp.eq
  simpa [MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_single_mul_apply, mul_assoc] using h

/-- Flatness is proved on the actual nonzero row orbit; it is not a supplier premise. -/
theorem row_coeff_flat (hd : 0 < d)
    (phi : GL (Unit ⊕ Fin d) F →* G) (y : MonoidAlgebra ℂ G)
    (hdiag : ∀ h : GL (Fin d) F,
      Commute y (MonoidAlgebra.single (phi (blockGL (1, h))) 1))
    (r : Fin d → F) (hr : r ≠ 0) :
    (y * MonoidAlgebra.single (phi (rowShear r)) 1).coeff 1 =
      (y * MonoidAlgebra.single (phi (rowShear (Pi.single ⟨0, hd⟩ 1))) 1).coeff 1 := by
  obtain ⟨h, hh⟩ := exists_standard_row_conjugator hd r hr
  have hphi : phi (rowShear r) =
      phi (blockGL (1, h)) * phi (rowShear (Pi.single ⟨0, hd⟩ 1)) *
        (phi (blockGL (1, h)))⁻¹ := by
    rw [← hh, map_mul, map_mul, map_inv]
  rw [hphi]
  exact coeff_mul_single_conjugate y _ _ (hdiag h)

variable [Fintype F]

/-- The one-row average has exactly q^d terms and the actual selected theta character. -/
def rowAverage (hd : 0 < d) (phi : GL (Unit ⊕ Fin d) F →* G)
    (theta : AddChar F ℂ) (c : F) : MonoidAlgebra ℂ G :=
  ((Fintype.card F ^ d : ℕ) : ℂ)⁻¹ •
    ∑ r : Fin d → F, MonoidAlgebra.single (phi (rowShear r))
      ((theta (c * r ⟨0, hd⟩))⁻¹)

private theorem rowAverage_eq_average (hd : 0 < d)
    (phi : GL (Unit ⊕ Fin d) F →* G) (theta : AddChar F ℂ) (c : F) :
    rowAverage hd phi theta c =
      FiniteBesselTwoAverage.average (phi.comp rowHom) (rowCharacter hd theta c) := by
  have hsum := (Multiplicative.ofAdd : (Fin d → F) ≃ Multiplicative (Fin d → F)).sum_comp
    (fun r : Multiplicative (Fin d → F) ↦ MonoidAlgebra.single
      (phi (rowShear r.toAdd)) ((theta (c * r.toAdd ⟨0, hd⟩))⁻¹))
  simpa only [rowAverage, FiniteBesselTwoAverage.average, rowCharacter, rowHom,
    MonoidHom.comp_apply, Fintype.card_multiplicative, Fintype.card_fun,
    Fintype.card_fin] using congrArg (((Fintype.card F ^ d : ℕ) : ℂ)⁻¹ • ·) hsum

/-- First-column fixing is exactly the concrete condition needed to preserve the
selected row character, and hence its average in any ambient group algebra. -/
theorem rowAverage_commutes_first_column (hd : 0 < d)
    (phi : GL (Unit ⊕ Fin d) F →* G) (theta : AddChar F ℂ) (c : F)
    (h : GL (Fin d) F)
    (hfix : ∀ i, h i ⟨0, hd⟩ =
      (1 : Matrix (Fin d) (Fin d) F) i ⟨0, hd⟩) :
    Commute (rowAverage hd phi theta c)
      (MonoidAlgebra.single (phi (blockGL (1, h))) 1) := by
  let std : Fin d → F := Pi.single ⟨0, hd⟩ 1
  have hstd : h.val *ᵥ std = std := by
    ext i
    simpa [std, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using hfix i
  have hinvstd : h⁻¹.val *ᵥ std = std := by
    have H := congrArg (fun v : Fin d → F ↦ h⁻¹.val *ᵥ v) hstd
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using H.symm
  have hinvcol (i : Fin d) : h⁻¹ i ⟨0, hd⟩ = std i := by
    simpa [std, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hinvstd i
  have hcoord (r : Fin d → F) : (r ᵥ* h⁻¹.val) ⟨0, hd⟩ = r ⟨0, hd⟩ := by
    simp [Matrix.vecMul, dotProduct, hinvcol, std, Pi.single_apply]
  have hbij : Function.Bijective (fun r : Fin d → F ↦ r ᵥ* h⁻¹.val) := by
    constructor
    · intro r s hrs
      have H := congrArg (fun v : Fin d → F ↦ v ᵥ* h.val) hrs
      simpa [Matrix.vecMul_vecMul, ← Units.val_mul] using H
    · intro r
      exact ⟨r ᵥ* h.val, by simp [Matrix.vecMul_vecMul, ← Units.val_mul]⟩
  have hconj (r : Fin d → F) :
      blockGL (1, h) * rowShear r * (blockGL (1, h))⁻¹ =
        rowShear (r ᵥ* h⁻¹.val) := by
    have H := block_conjugate_rowShear h⁻¹ r
    have hdiag : blockGL (1, h⁻¹) = (blockGL (1, h))⁻¹ := by
      simpa only [Prod.inv_mk, inv_one] using (map_inv
        (blockGL : GL Unit F × GL (Fin d) F →* GL (Unit ⊕ Fin d) F) (1, h)).symm
    simpa only [hdiag, inv_inv] using H
  have hphi (r : Fin d → F) :
      phi (blockGL (1, h)) * phi (rowShear r) * (phi (blockGL (1, h)))⁻¹ =
        phi (rowShear (r ᵥ* h⁻¹.val)) := by
    calc
      _ = phi (blockGL (1, h) * rowShear r * (blockGL (1, h))⁻¹) := by
        simp only [map_mul, map_inv]
      _ = _ := congrArg phi (hconj r)
  have hsum :
      (∑ r : Fin d → F, MonoidAlgebra.single (phi (rowShear (r ᵥ* h⁻¹.val)))
        ((theta (c * r ⟨0, hd⟩))⁻¹)) =
      ∑ r : Fin d → F, MonoidAlgebra.single (phi (rowShear r))
        ((theta (c * r ⟨0, hd⟩))⁻¹) := by
    simpa only [hcoord] using Function.Bijective.sum_comp hbij
      (fun r : Fin d → F ↦ MonoidAlgebra.single (phi (rowShear r))
        ((theta (c * r ⟨0, hd⟩))⁻¹))
  have heq : MonoidAlgebra.single (phi (blockGL (1, h))) 1 * rowAverage hd phi theta c *
      MonoidAlgebra.single (phi (blockGL (1, h)))⁻¹ 1 = rowAverage hd phi theta c := by
    simp only [rowAverage, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Finset.mul_sum, Finset.sum_mul, MonoidAlgebra.single_mul_single,
      one_mul, mul_one, hphi]
    exact congrArg (((Fintype.card F ^ d : ℕ) : ℂ)⁻¹ • ·) hsum
  have H := congrArg (fun z : MonoidAlgebra ℂ G ↦
    z * MonoidAlgebra.single (phi (blockGL (1, h))) 1) heq
  change rowAverage hd phi theta c * MonoidAlgebra.single (phi (blockGL (1, h))) 1 =
    MonoidAlgebra.single (phi (blockGL (1, h))) 1 * rowAverage hd phi theta c
  simpa [mul_assoc, MonoidAlgebra.single_mul_single] using H.symm

/-- The actual mirabolic row step in a fixed ambient group. Full centrality of y is
replaced by commutation with the actual row and actual trailing diagonal blocks. -/
theorem mirabolic_row_bound (hd : 0 < d)
    (phi : GL (Unit ⊕ Fin d) F →* G)
    (theta : AddChar F ℂ) (htheta : theta ≠ 1) (c : F) (hc : c ≠ 0)
    (y : MonoidAlgebra ℂ G) (hy : IsIdempotentElem y)
    (hrow : ∀ r : Fin d → F,
      Commute y (MonoidAlgebra.single (phi (rowShear r)) 1))
    (hdiag : ∀ h : GL (Fin d) F,
      Commute y (MonoidAlgebra.single (phi (blockGL (1, h))) 1)) :
    ((y * rowAverage hd phi theta c).coeff 1).im = 0 ∧
      0 ≤ ((y * rowAverage hd phi theta c).coeff 1).re ∧
      (((Fintype.card F ^ d : ℕ) : ℝ) - 1) *
        ((y * rowAverage hd phi theta c).coeff 1).re ≤ (y.coeff 1).re := by
  let t := (y * MonoidAlgebra.single
    (phi (rowShear (Pi.single ⟨0, hd⟩ (1 : F)))) 1).coeff 1
  have hflat (a : Multiplicative (Fin d → F)) (ha : a ≠ 1) :
      (y * MonoidAlgebra.single ((phi.comp rowHom) a) 1).coeff 1 = t := by
    have ha' : a.toAdd ≠ 0 := by
      intro he
      apply ha
      simpa using congrArg Multiplicative.ofAdd he
    exact row_coeff_flat hd phi y hdiag a.toAdd ha'
  have h := FiniteBesselTwoAverage.two_average_bound_of_flat
    (phi.comp rowHom) (rowCharacter hd theta c)
    (rowCharacter_ne_one hd theta htheta c hc) y hy
    (fun a ↦ hrow a.toAdd) t hflat
  simpa only [← rowAverage_eq_average, Fintype.card_multiplicative,
    Fintype.card_fun, Fintype.card_fin] using h


/-- The full one-row induction step retains idempotence, the next mirabolic
commutation invariant and the exact scalar trace estimate. -/
theorem mirabolic_row_step (hd : 0 < d)
    (phi : GL (Unit ⊕ Fin d) F →* G)
    (theta : AddChar F ℂ) (htheta : theta ≠ 1) (c : F) (hc : c ≠ 0)
    (y : MonoidAlgebra ℂ G) (hy : IsIdempotentElem y)
    (hrow : ∀ r : Fin d → F,
      Commute y (MonoidAlgebra.single (phi (rowShear r)) 1))
    (hdiag : ∀ h : GL (Fin d) F,
      Commute y (MonoidAlgebra.single (phi (blockGL (1, h))) 1)) :
    IsIdempotentElem (y * rowAverage hd phi theta c) ∧
      (∀ h : GL (Fin d) F,
        (∀ i, h i ⟨0, hd⟩ = (1 : Matrix (Fin d) (Fin d) F) i ⟨0, hd⟩) →
        Commute (y * rowAverage hd phi theta c)
          (MonoidAlgebra.single (phi (blockGL (1, h))) 1)) ∧
      (((y * rowAverage hd phi theta c).coeff 1).im = 0 ∧
        0 ≤ ((y * rowAverage hd phi theta c).coeff 1).re ∧
        (((Fintype.card F ^ d : ℕ) : ℝ) - 1) *
          ((y * rowAverage hd phi theta c).coeff 1).re ≤ (y.coeff 1).re) := by
  have he : IsIdempotentElem (rowAverage hd phi theta c) := by
    rw [rowAverage_eq_average]
    exact FiniteBesselTwoAverage.average_idempotent _ _
  have hyE : Commute y (rowAverage hd phi theta c) := by
    rw [rowAverage_eq_average]
    exact FiniteBesselTwoAverage.commute_average _ _ y (fun a ↦ hrow a.toAdd)
  refine ⟨IsIdempotentElem.mul_of_commute hyE hy he, ?_,
    mirabolic_row_bound hd phi theta htheta c hc y hy hrow hdiag⟩
  intro h hfix
  have hE := rowAverage_commutes_first_column hd phi theta c h hfix
  change (y * rowAverage hd phi theta c) *
      MonoidAlgebra.single (phi (blockGL (1, h))) 1 =
    MonoidAlgebra.single (phi (blockGL (1, h))) 1 * (y * rowAverage hd phi theta c)
  calc
    _ = y * (rowAverage hd phi theta c *
        MonoidAlgebra.single (phi (blockGL (1, h))) 1) := mul_assoc _ _ _
    _ = y * (MonoidAlgebra.single (phi (blockGL (1, h))) 1 *
        rowAverage hd phi theta c) := congrArg (y * ·) hE.eq
    _ = (y * MonoidAlgebra.single (phi (blockGL (1, h))) 1) *
        rowAverage hd phi theta c := (mul_assoc _ _ _).symm
    _ = (MonoidAlgebra.single (phi (blockGL (1, h))) 1 * y) *
        rowAverage hd phi theta c := congrArg (· * rowAverage hd phi theta c) (hdiag h).eq
    _ = _ := mul_assoc _ _ _

end Ambient
end FiniteBesselMirabolic
