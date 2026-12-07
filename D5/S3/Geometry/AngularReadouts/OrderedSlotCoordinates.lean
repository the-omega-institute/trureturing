/- GID: D5/S3/Geometry/AngularReadouts/OrderedSlotCoordinates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/OrderedSlotCoordinates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Restricting a visible coefficient row to one slot gives a rational transition between adjacent prefix coordinates of any prescribed width covering the cut ranks. -/
import D5.S3.Geometry.AngularReadouts.ShellProductRank
import D5.S3.Geometry.AngularReadouts.LinearSlotProgram

namespace D5.S3.Geometry.AngularReadouts.OrderedSlotCoordinates
open FreeSlotPolynomial OrderedSlotProgram
open scoped Matrix
set_option autoImplicit false

/-- Encode rows in at most d rational coordinates and reconstruct their original entries. -/
theorem coordinates {I J : Type} [Fintype I] [Fintype J] (a : Matrix I J ℚ) {d : ℕ}
    (width : a.rank ≤ d) : ∃ (q : Matrix J (Fin d) ℚ) (b : Matrix (Fin d) J ℚ), a*q*b=a := by
  classical
  obtain ⟨l,r,p,q,lr,pmq⟩ := ShellProductRank.split_rank a
  have one : (p*l)*(r*q)=1 := by rw [Matrix.mul_assoc,←Matrix.mul_assoc l,lr,←Matrix.mul_assoc,pmq]
  have undo : (r*q)*(p*l)=1 := mul_eq_one_comm.mp one
  let e := Fin.castLEEmb width
  let u : Matrix (Fin a.rank) (Fin d) ℚ := Matrix.of fun i j => if j=e i then 1 else 0
  have uu : u*u.transpose=1 := by
    ext i j
    simp [u,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  refine ⟨q*(p*l)*u,u.transpose*r,?_⟩
  calc
    _ = l*((r*q)*(p*l))*(u*u.transpose)*r := (congrArg (fun z : Matrix I J ℚ => z*(q*(p*l)*u)*(u.transpose*r)) lr.symm).trans (by simp only [Matrix.mul_assoc])
    _ = a := by rw [undo,uu,Matrix.mul_one,Matrix.mul_one,lr]

abbrev Word (n : ℕ) := Fin n → Name
variable {n d : ℕ} (coeff : Word n → ℚ) (e : Fin n ≃ Fin n)

def cut (t : Fin (n+1)) (j : Fin n) := decide ((e.symm j).val<t.val)

def table (t : Fin (n+1)) : Matrix (Word n) (Word n) ℚ :=
  Matrix.of fun l r => coeff (fun j => if cut e t j then l j else r j)

structure Factors (d : ℕ) where
  project : (t : Fin (n+1)) → Matrix (Word n) (Fin d) ℚ
  basis : (t : Fin (n+1)) → Matrix (Fin d) (Word n) ℚ
  recover : ∀ t, table coeff e t * project t * basis t = table coeff e t

noncomputable def factors (width : ∀ t, (table coeff e t).rank ≤ d) : Factors coeff e d := by
  choose q b h using fun t => coordinates _ (width t)
  exact ⟨q,b,h⟩

variable {coeff e} (f : Factors coeff e d)
noncomputable def row (t : Fin (n+1)) (w : Word n) := (table coeff e t * f.project t) w

noncomputable def transition (i : Fin n) (x : Name) : Sq d ℚ :=
  (f.basis i.castSucc).submatrix id (fun r => Function.update r (e i) x) * f.project i.succ

private theorem restrict_entry (i : Fin n) (w r : Word n) :
    table coeff e i.castSucc w (Function.update r (e i) (w (e i))) = table coeff e i.succ w r := by
  apply congrArg coeff
  funext j
  by_cases h : j=e i
  · subst j; simp [cut]
  · have ne : e.symm j ≠ i := fun eq => h ((e.apply_symm_apply j).symm.trans (congrArg e eq))
    have nv : (e.symm j).val ≠ i.val := fun eq => ne (Fin.ext eq)
    simp [cut,Function.update_of_ne h,le_iff_lt_or_eq,nv]

theorem advance (i : Fin n) (w : Word n) :
    row f i.castSucc w ᵥ* transition f i (w (e i)) = row f i.succ w := by
  unfold transition row
  rw [←Matrix.vecMul_vecMul]
  have restricted : (table coeff e i.castSucc*f.project i.castSucc) w ᵥ*
      (f.basis i.castSucc).submatrix id (fun r => Function.update r (e i) (w (e i))) =
      table coeff e i.succ w := by
    funext r
    change (table coeff e i.castSucc*f.project i.castSucc*f.basis i.castSucc) w
      (Function.update r (e i) (w (e i)))=_
    rw [f.recover,restrict_entry]
  rw [restricted]
  rfl

end D5.S3.Geometry.AngularReadouts.OrderedSlotCoordinates
