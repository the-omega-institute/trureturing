/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATScalarIntervalProducts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATScalarIntervalProducts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Build the two monic products on the positive and negative sample grids, prove the required nonvanishing conditions, and cancel their leading terms to obtain a numerator and a denominator of degree at most the magnitude bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarSignedInterval

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalProducts
open Finset Polynomial
open KleinOctantSATScalarSignedInterval (Separated)
set_option autoImplicit false

def offset {B : ℕ} (i : Fin B) : ℚ := i.val+1
def base (t : ℚ) := 1+t
noncomputable def nodes (B : ℕ) (t slope : ℚ) : ℚ[X] :=
  ∏ i : Fin B,(X-C (base t+slope*offset i))
noncomputable def numerator (B : ℕ) (t : ℚ) :=
  (X-C (base t))*(nodes B t t - nodes B t 1)
noncomputable def denominator (B : ℕ) (t : ℚ) :=
  nodes B t t + C t*nodes B t 1

private theorem monic (B : ℕ) (t slope : ℚ) : IsMonicOfDegree (nodes B t slope) B :=
  ⟨by simp only [nodes,natDegree_finsetProd_X_sub_C_eq_card,card_univ,Fintype.card_fin],
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)⟩

theorem degrees {B : ℕ} (hB : 0<B) (t : ℚ) :
    (numerator B t).natDegree≤B ∧ (denominator B t).natDegree≤B := by
  have diff := (monic B t t).natDegree_sub_lt hB.ne' (monic B t 1)
  constructor
  · unfold numerator
    exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C]; omega)
  · unfold denominator
    apply (natDegree_add_le _ _).trans
    exact max_le ((monic B t t).1.le) (natDegree_mul_le.trans (by simp [(monic B t 1).1]))

theorem eval_nodes (B : ℕ) (t slope u : ℚ) :
    (nodes B t slope).eval (base t+u)=∏ i : Fin B,(u-slope*offset i) := by
  simp [nodes,eval_prod]

theorem on_grid {B : ℕ} (t slope : ℚ) (j : Fin B) :
    (nodes B t slope).eval (base t+slope*offset j)=0 := by
  rw [eval_nodes]; exact prod_eq_zero (mem_univ j) (sub_self _)

theorem other_positive {B : ℕ} {t : ℚ} (sep : Separated B t) (j : Fin B) :
    (nodes B t t).eval (base t+offset j)≠0 := by
  rw [eval_nodes,prod_ne_zero_iff]; exact fun i _ => sub_ne_zero.mpr (sep j i)

theorem other_negative {B : ℕ} {t : ℚ} (sep : Separated B t) (j : Fin B) :
    (nodes B t 1).eval (base t+t*offset j)≠0 := by
  rw [eval_nodes,prod_ne_zero_iff]; intro i _
  rw [one_mul]; exact sub_ne_zero.mpr (sep i j).symm

theorem at_origin (B : ℕ) {t : ℚ} (nz : t≠0) (ordinary : t≠ -1) : (denominator B t).eval (base t)≠0 := by
  let u := ∏ i : Fin B,(-offset i)
  have un : u≠0 := by
    apply prod_ne_zero_iff.mpr
    intro i _; unfold offset; have := Nat.cast_nonneg (α:=ℚ) i.val; linarith
  have at_center (s : ℚ) : (nodes B t s).eval (base t)=s^B*u := by
    rw [←add_zero (base t),eval_nodes]
    simp only [zero_sub,←mul_neg,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,u]
  rw [denominator,eval_add,eval_mul,eval_C,at_center,at_center,one_pow,one_mul,←add_mul]
  apply mul_ne_zero _ un
  cases B with
  | zero => simp; intro eq; apply ordinary; linarith
  | succ n =>
    rw [pow_succ,←add_one_mul (t^n) t]
    apply mul_ne_zero _ nz
    intro eq
    exact ordinary (pow_eq_neg_one_iff.mp (show t^n= -1 by linarith)).1

end D5.S3.Geometry.AngularReadouts.KleinOctantSATScalarIntervalProducts
