/- GID: D5/S3/Arith/Binomial/CalderonBarnesRectangle
   generality: G
   mirror-B: D5/B/S3/Arith/Binomial/CalderonBarnesRectangle
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Finite mixed corner product telescoping, actual Gaussian rectangle specialization and both literal source recurrences. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Units.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
open Finset
namespace D5.S3.Arith.Binomial.CalderonBarnesRectangle

def cell {G:Type*} [CommGroup G] (g:ℕ→ℕ→G) (x y:ℕ) : G :=
  g (x+1) y * g x (y+1) / (g (x+1) (y+1) * g x y)

def corner {G:Type*} [CommGroup G] (g:ℕ→ℕ→G) (a b C D:ℕ) : G :=
  g (a+C) b * g a (b+D) / (g (a+C) (b+D) * g a b)

def rectProd {G:Type*} [CommGroup G] (f:ℕ→ℕ→G) (a b C D:ℕ) : G :=
  ∏ x∈range C, ∏ y∈range D, f (a+x) (b+y)

theorem cross_cancel {G:Type*} [CommGroup G] (A B C D E F:G) :
    (A*B/(C*D))*(C*E/(F*B))=A*E/(F*D) := by
  rw [div_mul_div_comm]
  have hn:(A*B)*(C*E)=(A*E)*(B*C):=by ac_rfl
  have hd:(C*D)*(F*B)=(F*D)*(B*C):=by ac_rfl
  rw [hn,hd,mul_div_mul_right_eq_div]

theorem column_telescope {G:Type*} [CommGroup G] (g:ℕ→ℕ→G) (a b D:ℕ) :
    (∏ y∈range D, cell g a (b+y))=corner g a b 1 D := by
  induction D with
  | zero => simp [corner]
  | succ D ih =>
    rw [Finset.prod_range_succ,ih]
    simpa [corner,cell,Nat.add_assoc] using
      (cross_cancel (g (a+1) b) (g a (b+D)) (g (a+1) (b+D)) (g a b)
        (g a (b+D+1)) (g (a+1) (b+D+1)))

theorem mixed_telescope {G:Type*} [CommGroup G] (g:ℕ→ℕ→G) (a b C D:ℕ) :
    rectProd (cell g) a b C D=corner g a b C D := by
  induction C with
  | zero => simp [rectProd,corner,mul_comm]
  | succ C ih =>
    rw [rectProd,Finset.prod_range_succ,←rectProd,ih,column_telescope]
    simpa [corner,Nat.add_assoc,mul_comm] using
      (cross_cancel (g a (b+D)) (g (a+C) b) (g (a+C) (b+D)) (g a b)
        (g (a+C+1) b) (g (a+C+1) (b+D)))

def unitSource {G:Type*} [CommGroup G] (f:ℕ→ℕ→G) (A B C D:ℕ) : G :=
  rectProd f (A-C) (B-D) C D / rectProd f 0 0 C D

def barnesRatio {G:Type*} [CommGroup G] (g:ℕ→ℕ→G) (A B C D:ℕ) : G :=
  corner g (A-C) (B-D) C D / corner g 0 0 C D

theorem exact_ratio {G:Type*} [CommGroup G] (g f:ℕ→ℕ→G)
    (h:∀ x y,cell g x y=f x y) (A B C D:ℕ) :
    barnesRatio g A B C D=unitSource f A B C D := by
  have he:cell g=f:=by funext x y;exact h x y
  unfold barnesRatio unitSource
  rw [←mixed_telescope g,←mixed_telescope g,he]

theorem barnes_eight_factors {G:Type*} [CommGroup G] (g:ℕ→ℕ→G)
    (A B C D:ℕ) (hCA:C≤A) (hDB:D≤B) :
    barnesRatio g A B C D=
      (g A (B-D)*g (A-C) B*g C D*g 0 0)/
      (g A B*g (A-C) (B-D)*g C 0*g 0 D) := by
  unfold barnesRatio corner
  rw [Nat.sub_add_cancel hCA,Nat.sub_add_cancel hDB]
  simp only [zero_add]
  simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

theorem unitSource_col_succ {G:Type*} [CommGroup G] (f:ℕ→ℕ→G)
    (A B C D:ℕ) (hCA:C+1≤A) :
    unitSource f A B (C+1) D / unitSource f A B C D =
      (∏ y∈range D, f (A-(C+1)) (B-D+y))/
      (∏ y∈range D, f C y) := by
  unfold unitSource rectProd
  rw [Finset.prod_range_succ']
  rw [Finset.prod_range_succ]
  have he:∀ x:ℕ,A-(C+1)+(x+1)=A-C+x:=by intro x;omega
  simp only [he,add_zero,zero_add]
  simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]

theorem unitSource_row_succ {G:Type*} [CommGroup G] (f:ℕ→ℕ→G)
    (A B C D:ℕ) (hDB:D+1≤B) :
    unitSource f A B C (D+1) / unitSource f A B C D =
      (∏ x∈range C, f (A-C+x) (B-(D+1)))/
      (∏ x∈range C, f x D) := by
  unfold unitSource rectProd
  have he:∀ y:ℕ,B-(D+1)+(y+1)=B-D+y:=by intro y;omega
  have hn:(∏ x∈range C,∏ y∈range (D+1), f (A-C+x) (B-(D+1)+y)) =
      (∏ x∈range C,∏ y∈range D, f (A-C+x) (B-D+y))*
      (∏ x∈range C, f (A-C+x) (B-(D+1))):=by
    simp_rw [Finset.prod_range_succ',he,add_zero]
    rw [Finset.prod_mul_distrib]
  have hd:(∏ x∈range C,∏ y∈range (D+1), f (0+x) (0+y)) =
      (∏ x∈range C,∏ y∈range D, f x y)*(∏ x∈range C, f x D):=by
    simp_rw [Finset.prod_range_succ,zero_add]
    rw [Finset.prod_mul_distrib]
  rw [hn,hd]
  simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]


noncomputable def gaussianCell (x y:ℕ) : ℂˣ :=
  Units.mk0 (((x+1:ℕ):ℂ)+((y+1:ℕ):ℂ)*Complex.I) (by
    intro h
    have hre:((x+1:ℕ):ℝ)=0:=by simpa using congrArg Complex.re h
    exact (ne_of_gt (by exact_mod_cast Nat.succ_pos x : (0:ℝ)<((x+1:ℕ):ℝ))) hre)

noncomputable def gaussianSource (A B C D:ℕ) : ℂ :=
  (∏ x∈range C, ∏ y∈range D,
    (((A-C+x+1:ℕ):ℂ)+((B-D+y+1:ℕ):ℂ)*Complex.I)) /
  (∏ x∈range C, ∏ y∈range D,
    (((x+1:ℕ):ℂ)+((y+1:ℕ):ℂ)*Complex.I))

theorem gaussian_unit_source (A B C D:ℕ) :
    ((unitSource gaussianCell A B C D : ℂˣ):ℂ)=gaussianSource A B C D := by
  simp [unitSource,rectProd,gaussianCell,gaussianSource,Units.val_div_eq_div_val]

theorem gaussian_barnes_exact (g:ℕ→ℕ→ℂˣ)
    (h:∀ x y,cell g x y=gaussianCell x y) (A B C D:ℕ) :
    ((barnesRatio g A B C D:ℂˣ):ℂ)=gaussianSource A B C D := by
  rw [exact_ratio g gaussianCell h,gaussian_unit_source]


theorem gaussian_source_col_succ (A B C D:ℕ) (hCA:C+1≤A) :
    gaussianSource A B (C+1) D / gaussianSource A B C D =
      (∏ y∈range D, (((A-(C+1)+1:ℕ):ℂ)+((B-D+y+1:ℕ):ℂ)*Complex.I)) /
      (∏ y∈range D, (((C+1:ℕ):ℂ)+((y+1:ℕ):ℂ)*Complex.I)) := by
  have h:=congrArg (fun u:ℂˣ=>(u:ℂ)) (unitSource_col_succ gaussianCell A B C D hCA)
  simpa [gaussian_unit_source,gaussianCell,Units.val_div_eq_div_val] using h

theorem gaussian_source_row_succ (A B C D:ℕ) (hDB:D+1≤B) :
    gaussianSource A B C (D+1) / gaussianSource A B C D =
      (∏ x∈range C, (((A-C+x+1:ℕ):ℂ)+((B-(D+1)+1:ℕ):ℂ)*Complex.I)) /
      (∏ x∈range C, (((x+1:ℕ):ℂ)+((D+1:ℕ):ℂ)*Complex.I)) := by
  have h:=congrArg (fun u:ℂˣ=>(u:ℂ)) (unitSource_row_succ gaussianCell A B C D hDB)
  simpa [gaussian_unit_source,gaussianCell,Units.val_div_eq_div_val] using h

theorem gaussian_source_zero_left (A B D:ℕ) : gaussianSource A B 0 D=1 := by
  simp [gaussianSource]

theorem gaussian_source_zero_right (A B C:ℕ) : gaussianSource A B C 0=1 := by
  simp [gaussianSource]

theorem gaussian_barnes_eight (g:ℕ→ℕ→ℂˣ)
    (h:∀ x y,cell g x y=gaussianCell x y) (A B C D:ℕ)
    (hCA:C≤A) (hDB:D≤B) :
    gaussianSource A B C D=
      (((g A (B-D)*g (A-C) B*g C D*g 0 0)/
        (g A B*g (A-C) (B-D)*g C 0*g 0 D):ℂˣ):ℂ) := by
  rw [←barnes_eight_factors g A B C D hCA hDB]
  exact (gaussian_barnes_exact g h A B C D).symm

end D5.S3.Arith.Binomial.CalderonBarnesRectangle
