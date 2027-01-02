/- GID: D5/S3/Arith/Binomial/CalderonRectangleInversion
   generality: G
   mirror-B: D5/B/S3/Arith/Binomial/CalderonRectangleInversion
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Actual shifted generalized-binomial kernel composition, Segre Mobius recurrence and literal Calderon Gaussian row and column rectangle inversion. -/
import D5.S3.Arith.Binomial.CalderonBarnesRectangle
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
open Finset
namespace D5.S3.Arith.Binomial.CalderonRectangleInversion

noncomputable def generalizedChoose (z:ℂ) (m:ℕ) : ℂ :=
  (∏ x∈range m, (z-(x:ℂ))) / (m.factorial:ℂ)

theorem generalizedChoose_zero (z:ℂ) : generalizedChoose z 0=1 := by simp [generalizedChoose]

theorem generalizedChoose_product (z:ℂ) (m n:ℕ) :
    generalizedChoose z m * generalizedChoose (z-(m:ℂ)) n =
      generalizedChoose z (m+n) * ((m+n).choose m:ℂ) := by
  unfold generalizedChoose
  rw [Finset.prod_range_add]
  have hp : (∏ x∈range n, (z-((m+x:ℕ):ℂ))) =
      ∏ x∈range n, (z-(m:ℂ)-(x:ℂ)) := by
    apply Finset.prod_congr rfl
    intro x hx
    push_cast
    ring
  rw [hp]
  have hf0 : (m.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hf1 : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hf2 : ((m+n).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (m+n)
  have hnat:=Nat.choose_mul_factorial_mul_factorial (n:=m+n) (k:=m) (by omega)
  rw [Nat.add_sub_cancel_left] at hnat
  have hcast: ((m+n).choose m:ℂ)*(m.factorial:ℂ)*(n.factorial:ℂ)=((m+n).factorial:ℂ):=by exact_mod_cast hnat
  field_simp
  rw [←hcast]
  ring

noncomputable def rowKernel (D:ℕ) (lam:ℕ→ℂ) (s:ℂ) (A j:ℕ) : ℂ :=
  s^(A-j) * ∏ y∈range D, generalizedChoose ((A:ℂ)+lam y) (A-j)

theorem rowKernel_diagonal (D:ℕ) (lam:ℕ→ℂ) (s:ℂ) (A:ℕ) :
    rowKernel D lam s A A=1 := by simp [rowKernel,generalizedChoose_zero]

theorem rowKernel_product (D:ℕ) (lam:ℕ→ℂ) (s:ℂ) (A j k:ℕ)
    (hkj:k≤j) (hjA:j≤A) :
    rowKernel D lam s A j * rowKernel D lam s j k =
      rowKernel D lam s A k * (((A-k).choose (A-j):ℂ)^D) := by
  unfold rowKernel
  have hm : A-j+(j-k)=A-k:=by omega
  have he : ∀ y:ℕ, ((A:ℂ)+lam y)-((A-j:ℕ):ℂ)=(j:ℂ)+lam y:=by
    intro y
    push_cast [Nat.cast_sub hjA]
    ring
  calc
    s^(A-j)*(∏ y∈range D,generalizedChoose ((A:ℂ)+lam y) (A-j)) *
        (s^(j-k)*(∏ y∈range D,generalizedChoose ((j:ℂ)+lam y) (j-k))) =
      (s^(A-j)*s^(j-k))*((∏ y∈range D,generalizedChoose ((A:ℂ)+lam y) (A-j)) *
        (∏ y∈range D,generalizedChoose ((j:ℂ)+lam y) (j-k))) := by ring
    _ = s^(A-k)*(∏ y∈range D,generalizedChoose ((A:ℂ)+lam y) (A-k)*
        ((A-k).choose (A-j):ℂ)) := by
      rw [←pow_add,hm,←Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro y hy
      rw [←he y,generalizedChoose_product,hm]
    _ = _ := by rw [Finset.prod_mul_distrib];simp;ring

def mu (d:ℕ) (n:ℕ) : ℤ :=
  if _h:n=0 then 1 else -∑ r:Fin n, ((n.choose r:ℕ):ℤ)^d * mu d r
termination_by n
decreasing_by exact r.isLt

theorem mu_zero (d:ℕ) : mu d 0=1 := by rw [mu];simp

theorem mu_recurrence (d n:ℕ) (hn:0<n) :
    mu d n= -∑ r∈range n, ((n.choose r:ℕ):ℤ)^d*mu d r := by
  rw [mu,dite_eq_right (by omega : n≠0)]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ => ((n.choose r:ℕ):ℤ)^d*mu d r)]

theorem mu_convolution (d n:ℕ) :
    (∑ r∈range (n+1), ((n.choose r:ℕ):ℤ)^d*mu d r)=if n=0 then 1 else 0 := by
  by_cases h:n=0
  · subst n;simp [mu_zero]
  · rw [Finset.sum_range_succ,mu_recurrence d n (by omega),ite_eq_right h]
    simp

theorem rowKernel_inverse_sum (D:ℕ) (lam:ℕ→ℂ) (s:ℂ) (k m:ℕ) :
    (∑ r∈range (m+1), rowKernel D lam s (k+m) (k+r) *
      (((mu D r:ℤ):ℂ)*rowKernel D lam s (k+r) k)) = if m=0 then 1 else 0 := by
  calc
    _ = ∑ r∈range (m+1), rowKernel D lam s (k+m) k *
      (((m.choose r:ℕ):ℂ)^D*((mu D r:ℤ):ℂ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrm:r≤m:=by simpa using Finset.mem_range.mp hr
      rw [←mul_assoc,mul_comm (rowKernel D lam s (k+m) (k+r)) ((mu D r:ℤ):ℂ),
        mul_assoc,rowKernel_product D lam s _ _ _ (by omega) (by omega)]
      have h1:k+m-k=m:=by omega
      have h2:k+m-(k+r)=m-r:=by omega
      rw [h1,h2,Nat.choose_symm hrm]
      ring
    _ = rowKernel D lam s (k+m) k * ((∑ r∈range (m+1), ((m.choose r:ℕ):ℤ)^D*mu D r:ℤ):ℂ) := by
      push_cast
      rw [Finset.mul_sum]
    _ = _ := by
      rw [mu_convolution]
      by_cases hm:m=0
      · subst m;simp [rowKernel_diagonal]
      · simp [hm]


theorem rowKernel_inverse_left_sum (D:ℕ) (lam:ℕ→ℂ) (s:ℂ) (k m:ℕ) :
    (∑ r∈range (m+1), ((mu D (m-r):ℤ):ℂ) *
      (rowKernel D lam s (k+m) (k+r)*rowKernel D lam s (k+r) k)) = if m=0 then 1 else 0 := by
  calc
    _ = ∑ r∈range (m+1), rowKernel D lam s (k+m) k *
      (((m.choose (m-r):ℕ):ℂ)^D*((mu D (m-r):ℤ):ℂ)) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrm:r≤m:=by simpa using Finset.mem_range.mp hr
      rw [rowKernel_product D lam s _ _ _ (by omega) (by omega)]
      have h1:k+m-k=m:=by omega
      have h2:k+m-(k+r)=m-r:=by omega
      rw [h1,h2]
      ring
    _ = ∑ r∈range (m+1), rowKernel D lam s (k+m) k *
      (((m.choose r:ℕ):ℂ)^D*((mu D r:ℤ):ℂ)) := by
      simpa using (Finset.sum_range_reflect
        (fun r=>rowKernel D lam s (k+m) k * (((m.choose r:ℕ):ℂ)^D*((mu D r:ℤ):ℂ))) (m+1))
    _ = rowKernel D lam s (k+m) k * ((∑ r∈range (m+1), ((m.choose r:ℕ):ℤ)^D*mu D r:ℤ):ℂ) := by
      push_cast
      rw [Finset.mul_sum]
    _ = _ := by
      rw [mu_convolution]
      by_cases hm:m=0
      · subst m;simp [rowKernel_diagonal]
      · simp [hm]

noncomputable def normalizedSource (A B C D:ℕ) : ℂ :=
  (∏ y∈range D,∏ x∈range C,
    (((A-C+x+1:ℕ):ℂ)+((B-D+y+1:ℕ):ℂ)*Complex.I)) /
  ((C.factorial:ℂ)^D*(D.factorial:ℂ)^C)

theorem row_falling_source (A C:ℕ) (hCA:C≤A) (lam:ℂ) :
    (∏ x∈range C, (((A:ℂ)+lam)-(x:ℂ)))=
      ∏ x∈range C, (((A-C+x+1:ℕ):ℂ)+lam) := by
  rw [←Finset.prod_range_reflect (fun x=>((A:ℂ)+lam)-(x:ℂ)) C]
  apply Finset.prod_congr rfl
  intro x hx
  have hxC:x<C:=Finset.mem_range.mp hx
  have he:A=(A-C+x+1)+(C-1-x):=by omega
  have hc:(A:ℂ)=((A-C+x+1:ℕ):ℂ)+((C-1-x:ℕ):ℂ):=by exact_mod_cast he
  rw [hc]
  ring

theorem actual_normalized_rowKernel (A B C D:ℕ) (hCA:C≤A) :
    rowKernel D (fun y=>((B-D+y+1:ℕ):ℂ)*Complex.I) (D.factorial:ℂ)⁻¹ A (A-C)
      = normalizedSource A B C D := by
  unfold rowKernel normalizedSource generalizedChoose
  have hm:A-(A-C)=C:=by omega
  rw [hm]
  simp_rw [row_falling_source A C hCA]
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,inv_pow]
  have h1:(C.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero C
  have h2:(D.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero D
  field_simp
  apply Finset.prod_congr rfl
  intro y hy
  apply Finset.prod_congr rfl
  intro x hx
  ring

theorem actual_rectangle_row_inverse (B D k m:ℕ) :
    (∑ r∈range (m+1), normalizedSource (k+m) B (m-r) D *
      (((mu D r:ℤ):ℂ)*normalizedSource (k+r) B r D))=if m=0 then 1 else 0 := by
  rw [←rowKernel_inverse_sum D (fun y=>((B-D+y+1:ℕ):ℂ)*Complex.I) (D.factorial:ℂ)⁻¹ k m]
  apply Finset.sum_congr rfl
  intro r hr
  have hrm:r≤m:=by simpa using Finset.mem_range.mp hr
  have h1:k+m-(m-r)=k+r:=by omega
  have h2:k+r-r=k:=by omega
  have he1:=actual_normalized_rowKernel (k+m) B (m-r) D (by omega)
  have he2:=actual_normalized_rowKernel (k+r) B r D (by omega)
  rw [h1] at he1
  rw [h2] at he2
  rw [he1,he2]

theorem actual_rectangle_row_inverse_left (B D k m:ℕ) :
    (∑ r∈range (m+1), ((mu D (m-r):ℤ):ℂ) *
      (normalizedSource (k+m) B (m-r) D*normalizedSource (k+r) B r D))=if m=0 then 1 else 0 := by
  rw [←rowKernel_inverse_left_sum D (fun y=>((B-D+y+1:ℕ):ℂ)*Complex.I) (D.factorial:ℂ)⁻¹ k m]
  apply Finset.sum_congr rfl
  intro r hr
  have hrm:r≤m:=by simpa using Finset.mem_range.mp hr
  have h1:k+m-(m-r)=k+r:=by omega
  have h2:k+r-r=k:=by omega
  have he1:=actual_normalized_rowKernel (k+m) B (m-r) D (by omega)
  have he2:=actual_normalized_rowKernel (k+r) B r D (by omega)
  rw [h1] at he1
  rw [h2] at he2
  rw [he1,he2]


theorem actual_normalized_colKernel (A B C D:ℕ) (hDB:D≤B) :
    rowKernel C (fun x=>-(((A-C+x+1:ℕ):ℂ)*Complex.I))
      (Complex.I^C*(C.factorial:ℂ)⁻¹) B (B-D) =
      normalizedSource A B C D := by
  unfold rowKernel normalizedSource generalizedChoose
  have hm:B-(B-D)=D:=by omega
  rw [hm]
  simp_rw [row_falling_source B D hDB]
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range]
  rw [mul_pow,inv_pow]
  have hswap :
      (∏ y∈range D,∏ x∈range C, (((A-C+x+1:ℕ):ℂ)+((B-D+y+1:ℕ):ℂ)*Complex.I)) =
      Complex.I^(C*D) * (∏ x∈range C,∏ y∈range D,
        (((B-D+y+1:ℕ):ℂ)-((A-C+x+1:ℕ):ℂ)*Complex.I)) := by
    rw [Finset.prod_comm]
    have hcell:∀ x y:ℕ, (((A-C+x+1:ℕ):ℂ)+((B-D+y+1:ℕ):ℂ)*Complex.I) =
       Complex.I*(((B-D+y+1:ℕ):ℂ)-((A-C+x+1:ℕ):ℂ)*Complex.I) := by
      intro x y
      calc
        _=Complex.I*((B-D+y+1:ℕ):ℂ)-Complex.I^2*((A-C+x+1:ℕ):ℂ):=by
          simp [Complex.I_sq];ring
        _=_:=by ring
    simp_rw [hcell,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
    rw [←pow_mul]
    ring
  rw [hswap,←pow_mul]
  have h1:(C.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero C
  have h2:(D.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero D
  field_simp
  apply Finset.prod_congr rfl
  intro x hx
  apply Finset.prod_congr rfl
  intro y hy
  ring

theorem actual_rectangle_col_inverse (A C k m:ℕ) :
    (∑ r∈range (m+1), normalizedSource A (k+m) C (m-r) *
      (((mu C r:ℤ):ℂ)*normalizedSource A (k+r) C r))=if m=0 then 1 else 0 := by
  rw [←rowKernel_inverse_sum C (fun x=>-(((A-C+x+1:ℕ):ℂ)*Complex.I))
    (Complex.I^C*(C.factorial:ℂ)⁻¹) k m]
  apply Finset.sum_congr rfl
  intro r hr
  have hrm:r≤m:=by simpa using Finset.mem_range.mp hr
  have h1:k+m-(m-r)=k+r:=by omega
  have h2:k+r-r=k:=by omega
  have he1:=actual_normalized_colKernel A (k+m) C (m-r) (by omega)
  have he2:=actual_normalized_colKernel A (k+r) C r (by omega)
  rw [h1] at he1
  rw [h2] at he2
  rw [he1,he2]

theorem actual_rectangle_col_inverse_left (A C k m:ℕ) :
    (∑ r∈range (m+1), ((mu C (m-r):ℤ):ℂ) *
      (normalizedSource A (k+m) C (m-r)*normalizedSource A (k+r) C r))=if m=0 then 1 else 0 := by
  rw [←rowKernel_inverse_left_sum C (fun x=>-(((A-C+x+1:ℕ):ℂ)*Complex.I))
    (Complex.I^C*(C.factorial:ℂ)⁻¹) k m]
  apply Finset.sum_congr rfl
  intro r hr
  have hrm:r≤m:=by simpa using Finset.mem_range.mp hr
  have h1:k+m-(m-r)=k+r:=by omega
  have h2:k+r-r=k:=by omega
  have he1:=actual_normalized_colKernel A (k+m) C (m-r) (by omega)
  have he2:=actual_normalized_colKernel A (k+r) C r (by omega)
  rw [h1] at he1
  rw [h2] at he2
  rw [he1,he2]


noncomputable def sourceNormalizer (C D:ℕ) : ℂ :=
  (∏ x∈range C,∏ y∈range D, (((x+1:ℕ):ℂ)+((y+1:ℕ):ℂ)*Complex.I)) /
    ((C.factorial:ℂ)^D*(D.factorial:ℂ)^C)

theorem normalized_eq_gaussian_source (A B C D:ℕ) :
    normalizedSource A B C D =
      D5.S3.Arith.Binomial.CalderonBarnesRectangle.gaussianSource A B C D * sourceNormalizer C D := by
  unfold normalizedSource sourceNormalizer D5.S3.Arith.Binomial.CalderonBarnesRectangle.gaussianSource
  have hden:(∏ x∈range C,∏ y∈range D, (((x+1:ℕ):ℂ)+((y+1:ℕ):ℂ)*Complex.I))≠0:=by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    exact (D5.S3.Arith.Binomial.CalderonBarnesRectangle.gaussianCell x y).ne_zero
  have h1:(C.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero C
  have h2:(D.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero D
  rw [Finset.prod_comm]
  field_simp
  simp only [mul_comm Complex.I]
  exact (mul_div_cancel_right₀ _ hden).symm

end D5.S3.Arith.Binomial.CalderonRectangleInversion
