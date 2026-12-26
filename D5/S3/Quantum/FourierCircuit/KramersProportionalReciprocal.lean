/- GID: D5/S3/Quantum/FourierCircuit/KramersProportionalReciprocal
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/KramersProportionalReciprocal
   mirror-E: none(waiver:proportional-rowwise-reciprocal-obstruction)
   anchors: []
   utility: none
   digest: Exact normalized proportional reciprocal branch excludes independent profiles by collinearity and unit-coordinate correlations. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Literal proportional reciprocal coordinate obstructions. -/
noncomputable section
namespace D5.S3.Quantum.FourierCircuit.KramersProportionalReciprocal

private def sum3 (x : Fin 3 → ℝ) := x 0+x 1+x 2
private def dot3 (x y : Fin 3 → ℝ) := x 0*y 0+x 1*y 1+x 2*y 2
private def cyc (x : Fin 3 → ℝ) := x 0*x 1+x 1*x 2+x 2*x 0
def lineDet (x y : Fin 3 → ℝ) :=
  (x 1-x 0)*(y 2-y 0)-(x 2-x 0)*(y 1-y 0)

theorem affine_line (r v : Fin 3 → ℝ)
    (hr : r 0≠r 1) (h : lineDet r v=0) :
    ∃ A B : ℝ,∀ i,v i=A+B*r i := by
  let B : ℝ := (v 1-v 0)/(r 1-r 0)
  let A : ℝ := v 0-B*r 0
  have he : B*(r 1-r 0)=v 1-v 0 := by
    dsimp [B]
    field_simp [sub_ne_zero.mpr (Ne.symm hr)]
  refine ⟨A,B,?_⟩
  intro i
  fin_cases i
  · dsimp [A]; ring
  · dsimp [A]; linear_combination -he
  · have hh : (r 1-r 0)*(v 2-(A+B*r 2))=0 := by
      unfold lineDet at h
      dsimp [A]
      linear_combination h-(r 2-r 0)*he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm hr)))

private theorem line_const (a b v : Fin 3 → ℝ)
    (hab : lineDet a b≠0) (ha : lineDet a v=0) (hb : lineDet b v=0) :
    ∀ i,v i=v 0 := by
  have h1 : lineDet a b*(v 1-v 0)=0 := by
    unfold lineDet at *
    linear_combination (b 1-b 0)*ha-(a 1-a 0)*hb
  have h2 : lineDet a b*(v 2-v 0)=0 := by
    unfold lineDet at *
    linear_combination (b 2-b 0)*ha-(a 2-a 0)*hb
  have e1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hab)
  have e2 := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hab)
  intro i
  fin_cases i <;> first | rfl | exact e1 | exact e2

private theorem reciprocal_line_nonzero (q : Fin 3 → ℝ) (hn : ∀ i,q i≠0)
    (hd : ∀ i j,i≠j → q i≠q j) :
    lineDet q (fun i=>1/q i)≠0 := by
  intro h
  have he : lineDet q (fun i=>1/q i)*(q 0*q 1*q 2)=
      (q 1-q 0)*(q 2-q 0)*(q 2-q 1) := by
    unfold lineDet
    field_simp [hn 0,hn 1,hn 2] <;> ring
  rw [h,zero_mul] at he
  have hh : (q 1-q 0)*(q 2-q 0)*(q 2-q 1)=0 := he.symm
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hd 1 0 (by decide)))
    (sub_ne_zero.mpr (hd 2 0 (by decide)))) (sub_ne_zero.mpr (hd 2 1 (by decide)))) hh

private theorem square_line_nonzero (q : Fin 3 → ℝ)
    (hd : ∀ i j,i≠j → q i≠q j) :
    lineDet (fun i=>q i^2) q≠0 := by
  intro h
  unfold lineDet at h
  have hh : (q 1-q 0)*(q 2-q 0)*(q 1-q 2)=0 := by linear_combination h
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hd 1 0 (by decide)))
    (sub_ne_zero.mpr (hd 2 0 (by decide)))) (sub_ne_zero.mpr (hd 1 2 (by decide)))) hh

/-- The actual scalar and imaginary-coordinate line equations for
a proportional reciprocal pair of ratio c, with c squared unequal
to one, force the three axial components to vanish. Here rho is
the distinct nonzero ratio y/x. These are exactly the normalized
scalar formulas in the radical-free rowwise commuting chart. A
vanishing axial component gives the already-excluded common
perpendicular complex field in the independent branch. -/
theorem actual_proportional_nonunit_ratio_axial_zero
    (rho v : Fin 3 → ℝ) (c : ℝ) (hc : c≠0) (hc2 : c^2≠1)
    (hn : ∀ i,rho i≠0) (hd : ∀ i j,i≠j → rho i≠rho j)
    (hU : lineDet (fun i=>c/(2*rho i)+(1/c-c)*rho i/2) v=0)
    (hW : lineDet (fun i=>1/(2*rho i)+(1-1/c^2)*rho i/2)
      (fun i=>v i/c)=0)
    (hV : lineDet (fun i=>c/(2*rho i^2)-(1/c+c)/2)
      (fun i=>v i/rho i)=0) : ∀ i,v i=0 := by
  let inv : Fin 3 → ℝ := fun i=>1/rho i
  have hUeq : lineDet (fun i=>c/(2*rho i)+(1/c-c)*rho i/2) v =
      (c/2)*lineDet inv v+((1/c-c)/2)*lineDet rho v := by
    unfold lineDet; dsimp [inv]
    field_simp [hc,hn 0,hn 1,hn 2] <;> ring
  have hWeq : lineDet (fun i=>1/(2*rho i)+(1-1/c^2)*rho i/2)
      (fun i=>v i/c) =
      ((1/2:ℝ)*lineDet inv v+((1-1/c^2)/2)*lineDet rho v)/c := by
    unfold lineDet; dsimp [inv]
    field_simp [hc,hn 0,hn 1,hn 2] <;> ring
  have hU' : (c/2)*lineDet inv v+((1/c-c)/2)*lineDet rho v=0 := hUeq.symm.trans hU
  have hW' : (1/2:ℝ)*lineDet inv v+((1-1/c^2)/2)*lineDet rho v=0 := by
    have he := hWeq.symm.trans hW
    simpa using (div_eq_iff hc).mp he
  have hdet : (c/2)*((1-1/c^2)/2)-(1/2)*((1/c-c)/2)≠0 := by
    have he : (c/2)*((1-1/c^2)/2)-(1/2)*((1/c-c)/2)=(c^2-1)/(2*c) := by
      field_simp [hc] <;> ring
    rw [he]
    exact div_ne_zero (sub_ne_zero.mpr hc2) (mul_ne_zero (by norm_num) hc)
  have hI : lineDet inv v=0 := by
    have hh : ((c/2)*((1-1/c^2)/2)-(1/2)*((1/c-c)/2))*lineDet inv v=0 := by
      linear_combination ((1-1/c^2)/2)*hU'-((1/c-c)/2)*hW'
    exact (mul_eq_zero.mp hh).resolve_left hdet
  have hR : lineDet rho v=0 := by
    have hh : ((c/2)*((1-1/c^2)/2)-(1/2)*((1/c-c)/2))*lineDet rho v=0 := by
      linear_combination (c/2)*hW'-(1/2)*hU'
    exact (mul_eq_zero.mp hh).resolve_left hdet
  have hv := line_const rho inv v (reciprocal_line_nonzero rho hn hd) hR hI
  have hv0 : v 0=0 := by
    have hEq : lineDet (fun i=>c/(2*rho i^2)-(1/c+c)/2)
        (fun i=>v i/rho i)=((c/2)*v 0)*lineDet (fun i=>(inv i)^2) inv := by
      unfold lineDet
      dsimp [inv]
      rw [hv 1,hv 2]
      field_simp [hc,hn 0,hn 1,hn 2] <;> ring
    have hL := hEq.symm.trans hV
    have hinv : ∀ i j,i≠j → inv i≠inv j := by
      intro i j hij h
      dsimp [inv] at h
      field_simp [hn i,hn j] at h
      exact (hd i j hij) h.symm
    have hl := (mul_eq_zero.mp hL).resolve_right (square_line_nonzero inv hinv)
    exact (mul_eq_zero.mp hl).resolve_left (div_ne_zero hc (by norm_num))
  intro i
  exact (hv i).trans hv0

private theorem zero_sum_projection (x T : Fin 3 → ℝ)
    (hx : sum3 x=0) (hT : sum3 T=0) (hd : dot3 x T=0) :
    ∀ i,3*(dot3 T T*x i^2+dot3 x x*T i^2)=2*dot3 x x*dot3 T T := by
  have hx2 : x 2= -x 0-x 1 := by unfold sum3 at hx; linarith
  have hT2 : T 2= -T 0-T 1 := by unfold sum3 at hT; linarith
  unfold dot3 at hd
  rw [hx2,hT2] at hd
  intro i
  fin_cases i
  · change 3*(dot3 T T*x 0^2+dot3 x x*T 0^2)=2*dot3 x x*dot3 T T
    unfold dot3
    rw [hx2,hT2]
    linear_combination (2*x 0*T 0-2*x 0*T 1-2*x 1*T 0-4*x 1*T 1)*hd
  · change 3*(dot3 T T*x 1^2+dot3 x x*T 1^2)=2*dot3 x x*dot3 T T
    unfold dot3
    rw [hx2,hT2]
    linear_combination (-4*x 0*T 0-2*x 0*T 1-2*x 1*T 0+2*x 1*T 1)*hd
  · change 3*(dot3 T T*x 2^2+dot3 x x*T 2^2)=2*dot3 x x*dot3 T T
    unfold dot3
    rw [hx2,hT2]
    linear_combination (2*x 0*T 0+4*x 0*T 1+4*x 1*T 0+2*x 1*T 1)*hd

/-- In the actual c=±1 proportional reciprocal branch, the U and V
line equations, real cyclic correlation, reciprocal zero sums and
literal U unit norms force two reciprocal beta squares to agree.
This is exactly a repeated physical quaternionic profile through
the root, by the separately established equal-profile criterion. -/
theorem actual_proportional_unit_ratio_repeated_profile
    (x r v : Fin 3 → ℝ) (c : ℝ) (hc : c^2=1)
    (hx : ∀ i,x i≠0) (hr : ∀ i,r i≠0)
    (hd : ∀ i j,i≠j → r i≠r j)
    (hxsum : sum3 x=0) (hysum : sum3 (fun i=>c*x i/(2*r i))=0)
    (hU : lineDet r v=0)
    (hV : lineDet (fun i=>c*(2*r i^2-1)) (fun i=>2*c*r i*v i)=0)
    (hrealU : cyc r+cyc v=0)
    (hunit : ∀ i,r i^2+v i^2+(1/x i)^2=1) :
    ∃ i j : Fin 3,i≠j ∧ (x i)^2=(x j)^2 := by
  have hc0 : c≠0 := by intro hz; rw [hz] at hc; norm_num at hc
  obtain ⟨A,B,hv⟩ := affine_line r v (hd 0 1 (by decide)) hU
  have hA0 : A=0 := by
    have he : (4*c^2*A)*lineDet (fun i=>r i^2) r=0 := by
      unfold lineDet at hV ⊢
      dsimp only at hV ⊢
      rw [hv 0,hv 1,hv 2] at hV
      linear_combination hV
    have hfc := (mul_eq_zero.mp he).resolve_right (square_line_nonzero r hd)
    exact (mul_eq_zero.mp hfc).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hc0))
  have hv' (i : Fin 3) : v i=B*r i := by rw [hv i,hA0,zero_add]
  have hcyc : cyc r=0 := by
    unfold cyc at hrealU
    rw [hv' 0,hv' 1,hv' 2] at hrealU
    have he : (1+B^2)*cyc r=0 := by unfold cyc; linear_combination hrealU
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  let T : Fin 3 → ℝ := fun i=>1/r i
  have hTsum : sum3 T=0 := by
    unfold sum3 T
    field_simp [hr 0,hr 1,hr 2]
    unfold cyc at hcyc
    linear_combination hcyc
  have hdot : dot3 x T=0 := by
    have he : sum3 (fun i=>c*x i/(2*r i))=(c/2)*dot3 x T := by
      unfold sum3 dot3 T
      field_simp [hr 0,hr 1,hr 2] <;> ring
    have hh := he.symm.trans hysum
    exact (mul_eq_zero.mp hh).resolve_left (div_ne_zero hc0 (by norm_num))
  let NX := dot3 x x
  let NT := dot3 T T
  have hNT : 0<NT := by
    have h0 : 0<(1/r 0 : ℝ)^2 := sq_pos_of_ne_zero (one_div_ne_zero (hr 0))
    have h1 := sq_nonneg (1/r 1 : ℝ)
    have h2 := sq_nonneg (1/r 2 : ℝ)
    dsimp [NT,dot3,T]
    nlinarith
  have hp (i : Fin 3) :
      3*(NT*x i^2+NX*T i^2)=2*NX*NT := zero_sum_projection x T hxsum hTsum hdot i
  have hu (i : Fin 3) : (1+B^2)*x i^2+T i^2=x i^2*T i^2 := by
    have hh := hunit i
    rw [hv' i] at hh
    dsimp [T]
    field_simp [hx i,hr i] at hh ⊢
    nlinarith only [hh]
  have hquad (i : Fin 3) :
      (3*NT)*(x i^2)^2+
        (3*NX*(1+B^2)-3*NT-2*NX*NT)*(x i^2)+2*NX*NT=0 := by
    linear_combination 3*NX*hu i+(x i^2-1)*hp i
  by_contra! hne
  have h01 :
      3*NT*(x 0^2+x 1^2)+(3*NX*(1+B^2)-3*NT-2*NX*NT)=0 := by
    have he : (x 0^2-x 1^2)*(3*NT*(x 0^2+x 1^2)+
        (3*NX*(1+B^2)-3*NT-2*NX*NT))=0 := by
      linear_combination hquad 0-hquad 1
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hne 0 1 (by decide)))
  have h02 :
      3*NT*(x 0^2+x 2^2)+(3*NX*(1+B^2)-3*NT-2*NX*NT)=0 := by
    have he : (x 0^2-x 2^2)*(3*NT*(x 0^2+x 2^2)+
        (3*NX*(1+B^2)-3*NT-2*NX*NT))=0 := by
      linear_combination hquad 0-hquad 2
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hne 0 2 (by decide)))
  have he : (3*NT)*(x 1^2-x 2^2)=0 := by linear_combination h01-h02
  exact (hne 1 2 (by decide)) (sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (by positivity)))

#print axioms actual_proportional_nonunit_ratio_axial_zero
#print axioms actual_proportional_unit_ratio_repeated_profile
end D5.S3.Quantum.FourierCircuit.KramersProportionalReciprocal
end
