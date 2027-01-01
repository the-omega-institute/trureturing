/- GID: D5/S3/Arith/Primes/WSS/ComplementaryDeterminant
   generality: G
   mirror-B: D5/B/S3/Arith/Primes/WSS/ComplementaryDeterminant
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: The complementary parity rational harmonic kernel is nonsingular on every finite positive index set by opposite signed diagonal dominance and exact quadratic separation. -/
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Arith.Primes.WSS.ComplementaryDeterminant
def J (u : ℕ) (opp : ℤ) : Finset ℤ :=
  (Finset.Icc (-(u:ℤ)+1) (u:ℤ)).filter fun j => j%2 = ((u:ℤ)+opp)%2
theorem J_same_step (u : ℕ) :
    J (u+2) 0 = insert (-(u:ℤ)) (insert ((u:ℤ)+2) (J u 0)) := by
  ext j
  simp only [J,Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Nat.cast_add,Nat.cast_ofNat]
  omega
theorem J_opp_step (u : ℕ) :
    J (u+2) 1 = insert (-(u:ℤ)-1) (insert ((u:ℤ)+1) (J u 1)) := by
  ext j
  simp only [J,Finset.mem_filter,Finset.mem_Icc,Finset.mem_insert,Nat.cast_add,Nat.cast_ofNat]
  omega
def S (u : ℕ) (eta : ℚ) (opp : ℤ) (ell : ℕ) : ℚ :=
  ∑ j ∈ J u opp, (|((j:ℤ):ℚ)-eta|^ell)⁻¹
def D (u : ℕ) (ell : ℕ) : ℚ := S u (1/3) 0 ell - S u (2/5) 1 ell
theorem S_same_step (u ell : ℕ) :
    S (u+2) (1/3) 0 ell =
      S u (1/3) 0 ell + (((u:ℚ)+1/3)^ell)⁻¹ + (((u:ℚ)+5/3)^ell)⁻¹ := by
  unfold S
  rw [J_same_step,Finset.sum_insert,Finset.sum_insert]
  · push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℚ) u] : -(u:ℚ)-1/3≤0),abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℚ) u] : 0≤(u:ℚ)+2-1/3)]
    ring_nf
  · simp [J]
  · simp [J]
    omega
theorem S_opp_step (u ell : ℕ) :
    S (u+2) (2/5) 1 ell =
      S u (2/5) 1 ell + (((u:ℚ)+7/5)^ell)⁻¹ + (((u:ℚ)+3/5)^ell)⁻¹ := by
  unfold S
  rw [J_opp_step,Finset.sum_insert,Finset.sum_insert]
  · push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℚ) u] : -(u:ℚ)-1-2/5≤0),
      abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℚ) u] : 0≤(u:ℚ)+1-2/5)]
    ring_nf
  · simp [J]
  · simp [J]; omega
theorem D_step_exact (u : ℕ) :
    D (u+2) 1-D u 1 =
      (2*(64/225:ℚ)*((u:ℚ)+1)) /
      ((((u:ℚ)+1)^2-4/9)*(((u:ℚ)+1)^2-4/25)) := by
  unfold D
  rw [S_same_step,S_opp_step]
  simp only [pow_one]
  have hu : (0:ℚ) ≤ u := by positivity
  have h1 : ((u:ℚ)+1)^2-4/9 ≠ 0 := by nlinarith
  have h2 : ((u:ℚ)+1)^2-4/25 ≠ 0 := by nlinarith
  have h3 : (u:ℚ)+1/3 ≠ 0 := by linarith
  have h4 : (u:ℚ)+5/3 ≠ 0 := by linarith
  have h5 : (u:ℚ)+7/5 ≠ 0 := by linarith
  have h6 : (u:ℚ)+3/5 ≠ 0 := by linarith
  have h7 : (105 + (u:ℚ)*628 + (u:ℚ)^2*1214 + (u:ℚ)^3*900 + (u:ℚ)^4*225) ≠ 0 := by positivity
  field_simp [h1,h2,h3,h4,h5,h6]
  ring_nf
  field_simp [h7]
  ring
def gapDen (u : ℚ) := (u+1)^2-1
theorem D_step_bounds (u : ℕ) (hu : 0<u) :
    0 < D (u+2) 1-D u 1 ∧
    D (u+2) 1-D u 1 < (32/225:ℚ)*(((u:ℚ)^2)⁻¹-(((u:ℚ)+2)^2)⁻¹) := by
  rw [D_step_exact]
  let x : ℚ := u
  have hx : 0<x := by dsimp [x]; exact_mod_cast hu
  change 0 < (2*(64/225)* (x+1))/(((x+1)^2-4/9)*((x+1)^2-4/25)) ∧ _
  have hL : 0 < (x+1)^2-1 := by nlinarith
  have hA : (x+1)^2-1 < (x+1)^2-4/9 := by linarith
  have hB : (x+1)^2-1 < (x+1)^2-4/25 := by linarith
  have hAp : 0 < (x+1)^2-4/9 := hL.trans hA
  have hBp : 0 < (x+1)^2-4/25 := hL.trans hB
  constructor
  · positivity
  · have hprod : ((x+1)^2-1)^2 < ((x+1)^2-4/9)*((x+1)^2-4/25) := by
      rw [pow_two]
      exact mul_lt_mul hA hB.le hL (le_of_lt hAp)
    have h := div_lt_div_of_pos_left (show 0 < 2*(64/225:ℚ)*(x+1) by positivity)
      (show 0 < ((x+1)^2-1)^2 by positivity) hprod
    apply h.trans_eq
    change (2*(64/225:ℚ)*(x+1))/((x+1)^2-1)^2 =
      (32/225:ℚ)*((x^2)⁻¹-((x+2)^2)⁻¹)
    have h1 : x ≠ 0 := ne_of_gt hx
    have h2 : x+2 ≠ 0 := by positivity
    have h3 : (x+1)^2-1 ≠ 0 := ne_of_gt hL
    field_simp [h1,h2,h3]
    ring
theorem D_same_parity_range (a n : ℕ) (ha : 0<a) :
    0 ≤ D (a+2*n) 1-D a 1 ∧
    D (a+2*n) 1-D a 1 ≤ (32/225:ℚ)*(((a:ℚ)^2)⁻¹-(((a:ℚ)+2*n)^2)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := D_step_bounds (a+2*n) (by omega)
    rw [show a+2*(n+1)=a+2*n+2 by omega]
    push_cast at hs ⊢
    constructor
    · linarith [ih.1,hs.1]
    · rw [show (a:ℚ)+2*(n+1)=(a:ℚ)+2*n+2 by ring]
      linarith [ih.2,hs.2]
theorem S_contains_zero_lower (u : ℕ) (eta : ℚ) (opp : ℤ)
    (hu : 0<u) (hp : ((u:ℤ)+opp)%2=0) :
    (|eta|^2)⁻¹ ≤ S u eta opp 2 := by
  have hj : (0:ℤ) ∈ J u opp := by
    simp [J,hp]
    omega
  have hh := Finset.single_le_sum (s:=J u opp) (f:=fun j => (|((j:ℤ):ℚ)-eta|^2)⁻¹)
    (fun i _ => by positivity) hj
  simpa [S,abs_neg] using hh
theorem B_odd_upper (k : ℕ) :
    S (2*k+3) (1/3) 0 2 ≤ 4-((2*(k:ℚ)+1))⁻¹ := by
  induction k with
  | zero =>
    have hJ : J 3 0 = {-1,1,3} := by ext j; simp [J]; omega
    norm_num [S,hJ]
  | succ k ih =>
    rw [show 2*(k+1)+3=(2*k+3)+2 by omega,S_same_step]
    push_cast
    let x : ℚ := 2*k+3
    have hx : 3≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℚ) k]
    have h1 : (x*(x-2))⁻¹ ≥ ((x+1/3)^2)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by nlinarith)).2
      nlinarith
    have h2 : (x*(x-2))⁻¹ ≥ ((x+5/3)^2)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by nlinarith)).2
      nlinarith
    have h3 : 2*(x*(x-2))⁻¹=(x-2)⁻¹-x⁻¹ := by
      have hx₁ : x≠0 := by linarith
      have hx₂ : x-2≠0 := by linarith
      field_simp [hx₁,hx₂]; ring
    have he1 : 2*(k:ℚ)+1=x-2 := by dsimp [x]; ring
    have he2 : 2*((k:ℚ)+1)+1=x := by dsimp [x]; ring
    rw [he1] at ih
    rw [he2]
    change S (2*k+3) (1/3) 0 2+((x+1/3)^2)⁻¹+((x+5/3)^2)⁻¹ ≤ _
    linarith
theorem A_even_upper (k : ℕ) :
    S (2*k+2) (2/5) 1 2 ≤ 5-((2*(k:ℚ)+1))⁻¹ := by
  induction k with
  | zero =>
    have hJ : J 2 1 = {-1,1} := by ext j; simp [J]; omega
    norm_num [S,hJ]
  | succ k ih =>
    rw [show 2*(k+1)+2=(2*k+2)+2 by omega,S_opp_step]
    push_cast
    let x : ℚ := 2*k+2
    have hx : 2≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℚ) k]
    have h1 : ((x-1)*(x+1))⁻¹ ≥ ((x+7/5)^2)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by nlinarith)).2
      nlinarith
    have h2 : ((x-1)*(x+1))⁻¹ ≥ ((x+3/5)^2)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by nlinarith)).2
      nlinarith
    have h3 : 2*((x-1)*(x+1))⁻¹=(x-1)⁻¹-(x+1)⁻¹ := by
      have hx₁ : x+1≠0 := by linarith
      have hx₂ : x-1≠0 := by linarith
      field_simp [hx₁,hx₂]; ring
    have he1 : 2*(k:ℚ)+1=x-1 := by dsimp [x]; ring
    have he2 : 2*((k:ℚ)+1)+1=x+1 := by dsimp [x]; ring
    rw [he1] at ih
    rw [he2]
    change S (2*k+2) (2/5) 1 2+((x+7/5)^2)⁻¹+((x+3/5)^2)⁻¹ ≤ _
    linarith
theorem odd_diagonal (u : ℕ) (hu : u%2=1) :
    D u 2 ≤ -9/4 := by
  have hA := S_contains_zero_lower u (2/5) 1 (by omega) (by omega)
  norm_num at hA
  have hB : S u (1/3) 0 2 ≤ 4 := by
    by_cases hu1 : u=1
    · subst u
      have hJ : J 1 0 = {1} := by ext j; simp [J]; omega
      norm_num [S,hJ]
    · obtain ⟨k,hk⟩ : ∃ k, u=2*k+3 := ⟨(u-3)/2,by omega⟩
      rw [hk]
      have hh := B_odd_upper k
      have hp : 0≤ (2*(k:ℚ)+1)⁻¹ := by positivity
      linarith
  unfold D
  linarith
theorem even_diagonal (u : ℕ) (hu : 0<u) (he : u%2=0) :
    4 ≤ D u 2 := by
  have hB := S_contains_zero_lower u (1/3) 0 hu (by omega)
  norm_num at hB
  have hA : S u (2/5) 1 2 ≤ 5 := by
    obtain ⟨k,hk⟩ : ∃ k, u=2*k+2 := ⟨(u-2)/2,by omega⟩
    rw [hk]
    have hh := A_even_upper k
    have hp : 0≤ (2*(k:ℚ)+1)⁻¹ := by positivity
    linarith
  unfold D
  linarith
def Qentry (a b : ℕ) : ℚ :=
    if a=b then D a 2/(a:ℚ) else 2*(D a 1-D b 1)/((b:ℚ)^2-(a:ℚ)^2)
theorem Qentry_sym (a b : ℕ) : Qentry a b = Qentry b a := by
  by_cases h : a=b
  · subst b; rfl
  · unfold Qentry
    rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
    rw [show (2:ℚ)*(D b 1-D a 1)=-(2*(D a 1-D b 1)) by ring,
        show (a:ℚ)^2-(b:ℚ)^2=-((b:ℚ)^2-(a:ℚ)^2) by ring,neg_div_neg_eq]
theorem Qentry_offdiag_ordered (a b : ℕ) (ha : 0<a) (hab : a<b)
    (hp : a%2=b%2) :
    |Qentry a b| ≤ (64/225:ℚ)/((a:ℚ)^2*(b:ℚ)^2) := by
  obtain ⟨n,hn⟩ : ∃ n, b=a+2*n := ⟨(b-a)/2,by omega⟩
  have hh := D_same_parity_range a n ha
  rw [←hn] at hh
  have hc : ((a:ℚ)+2*n)=(b:ℚ) := by exact_mod_cast hn.symm
  rw [hc] at hh
  have haR : (0:ℚ)<a := by exact_mod_cast ha
  have habR : (a:ℚ)<b := by exact_mod_cast hab
  have hbR : (0:ℚ)<b := haR.trans habR
  have hd : (0:ℚ)<(b:ℚ)^2-(a:ℚ)^2 := by nlinarith
  unfold Qentry
  rw [ite_eq_right (ne_of_lt hab),abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [hh.1]) (le_of_lt hd)),←neg_div]
  have hnum : -(2*(D a 1-D b 1)) ≤ (64/225:ℚ)*(((a:ℚ)^2)⁻¹-((b:ℚ)^2)⁻¹) := by linarith [hh.2]
  apply (div_le_div_of_nonneg_right hnum (le_of_lt hd)).trans_eq
  have hA : (a:ℚ)≠0 := ne_of_gt haR
  have hB : (b:ℚ)≠0 := ne_of_gt hbR
  field_simp [hA,hB,ne_of_gt hd]
theorem Qentry_offdiag (a b : ℕ) (ha : 0<a) (hb : 0<b) (hne : a≠b)
    (hp : a%2=b%2) : |Qentry a b| ≤ (64/225:ℚ)/((a:ℚ)^2*(b:ℚ)^2) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact Qentry_offdiag_ordered a b ha h hp
  · rw [Qentry_sym,mul_comm]
    exact Qentry_offdiag_ordered b a hb h hp.symm
theorem sum_inv_sq_range (n : ℕ) (hn : 0<n) :
    (∑ b∈Finset.range (n+1), (((b:ℚ)^2)⁻¹)) ≤ 2-(n:ℚ)⁻¹ := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n=0
    · subst n
      norm_num [Finset.sum_range_succ]
    · have hn0 : 0<n := Nat.pos_of_ne_zero h0
      have hnR : (0:ℚ)<n := by exact_mod_cast hn0
      have hh := ih hn0
      rw [Finset.sum_range_succ]
      push_cast
      have hden : (n:ℚ)*(n+1) ≤ ((n:ℚ)+1)^2 := by nlinarith
      have hi : (((n:ℚ)+1)^2)⁻¹ ≤ ((n:ℚ)*(n+1))⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).2 hden
      have he : ((n:ℚ)*(n+1))⁻¹=(n:ℚ)⁻¹-((n:ℚ)+1)⁻¹ := by
        have h1 : (n:ℚ)≠0 := ne_of_gt hnR
        have h2 : (n:ℚ)+1≠0 := by positivity
        field_simp [h1,h2]; ring
      linarith
theorem sum_inv_sq_finset (I : Finset ℕ) :
    (∑ b∈I, (((b:ℚ)^2)⁻¹)) ≤ 2 := by
  classical
  let N := I.sup id+1
  have hN : 0<N := by dsimp [N]; omega
  have hsub : I ⊆ Finset.range (N+1) := by
    intro b hb
    have hh := Finset.le_sup (f:=id) hb
    simp only [id_eq] at hh
    simp only [Finset.mem_range,N]
    omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun b : ℕ => (((b:ℚ)^2)⁻¹)) (by intro i hi hnot; positivity)
  have hh := sum_inv_sq_range N hN
  have hi : 0≤(N:ℚ)⁻¹ := by positivity
  linarith
theorem actual_row_dominance (I : Finset ℕ) (a : ℕ) (ha : 0<a)
    (hI : ∀ b∈I, 0<b ∧ b≠a ∧ b%2=a%2) :
    ∑ b∈I, |Qentry a b| < |Qentry a a| := by
  have haR : (0:ℚ)<a := by exact_mod_cast ha
  have hsum : ∑ b∈I, |Qentry a b| ≤
      ∑ b∈I, ((64/225:ℚ)/((a:ℚ)^2))*(((b:ℚ)^2)⁻¹) := by
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hb0,hba,hbp⟩ := hI b hb
    have hh := Qentry_offdiag a b ha hb0 hba.symm hbp.symm
    convert hh using 1
    ring
  rw [←Finset.mul_sum] at hsum
  have h1 := mul_le_mul_of_nonneg_left (sum_inv_sq_finset I) (show 0≤(64/225:ℚ)/(a:ℚ)^2 by positivity)
  have hdiag : (9/4:ℚ)/(a:ℚ) ≤ |Qentry a a| := by
    unfold Qentry
    rw [ite_eq_left rfl,abs_div,abs_of_pos haR]
    apply div_le_div_of_nonneg_right _ haR.le
    rcases Nat.mod_two_eq_zero_or_one a with hp|hp
    · have hh := even_diagonal a ha hp
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hh := odd_diagonal a hp
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hsmall : (64/225:ℚ)/(a:ℚ)^2*2 < (9/4:ℚ)/(a:ℚ) := by
    have hh : (1:ℚ)≤a := by exact_mod_cast ha
    have hh1 : (a:ℚ)≠0 := ne_of_gt haR
    apply (lt_div_iff₀ haR).2
    field_simp [hh1]
    nlinarith
  exact (hsum.trans h1).trans_lt (hsmall.trans_le hdiag)
def quad (I J : Finset ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ) : ℚ :=
  ∑ a∈I, ∑ b∈J, A a b*x a*x b
def off (A : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  if a=b then 0 else |A a b|
theorem off_sym (A : ℕ → ℕ → ℚ) (hs : ∀ a b, A a b=A b a) (a b : ℕ) :
    off A a b = off A b a := by
  unfold off
  by_cases h : a=b
  · subst b; rfl
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),hs]
theorem off_diag (A : ℕ → ℕ → ℚ) (a : ℕ) : off A a a = 0 := by simp [off]
theorem off_sum (I : Finset ℕ) (A : ℕ → ℕ → ℚ) (a : ℕ) (ha : a∈I) :
    ∑ b∈I, off A a b = ∑ b∈I.erase a, |A a b| := by
  rw [←Finset.sum_erase_add I (off A a) ha,off_diag,add_zero]
  apply Finset.sum_congr rfl
  intro b hb
  unfold off
  exact ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hb))
theorem quad_lower (I : Finset ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ)
    (hs : ∀ a b, A a b=A b a) :
    ∑ a∈I, (A a a-(∑ b∈I,off A a b))*x a^2 ≤ quad I I A x := by
  have hpoint (a b : ℕ) :
      (if a=b then A a a*x a^2 else 0) -
      (off A a b*x a^2/2 + off A a b*x b^2/2) ≤ A a b*x a*x b := by
    by_cases h : a=b
    · subst b
      simp [off]
      ring_nf
      rfl
    · rw [ite_eq_right h]
      simp only [off,ite_eq_right h]
      have h1 : -( |A a b| * ((x a)^2+(x b)^2)) ≤ 2*A a b*x a*x b := by
        have hsq1 := sq_nonneg (x a-x b)
        have hsq2 := sq_nonneg (x a+x b)
        have hA := abs_nonneg (A a b)
        by_cases hc : 0≤A a b
        · rw [abs_of_nonneg hc]
          have hh := mul_nonneg hc hsq2
          nlinarith
        · have hc' : A a b≤0 := le_of_not_ge hc
          rw [abs_of_nonpos hc']
          have hh := mul_nonneg (neg_nonneg.mpr hc') hsq1
          nlinarith
      linarith
  have hh := Finset.sum_le_sum (s:=I) (fun a _ =>
    Finset.sum_le_sum (s:=I) (fun b _ => hpoint a b))
  unfold quad
  apply le_trans _ hh
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have hswap : (∑ a∈I, ∑ b∈I,off A a b*x b^2/2) =
      ∑ a∈I, ∑ b∈I,off A a b*x a^2/2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [off_sym A hs b a]
  rw [hswap]
  have hdiag (a : ℕ) (ha : a∈I) :
      (∑ b∈I, if a=b then A a a*x a^2 else 0) = A a a*x a^2 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b hb hne; simp [Ne.symm hne]
    · intro hna; exact (hna ha).elim
  have hdiagSum : (∑ a∈I, ∑ b∈I, if a=b then A a a*x a^2 else 0) =
      ∑ a∈I,A a a*x a^2 := Finset.sum_congr rfl hdiag
  rw [hdiagSum]
  have hrow (a : ℕ) :
      ∑ b∈I,off A a b*x a^2/2 = (∑ b∈I,off A a b)*x a^2/2 := by
    rw [←Finset.sum_div,←Finset.sum_mul]
  simp_rw [hrow]
  simp only [sub_mul,Finset.sum_sub_distrib]
  rw [←Finset.sum_add_distrib]
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  ring
theorem quad_positive (I : Finset ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ)
    (hs : ∀ a b, A a b=A b a)
    (hd : ∀ a∈I, ∑ b∈I,off A a b < A a a)
    (hx : ∃ a∈I, x a≠0) : 0 < quad I I A x := by
  apply lt_of_lt_of_le _ (quad_lower I A x hs)
  obtain ⟨a,ha,hxa⟩ := hx
  have hpositive : 0 < (A a a-(∑ b∈I,off A a b))*x a^2 :=
    mul_pos (sub_pos.mpr (hd a ha)) (sq_pos_of_ne_zero hxa)
  exact hpositive.trans_le (Finset.single_le_sum (fun i hi => mul_nonneg (sub_nonneg.mpr (hd i hi).le) (sq_nonneg _)) ha)
theorem quad_swap (I J : Finset ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ)
    (hs : ∀ a b, A a b=A b a) : quad I J A x = quad J I A x := by
  unfold quad
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [hs b a]
  ring
theorem quad_neg (I J : Finset ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ) :
    quad I J (fun a b => -A a b) x = -quad I J A x := by
  simp [quad,neg_mul,Finset.sum_neg_distrib]
theorem quad_union (I E O : Finset ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ)
    (hd : Disjoint E O) : quad I (E∪O) A x = quad I E A x+quad I O A x := by
  simp [quad,Finset.sum_union hd,Finset.sum_add_distrib]
theorem quad_zero_of_zero (I : Finset ℕ) (A : ℕ → ℕ → ℚ) (x : ℕ → ℚ)
    (hx : ∀ a∈I, x a=0) : quad I I A x=0 := by
  unfold quad
  apply Finset.sum_eq_zero
  intro a ha
  simp [hx a ha]
theorem quad_actual_even (I : Finset ℕ) (x : ℕ → ℚ)
    (hI : ∀ a∈I, 0<a ∧ a%2=0) (hx : ∃ a∈I, x a≠0) :
    0<quad I I Qentry x := by
  apply quad_positive I Qentry x Qentry_sym _ hx
  intro a ha
  rw [off_sum I Qentry a ha]
  have hh := actual_row_dominance (I.erase a) a (hI a ha).1 (by
    intro b hb
    obtain ⟨hbne,hbI⟩ := Finset.mem_erase.mp hb
    exact ⟨(hI b hbI).1,hbne,by rw [(hI b hbI).2,(hI a ha).2]⟩)
  have hp : 0≤Qentry a a := by
    unfold Qentry
    rw [ite_eq_left rfl]
    have hd := even_diagonal a (hI a ha).1 (hI a ha).2
    exact div_nonneg (by linarith) (by positivity)
  simpa [abs_of_nonneg hp] using hh
theorem quad_actual_odd (I : Finset ℕ) (x : ℕ → ℚ)
    (hI : ∀ a∈I, 0<a ∧ a%2=1) (hx : ∃ a∈I, x a≠0) :
    quad I I Qentry x<0 := by
  have hp := quad_positive I (fun a b => -Qentry a b) x (by intro a b; rw [Qentry_sym]) (by
    intro a ha
    rw [off_sum I (fun a b => -Qentry a b) a ha]
    simp only [abs_neg]
    have hh := actual_row_dominance (I.erase a) a (hI a ha).1 (by
      intro b hb
      obtain ⟨hbne,hbI⟩ := Finset.mem_erase.mp hb
      exact ⟨(hI b hbI).1,hbne,by rw [(hI b hbI).2,(hI a ha).2]⟩)
    have hn : Qentry a a≤0 := by
      unfold Qentry
      rw [ite_eq_left rfl]
      have hd := odd_diagonal a (hI a ha).2
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simpa [abs_of_nonpos hn] using hh) hx
  rw [quad_neg] at hp
  linarith
theorem actual_kernel_trivial (I : Finset ℕ) (x : ℕ → ℚ)
    (hI : ∀ a∈I, 0<a)
    (hker : ∀ a∈I, ∑ b∈I, Qentry a b*x b=0) : ∀ a∈I,x a=0 := by
  let E := I.filter (fun a => a%2=0)
  let O := I.filter (fun a => a%2=1)
  have hEU : E ⊆ I := Finset.filter_subset _ _
  have hOU : O ⊆ I := Finset.filter_subset _ _
  have hEO : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro a ha hb
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    omega
  have hU : E∪O=I := by
    ext a
    rcases Nat.mod_two_eq_zero_or_one a with h|h <;> simp [E,O,h]
  have hrow (J : Finset ℕ) (hJ : J⊆I) : quad J I Qentry x=0 := by
    unfold quad
    apply Finset.sum_eq_zero
    intro a ha
    calc
      _ = x a*(∑ b∈I,Qentry a b*x b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        ring
      _ = 0 := by rw [hker a (hJ ha),mul_zero]
  have hEqE := hrow E hEU
  have hEqO := hrow O hOU
  rw [←hU,quad_union E E O Qentry x hEO] at hEqE
  rw [←hU,quad_union O E O Qentry x hEO] at hEqO
  have hcross := quad_swap E O Qentry x Qentry_sym
  have hEq : quad E E Qentry x=quad O O Qentry x := by linarith
  have hEven : ∀ a∈E, 0<a ∧ a%2=0 := by
    intro a ha
    exact ⟨hI a (hEU ha),(Finset.mem_filter.mp ha).2⟩
  have hOdd : ∀ a∈O, 0<a ∧ a%2=1 := by
    intro a ha
    exact ⟨hI a (hOU ha),(Finset.mem_filter.mp ha).2⟩
  have hNE : 0≤quad E E Qentry x := by
    by_cases hx : ∃ a∈E,x a≠0
    · exact (quad_actual_even E x hEven hx).le
    · push Not at hx
      rw [quad_zero_of_zero E Qentry x hx]
  have hNO : quad O O Qentry x≤0 := by
    by_cases hx : ∃ a∈O,x a≠0
    · exact (quad_actual_odd O x hOdd hx).le
    · push Not at hx
      rw [quad_zero_of_zero O Qentry x hx]
  intro a ha
  by_contra hxa
  rw [←hU,Finset.mem_union] at ha
  rcases ha with he|ho
  · have hp := quad_actual_even E x hEven ⟨a,he,hxa⟩
    linarith
  · have hp := quad_actual_odd O x hOdd ⟨a,ho,hxa⟩
    linarith
def companionMatrix (I : Finset ℕ) : Matrix I I ℚ := fun a b =>
    if a=b then D a 2 else 2*(a:ℚ)*(D a 1-D b 1)/((b:ℚ)^2-(a:ℚ)^2)
theorem companion_entry_normalize (I : Finset ℕ) (a b : I) (ha : 0<a.val) :
    companionMatrix I a b = (a.val:ℚ)*Qentry a b := by
  unfold companionMatrix Qentry
  by_cases h : a=b
  · subst b
    simp
    have haR : (a.val:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
    field_simp
  · have h' : a.val≠b.val := fun hv => h (Subtype.ext hv)
    rw [ite_eq_right h,ite_eq_right h']
    ring
theorem actual_companion_nonsingular (I : Finset ℕ)
    (hI : ∀ a∈I, 0<a) : (companionMatrix I).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det (companionMatrix I)).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hv
  let y : ℕ → ℚ := fun b => if h:b∈I then v ⟨b,h⟩-w ⟨b,h⟩ else 0
  have hym : ∀ a∈I, ∑ b∈I,Qentry a b*y b=0 := by
    intro a ha
    let a' : I := ⟨a,ha⟩
    have hsub : (companionMatrix I).mulVec (v-w) = 0 := by
      rw [Matrix.mulVec_sub,hv,sub_self]
    have hrow := congrFun hsub a'
    simp only [Matrix.mulVec, dotProduct,Pi.sub_apply,Pi.zero_apply] at hrow
    simp_rw [companion_entry_normalize I a' _ (hI a ha)] at hrow
    have hy (b : I) : v b-w b=y b.val := by simp [y,b.property]
    simp_rw [hy,mul_assoc,←Finset.mul_sum] at hrow
    change (a:ℚ)*(∑ b:I,Qentry a b.val*y b.val)=0 at hrow
    have hsum := Finset.sum_coe_sort I (fun b => Qentry a b*y b)
    rw [hsum] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (by exact_mod_cast (Nat.ne_of_gt (hI a ha)))
  have hy0 := actual_kernel_trivial I y hI hym
  funext a
  have ht := hy0 a.val a.property
  simpa [y,a.property,sub_eq_zero] using ht
end D5.S3.Arith.Primes.WSS.ComplementaryDeterminant
