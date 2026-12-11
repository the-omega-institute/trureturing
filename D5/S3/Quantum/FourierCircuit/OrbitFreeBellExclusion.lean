/- GID: D5/S3/Quantum/FourierCircuit/OrbitFreeBellExclusion
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/OrbitFreeBellExclusion
   mirror-E: none(waiver:physical-cyclic-arrowhead-raw-site-energy-bound)
   anchors: []
   utility: none
   digest: Original unit diagonals in an arbitrary real orthogonal site frame bound the shear below the rank-two Bell gate without assuming a cyclic row orbit. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.FourierCircuit.OrbitFreeBellExclusion
noncomputable section

set_option maxHeartbeats 350000
set_option maxRecDepth 2000

def L (δ x y z : ℝ) : ℝ := -3/2*x + δ*(y-z)

theorem spectral_identity (δ m x d e f n : ℝ)
    (hz : d+e+f=0) (hn : d^2+e^2+f^2=n) (hp : 0 < n)
    (h0 : L δ (2*m*d+d^2-n/3) (2*m*e+e^2-n/3) (2*m*f+f^2-n/3) + 2*x*(e-f)=0)
    (h1 : L δ (2*m*e+e^2-n/3) (2*m*f+f^2-n/3) (2*m*d+d^2-n/3) + 2*x*(f-d)=0)
    (h2 : L δ (2*m*f+f^2-n/3) (2*m*d+d^2-n/3) (2*m*e+e^2-n/3) + 2*x*(d-e)=0) :
    let l := 9/4+3*δ^2
    l^2*n/6 = (2*m*l+6*δ*x)^2 + 27*x^2 := by
  dsimp [L] at h0 h1 h2
  dsimp
  let l := (9/4 : ℝ)+3*δ^2
  let w := 2*m*l+6*δ*x
  change l^2*n/6 = w^2 + 27*x^2
  have hh : (d^2-n/3)+(e^2-n/3)+(f^2-n/3)=0 := by linarith
  have hq : (2*m*d+d^2-n/3)+(2*m*e+e^2-n/3)+(2*m*f+f^2-n/3)=0 := by
    linear_combination hh + (2*m)*hz
  have hd : l * (d^2-n/3) = -w*d+3*x*(e-f) := by
    dsimp [l,w]
    linear_combination (-3/2)*h0 - δ*h1 + δ*h2 + δ^2*hq + (2*δ*x)*hz
  have he : l * (e^2-n/3) = -w*e+3*x*(f-d) := by
    dsimp [l,w]
    linear_combination (-3/2)*h1 - δ*h2 + δ*h0 + δ^2*hq + (2*δ*x)*hz
  have hf : l * (f^2-n/3) = -w*f+3*x*(d-e) := by
    dsimp [l,w]
    linear_combination (-3/2)*h2 - δ*h0 + δ*h1 + δ^2*hq + (2*δ*x)*hz
  have hf' : f = -d-e := by linarith
  have hs4 : d^4+e^4+f^4 = (d^2+e^2+f^2)^2/2 := by rw [hf']; ring
  have hs : (d^2-n/3)^2+(e^2-n/3)^2+(f^2-n/3)^2 = n^2/6 := by
    rw [hn] at hs4
    nlinarith [show (d^2-n/3)^2+(e^2-n/3)^2+(f^2-n/3)^2 =
      d^4+e^4+f^4-(2*n/3)*(d^2+e^2+f^2)+n^2/3 by ring]
  have hsk : (e-f)^2+(f-d)^2+(d-e)^2=3*n := by
    linear_combination 3*hn - (d+e+f)*hz
  have ho : d*(e-f)+e*(f-d)+f*(d-e)=0 := by ring
  have heq : l^2*((d^2-n/3)^2+(e^2-n/3)^2+(f^2-n/3)^2) =
      w^2*(d^2+e^2+f^2)+(3*x)^2*((e-f)^2+(f-d)^2+(d-e)^2) := by
    calc
      _ = (l*(d^2-n/3))^2+(l*(e^2-n/3))^2+(l*(f^2-n/3))^2 := by ring
      _ = _ := by
        rw [hd,he,hf]
        linear_combination -(6*w*x)*ho
  rw [hs,hn,hsk] at heq
  have hprod : n*(l^2*n/6-(w^2+27*x^2))=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hp.ne')

def energy (δ l t m z : ℝ) : ℝ := (2*m*l+6*δ*(t*z))^2 + 27*(t*z)^2

theorem empty_row_bound (δ l t m z : ℝ) (hl : l = 9/4+3*δ^2)
    (hd0 : -1/2 ≤ δ) (hd1 : δ ≤ 1/2) (hn : 3*m^2+z^2=1)
    (he : energy δ l t m z = l^2+12*l*t^2) : t^2 ≤ 1/8 := by
  have hl0 : 0 < l := by nlinarith [sq_nonneg δ]
  have hd : δ^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ δ+1/2 by linarith) (show 0 ≤ 1/2-δ by linarith)]
  have hl' : l ≤ 3 := by nlinarith
  have hl2 : l^2 ≤ 9 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl') (show 0 ≤ 3+l by linarith)]
  have hs : 0 = (l*z-12*δ*t*m)^2 + ((81-36*δ^2)*t^2-l^2)*m^2 := by
    unfold energy at he
    linear_combination he - (l^2+12*l*t^2)*hn + (36*t^2*m^2+12*t^2*z^2)*hl
  by_contra! ht
  have hcoef : 0 < (81-36*δ^2)*t^2-l^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 9-36*δ^2 by nlinarith) (sq_nonneg t)]
  have hm : m=0 := by
    by_contra h
    have := mul_pos hcoef (sq_pos_of_ne_zero h)
    nlinarith [sq_nonneg (l*z-12*δ*t*m)]
  subst m
  have hz : l*z=0 := by
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero, add_zero] at hs
    nlinarith
  have hz0 := (mul_eq_zero.mp hz).resolve_left hl0.ne'
  norm_num [hz0] at hn

theorem four_rows (δ l t : ℝ) (m z n : Fin 4 → ℝ) (hl : l = 9/4+3*δ^2)
    (hd0 : -1/2 ≤ δ) (hd1 : δ ≤ 1/2)
    (hnon : ∀ i, 0 ≤ n i)
    (hn : ∀ i, 3*(m i)^2+(z i)^2+n i=1)
    (hs : n 0+n 1+n 2+n 3=2)
    (he : ∀ i, 0 < n i → energy δ l t (m i) (z i) = l^2*n i/6)
    (htot : energy δ l t (m 0) (z 0)+energy δ l t (m 1) (z 1)+
      energy δ l t (m 2) (z 2)+energy δ l t (m 3) (z 3)
      = 4*l^2/3+12*l*t^2) : t^2 ≤ 1/8 := by
  have hl0 : 0 < l := by nlinarith [sq_nonneg δ]
  have hi : ∀ i, n i < 1 := by
    intro i
    by_contra! h
    have hmi : m i=0 := by nlinarith [hn i, sq_nonneg (z i)]
    have hzi : z i=0 := by nlinarith [hn i, sq_nonneg (m i)]
    have hni : n i=1 := by simpa [hmi,hzi] using hn i
    have hqi := he i (by linarith)
    norm_num [hmi,hzi,hni,energy] at hqi
    nlinarith [sq_pos_of_pos hl0]
  have hpair : ∀ i j, i ≠ j → n i = 0 → 0 < n j := by
    intro i j hij h
    by_contra! h'
    have hz : n j = 0 := le_antisymm h' (hnon j)
    have h0 := hi 0
    have h1 := hi 1
    have h2 := hi 2
    have h3 := hi 3
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hij rfl
      | (first | change n 0 = 0 at h | change n 1 = 0 at h | change n 2 = 0 at h | change n 3 = 0 at h)
        (first | change n 0 = 0 at hz | change n 1 = 0 at hz | change n 2 = 0 at hz | change n 3 = 0 at hz)
        linarith only [h0,h1,h2,h3,hs,h,hz]
  by_cases h : ∃ i, n i=0
  · obtain ⟨i,hi⟩ := h
    apply empty_row_bound δ l t (m i) (z i) hl hd0 hd1 (by linarith [hn i])
    fin_cases i
    · change n 0=0 at hi
      change energy δ l t (m 0) (z 0) = _
      have h1 := he 1 (hpair 0 1 (by decide) hi)
      have h2 := he 2 (hpair 0 2 (by decide) hi)
      have h3 := he 3 (hpair 0 3 (by decide) hi)
      linear_combination htot-h1-h2-h3-(l^2/6)*(hs-hi)
    · change n 1=0 at hi
      change energy δ l t (m 1) (z 1) = _
      have h0 := he 0 (hpair 1 0 (by decide) hi)
      have h2 := he 2 (hpair 1 2 (by decide) hi)
      have h3 := he 3 (hpair 1 3 (by decide) hi)
      linear_combination htot-h0-h2-h3-(l^2/6)*(hs-hi)
    · change n 2=0 at hi
      change energy δ l t (m 2) (z 2) = _
      have h0 := he 0 (hpair 2 0 (by decide) hi)
      have h1 := he 1 (hpair 2 1 (by decide) hi)
      have h3 := he 3 (hpair 2 3 (by decide) hi)
      linear_combination htot-h0-h1-h3-(l^2/6)*(hs-hi)
    · change n 3=0 at hi
      change energy δ l t (m 3) (z 3) = _
      have h0 := he 0 (hpair 3 0 (by decide) hi)
      have h1 := he 1 (hpair 3 1 (by decide) hi)
      have h2 := he 2 (hpair 3 2 (by decide) hi)
      linear_combination htot-h0-h1-h2-(l^2/6)*(hs-hi)
  · have hp : ∀ i, 0 < n i := fun i => lt_of_le_of_ne (hnon i) (by intro heq; exact h ⟨i,heq.symm⟩)
    have hz : 0 = l^2+12*l*t^2 := by
      linear_combination htot-he 0 (hp 0)-he 1 (hp 1)-he 2 (hp 2)-he 3 (hp 3)-(l^2/6)*hs
    nlinarith [sq_pos_of_pos hl0, mul_nonneg hl0.le (sq_nonneg t)]

def siteWeight (a t _x y v z : ℝ) : ℝ :=
  a*y^2+(3-a)*v^2+z^2+2*t*z*(y-v)

open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def A (a t : ℝ) : M4 := !![0,0,0,0;0,a,0,t;0,0,3-a,-t;0,t,-t,1]
def B (a t : ℝ) : M4 := !![3-a,0,0,-t;0,0,0,0;0,0,a,t;-t,0,t,1]

def Gate (G J : M4) :=
  let T := trace (G*J)
  let W := trace ((G*J)*(G*J))
  T ≤ 4 ∧ 2*(T^2-W) ≤ (4-T)^2

private theorem actual_pair_gate (a t : ℝ) :
    Gate (A a t) (B a t) ↔
      (a*(3-a)-1)*(9-a*(3-a)) ≤ 4*(6-a*(3-a))*t^2 := by
  have hT : trace (A a t * B a t) = 1+a*(3-a)-2*t^2 := by
    norm_num [trace, diag, A, B, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  have hW : trace ((A a t * B a t) * (A a t * B a t)) =
      (1+a*(3-a)-2*t^2)^2 - 2*(a-t^2)*(3-a-t^2) := by
    norm_num [trace, diag, A, B, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  have hcap : 1+a*(3-a)-2*t^2 ≤ 4 := by nlinarith [sq_nonneg (a-3/2), sq_nonneg t]
  unfold Gate
  rw [hT,hW]
  constructor
  · intro h
    nlinarith [h.2]
  · intro h
    exact ⟨hcap, by nlinarith⟩

private theorem chart_row_dot (H : M4) (i j : Fin 4) :
    (H*Hᵀ) i j = H i 0*H j 0 + H i 1*H j 1 + H i 2*H j 2 + H i 3*H j 3 := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, add_assoc]

def C (a t : ℝ) : M4 := !![a,0,0,t;0,3-a,0,-t;0,0,0,0;t,-t,0,1]

def rowMean (x y v : ℝ) : ℝ := (x+y+v)/3
def rowPlane (x y v : ℝ) : ℝ :=
  (x-rowMean x y v)^2+(y-rowMean x y v)^2+(v-rowMean x y v)^2

theorem active_energy (a t x y v z : ℝ)
    (hn : x^2+y^2+v^2+z^2=1)
    (h0 : siteWeight a t x y v z=1)
    (h1 : siteWeight a t y v x z=1)
    (h2 : siteWeight a t v x y z=1)
    (hp : 0 < rowPlane x y v) :
    let δ := a-3/2
    let l := 9/4+3*δ^2
    energy δ l t (rowMean x y v) z=l^2*rowPlane x y v/6 := by
  dsimp
  let δ := a-3/2
  let m := rowMean x y v
  let d := x-m
  let e := y-m
  let f := v-m
  let n := rowPlane x y v
  have hsum : d+e+f=0 := by dsimp [d,e,f,m,rowMean]; ring
  have hnorm : d^2+e^2+f^2=n := rfl
  have hmean : m^2+n/3=(x^2+y^2+v^2)/3 := by dsimp [m,n,rowMean,rowPlane]; ring
  have hx : 2*m*d+d^2-n/3=x^2-(x^2+y^2+v^2)/3 := by
    dsimp [d]
    linear_combination -hmean
  have hy : 2*m*e+e^2-n/3=y^2-(x^2+y^2+v^2)/3 := by
    dsimp [e]
    linear_combination -hmean
  have hv : 2*m*f+f^2-n/3=v^2-(x^2+y^2+v^2)/3 := by
    dsimp [f]
    linear_combination -hmean
  have h0' : L δ (2*m*d+d^2-n/3) (2*m*e+e^2-n/3) (2*m*f+f^2-n/3) + 2*(t*z)*(e-f)=0 := by
    rw [hx,hy,hv]
    simp only [δ,e,f,L,siteWeight] at h0 ⊢
    linear_combination h0-hn
  have h1' : L δ (2*m*e+e^2-n/3) (2*m*f+f^2-n/3) (2*m*d+d^2-n/3) + 2*(t*z)*(f-d)=0 := by
    rw [hx,hy,hv]
    simp only [δ,f,d,L,siteWeight] at h1 ⊢
    linear_combination h1-hn
  have h2' : L δ (2*m*f+f^2-n/3) (2*m*d+d^2-n/3) (2*m*e+e^2-n/3) + 2*(t*z)*(d-e)=0 := by
    rw [hx,hy,hv]
    simp only [δ,d,e,L,siteWeight] at h2 ⊢
    linear_combination h2-hn
  exact (spectral_identity δ m (t*z) d e f n hsum hnorm hp h0' h1' h2').symm

private theorem chart_col_dot (H : M4) (i j : Fin 4) :
    (Hᵀ*H) i j = H 0 i*H 0 j + H 1 i*H 1 j + H 2 i*H 2 j + H 3 i*H 3 j := by
  simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, add_assoc]

private theorem literal_diagonals (H : M4) (i : Fin 4) (a t : ℝ) :
    (H*A a t*Hᵀ) i i = siteWeight a t (H i 0) (H i 1) (H i 2) (H i 3) ∧
    (H*B a t*Hᵀ) i i = siteWeight a t (H i 1) (H i 2) (H i 0) (H i 3) ∧
    (H*C a t*Hᵀ) i i = siteWeight a t (H i 2) (H i 0) (H i 1) (H i 3) := by
  constructor
  · norm_num [siteWeight,A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
    ring
  · constructor
    · norm_num [siteWeight,B, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    · norm_num [siteWeight,C, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring

/-- In the cyclic arrowhead chart the original three unit diagonals give a
shear cap for any real orthogonal site frame, not just a cyclic row orbit. -/
theorem arbitrary_site_frame_shear (H : M4) (a t : ℝ)
    (ha : 1 ≤ a) (hb : a ≤ 2) (orth : H*Hᵀ=1)
    (hA : ∀ i, (H*A a t*Hᵀ) i i = 1)
    (hB : ∀ i, (H*B a t*Hᵀ) i i = 1)
    (hC : ∀ i, (H*C a t*Hᵀ) i i = 1) : t^2 ≤ 1/8 := by
  let δ := a-3/2
  let l := 9/4+3*δ^2
  let m : Fin 4 → ℝ := fun i => rowMean (H i 0) (H i 1) (H i 2)
  let z : Fin 4 → ℝ := fun i => H i 3
  let n : Fin 4 → ℝ := fun i => rowPlane (H i 0) (H i 1) (H i 2)
  have hrow : ∀ i, H i 0^2+H i 1^2+H i 2^2+H i 3^2=1 := by
    intro i
    have := chart_row_dot H i i
    rw [orth, Matrix.one_apply_eq] at this
    nlinarith
  have orth' : Hᵀ*H=1 := mul_eq_one_comm.mp orth
  have col : ∀ (i j : Fin 4), ∑ k, H k i*H k j = if i=j then 1 else 0 := by
    intro i j
    change (Hᵀ*H) i j = _
    rw [orth', Matrix.one_apply]
  have h00 := col 0 0
  have h01 := col 0 1
  have h02 := col 0 2
  have h03 := col 0 3
  have h11 := col 1 1
  have h12 := col 1 2
  have h13 := col 1 3
  have h22 := col 2 2
  have h23 := col 2 3
  have h33 := col 3 3
  norm_num [Fin.sum_univ_succ] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  have mm : (m 0)^2+(m 1)^2+(m 2)^2+(m 3)^2=1/3 := by
    dsimp [m,rowMean]
    linear_combination (h00+h11+h22+2*h01+2*h02+2*h12)/9
  have zz : (z 0)^2+(z 1)^2+(z 2)^2+(z 3)^2=1 := by
    dsimp [z]
    linear_combination h33
  have mz : m 0*z 0+m 1*z 1+m 2*z 2+m 3*z 3=0 := by
    dsimp [m,z,rowMean]
    linear_combination (h03+h13+h23)/3
  have hn : ∀ i, 3*(m i)^2+(z i)^2+n i=1 := by
    intro i
    dsimp [m,z,n,rowMean,rowPlane]
    linear_combination hrow i
  have hs : n 0+n 1+n 2+n 3=2 := by
    linear_combination hn 0+hn 1+hn 2+hn 3-3*mm-zz
  apply four_rows δ l t m z n rfl (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
    (fun i => by dsimp [n,rowPlane]; positivity) hn hs
  · intro i hp
    obtain ⟨qA,qB,qC⟩ := literal_diagonals H i a t
    exact active_energy a t (H i 0) (H i 1) (H i 2) (H i 3) (hrow i)
      (qA ▸ hA i) (qB ▸ hB i) (qC ▸ hC i) hp
  · unfold energy
    have hh : 12*l=36*δ^2+27 := by dsimp [l]; ring
    linear_combination (4*l^2)*mm+(12*l*t^2)*zz+(24*l*δ*t)*mz-
      (t^2*((z 0)^2+(z 1)^2+(z 2)^2+(z 3)^2))*hh

theorem arbitrary_site_frame_has_no_bell_pair (H : M4) (a t : ℝ)
    (ha : 1 ≤ a) (hb : a ≤ 2) (orth : H*Hᵀ=1)
    (hA : ∀ i, (H*A a t*Hᵀ) i i = 1)
    (hB : ∀ i, (H*B a t*Hᵀ) i i = 1)
    (hC : ∀ i, (H*C a t*Hᵀ) i i = 1) : ¬ Gate (A a t) (B a t) := by
  have ht := arbitrary_site_frame_shear H a t ha hb orth hA hB hC
  rw [actual_pair_gate]
  intro hg
  let p := a*(3-a)
  change (p-1)*(9-p) ≤ 4*(6-p)*t^2 at hg
  have hp : p ≥ 2 := by
    dsimp [p]
    nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ 2-a by linarith)]
  have hq : p ≤ 9/4 := by dsimp [p]; nlinarith [sq_nonneg (a-3/2)]
  have hlo : (p-1)*(9-p) ≥ 7 := by
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ 8-p by linarith)]
  have hhi : 4*(6-p)*t^2 ≤ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (sq_nonneg t)]
  linarith

end
end D5.S3.Quantum.FourierCircuit.OrbitFreeBellExclusion
