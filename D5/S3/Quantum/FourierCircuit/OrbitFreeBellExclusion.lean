/- GID: D5/S3/Quantum/FourierCircuit/OrbitFreeBellExclusion
   generality: I
   mirror-B: D5/B/S3/Quantum/FourierCircuit/OrbitFreeBellExclusion
   mirror-E: none(waiver:physical-cyclic-arrowhead-raw-site-energy-bound)
   anchors: []
   utility: none
   digest: Original unit diagonals in an arbitrary real orthogonal site frame bound the shear below the rank-two Bell gate without assuming a cyclic row orbit. -/
import D5.S3.Quantum.FourierCircuit.SiteSignParityObstruction
import D5.S3.Quantum.FourierCircuit.SharpArrowheadBoundary
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Quantum.FourierCircuit.OrbitFreeBellExclusion

open SharpArrowheadBoundary (energy)
open SiteSignParityObstruction (Gate)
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

theorem four_rows (δ l t : ℝ) (m z n : Fin 4 → ℝ) (hl : l = 9/4+3*δ^2)
    (hd0 : -1/2 ≤ δ) (hd1 : δ ≤ 1/2)
    (hnon : ∀ i, 0 ≤ n i)
    (hn : ∀ i, 3*(m i)^2+(z i)^2+n i=1)
    (hs : n 0+n 1+n 2+n 3=2)
    (he : ∀ i, 0 < n i → energy δ l t (m i) (z i) = l^2*n i/6)
    (htot : energy δ l t (m 0) (z 0)+energy δ l t (m 1) (z 1)+
      energy δ l t (m 2) (z 2)+energy δ l t (m 3) (z 3)
      = 4*l^2/3+12*l*t^2) : t^2 ≤ 1/8 := by
  obtain ⟨i, _, _, hnorm, henergy⟩ := SharpArrowheadBoundary.row_energy_structure
    δ l t m z n hl hnon hn hs he htot
  let u := (9/4 : ℝ) - δ^2
  have hδ : δ^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ δ+1/2 by linarith) (show 0 ≤ 1/2-δ by linarith)]
  have hu : 2 ≤ u := by dsimp [u]; linarith
  have hupper : u ≤ 9/4 := by dsimp [u]; nlinarith [sq_nonneg δ]
  have hshear := SharpArrowheadBoundary.inactive_shear δ l t (m i) (z i) u hl rfl hnorm henergy
  have hcap : (3-u)^2 ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ u-2 by linarith) (show 0 ≤ 4-u by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ u-2 by linarith) (sq_nonneg t)]

def siteWeight (a t _x y v z : ℝ) : ℝ :=
  a*y^2+(3-a)*v^2+z^2+2*t*z*(y-v)

open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

def A (a t : ℝ) : M4 := !![0,0,0,0;0,a,0,t;0,0,3-a,-t;0,t,-t,1]
def B (a t : ℝ) : M4 := !![3-a,0,0,-t;0,0,0,0;0,0,a,t;-t,0,t,1]

theorem actual_pair_gate (a t : ℝ) :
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
  unfold SiteSignParityObstruction.Gate
  rw [hT,hW]
  constructor
  · intro h
    nlinarith [h.2]
  · intro h
    exact ⟨hcap, by nlinarith⟩

theorem chart_row_dot (H : M4) (i j : Fin 4) :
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

theorem literal_diagonals (H : M4) (i : Fin 4) (a t : ℝ) :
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
