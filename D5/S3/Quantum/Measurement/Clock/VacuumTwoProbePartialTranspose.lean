/- GID: D5/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Clock/VacuumTwoProbePartialTranspose
   mirror-E: none(waiver:information-registration-supplied-separately)
   anchors: [D5/S3/Quantum/Entanglement/AbsolutePPT/Bipartite]
   utility: none
   digest: The full partially transposed vacuum two-path output has a negative direction exactly at the strict interference threshold. -/
import D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

noncomputable section
open Matrix Complex
open D5.S3.Quantum.Entanglement.AbsolutePPT.Bipartite (partialTranspose)
open scoped BigOperators Matrix

namespace D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose

abbrev Path := Fin 2 × Fin 2
abbrev Vec := Path → ℂ
abbrev Mat := Matrix Path Path ℂ

private def index (p : Path) : Fin 4 := ![![0,1],![2,3]] p.1 p.2
private def cis (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*I)
private theorem cis_unit (x : ℝ) : ‖cis x‖=1 := by simp [cis]

/-- The actual four-output Weyl density. A and B are the single-label fringe
amplitudes, E and D the opposite/same-sense joint displacement overlaps, H the half
controlled phase and K the imaginary overlap phase. -/
private def table (A B E D : ℝ) (H K : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,B,A,(D:ℂ)*star H^2;
     B,1,(E:ℂ)*K,(A:ℂ)*K*star H^2;
     A,(E:ℂ)*star K,1,(B:ℂ)*star K*star H^2;
     (D:ℂ)*H^2,(A:ℂ)*star K*H^2,(B:ℂ)*K*H^2,1]

private def expanded (N M a b phi : ℝ) : Mat :=
  let A := Real.exp (-N/2)
  let B := Real.exp (-M/2)
  let E := Real.exp (-(N+M)/2+a)
  let D := Real.exp (-(N+M)/2-a)
  fun p q => table A B E D (cis (phi/2)) (cis b) (index p) (index q) / 4

private def bit (j : Fin 2) : ℝ := ![0,1] j

/-- Vacuum branch overlap in physical order. The real exponent is minus half the
squared displacement difference. The two phases are the coherent-state overlap
phase and the retarded controlled phase. The balanced product input fixes 1/4. -/
def density (N M a b phi : ℝ) : Mat := fun p q =>
  let i := bit p.1
  let j := bit p.2
  let k := bit q.1
  let l := bit q.2
  (Real.exp (-(N*(i-k)^2 + M*(j-l)^2 + 2*a*(i-k)*(j-l))/2) : ℝ) *
    cis (phi*(i*j-k*l)+b*(k*j-l*i))/4

private theorem path_entries (N M a b phi : ℝ) : density N M a b phi=expanded N M a b phi := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bit,index,table,expanded,density,cis,Complex.star_def,← Complex.exp_conj,
      ← Complex.exp_add,← Complex.exp_nat_mul] <;>
    push_cast <;> try simp only [← Complex.exp_add,← Complex.exp_nat_mul] <;>
    first | rfl | (congr 2 <;> ring)
  all_goals apply congrArg Complex.exp; try rw [show (starRingEnd ℂ) 2=2 by exact map_ofNat _ 2]
  all_goals ring
/-- Negative expectation on an arbitrary complex two-qubit vector. -/
def Negative (G : Mat) : Prop := ∃ v : Vec, (star v ⬝ᵥ (G *ᵥ v)).re<0

private def qform (d e : ℝ) (z x y : ℂ) : ℝ :=
  d*‖x‖^2+e*‖y‖^2+2*(star x*z*y).re

private theorem two_nonneg (d e : ℝ) (hd : 0≤d) (he : 0≤e) (z : ℂ) :
    (∀ x y : ℂ,0≤qform d e z x y) ↔ ‖z‖^2≤d*e := by
  constructor
  · intro hn
    have hh (r : ℝ) := hn z (r:ℂ)
    have quad (r : ℝ) : 0≤e*(r*r)+(2*‖z‖^2)*r+d*‖z‖^2 := by
      have realz : star z*z=(‖z‖^2:ℝ) := by rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.sq_norm]
      have g := hh r
      unfold qform at g
      rw [realz] at g
      simp [Complex.mul_re,Real.norm_eq_abs,sq_abs] at g
      simp only [← Complex.ofReal_pow, Complex.ofReal_re] at g
      nlinarith
    have disc := discrim_le_zero quad
    unfold discrim at disc
    by_cases h0 : ‖z‖=0
    · simpa [h0] using mul_nonneg hd he
    · have hp : 0<‖z‖^2 := sq_pos_of_ne_zero h0
      exact le_of_not_gt (fun hl => by nlinarith [mul_pos hp (sub_pos.mpr hl)])
  · intro hz x y
    have hde : ‖z‖≤Real.sqrt d*Real.sqrt e := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
      simpa [mul_pow,Real.sq_sqrt hd,Real.sq_sqrt he] using hz
    have ht := (abs_le.mp (Complex.abs_re_le_norm (star x*z*y))).1
    have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hde (norm_nonneg x)) (norm_nonneg y)
    have hs := sq_nonneg (Real.sqrt d*‖x‖-Real.sqrt e*‖y‖)
    have ID : (Real.sqrt d*‖x‖-Real.sqrt e*‖y‖)^2=
        d*‖x‖^2+e*‖y‖^2-2*(‖x‖*(Real.sqrt d*Real.sqrt e)*‖y‖) := by
      rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt he];ring
    rw [ID] at hs
    simp only [norm_mul,norm_star] at ht
    unfold qform
    linarith

private def center (A B E D : ℝ) (H : ℂ) : Mat := fun p q =>
  (!![1,(B:ℂ)*star H,(A:ℂ)*H,E;
    (B:ℂ)*H,1,D,(A:ℂ)*star H;
    (A:ℂ)*star H,D,1,(B:ℂ)*H;
    E,(A:ℂ)*H,(B:ℂ)*star H,1] : Matrix (Fin 4) (Fin 4) ℂ) (index p) (index q)

private def gauge (H K : ℂ) (p : Path) : ℂ := ![1,star H,H,star K] (index p)

private theorem entries (A B E D : ℝ) (H K : ℂ) (uh : H*star H=1) (uk : K*star K=1)
    (p q : Path) :
    partialTranspose (fun r s : Path => table A B E D H K (index r) (index s)) p q=
      gauge H K p * center A B E D H p q * star (gauge H K q) := by
  rcases p with ⟨i,j⟩;rcases q with ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [partialTranspose,table,gauge,center,index]
  all_goals simp only [Complex.star_def] at uh uk
  all_goals grind

private def expect (G : Mat) (v : Vec) : ℝ := (star v ⬝ᵥ (G *ᵥ v)).re

private theorem phase_remove (G : Mat) (g : Vec) (hg : ∀ j,g j*star (g j)=1) :
    Negative (fun i j => g i*G i j*star (g j)/4) ↔ Negative G := by
  have eq (v : Vec) :
      4*expect (fun i j => g i*G i j*star (g j)/4) v =
        expect G (fun j => star (g j)*v j) := by
    unfold expect
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply,star_mul',star_star,
      Finset.mul_sum,Complex.re_sum]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    have ee : (4:ℂ)*(star (v i)*(g i*G i j*star (g j)/4*v j))=
        g i*star (v i)*(G i j*(star (g j)*v j)) := by ring
    simpa [Complex.mul_re] using congrArg Complex.re ee
  change (∃ v,expect _ v<0) ↔ ∃ v,expect G v<0
  constructor
  · rintro ⟨v,h⟩
    exact ⟨_,by rw [← eq v];linarith⟩
  · rintro ⟨v,h⟩
    let w : Vec := fun j => g j*v j
    have hi : (fun j => star (g j)*w j)=v := by
      funext j; change star (g j)*(g j*v j)=v j;rw [← mul_assoc,mul_comm (star (g j)),hg,one_mul]
    refine ⟨w,?_⟩
    have hq := eq w;rw [hi] at hq;linarith

private theorem split (A B E D : ℝ) (H : ℂ) (v : Vec) :
    2*expect (center A B E D H) v =
      qform (1+E) (1+D) ((B:ℂ)*star H+(A:ℂ)*H)
        (v (0,0)+v (1,1)) (v (0,1)+v (1,0)) +
      qform (1-E) (1-D) ((B:ℂ)*star H-(A:ℂ)*H)
        (v (0,0)-v (1,1)) (v (0,1)-v (1,0)) := by
  unfold qform expect
  simp only [Complex.sq_norm,Complex.normSq_apply]
  simp [center,index,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_succ,Complex.mul_re,Complex.mul_im]
  ring

private theorem parity_test (A B E D : ℝ) (H : ℂ) (he : |E|≤1) (hd : |D|≤1) :
    ¬Negative (center A B E D H) ↔
      ‖(B:ℂ)*star H+(A:ℂ)*H‖^2≤(1+E)*(1+D) ∧
      ‖(B:ℂ)*star H-(A:ℂ)*H‖^2≤(1-E)*(1-D) := by
  have ⟨he',he''⟩ := abs_le.mp he
  have ⟨hd',hd''⟩ := abs_le.mp hd
  rw [← two_nonneg _ _ (by linarith) (by linarith),← two_nonneg _ _ (by linarith) (by linarith)]
  change (¬∃ v,expect (center A B E D H) v<0) ↔ _
  push Not
  constructor
  · intro h
    constructor
    all_goals
      intro x y
    · let v : Vec := fun p => ![x,y,y,x] (index p)
      have e := split A B E D H v
      have hv := h v
      simp [v,index,qform,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at e hv ⊢
      linarith only [e,hv]
    · let v : Vec := fun p => ![x,y,-y,-x] (index p)
      have e := split A B E D H v
      have hv := h v
      simp [v,index,qform,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at e hv ⊢
      linarith only [e,hv]
  · rintro ⟨l,r⟩ v
    have e := split A B E D H v
    linarith [l (v (0,0)+v (1,1)) (v (0,1)+v (1,0)),r (v (0,0)-v (1,1)) (v (0,1)-v (1,0))]


private theorem norm_side (A B x : ℝ) :
    ‖(B:ℂ)*star (cis x)+(A:ℂ)*cis x‖^2=A^2+B^2+2*A*B*(1-2*(Real.sin x)^2) := by
  rw [Complex.sq_norm]
  simp [cis,Complex.exp_mul_I,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  have h := Real.sin_sq_add_cos_sq x
  linear_combination (A+B)^2*h

private theorem exp_sinh (x : ℝ) : 1-(Real.exp (-x))^2=2*Real.exp (-x)*Real.sinh x := by
  rw [Real.sinh_eq,Real.exp_neg];field_simp

private theorem phase_bounds (N M a b phi : ℝ) (hN : 0≤N) (hM : 0≤M)
    (hA : |a|≤(N+M)/2) :
    Negative (partialTranspose (density N M a b phi)) ↔
      Real.sinh (N/2)*Real.sinh (M/2)<Real.sin (phi/2)^2+Real.sinh (a/2)^2 := by
  let A := Real.exp (-N/2)
  let B := Real.exp (-M/2)
  let E := Real.exp (-(N+M)/2+a)
  let D := Real.exp (-(N+M)/2-a)
  let H := cis (phi/2)
  let K := cis b
  let S := Real.sin (phi/2)^2+Real.sinh (a/2)^2
  let J := Real.sinh (N/2)*Real.sinh (M/2)
  have un (x : ℝ) : cis x*star (cis x)=1 := by
    rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,cis_unit];norm_num
  have bE : |E|≤1 := by
    simp only [E,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff];linarith [(abs_le.mp hA).2]
  have bD : |D|≤1 := by
    simp only [D,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff];linarith [(abs_le.mp hA).1]
  have rewrite_pt : partialTranspose (density N M a b phi)=
      fun i j => gauge H K i*center A B E D H i j*star (gauge H K j)/4 := by
    rw [path_entries]
    ext i j
    simpa only [expanded,A,B,E,D,H,K] using congrArg (fun z : ℂ => z/4)
      (entries A B E D H K (un _) (un _) i j)
  rw [rewrite_pt,phase_remove]
  swap
  · rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [gauge,index,H,K,mul_comm] <;> exact un _
  rw [← not_iff_not]
  push Not
  rw [parity_test _ _ _ _ _ bE bD]
  have hAB : A*B=Real.exp (-(N+M)/2) := by dsimp [A,B];rw [← Real.exp_add];congr 1;ring
  have hED : E*D=A^2*B^2 := by
    dsimp [E,D]
    rw [← mul_pow, hAB,← Real.exp_add,← Real.exp_nat_mul];congr 1;ring
  have hsum : E+D=2*(A*B)*(1+2*Real.sinh (a/2)^2) := by
    dsimp [E,D];rw [hAB,sub_eq_add_neg,Real.exp_add,Real.exp_add,← mul_add]
    have e : Real.exp a+Real.exp (-a)=2*(1+2*Real.sinh (a/2)^2) := by
      have h := Real.cosh_two_mul (a/2)
      rw [show 2*(a/2)=a by ring] at h
      have hh := Real.cosh_sq_sub_sinh_sq (a/2)
      rw [Real.cosh_eq] at h
      nlinarith
    rw [e];ring
  have base : (1-A^2)*(1-B^2)=4*(A*B)*J := by
    dsimp [A,B,J]
    simp only [neg_div]
    rw [exp_sinh (N/2),exp_sinh (M/2)];ring
  have plus := norm_side A B (phi/2)
  have minus := norm_side (-A) B (phi/2)
  have plusdet : (1+E)*(1+D)-‖(B:ℂ)*star H+(A:ℂ)*H‖^2=4*(A*B)*(J+S) := by
    dsimp only [H,S]; rw [plus]
    linear_combination hED+hsum+base
  have minusdet : (1-E)*(1-D)-‖(B:ℂ)*star H-(A:ℂ)*H‖^2=4*(A*B)*(J-S) := by
    dsimp only [H,S];rw [show (B:ℂ)*star (cis (phi/2))-(A:ℂ)*cis (phi/2)=
      (B:ℂ)*star (cis (phi/2))+((-A:ℝ):ℂ)*cis (phi/2) by push_cast;ring,minus]
    linear_combination hED-hsum+base
  have hpos : 0<4*(A*B) := by dsimp [A,B];positivity
  have hj : 0≤J := mul_nonneg (Real.sinh_nonneg_iff.mpr (by linarith))
    (Real.sinh_nonneg_iff.mpr (by linarith))
  have hS : 0≤S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change _ ↔ S≤J
  constructor
  · rintro ⟨_,h⟩
    by_contra! hn
    linarith [mul_neg_of_pos_of_neg hpos (sub_neg.mpr hn)]
  · intro hs
    exact ⟨by linarith [mul_nonneg hpos.le (add_nonneg hj hS)],by linarith [mul_nonneg hpos.le (sub_nonneg.mpr hs)]⟩

/-- For valid vacuum displacement Gram data, exactly the strict interference threshold
produces a negative complex quadratic form on the second-probe partial transpose. -/
private theorem fixed (N M a b phi : ℝ) (hN : 0≤N) (hM : 0≤M) (gram : a^2+b^2≤N*M) :
    Negative (partialTranspose (density N M a b phi)) ↔
      Real.sinh (N/2)*Real.sinh (M/2)<Real.sin (phi/2)^2+Real.sinh (a/2)^2 := by
  apply phase_bounds N M a b phi hN hM
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg b,sq_nonneg (N-M),sq_nonneg (2*a-(N+M)),sq_nonneg (2*a+(N+M))]


open Filter Topology

private theorem cosh_tail (u v w : ℝ) (h : v^2+w^2≤u^2) :
    (Real.cosh v-1-v^2/2)+(Real.cosh w-1-w^2/2) ≤ Real.cosh u-1-u^2/2 := by
  let tail (x : ℝ) (n : ℕ) := x^(2*(n+2)) / ((2*(n+2)).factorial:ℝ)
  have hs (x : ℝ) : HasSum (tail x) (Real.cosh x-1-x^2/2) := by
    unfold tail
    apply (hasSum_nat_add_iff (f:=fun j : ℕ => x^(2*j)/((2*j).factorial:ℝ)) 2).mpr
    convert Real.hasSum_cosh x using 1
    norm_num [Finset.sum_range_succ]
  apply hasSum_le _ ((hs v).add (hs w)) (hs u)
  intro n
  change _/_+_/_≤_/_
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [pow_mul]
  exact (pow_add_pow_le (sq_nonneg v) (sq_nonneg w) (by omega : n+2≠0)).trans
    (pow_le_pow_left₀ (add_nonneg (sq_nonneg v) (sq_nonneg w)) h _)

private theorem global (x y f g : ℝ) (h : f^2+g^2≤x*y) :
    Real.sin f^2+Real.sinh g^2≤Real.sinh x*Real.sinh y := by
  have e := cosh_tail (x+y) (x-y) (2*g) (by nlinarith [sq_nonneg f])
  rw [Real.cosh_sub,Real.cosh_add,Real.cosh_two_mul] at e
  nlinarith [Real.sin_sq_le_sq (x:=f),Real.cosh_sq_sub_sinh_sq g]

private theorem scaling (N M a b phi : ℝ) (hN : 0≤N) (hM : 0≤M) (gram : a^2+b^2≤N*M) :
    (∃ t : ℝ, 0<t ∧ Negative (partialTranspose (density (t*N) (t*M) (t*a) (t*b) (t*phi)))) ↔
      N*M<phi^2+a^2 := by
  have scaled (t : ℝ) (ht : 0<t) := fixed (t*N) (t*M) (t*a) (t*b) (t*phi)
    (mul_nonneg ht.le hN) (mul_nonneg ht.le hM) (by nlinarith [mul_le_mul_of_nonneg_left gram (sq_nonneg t)])
  constructor
  · rintro ⟨t,ht,h⟩
    have hn := (scaled t ht).mp h
    by_contra! h0
    apply (not_lt.mpr (global _ _ _ _ ?_)) hn
    nlinarith [mul_le_mul_of_nonneg_left h0 (sq_nonneg t)]
  · intro h
    have sh (r : ℝ) : Tendsto (fun t : ℝ => Real.sinh (t*r/2)/t) (𝓝[>] 0) (𝓝 (r/2)) := by
      have hd : HasDerivAt (fun t : ℝ => Real.sinh (t*r/2)) (r/2) 0 := by
        convert (Real.hasDerivAt_sinh ((0:ℝ)*r/2)).comp 0 (((hasDerivAt_id (0:ℝ)).mul_const r).div_const 2) using 1 <;> simp [Function.comp_def]
      simpa [div_eq_mul_inv,mul_comm,smul_eq_mul] using hd.tendsto_slope_zero_right
    have si : Tendsto (fun t : ℝ => Real.sin (t*phi/2)/t) (𝓝[>] 0) (𝓝 (phi/2)) := by
      have hd : HasDerivAt (fun t : ℝ => Real.sin (t*phi/2)) (phi/2) 0 := by
        convert (Real.hasDerivAt_sin ((0:ℝ)*phi/2)).comp 0 (((hasDerivAt_id (0:ℝ)).mul_const phi).div_const 2) using 1 <;> simp [Function.comp_def]
      simpa [div_eq_mul_inv,mul_comm,smul_eq_mul] using hd.tendsto_slope_zero_right
    have ev := ((sh N).mul (sh M)).eventually_lt ((si.pow 2).add ((sh a).pow 2)) (by nlinarith)
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
    obtain ⟨t,ht,he⟩ := (pos.and ev).exists
    refine ⟨t,ht,(scaled t ht).mpr ?_⟩
    field_simp [ne_of_gt ht] at he
    nlinarith only [he]

/-- Exact thresholds for a specified physical output and for the existence of a positive
common drive intensity producing a negative direction on that same two-probe port. -/
theorem classification (N M a b phi : ℝ) (hN : 0≤N) (hM : 0≤M) (gram : a^2+b^2≤N*M) :
    (Negative (partialTranspose (density N M a b phi)) ↔
      Real.sinh (N/2)*Real.sinh (M/2)<Real.sin (phi/2)^2+Real.sinh (a/2)^2) ∧
    ((∃ t : ℝ, 0<t ∧ Negative (partialTranspose (density (t*N) (t*M) (t*a) (t*b) (t*phi)))) ↔
      N*M<phi^2+a^2) :=
  ⟨fixed N M a b phi hN hM gram,scaling N M a b phi hN hM gram⟩


end D5.S3.Quantum.Measurement.Clock.VacuumTwoProbePartialTranspose
