/- GID: D5/S3/Arith/Recurrence/SlowTribonacciWalks
   generality: G
   mirror-B: D5/B/S3/Arith/Recurrence/SlowTribonacciWalks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform finite multiplicity of slow Tribonacci walks via exact inverse-fibre rounding and transverse quadratic energy. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FunProp
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 800000
universe u
namespace D5.S3.Arith.Recurrence.SlowTribonacciWalks

abbrev Triple (R : Type*) := R × R × R
def adv {R : Type*} [Add R] (v : Triple R) : Triple R :=
  (v.2.1, v.2.2, v.1 + v.2.1 + v.2.2)
def back {R : Type*} [Sub R] (v : Triple R) : Triple R :=
  (v.2.2 - v.1 - v.2.1, v.1, v.2.1)
def advN {R : Type u} [Add R] : ℕ → Triple R → Triple R
  | 0, v => v
  | k+1, v => adv (advN k v)
def backN {R : Type u} [Sub R] : ℕ → Triple R → Triple R
  | 0, v => v
  | k+1, v => back (backN k v)

theorem adv_back {R : Type*} [AddCommGroup R] (v : Triple R) : adv (back v) = v := by
  rcases v with ⟨x,y,z⟩
  simp [adv,back]
  abel

theorem back_adv {R : Type*} [AddCommGroup R] (v : Triple R) : back (adv v) = v := by
  rcases v with ⟨x,y,z⟩
  simp [adv,back]
  abel

theorem advN_succ_right {R : Type*} [Add R] (k : ℕ) (v : Triple R) :
    advN (k+1) v = advN k (adv v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show k.succ+1=k+1+1 by omega, advN, ih, advN]

theorem backN_succ_right {R : Type*} [Sub R] (k : ℕ) (v : Triple R) :
    backN (k+1) v = backN k (back v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show k.succ+1=k+1+1 by omega, backN, ih, backN]

theorem backN_advN {R : Type*} [AddCommGroup R] (k : ℕ) (v : Triple R) :
    backN k (advN k v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [advN_succ_right, backN, ih, back_adv]

theorem advN_backN {R : Type*} [AddCommGroup R] (k : ℕ) (v : Triple R) :
    advN k (backN k v) = v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [backN_succ_right, advN, ih, adv_back]

def subV {R : Type*} [Sub R] (v w : Triple R) : Triple R :=
  (v.1-w.1, v.2.1-w.2.1, v.2.2-w.2.2)
def scale {R : Type*} [Mul R] (c : R) (v : Triple R) : Triple R :=
  (c*v.1, c*v.2.1, c*v.2.2)

def castV (v : Triple ℤ) : Triple ℝ := (v.1, v.2.1, v.2.2)

theorem cast_adv (v : Triple ℤ) : castV (adv v) = adv (castV v) := by
  rcases v with ⟨x,y,z⟩
  simp [castV,adv]

theorem cast_back (v : Triple ℤ) : castV (back v) = back (castV v) := by
  rcases v with ⟨x,y,z⟩
  simp [castV,back]

theorem cast_advN (k : ℕ) (v : Triple ℤ) : castV (advN k v) = advN k (castV v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [advN,cast_adv,ih]

theorem cast_backN (k : ℕ) (v : Triple ℤ) : castV (backN k v) = backN k (castV v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [backN,cast_back,ih]

theorem cast_sub (v w : Triple ℤ) : castV (subV v w) = subV (castV v) (castV w) := by
  rcases v with ⟨x,y,z⟩
  rcases w with ⟨a,b,c⟩
  simp [castV,subV]

theorem back_sub {R : Type*} [AddCommGroup R] (v w : Triple R) :
    back (subV v w) = subV (back v) (back w) := by
  rcases v with ⟨x,y,z⟩
  rcases w with ⟨a,b,c⟩
  simp [back,subV]
  abel

theorem backN_sub {R : Type*} [AddCommGroup R] (k : ℕ) (v w : Triple R) :
    backN k (subV v w) = subV (backN k v) (backN k w) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [backN,ih,back_sub]

theorem adv_scale {R : Type*} [CommRing R] (c : R) (v : Triple R) :
    adv (scale c v) = scale c (adv v) := by
  rcases v with ⟨x,y,z⟩
  simp [adv,scale]
  ring

theorem advN_scale {R : Type*} [CommRing R] (k : ℕ) (c : R) (v : Triple R) :
    advN k (scale c v) = scale c (advN k v) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [advN,ih,adv_scale]

/-- Index zero denotes the first term in the source's one-based walk. -/
def walkTerm (v : Triple ℤ) (k : ℕ) : ℤ := (advN k v).1

theorem walkTerm_initial (v : Triple ℤ) :
    (walkTerm v 0,walkTerm v 1,walkTerm v 2)=v := rfl

theorem walkTerm_recurrence (v : Triple ℤ) (k : ℕ) :
    walkTerm v (k+3)=walkTerm v k+walkTerm v (k+1)+walkTerm v (k+2) := rfl

def Pos (v : Triple ℤ) : Prop := 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2
def Hit (n : ℕ) (k : ℕ) (v : Triple ℤ) : Prop :=
  Pos v ∧ (advN k v).1 = (n:ℤ)
def Slow (n k : ℕ) (v : Triple ℤ) : Prop :=
  Hit n k v ∧ ∀ l w, Hit n l w → l ≤ k
def SlowWalk (n : ℕ) (v : Triple ℤ) : Prop := ∃ k, Slow n k v

theorem extend_one {n k : ℕ} {v : Triple ℤ}
    (h : Hit n k v) (hc : v.1+v.2.1<v.2.2) :
    Hit n (k+1) (back v) := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨hx,hy,hz⟩
    simp [Pos, back]
    omega
  · rw [advN_succ_right,adv_back]
    exact h.2

theorem no_extension {n k : ℕ} {v w : Triple ℤ}
    (h : Slow n k v) (hw : Hit n k w) : w.2.2 ≤ w.1+w.2.1 := by
  by_contra! hh
  have := h.2 (k+1) _ (extend_one hw hh)
  omega

theorem hit_fibre {n k : ℕ} {v : Triple ℤ} :
    (advN k v).1=(n:ℤ) ↔ ∃ s t : ℤ, v = backN k ((n:ℤ),s,t) := by
  constructor
  · intro h
    refine ⟨(advN k v).2.1,(advN k v).2.2,?_⟩
    calc
      v = backN k (advN k v) := (backN_advN k v).symm
      _ = backN k ((n:ℤ),(advN k v).2.1,(advN k v).2.2) := by rw [←h]
  · rintro ⟨s,t,rfl⟩
    rw [advN_backN]

theorem slow_index_ge_three {n k : ℕ} {v : Triple ℤ} (hn : 3 ≤ n) (h : Slow n k v) :
    3 ≤ k := by
  apply h.2 3 (1,1,(n:ℤ)-2)
  constructor
  · simp [Pos]
    omega
  · simp [advN,adv]


def errL (a : ℝ) (v : Triple ℝ) : ℝ := v.2.1-a*v.1
def errM (a : ℝ) (v : Triple ℝ) : ℝ := v.2.2-a*v.2.1
noncomputable def qEnergy (a : ℝ) (v : Triple ℝ) : ℝ :=
  (errM a v)^2 + (a-1)*errM a v*errL a v + a⁻¹*(errL a v)^2
def perron (a : ℝ) (v : Triple ℝ) : ℝ :=
  v.1+(a^2-a)*v.2.1+a*v.2.2
def Bounded (v : Triple ℝ) (r : ℝ) : Prop :=
  |v.1| ≤ r ∧ |v.2.1| ≤ r ∧ |v.2.2| ≤ r

theorem errL_back {a : ℝ} (ha : a^3=a^2+a+1) (v : Triple ℝ) :
    errL a (back v) = a*((1-a)*errL a v-errM a v) := by
  rcases v with ⟨x,y,z⟩
  simp only [errL,errM,back]
  nlinarith [congrArg (fun b : ℝ => b*x) ha]

theorem errM_back (a : ℝ) (v : Triple ℝ) : errM a (back v) = errL a v := rfl

theorem energy_back {a : ℝ} (ha0 : 0<a) (ha : a^3=a^2+a+1) (v : Triple ℝ) :
    qEnergy a (back v) = a*qEnergy a v := by
  simp only [qEnergy,errL_back ha,errM_back]
  field_simp [ha0.ne']
  ring

theorem perron_back {a : ℝ} (ha0 : 0<a) (ha : a^3=a^2+a+1) (v : Triple ℝ) :
    perron a (back v) = a⁻¹*perron a v := by
  rcases v with ⟨x,y,z⟩
  simp only [perron,back]
  field_simp [ha0.ne']
  nlinarith [congrArg (fun b : ℝ => b*x) ha]

theorem energy_backN {a : ℝ} (ha0 : 0<a) (ha : a^3=a^2+a+1) (k : ℕ) (v : Triple ℝ) :
    qEnergy a (backN k v) = a^k*qEnergy a v := by
  induction k with
  | zero => simp [backN]
  | succ k ih => rw [backN,energy_back ha0 ha,ih,pow_succ]; ring

theorem perron_backN {a : ℝ} (ha0 : 0<a) (ha : a^3=a^2+a+1) (k : ℕ) (v : Triple ℝ) :
    perron a (backN k v) = a⁻¹^k*perron a v := by
  induction k with
  | zero => simp [backN]
  | succ k ih => rw [backN,perron_back ha0 ha,ih,pow_succ]; ring

theorem inv_bounds {a : ℝ} (ha1 : 1<a) (ha2 : a<2) : (1/2:ℝ) ≤ a⁻¹ ∧ a⁻¹ ≤ 1 := by
  have ha0 : 0<a := by linarith
  constructor
  · have h := mul_le_mul_of_nonneg_right ha2.le (inv_nonneg.mpr ha0.le)
    rw [mul_inv_cancel₀ ha0.ne'] at h
    linarith
  · exact inv_le_one_of_one_le₀ ha1.le

theorem q_bounds {a : ℝ} (ha1 : 1<a) (ha2 : a<2) (v : Triple ℝ) :
    ((errL a v)^2+(errM a v)^2)/8 ≤ qEnergy a v ∧
    qEnergy a v ≤ 2*((errL a v)^2+(errM a v)^2) := by
  let l := errL a v
  let m := errM a v
  have hdi := inv_bounds ha1 ha2
  have hlo : -(l^2/3+3*m^2/4) ≤ (a-1)*m*l := by
    by_cases h : 0 ≤ m*l
    · have hp : 0 ≤ (a-1)*(m*l) := mul_nonneg (by linarith) h
      nlinarith [sq_nonneg l,sq_nonneg m]
    · have hp : (a-1)*(m*l) ≥ m*l := by
        simpa using mul_le_mul_of_nonpos_right (show a-1≤1 by linarith) (le_of_not_ge h)
      nlinarith [sq_nonneg (2*l+3*m)]
  have hhi : (a-1)*m*l ≤ (l^2+m^2)/2 := by
    by_cases h : 0 ≤ m*l
    · have hp : (a-1)*(m*l) ≤ m*l := by
        simpa using mul_le_mul_of_nonneg_right (show a-1≤1 by linarith) h
      nlinarith [sq_nonneg (l-m)]
    · have hp : (a-1)*(m*l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge h)
      nlinarith [sq_nonneg l,sq_nonneg m]
  have hdlo := mul_le_mul_of_nonneg_right hdi.1 (sq_nonneg l)
  have hdhi := mul_le_mul_of_nonneg_right hdi.2 (sq_nonneg l)
  change (l^2+m^2)/8 ≤ m^2+(a-1)*m*l+a⁻¹*l^2 ∧
    m^2+(a-1)*m*l+a⁻¹*l^2 ≤ 2*(l^2+m^2)
  constructor <;> nlinarith [sq_nonneg l,sq_nonneg m]

theorem energy_nonneg {a : ℝ} (ha1 : 1<a) (ha2 : a<2) (v : Triple ℝ) : 0≤qEnergy a v := by
  have := (q_bounds ha1 ha2 v).1
  nlinarith [sq_nonneg (errL a v),sq_nonneg (errM a v)]

theorem err_abs_bound {a K : ℝ} (ha1 : 1<a) (ha2 : a<2) {v : Triple ℝ}
    (h : Bounded v K) : |errL a v|≤3*K ∧ |errM a v|≤3*K := by
  rcases h with ⟨hx,hy,hz⟩
  have hk : 0≤K := le_trans (abs_nonneg _) hx
  have ha0 : 0≤a := by linarith
  have h1 := mul_le_mul_of_nonneg_left hx ha0
  have h2 := mul_le_mul_of_nonneg_left hy ha0
  have h3 := mul_le_mul_of_nonneg_right ha2.le hk
  constructor
  · calc
      |errL a v| ≤ |v.2.1|+|a*v.1| := abs_sub _ _
      _ ≤ 3*K := by rw [abs_mul,abs_of_nonneg ha0]; linarith
  · calc
      |errM a v| ≤ |v.2.2|+|a*v.2.1| := abs_sub _ _
      _ ≤ 3*K := by rw [abs_mul,abs_of_nonneg ha0]; linarith

theorem perron_coeff {a : ℝ} (ha1 : 1<a) (ha2 : a<2) :
    0≤a^2-a ∧ a^2-a≤2 := by
  constructor
  · nlinarith [mul_nonneg (show 0≤a by linarith) (show 0≤a-1 by linarith)]
  · nlinarith [mul_nonneg (show 0≤2-a by linarith) (show 0≤a+1 by linarith)]

theorem perron_abs_bound {a K : ℝ} (ha1 : 1<a) (ha2 : a<2) {v : Triple ℝ}
    (h : Bounded v K) : |perron a v| ≤ 5*K := by
  rcases h with ⟨hx,hy,hz⟩
  have hk : 0≤K := le_trans (abs_nonneg _) hx
  have ha0 : 0≤a := by linarith
  have hp := perron_coeff ha1 ha2
  have h1 := mul_le_mul_of_nonneg_left hy hp.1
  have h2 := mul_le_mul_of_nonneg_left hz ha0
  have h3 := mul_le_mul_of_nonneg_right hp.2 hk
  have h4 := mul_le_mul_of_nonneg_right ha2.le hk
  calc
    |perron a v| ≤ |v.1|+|(a^2-a)*v.2.1|+|a*v.2.2| := by
      unfold perron
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ 5*K := by rw [abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg ha0]; linarith

theorem energy_upper {a K : ℝ} (ha1 : 1<a) (ha2 : a<2) {v : Triple ℝ}
    (h : Bounded v K) : qEnergy a v ≤ 36*K^2 ∧ (perron a v)^2 ≤ 25*K^2 := by
  have herr := err_abs_bound ha1 ha2 h
  have hp := perron_abs_bound ha1 ha2 h
  have hK : 0≤K := le_trans (abs_nonneg _) h.1
  have hls : (errL a v)^2 ≤ (3*K)^2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (show 0≤3*K by positivity)] using herr.1)
  have hms : (errM a v)^2 ≤ (3*K)^2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (show 0≤3*K by positivity)] using herr.2)
  have hps : (perron a v)^2 ≤ (5*K)^2 := sq_le_sq.mpr (by simpa [abs_of_nonneg (show 0≤5*K by positivity)] using hp)
  constructor
  · have hq := (q_bounds ha1 ha2 v).2
    nlinarith
  · nlinarith


theorem recover_bound {a S : ℝ} (ha1 : 1<a) (ha2 : a<2) {v : Triple ℝ}
    (hl : |errL a v|≤S) (hm : |errM a v|≤S) (hp : |perron a v|≤S) :
    Bounded v (40*S) := by
  have hS : 0≤S := le_trans (abs_nonneg _) hl
  have ha0 : 0≤a := by linarith
  have haSq : a^2≤4 := by nlinarith [mul_nonneg (show 0≤2-a by linarith) (show 0≤a+2 by linarith)]
  have hc := perron_coeff ha1 ha2
  let C : ℝ := 1+(a^2-a)*a+a^3
  have hC : 1≤C := by
    dsimp [C]
    nlinarith [mul_nonneg hc.1 ha0,show 0≤a^3 by positivity]
  have hid : C*v.1 = perron a v - (a^2-a+a^2)*errL a v - a*errM a v := by
    simp [C,perron,errL,errM]
    ring
  have hcoef : 0≤a^2-a+a^2 := add_nonneg hc.1 (sq_nonneg a)
  have hcoef2 : a^2-a+a^2≤6 := by linarith
  have hx : |v.1|≤9*S := by
    have h0 : |v.1|≤C*|v.1| := by nlinarith [mul_nonneg (show 0≤C-1 by linarith) (abs_nonneg v.1)]
    have h1 := mul_le_mul_of_nonneg_left hl hcoef
    have h2 := mul_le_mul_of_nonneg_left hm ha0
    have h3 := mul_le_mul_of_nonneg_right hcoef2 hS
    have h4 := mul_le_mul_of_nonneg_right ha2.le hS
    calc
      |v.1|≤C*|v.1| := h0
      _ = |C*v.1| := by rw [abs_mul,abs_of_nonneg (show 0≤C by linarith)]
      _ ≤ 9*S := by
        rw [hid]
        have hh := (abs_sub (perron a v - (a^2-a+a^2)*errL a v) (a*errM a v)).trans
          (add_le_add_left (abs_sub (perron a v) ((a^2-a+a^2)*errL a v)) (|a*errM a v|))
        rw [abs_mul,abs_mul,abs_of_nonneg hcoef,abs_of_nonneg ha0] at hh
        linarith
  have hy : |v.2.1|≤19*S := by
    have hyid : v.2.1 = errL a v+a*v.1 := by unfold errL; ring
    rw [hyid]
    have hh := abs_add_le (errL a v) (a*v.1)
    rw [abs_mul,abs_of_nonneg ha0] at hh
    have h1 := mul_le_mul_of_nonneg_left hx ha0
    have h2 := mul_le_mul_of_nonneg_right ha2.le (show 0≤9*S by linarith)
    linarith
  have hz : |v.2.2|≤39*S := by
    have hzid : v.2.2 = errM a v+a*v.2.1 := by unfold errM; ring
    rw [hzid]
    have hh := abs_add_le (errM a v) (a*v.2.1)
    rw [abs_mul,abs_of_nonneg ha0] at hh
    have h1 := mul_le_mul_of_nonneg_left hy ha0
    have h2 := mul_le_mul_of_nonneg_right ha2.le (show 0≤19*S by linarith)
    linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem backN_cover_bound {a R K : ℝ} (ha1 : 1<a) (ha2 : a<2) (ha : a^3=a^2+a+1)
    (k : ℕ) (hR : 1≤R) (hRsq : R^2=a^k) {v : Triple ℝ} (hv : Bounded v K) :
    Bounded (backN k v) (800*R*K) := by
  have ha0 : 0<a := by linarith
  have hK : 0≤K := le_trans (abs_nonneg _) hv.1
  have hRK : 0≤R*K := mul_nonneg (by linarith) hK
  have henergy := energy_upper ha1 ha2 hv
  have hq : qEnergy a (backN k v) ≤ 36*(R*K)^2 := by
    rw [energy_backN ha0 ha,←hRsq]
    nlinarith [mul_le_mul_of_nonneg_left henergy.1 (sq_nonneg R)]
  have hb := (q_bounds ha1 ha2 (backN k v)).1
  have hl : |errL a (backN k v)|≤20*(R*K) := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (errM a (backN k v)), sq_nonneg (R*K)]
  have hm : |errM a (backN k v)|≤20*(R*K) := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (errL a (backN k v)), sq_nonneg (R*K)]
  have hp0 := perron_abs_bound ha1 ha2 hv
  have hpow0 : 0≤(a⁻¹)^k := by positivity
  have hpow1 : (a⁻¹)^k≤1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha1.le)
  have hp : |perron a (backN k v)|≤20*(R*K) := by
    rw [perron_backN ha0 ha,abs_mul,abs_of_nonneg hpow0]
    have h1 := mul_le_mul_of_nonneg_left hp0 hpow0
    have h2 := mul_le_mul_of_nonneg_right hpow1 (show 0≤5*K by positivity)
    have h3 := mul_le_mul_of_nonneg_right hR hK
    nlinarith
  have hr := recover_bound ha1 ha2 hl hm hp
  convert hr using 1; ring

theorem backN_transverse_bound {a R K : ℝ} (ha1 : 1<a) (ha2 : a<2) (ha : a^3=a^2+a+1)
    (k : ℕ) (hR : 1≤R) (hRsq : R^2=a^k) (hK : 0≤K)
    {v : Triple ℝ} (hv0 : v.1=0) (hv : Bounded (backN k v) (R*K)) :
    Bounded v (60*K) := by
  have ha0 : 0<a := by linarith
  have hh := (energy_upper ha1 ha2 hv).1
  rw [energy_backN ha0 ha,←hRsq] at hh
  have hq : qEnergy a v≤36*K^2 := by
    apply le_of_mul_le_mul_left _ (show 0<R^2 by positivity)
    nlinarith
  have hq2 := (q_bounds ha1 ha2 v).1
  have hl : |errL a v|≤20*K := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (errM a v),sq_nonneg K]
  have hm : |errM a v|≤20*K := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (errL a v),sq_nonneg K]
  have hy : |v.2.1|≤20*K := by simpa [errL,hv0] using hl
  have hzid : v.2.2 = errM a v + a*v.2.1 := by simp [errM]
  have hz : |v.2.2|≤60*K := by
    rw [hzid]
    have hh := abs_add_le (errM a v) (a*v.2.1)
    rw [abs_mul,abs_of_pos ha0] at hh
    have h1 := mul_le_mul_of_nonneg_left hy ha0.le
    have h2 := mul_le_mul_of_nonneg_right ha2.le (show 0≤20*K by positivity)
    linarith
  refine ⟨?_,by linarith,hz⟩
  simpa [hv0] using (show 0≤60*K by positivity)


def LEVec (v w : Triple ℝ) : Prop :=
  v.1≤w.1 ∧ v.2.1≤w.2.1 ∧ v.2.2≤w.2.2
def eig (a : ℝ) : Triple ℝ := (1,a,a^2)
def PosR (v : Triple ℝ) : Prop := 0<v.1 ∧ 0<v.2.1 ∧ 0<v.2.2

theorem adv_mono {v w : Triple ℝ} (h : LEVec v w) : LEVec (adv v) (adv w) := by
  rcases h with ⟨h1,h2,h3⟩
  exact ⟨h2,h3,by dsimp [adv]; linarith⟩

theorem advN_mono (k : ℕ) {v w : Triple ℝ} (h : LEVec v w) : LEVec (advN k v) (advN k w) := by
  induction k with
  | zero => exact h
  | succ k ih => exact adv_mono ih

theorem adv_posR {v : Triple ℝ} (h : PosR v) : PosR (adv v) := by
  rcases h with ⟨h1,h2,h3⟩
  exact ⟨h2,h3,by dsimp [adv]; linarith⟩

theorem advN_posR (k : ℕ) {v : Triple ℝ} (h : PosR v) : PosR (advN k v) := by
  induction k with
  | zero => exact h
  | succ k ih => exact adv_posR ih

theorem adv_eig {a : ℝ} (ha : a^3=a^2+a+1) : adv (eig a)=scale a (eig a) := by
  apply Prod.ext
  · simp [adv,eig,scale]
  · apply Prod.ext
    · simp [adv,eig,scale]; ring
    · change 1+a+a^2=a*a^2
      nlinarith

theorem advN_eig {a : ℝ} (ha : a^3=a^2+a+1) (k : ℕ) :
    advN k (eig a) = scale (a^k) (eig a) := by
  induction k with
  | zero =>
    simp [advN,scale]
  | succ k ih =>
    rw [advN,ih,adv_scale,adv_eig ha]
    apply Prod.ext
    · simp [scale,pow_succ,eig]
    · apply Prod.ext <;> simp [scale,pow_succ,eig] <;> ring

theorem advN_add {R : Type*} [Add R] (k l : ℕ) (v : Triple R) :
    advN (k+l) v = advN k (advN l v) := by
  induction k with
  | zero => simp [advN]
  | succ k ih =>
    rw [show k.succ+l=k+l+1 by omega,advN,ih,advN]

theorem real_pos_of_int {v : Triple ℤ} (h : Pos v) : PosR (castV v) := by
  rcases h with ⟨h1,h2,h3⟩
  refine ⟨?_,?_,?_⟩
  · change (0:ℝ)<(v.1:ℝ); exact_mod_cast h1
  · change (0:ℝ)<(v.2.1:ℝ); exact_mod_cast h2
  · change (0:ℝ)<(v.2.2:ℝ); exact_mod_cast h3

theorem row_test_bound {a : ℝ} (ha1 : 1<a) (ha : a^3=a^2+a+1) (k : ℕ) :
    0<(advN k ((1,1,4):Triple ℝ)).1 ∧ (advN k ((1,1,4):Triple ℝ)).1 ≤ 4*a^k := by
  constructor
  · exact (advN_posR k (by norm_num [PosR] : PosR ((1,1,4):Triple ℝ))).1
  · have ht : LEVec ((1,1,4):Triple ℝ) (scale 4 (eig a)) := by
      change (1:ℝ)≤4*1 ∧ 1≤4*a ∧ 4≤4*a^2
      refine ⟨by norm_num,by linarith,?_⟩
      nlinarith [mul_nonneg (show 0≤a-1 by linarith) (show 0≤a+1 by linarith)]
    have hh := (advN_mono k ht).1
    rw [advN_scale,advN_eig ha] at hh
    simpa [scale,eig] using hh

theorem coordinate_growth {a M : ℝ} (ha1 : 1<a) (ha2 : a<2) (ha : a^3=a^2+a+1)
    {k : ℕ} (hk : 3≤k) {v : Triple ℝ} (hv : PosR v)
    (hM : 0≤M) (hmax : M≤v.1 ∨ M≤v.2.1 ∨ M≤v.2.2) :
    M*a^k ≤ 32*(advN k v).1 := by
  have ha0 : 0<a := by linarith
  have h3 : M≤(advN 3 v).1 ∧ M≤(advN 3 v).2.1 ∧ M≤(advN 3 v).2.2 := by
    rcases hv with ⟨hx,hy,hz⟩
    rcases hmax with h|h|h <;> simp only [advN,adv] <;> exact ⟨by linarith,by linarith,by linarith⟩
  have haSq : a^2≤4 := by nlinarith [mul_nonneg (show 0≤2-a by linarith) (show 0≤a+2 by linarith)]
  have hle : LEVec (scale (M/4) (eig a)) (advN 3 v) := by
    rcases h3 with ⟨h1,h2,h3⟩
    simp only [LEVec,scale,eig,mul_one]
    have h2' := mul_le_mul_of_nonneg_left ha2.le (show 0≤M/4 by positivity)
    have h3' := mul_le_mul_of_nonneg_left haSq (show 0≤M/4 by positivity)
    exact ⟨by linarith,by linarith,by linarith⟩
  have hh := (advN_mono (k-3) hle).1
  rw [advN_scale,advN_eig ha,←advN_add] at hh
  rw [show k-3+3=k by omega] at hh
  change M/4*(a^(k-3)*1) ≤ (advN k v).1 at hh
  rw [mul_one] at hh
  have hp : 0≤4*a^3 := by positivity
  have hf := mul_le_mul_of_nonneg_right hh hp
  have ha3 : a^3≤8 := by
    calc a^3 ≤ 2^3 := pow_le_pow_left₀ ha0.le ha2.le _
      _ = 8 := by norm_num
  have hn : 0≤(advN k v).1 := (advN_posR k hv).1.le
  calc
    M*a^k = M*(a^(k-3)*a^3) := by rw [←pow_add,show k-3+3=k by omega]
    _ = (M/4*a^(k-3))*(4*a^3) := by ring
    _ ≤ (advN k v).1*(4*a^3) := hf
    _ ≤ 32*(advN k v).1 := by nlinarith [mul_le_mul_of_nonneg_left ha3 hn]

theorem slow_bound_from_n {a R : ℝ} (ha1 : 1<a) (ha2 : a<2) (ha : a^3=a^2+a+1)
    {n k : ℕ} (hk : 3≤k) (_hR : 1≤R) (hn : (n:ℝ) ≤ 6400*a^k*R)
    {v : Triple ℤ} (hv : Hit n k v) : Bounded (castV v) (204800*R) := by
  have hp := real_pos_of_int hv.1
  have hN : (advN k (castV v)).1=(n:ℝ) := by
    rw [←cast_advN]
    change ((advN k v).1:ℝ)=(n:ℝ)
    exact_mod_cast hv.2
  have ha0 : 0<a := by linarith
  have hkpos : 0<a^k := pow_pos ha0 _
  rcases hp with ⟨h1,h2,h3⟩
  constructor
  · rw [abs_of_pos h1]
    apply le_of_mul_le_mul_right _ hkpos
    have h := coordinate_growth ha1 ha2 ha hk ⟨h1,h2,h3⟩ h1.le (Or.inl le_rfl)
    rw [hN] at h
    nlinarith
  constructor
  · rw [abs_of_pos h2]
    apply le_of_mul_le_mul_right _ hkpos
    have h := coordinate_growth ha1 ha2 ha hk ⟨h1,h2,h3⟩ h2.le (Or.inr (Or.inl le_rfl))
    rw [hN] at h
    nlinarith
  · rw [abs_of_pos h3]
    apply le_of_mul_le_mul_right _ hkpos
    have h := coordinate_growth ha1 ha2 ha hk ⟨h1,h2,h3⟩ h3.le (Or.inr (Or.inr le_rfl))
    rw [hN] at h
    nlinarith


theorem floor_error (x : ℝ) : |(⌊x⌋:ℝ)-x|≤1 := by
  apply abs_le.mpr
  constructor
  · linarith [Int.lt_floor_add_one x]
  · linarith [Int.floor_le x]

theorem maximal_n_bound {a R : ℝ} (ha1 : 1<a) (ha2 : a<2) (ha : a^3=a^2+a+1)
    {n k : ℕ} (hR : 1≤R) (hRsq : R^2=a^k) {v : Triple ℤ} (hv : Slow n k v) :
    (n:ℝ) ≤ 6400*a^k*R := by
  by_contra! hc
  let H : ℝ := (advN k ((1,1,4):Triple ℝ)).1
  have hH : 0<H ∧ H≤4*a^k := row_test_bound ha1 ha k
  let r : ℝ := n/H
  have hr : 1600*R < r := by
    apply (lt_div_iff₀ hH.1).2
    have h := mul_le_mul_of_nonneg_left hH.2 (show 0≤1600*R by positivity)
    nlinarith
  let X : Triple ℝ := scale r (1,1,4)
  let Y : Triple ℝ := advN k X
  have hY : Y.1=(n:ℝ) := by
    dsimp [Y,X]
    rw [advN_scale]
    change (n:ℝ)/H*H=(n:ℝ)
    field_simp [hH.1.ne']
  let iy : Triple ℤ := ((n:ℤ),⌊Y.2.1⌋,⌊Y.2.2⌋)
  let ix : Triple ℤ := backN k iy
  have hround : Bounded (subV (castV iy) Y) 1 := by
    refine ⟨?_,floor_error _,floor_error _⟩
    change |(n:ℝ)-Y.1|≤1
    rw [hY,sub_self,abs_zero]
    norm_num
  have herror := backN_cover_bound ha1 ha2 ha k hR hRsq hround
  rw [backN_sub,←cast_backN,show backN k Y=X by exact backN_advN k X] at herror
  change Bounded (subV (castV ix) X) (800*R*1) at herror
  rcases herror with ⟨h1,h2,h3⟩
  have h1' := (abs_le.mp h1)
  have h2' := (abs_le.mp h2)
  have h3' := (abs_le.mp h3)
  change -(800*R*1)≤(ix.1:ℝ)-r*1 ∧ (ix.1:ℝ)-r*1≤800*R*1 at h1'
  change -(800*R*1)≤(ix.2.1:ℝ)-r*1 ∧ (ix.2.1:ℝ)-r*1≤800*R*1 at h2'
  change -(800*R*1)≤(ix.2.2:ℝ)-r*4 ∧ (ix.2.2:ℝ)-r*4≤800*R*1 at h3'
  have hx : 0<(ix.1:ℝ) := by linarith
  have hy : 0<(ix.2.1:ℝ) := by linarith
  have hz : 0<(ix.2.2:ℝ) := by linarith
  have hcone : (ix.1:ℝ)+(ix.2.1:ℝ)<(ix.2.2:ℝ) := by linarith
  have hhit : Hit n k ix := by
    refine ⟨⟨by exact_mod_cast hx,by exact_mod_cast hy,by exact_mod_cast hz⟩,?_⟩
    dsimp [ix]
    rw [advN_backN]
  have hcontra := no_extension hv hhit
  exact (not_lt_of_ge hcontra) (by exact_mod_cast hcone)

theorem positive_difference_bound {v w : Triple ℤ} {K : ℝ}
    (hv : Pos v) (hw : Pos w) (hbv : Bounded (castV v) K) (hbw : Bounded (castV w) K) :
    Bounded (subV (castV v) (castV w)) K := by
  rcases real_pos_of_int hv with ⟨hv1,hv2,hv3⟩
  rcases real_pos_of_int hw with ⟨hw1,hw2,hw3⟩
  rcases hbv with ⟨bv1,bv2,bv3⟩
  rcases hbw with ⟨bw1,bw2,bw3⟩
  rw [abs_of_pos hv1] at bv1
  rw [abs_of_pos hv2] at bv2
  rw [abs_of_pos hv3] at bv3
  rw [abs_of_pos hw1] at bw1
  rw [abs_of_pos hw2] at bw2
  rw [abs_of_pos hw3] at bw3
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    simp only [subV] <;> linarith

theorem integer_fibre_coordinate_bound {a R : ℝ} (ha1 : 1<a) (ha2 : a<2) (ha : a^3=a^2+a+1)
    {n k : ℕ} (hn : 3≤n) (hR : 1≤R) (hRsq : R^2=a^k)
    {v w : Triple ℤ} (hv : Slow n k v) (hw : Hit n k w) :
    Bounded (castV (subV (advN k w) (advN k v))) 12288000 := by
  have hk := slow_index_ge_three hn hv
  have hN := maximal_n_bound ha1 ha2 ha hR hRsq hv
  have h1 := slow_bound_from_n ha1 ha2 ha hk hR hN hv.1
  have h2 := slow_bound_from_n ha1 ha2 ha hk hR hN hw
  have hd := positive_difference_bound hw.1 hv.1.1 h2 h1
  let z := subV (advN k w) (advN k v)
  have hz0 : (castV z).1=0 := by
    simp [z,castV,subV,hw.2,hv.1.2]
  have hz : backN k (castV z) = subV (castV w) (castV v) := by
    rw [←cast_backN]
    simp only [z,backN_sub,backN_advN,cast_sub]
  have hzd : Bounded (backN k (castV z)) (R*204800) := by
    rw [hz,mul_comm R]
    exact hd
  have h := backN_transverse_bound ha1 ha2 ha k hR hRsq (by norm_num : 0≤(204800:ℝ)) hz0 hzd
  norm_num at h
  exact h

theorem root_exists : ∃ a : ℝ, 1<a ∧ a<2 ∧ a^3=a^2+a+1 := by
  let f : ℝ → ℝ := fun a => a^3-a^2-a-1
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hzero : (0:ℝ)∈Set.Icc (f 1) (f 2) := by norm_num [f,Set.mem_Icc]
  obtain ⟨a,ha,hfa⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)≤2) hcont.continuousOn hzero
  have hroot : a^3=a^2+a+1 := by dsimp [f] at hfa; linarith
  refine ⟨a,lt_of_le_of_ne ha.1 ?_,lt_of_le_of_ne ha.2 ?_,hroot⟩
  · intro he
    rw [←he] at hroot
    norm_num at hroot
  · intro he
    rw [he] at hroot
    norm_num at hroot

theorem scale_exists {a : ℝ} (ha : 1<a) (k : ℕ) : ∃ R:ℝ, 1≤R ∧ R^2=a^k := by
  have h : 1≤a^k := one_le_pow₀ ha.le
  refine ⟨Real.sqrt (a^k), ?_,Real.sq_sqrt (by positivity)⟩
  exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using h)

def intBoxCode (x : ℤ) (h : -(12288000:ℤ)≤x ∧ x≤12288000) : Fin 24576001 :=
  ⟨(x+12288000).toNat, (Int.toNat_lt (by omega)).mpr (by omega)⟩

theorem intBoxCode_inj {x y : ℤ} {hx : -(12288000:ℤ)≤x ∧ x≤12288000}
    {hy : -(12288000:ℤ)≤y ∧ y≤12288000} (h : intBoxCode x hx=intBoxCode y hy) : x=y := by
  have hh := congrArg Fin.val h
  change (x+12288000).toNat=(y+12288000).toNat at hh
  have hx' := Int.toNat_of_nonneg (show 0≤x+12288000 by omega)
  have hy' := Int.toNat_of_nonneg (show 0≤y+12288000 by omega)
  omega

theorem uniform_injection (n : ℕ) (hn : 3≤n) :
    ∃ f : {v : Triple ℤ // SlowWalk n v} → Fin 24576001 × Fin 24576001,
      Function.Injective f := by
  classical
  by_cases hne : Nonempty {v : Triple ℤ // SlowWalk n v}
  · obtain ⟨⟨v0,k,hv0⟩⟩ := hne
    obtain ⟨a,ha1,ha2,ha⟩ := root_exists
    obtain ⟨R,hR,hRsq⟩ := scale_exists ha1 k
    have hsame (v : {v : Triple ℤ // SlowWalk n v}) : Hit n k v.1 := by
      obtain ⟨l,hl⟩ := v.2
      have hkl := hv0.2 l _ hl.1
      have hlk := hl.2 k _ hv0.1
      have he : l=k := by omega
      simpa [he] using hl.1
    let z (v : {v : Triple ℤ // SlowWalk n v}) := subV (advN k v.1) (advN k v0)
    have hz1 (v : {v : Triple ℤ // SlowWalk n v}) : (z v).1=0 := by
      simp [z,subV,(hsame v).2,hv0.1.2]
    have hb (v : {v : Triple ℤ // SlowWalk n v}) :
        (-(12288000:ℤ)≤(z v).2.1 ∧ (z v).2.1≤12288000) ∧
        (-(12288000:ℤ)≤(z v).2.2 ∧ (z v).2.2≤12288000) := by
      have h := integer_fibre_coordinate_bound ha1 ha2 ha hn hR hRsq hv0 (hsame v)
      change Bounded (castV (z v)) 12288000 at h
      have h1 := abs_le.mp h.2.1
      have h2 := abs_le.mp h.2.2
      change -(12288000:ℝ)≤((z v).2.1:ℝ) ∧ ((z v).2.1:ℝ)≤12288000 at h1
      change -(12288000:ℝ)≤((z v).2.2:ℝ) ∧ ((z v).2.2:ℝ)≤12288000 at h2
      exact ⟨⟨by exact_mod_cast h1.1,by exact_mod_cast h1.2⟩,⟨by exact_mod_cast h2.1,by exact_mod_cast h2.2⟩⟩
    let f (v : {v : Triple ℤ // SlowWalk n v}) :=
      (intBoxCode (z v).2.1 (hb v).1,intBoxCode (z v).2.2 (hb v).2)
    refine ⟨f,?_⟩
    intro v w he
    have h2 := intBoxCode_inj (hx:=(hb v).1) (hy:=(hb w).1) (congrArg Prod.fst he)
    have h3 := intBoxCode_inj (hx:=(hb v).2) (hy:=(hb w).2) (congrArg Prod.snd he)
    have hz : z v=z w := by
      apply Prod.ext
      · rw [hz1,hz1]
      · exact Prod.ext h2 h3
    have hback := congrArg (backN k) hz
    simp only [z, backN_sub,backN_advN] at hback
    apply Subtype.ext
    apply Prod.ext
    · have hh := congrArg Prod.fst hback
      simp only [subV] at hh
      omega
    · apply Prod.ext
      · have hh := congrArg (fun z : Triple ℤ => z.2.1) hback
        simp only [subV] at hh
        omega
      · have hh := congrArg (fun z : Triple ℤ => z.2.2) hback
        simp only [subV] at hh
        omega
  · have : IsEmpty {v : Triple ℤ // SlowWalk n v} := not_nonempty_iff.mp hne
    exact ⟨fun v => isEmptyElim v,fun v => isEmptyElim v⟩

theorem slow_uniform_finite (n : ℕ) (hn : 3≤n) :
    Finite {v : Triple ℤ // SlowWalk n v} := by
  obtain ⟨f,hf⟩ := uniform_injection n hn
  exact Finite.of_injective f hf

theorem slow_uniform_count (n : ℕ) (hn : 3≤n) :
    Nat.card {v : Triple ℤ // SlowWalk n v} ≤ 24576001^2 := by
  obtain ⟨f,hf⟩ := uniform_injection n hn
  have hh := Nat.card_le_card_of_injective f hf
  simpa using hh


theorem adv_pos {v : Triple ℤ} (h : Pos v) : Pos (adv v) := by
  rcases h with ⟨h1,h2,h3⟩
  exact ⟨h2,h3,by dsimp [adv]; omega⟩

theorem advN_pos (k : ℕ) {v : Triple ℤ} (h : Pos v) : Pos (advN k v) := by
  induction k with
  | zero => exact h
  | succ k ih => exact adv_pos ih

theorem hit_ge_three {n k : ℕ} {v : Triple ℤ} (hk : 3≤k) (h : Hit n k v) : 3≤n := by
  have hp := advN_pos (k-3) h.1
  have hh := h.2
  rw [←show 3+(k-3)=k by omega,advN_add] at hh
  change (advN (k-3) v).1 + (advN (k-3) v).2.1 + (advN (k-3) v).2.2 = (n:ℤ) at hh
  rcases hp with ⟨h1,h2,h3⟩
  omega

theorem slow_small_infinite (n : ℕ) (hn : 0<n) (hn2 : n≤2) :
    Infinite {v : Triple ℤ // SlowWalk n v} := by
  let f (j : ℕ) : {v : Triple ℤ // SlowWalk n v} := ⟨((j:ℤ)+1,1,n),by
    refine ⟨2,⟨⟨⟨by change (0:ℤ)<(j:ℤ)+1; omega,by norm_num,by change (0:ℤ)<(n:ℤ); exact_mod_cast hn⟩,rfl⟩,?_⟩⟩
    intro k w hw
    by_contra! h
    have := hit_ge_three (by omega) hw
    omega⟩
  refine Infinite.of_injective f ?_
  intro i j h
  have H := congrArg (fun z : {v : Triple ℤ // SlowWalk n v} => z.1.1) h
  change (i:ℤ)+1=(j:ℤ)+1 at H
  omega

theorem spiro_question_three_three :
    ∃ c : ℕ, ∀ n : ℕ, 0<n →
      Infinite {v : Triple ℤ // SlowWalk n v} ∨
      (Finite {v : Triple ℤ // SlowWalk n v} ∧ Nat.card {v : Triple ℤ // SlowWalk n v}≤c) := by
  refine ⟨24576001^2,?_⟩
  intro n hn
  by_cases h : n≤2
  · exact Or.inl (slow_small_infinite n hn h)
  · exact Or.inr ⟨slow_uniform_finite n (by omega),slow_uniform_count n (by omega)⟩

#print axioms walkTerm_initial
#print axioms walkTerm_recurrence
#print axioms hit_fibre
#print axioms extend_one
#print axioms energy_backN
#print axioms q_bounds
#print axioms backN_cover_bound
#print axioms backN_transverse_bound
#print axioms coordinate_growth
#print axioms maximal_n_bound
#print axioms integer_fibre_coordinate_bound
#print axioms uniform_injection
#print axioms slow_small_infinite
#print axioms spiro_question_three_three
#print axioms slow_uniform_count
end D5.S3.Arith.Recurrence.SlowTribonacciWalks
