/- GID: D5/S3/LinearAlgebra/RationalCPOrderEleven
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/RationalCPOrderEleven
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact covariance obstruction for the explicit order-eleven nonnegative Gram matrix. -/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
open scoped Matrix BigOperators
set_option autoImplicit false
namespace D5.S3.LinearAlgebra.RationalCPOrderEleven

def witness : Matrix (Fin 11) (Fin 11) ℚ :=
  !![312,0,104,104,104,104,104,104,3120,3120,0;
  0,312,104,104,104,104,104,104,0,0,3120;
  104,104,208,104,0,0,0,104,1079,1053,1079;
  104,104,104,208,104,0,0,0,1079,1053,1118;
  104,104,0,104,208,104,0,0,975,1131,1040;
  104,104,0,0,104,208,104,0,975,1131,962;
  104,104,0,0,0,104,208,104,1066,936,1001;
  104,104,104,0,0,0,104,208,1066,936,1040;
  3120,0,1079,1079,975,975,1066,1066,31304,31122,0;
  3120,0,1053,1053,1131,1131,936,936,31122,31512,0;
  0,3120,1079,1118,1040,962,1001,1040,0,0,31344]

/-- Two necessary covariance forms, before converting the scalar to the irrational root. -/
theorem covariance_forces_square (s : ℚ)
    (hp : ∀ x y : ℚ, 0 ≤ s/3*x^2 + x*y/2 + s*y^2)
    (hm : ∀ x y z : ℚ, 0 ≤ (1-s)/3*x^2 + (1+s)/3*y^2 +
      (x+y)*z/2 + (6/13)*z^2) :
    0 < s ∧ s^2 = 3/16 := by
  have hs : 0 < s := by
    have h := hp 1 (-1)
    norm_num at h
    linarith
  have hplus := hp s (-1/4)
  have hf : 0 ≤ (s^2/3-1/16)*s := by
    convert hplus using 1; ring
  have hlow := nonneg_of_mul_nonneg_left hf hs
  have ha := hm 1 0 0
  have hb := hm 0 1 0
  norm_num at ha hb
  have hs1 : s < 1 := by
    by_contra! h
    have he : s = 1 := by linarith
    have hbad := hm (-10) 0 1
    rw [he] at hbad
    norm_num at hbad
  have hsm : -1 < s := by linarith
  have hpos : 0 < 1 - s^2 := by nlinarith
  have hminus := hm (-3*(1+s)) (-3*(1-s)) (4*(1-s^2))
  have hg : 0 ≤ (96/13*(1-s^2)-6)*(1-s^2) := by
    convert hminus using 1; ring
  have hu := nonneg_of_mul_nonneg_left hg hpos
  exact ⟨hs, by linarith⟩

/-- No rational covariance scalar can meet the two exact tests. -/
theorem rational_covariance_impossible (s : ℚ)
    (hp : ∀ x y : ℚ, 0 ≤ s/3*x^2 + x*y/2 + s*y^2)
    (hm : ∀ x y z : ℚ, 0 ≤ (1-s)/3*x^2 + (1+s)/3*y^2 +
      (x+y)*z/2 + (6/13)*z^2) : False := by
  obtain ⟨hs, he⟩ := covariance_forces_square s hp hm
  have hr : Irrational (Real.sqrt 3) := by norm_num
  have hq : (4*s : ℚ) ^ 2 = 3 := by nlinarith
  have hcast : ((4*s : ℚ) : ℝ)^2 = 3 := by exact_mod_cast hq
  have hnonneg : 0 ≤ ((4*s : ℚ) : ℝ) := by exact_mod_cast (show 0 ≤ 4*s by positivity)
  have hroot : Real.sqrt 3 = ((4*s : ℚ) : ℝ) := by
    have hsqrt := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have hn := Real.sqrt_nonneg (3:ℝ)
    nlinarith
  exact hr.ne_rat (4*s) hroot

variable {κ : Type*} [Fintype κ]
def ip (x y : κ → ℚ) : ℚ := ∑ k, x k * y k

theorem ip_comm (x y : κ → ℚ) : ip x y = ip y x := by
  unfold ip
  congr 1
  funext k
  ring

theorem ip_add (x y z : κ → ℚ) : ip (fun k => x k + y k) z = ip x z + ip y z := by
  simp [ip, add_mul, Finset.sum_add_distrib]

theorem ip_sub (x y z : κ → ℚ) : ip (fun k => x k - y k) z = ip x z - ip y z := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

theorem ip_scale (a : ℚ) (x y : κ → ℚ) :
    ip (fun k => a*x k) y = a * ip x y := by
  simp [ip, mul_assoc, Finset.mul_sum]

theorem ip_add_right (x y z : κ → ℚ) : ip x (fun k => y k + z k) = ip x y + ip x z := by
  rw [ip_comm x,ip_add,ip_comm y,ip_comm z]

theorem ip_sub_right (x y z : κ → ℚ) : ip x (fun k => y k - z k) = ip x y - ip x z := by
  rw [ip_comm x,ip_sub,ip_comm y,ip_comm z]

theorem ip_scale_right (a : ℚ) (x y : κ → ℚ) :
    ip x (fun k => a*y k) = a * ip x y := by rw [ip_comm x,ip_scale,ip_comm y]

theorem ip_self_nonneg (x : κ → ℚ) : 0 ≤ ip x x := by
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)

theorem ip_zero_atoms (x y : κ → ℚ) (h : ∀ k, 0 ≤ x k*y k) (hzero : ip x y = 0) :
    ∀ k, x k*y k = 0 := by
  intro k
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => h k)).mp hzero k (Finset.mem_univ k)

def IsGram (f : Fin 11 → κ → ℚ) : Prop :=
  ∀ i j, ip (f i) (f j) = witness i j

def xp (f : Fin 11 → κ → ℚ) (k : κ) : ℚ := f 8 k - 10 * f 0 k
def yp (f : Fin 11 → κ → ℚ) (k : κ) : ℚ := f 9 k - 10 * f 0 k
def xm (f : Fin 11 → κ → ℚ) (k : κ) : ℚ := f 10 k - 10 * f 1 k
def vc (z : Fin 6 → κ → ℚ) (k : κ) : ℚ := z 1 k-z 2 k
def uc (z : Fin 6 → κ → ℚ) (k : κ) : ℚ := z 1 k-z 2 k + 2*z 3 k - 2*z 4 k
def wc (z : Fin 6 → κ → ℚ) (k : κ) : ℚ := z 2 k-z 3 k


def zrow (f : Fin 11 → κ → ℚ) : Fin 6 → κ → ℚ :=
  ![f 2,f 3,f 4,f 5,f 6,f 7]

def evenNull (f : Fin 11 → κ → ℚ) (k : κ) : ℚ :=
  f 2 k + f 4 k + f 6 k - f 0 k - f 1 k
def oddNull (f : Fin 11 → κ → ℚ) (k : κ) : ℚ :=
  f 3 k + f 5 k + f 7 k - f 0 k - f 1 k

theorem witness_zero_atoms (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) {i j : Fin 11} (hz : witness i j = 0) :
    ∀ k, f i k*f j k = 0 := by
  exact ip_zero_atoms _ _ (fun k => mul_nonneg (hn i k) (hn j k)) ((hg i j).trans hz)

theorem witness_parity_null (f : Fin 11 → κ → ℚ) (hg : IsGram f) :
    ∀ k, evenNull f k = 0 ∧ oddNull f k = 0 := by
  change ∀ i j, ip (f i) (f j) = witness i j at hg
  have he : ip (evenNull f) (evenNull f) = 0 := by
    unfold evenNull
    norm_num [ip_add, ip_sub, ip_scale, ip_add_right, ip_sub_right, ip_scale_right, hg, witness, zrow, xp, yp, xm, vc, uc, wc, evenNull, oddNull]
  have ho : ip (oddNull f) (oddNull f) = 0 := by
    unfold oddNull
    norm_num [ip_add, ip_sub, ip_scale, ip_add_right, ip_sub_right, ip_scale_right, hg, witness, zrow, xp, yp, xm, vc, uc, wc, evenNull, oddNull]
  intro k
  have h1 := ip_zero_atoms _ _ (fun k => mul_self_nonneg _) he k
  have h2 := ip_zero_atoms _ _ (fun k => mul_self_nonneg _) ho k
  exact ⟨(mul_self_eq_zero.mp h1), (mul_self_eq_zero.mp h2)⟩

theorem witness_response_moments (f : Fin 11 → κ → ℚ) (hg : IsGram f) :
    ip (xp f) (xp f) = 104 ∧ ip (xp f) (yp f) = -78 ∧
    ip (yp f) (yp f) = 312 ∧ ip (xm f) (xm f) = 144 ∧
    ip (vc (zrow f)) (xp f) = 104 ∧ ip (vc (zrow f)) (yp f) = -78 ∧
    ip (uc (zrow f)) (xp f) = -78 ∧ ip (uc (zrow f)) (yp f) = 312 ∧
    ip (vc (zrow f)) (xm f) = 78 ∧ ip (wc (zrow f)) (xm f) = 78 := by
  change ∀ i j, ip (f i) (f j) = witness i j at hg
  unfold xp yp xm vc uc wc zrow
  norm_num [ip_add, ip_sub, ip_scale, ip_add_right, ip_sub_right, ip_scale_right, hg, witness, zrow, xp, yp, xm, vc, uc, wc, evenNull, oddNull]


/-- The alternating edge-mass Gram with a common vertex mass 104. -/
def cycleGram (m : ℚ) : Matrix (Fin 6) (Fin 6) ℚ :=
  !![104,m,0,0,0,104-m;
     m,104,104-m,0,0,0;
     0,104-m,104,m,0,0;
     0,0,m,104,104-m,0;
     0,0,0,104-m,104,m;
     104-m,0,0,0,m,104]

def NonNeighbor (i j : Fin 6) : Prop :=
  i ≠ j ∧ (i.val+1)%6 ≠ j.val ∧ (j.val+1)%6 ≠ i.val

theorem cycle_moments (z : Fin 6 → κ → ℚ) (e : κ → ℚ)
    (heven : ∀ k, z 0 k + z 2 k + z 4 k = e k)
    (hodd : ∀ k, z 1 k + z 3 k + z 5 k = e k)
    (hzero : ∀ i j, NonNeighbor i j → ∀ k, z i k*z j k = 0)
    (hrow : ∀ i, ip (z i) e = 104) :
    ∀ i j, ip (z i) (z j) = cycleGram (ip (z 0) (z 1)) i j := by
  have h02 : ip (z 0) (z 2) = 0 := by
    unfold ip
    simp [hzero 0 2 (by unfold NonNeighbor; decide : NonNeighbor 0 2)]
  have h20 : ip (z 2) (z 0) = 0 := by rw [ip_comm]; exact h02
  have h03 : ip (z 0) (z 3) = 0 := by
    unfold ip
    simp [hzero 0 3 (by unfold NonNeighbor; decide : NonNeighbor 0 3)]
  have h30 : ip (z 3) (z 0) = 0 := by rw [ip_comm]; exact h03
  have h04 : ip (z 0) (z 4) = 0 := by
    unfold ip
    simp [hzero 0 4 (by unfold NonNeighbor; decide : NonNeighbor 0 4)]
  have h40 : ip (z 4) (z 0) = 0 := by rw [ip_comm]; exact h04
  have h13 : ip (z 1) (z 3) = 0 := by
    unfold ip
    simp [hzero 1 3 (by unfold NonNeighbor; decide : NonNeighbor 1 3)]
  have h31 : ip (z 3) (z 1) = 0 := by rw [ip_comm]; exact h13
  have h14 : ip (z 1) (z 4) = 0 := by
    unfold ip
    simp [hzero 1 4 (by unfold NonNeighbor; decide : NonNeighbor 1 4)]
  have h41 : ip (z 4) (z 1) = 0 := by rw [ip_comm]; exact h14
  have h15 : ip (z 1) (z 5) = 0 := by
    unfold ip
    simp [hzero 1 5 (by unfold NonNeighbor; decide : NonNeighbor 1 5)]
  have h51 : ip (z 5) (z 1) = 0 := by rw [ip_comm]; exact h15
  have h24 : ip (z 2) (z 4) = 0 := by
    unfold ip
    simp [hzero 2 4 (by unfold NonNeighbor; decide : NonNeighbor 2 4)]
  have h42 : ip (z 4) (z 2) = 0 := by rw [ip_comm]; exact h24
  have h25 : ip (z 2) (z 5) = 0 := by
    unfold ip
    simp [hzero 2 5 (by unfold NonNeighbor; decide : NonNeighbor 2 5)]
  have h52 : ip (z 5) (z 2) = 0 := by rw [ip_comm]; exact h25
  have h35 : ip (z 3) (z 5) = 0 := by
    unfold ip
    simp [hzero 3 5 (by unfold NonNeighbor; decide : NonNeighbor 3 5)]
  have h53 : ip (z 5) (z 3) = 0 := by rw [ip_comm]; exact h35
  have hd0 : ip (z 0) (z 0) = 104 := by
    have he := hrow 0
    rw [show e = (fun k => z 0 k + z 2 k + z 4 k) from funext (fun k => (heven k).symm), ip_add_right, ip_add_right] at he
    linarith [h02,h04]
  have ha0 : ip (z 0) (z 5) + ip (z 0) (z 1) = 104 := by
    have he := hrow 0
    rw [show e = (fun k => z 1 k + z 3 k + z 5 k) from funext (fun k => (hodd k).symm), ip_add_right, ip_add_right] at he
    linarith [h03]
  have hd1 : ip (z 1) (z 1) = 104 := by
    have he := hrow 1
    rw [show e = (fun k => z 1 k + z 3 k + z 5 k) from funext (fun k => (hodd k).symm), ip_add_right, ip_add_right] at he
    linarith [h13,h15]
  have ha1 : ip (z 1) (z 0) + ip (z 1) (z 2) = 104 := by
    have he := hrow 1
    rw [show e = (fun k => z 0 k + z 2 k + z 4 k) from funext (fun k => (heven k).symm), ip_add_right, ip_add_right] at he
    linarith [h14]
  have hd2 : ip (z 2) (z 2) = 104 := by
    have he := hrow 2
    rw [show e = (fun k => z 0 k + z 2 k + z 4 k) from funext (fun k => (heven k).symm), ip_add_right, ip_add_right] at he
    linarith [h20,h24]
  have ha2 : ip (z 2) (z 1) + ip (z 2) (z 3) = 104 := by
    have he := hrow 2
    rw [show e = (fun k => z 1 k + z 3 k + z 5 k) from funext (fun k => (hodd k).symm), ip_add_right, ip_add_right] at he
    linarith [h25]
  have hd3 : ip (z 3) (z 3) = 104 := by
    have he := hrow 3
    rw [show e = (fun k => z 1 k + z 3 k + z 5 k) from funext (fun k => (hodd k).symm), ip_add_right, ip_add_right] at he
    linarith [h31,h35]
  have ha3 : ip (z 3) (z 2) + ip (z 3) (z 4) = 104 := by
    have he := hrow 3
    rw [show e = (fun k => z 0 k + z 2 k + z 4 k) from funext (fun k => (heven k).symm), ip_add_right, ip_add_right] at he
    linarith [h30]
  have hd4 : ip (z 4) (z 4) = 104 := by
    have he := hrow 4
    rw [show e = (fun k => z 0 k + z 2 k + z 4 k) from funext (fun k => (heven k).symm), ip_add_right, ip_add_right] at he
    linarith [h40,h42]
  have ha4 : ip (z 4) (z 3) + ip (z 4) (z 5) = 104 := by
    have he := hrow 4
    rw [show e = (fun k => z 1 k + z 3 k + z 5 k) from funext (fun k => (hodd k).symm), ip_add_right, ip_add_right] at he
    linarith [h41]
  have hd5 : ip (z 5) (z 5) = 104 := by
    have he := hrow 5
    rw [show e = (fun k => z 1 k + z 3 k + z 5 k) from funext (fun k => (hodd k).symm), ip_add_right, ip_add_right] at he
    linarith [h51,h53]
  have ha5 : ip (z 5) (z 4) + ip (z 5) (z 0) = 104 := by
    have he := hrow 5
    rw [show e = (fun k => z 0 k + z 2 k + z 4 k) from funext (fun k => (heven k).symm), ip_add_right, ip_add_right] at he
    linarith [h52]
  have hc0 : ip (z 1) (z 0) = ip (z 0) (z 1) := ip_comm _ _
  have hc1 : ip (z 2) (z 1) = ip (z 1) (z 2) := ip_comm _ _
  have hc2 : ip (z 3) (z 2) = ip (z 2) (z 3) := ip_comm _ _
  have hc3 : ip (z 4) (z 3) = ip (z 3) (z 4) := ip_comm _ _
  have hc4 : ip (z 5) (z 4) = ip (z 4) (z 5) := ip_comm _ _
  have hc5 : ip (z 0) (z 5) = ip (z 5) (z 0) := ip_comm _ _
  have he1 : ip (z 1) (z 2) = 104 - ip (z 0) (z 1) := by linarith [ha1,hc0]
  have he2 : ip (z 2) (z 3) = ip (z 0) (z 1) := by linarith [ha2,hc1,he1]
  have he3 : ip (z 3) (z 4) = 104 - ip (z 0) (z 1) := by linarith [ha3,hc2,he2]
  have he4 : ip (z 4) (z 5) = ip (z 0) (z 1) := by linarith [ha4,hc3,he3]
  have he5 : ip (z 5) (z 0) = 104 - ip (z 0) (z 1) := by linarith [ha5,hc4,he4]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cycleGram,hd0,hd1,hd2,hd3,hd4,hd5,hc0,hc1,hc2,hc3,hc4,hc5,he1,he2,he3,he4,he5,h02,h03,h04,h13,h14,h15,h20,h24,h25,h30,h31,h35,h40,h41,h42,h51,h52,h53]


def eventMask (z : Fin 6 → κ → ℚ) (e : κ → ℚ) : Fin 6 → κ → ℚ :=
  fun i k => if e k = 0 then 0 else z i k

theorem mask_event_ip (z : Fin 6 → κ → ℚ) (e : κ → ℚ) (i : Fin 6) :
    ip (eventMask z e i) e = ip (z i) e := by
  unfold ip
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : e k = 0 <;> simp [eventMask,h]

theorem mask_cycle (z : Fin 6 → κ → ℚ) (e g : κ → ℚ)
    (hAB : ∀ k, e k*g k = 0)
    (he : ∀ k, z 0 k + z 2 k + z 4 k = e k + g k)
    (ho : ∀ k, z 1 k + z 3 k + z 5 k = e k + g k)
    (hnn : ∀ i j, NonNeighbor i j → ∀ k, z i k*z j k = 0)
    (hrow : ∀ i, ip (z i) e = 104) :
    ∀ i j, ip (eventMask z e i) (eventMask z e j) =
       cycleGram (ip (eventMask z e 0) (eventMask z e 1)) i j := by
  apply cycle_moments _ e
  · intro k
    by_cases h : e k = 0
    · simp [eventMask,h]
    · have hg : g k = 0 := (mul_eq_zero.mp (hAB k)).resolve_left h
      simpa [eventMask,h,hg] using he k
  · intro k
    by_cases h : e k = 0
    · simp [eventMask,h]
    · have hg : g k = 0 := (mul_eq_zero.mp (hAB k)).resolve_left h
      simpa [eventMask,h,hg] using ho k
  · intro i j hij k
    by_cases h : e k = 0 <;> simp [eventMask,h,hnn i j hij k]
  · intro i
    rw [mask_event_ip]
    exact hrow i

def za (f : Fin 11 → κ → ℚ) : Fin 6 → κ → ℚ := eventMask (zrow f) (f 0)
def zb (f : Fin 11 → κ → ℚ) : Fin 6 → κ → ℚ := eventMask (zrow f) (f 1)

theorem witness_cycle_nonNeighbor (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) (i j : Fin 6) (h : NonNeighbor i j) (k : κ) :
    zrow f i k*zrow f j k = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [NonNeighbor] at h
  all_goals first
    | exact witness_zero_atoms f hg hn (i:=2) (j:=4) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=2) (j:=5) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=2) (j:=6) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=3) (j:=5) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=3) (j:=6) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=3) (j:=7) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=4) (j:=2) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=4) (j:=6) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=4) (j:=7) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=5) (j:=2) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=5) (j:=3) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=5) (j:=7) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=6) (j:=2) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=6) (j:=3) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=6) (j:=4) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=7) (j:=3) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=7) (j:=4) (by norm_num [witness]) k
    | exact witness_zero_atoms f hg hn (i:=7) (j:=5) (by norm_num [witness]) k

theorem witness_cycle_branch (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) :
    (∀ i j, ip (za f i) (za f j) = cycleGram (ip (za f 0) (za f 1)) i j) ∧
    (∀ i j, ip (zb f i) (zb f j) = cycleGram (ip (zb f 0) (zb f 1)) i j) := by
  have hAB := witness_zero_atoms f hg hn (i:=0) (j:=1) (by norm_num [witness])
  have hnull := witness_parity_null f hg
  have he : ∀ k, zrow f 0 k + zrow f 2 k + zrow f 4 k = f 0 k+f 1 k := by
    intro k
    have h := (hnull k).1
    simp [evenNull] at h
    simp [zrow]
    linarith
  have ho : ∀ k, zrow f 1 k + zrow f 3 k + zrow f 5 k = f 0 k+f 1 k := by
    intro k
    have h := (hnull k).2
    simp [oddNull] at h
    simp [zrow]
    linarith
  change ∀ i j, ip (f i) (f j) = witness i j at hg
  constructor
  · apply mask_cycle _ _ (f 1) hAB he ho (witness_cycle_nonNeighbor f hg hn)
    intro i
    fin_cases i <;> norm_num [zrow,hg,witness]
  · exact mask_cycle (zrow f) (f 1) (f 0) (fun k => by rw [mul_comm]; exact hAB k)
      (fun k => by rw [he,add_comm]) (fun k => by rw [ho,add_comm])
      (witness_cycle_nonNeighbor f hg hn)
      (by intro i; fin_cases i <;> norm_num [zrow,hg,witness])


theorem witness_z_zero_of_events_zero (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) (k : κ) (ha : f 0 k = 0) (hb : f 1 k = 0) :
    ∀ i, zrow f i k = 0 := by
  have h1 := (witness_parity_null f hg k).1
  have h2 := (witness_parity_null f hg k).2
  simp [evenNull,ha,hb] at h1
  simp [oddNull,ha,hb] at h2
  intro i
  fin_cases i <;> simp [zrow] <;> linarith [hn 2 k,hn 3 k,hn 4 k,hn 5 k,hn 6 k,hn 7 k]

theorem witness_edge_mass (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) :
    ip (za f 0) (za f 1) + ip (zb f 0) (zb f 1) = 104 := by
  have hAB := witness_zero_atoms f hg hn (i:=0) (j:=1) (by norm_num [witness])
  have h : ip (za f 0) (za f 1) + ip (zb f 0) (zb f 1) = ip (zrow f 0) (zrow f 1) := by
    unfold ip
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases ha : f 0 k = 0
    · by_cases hb : f 1 k = 0
      · simp [za,zb,eventMask,ha,hb,witness_z_zero_of_events_zero f hg hn k ha hb]
      · simp [za,zb,eventMask,ha,hb]
    · have hb : f 1 k = 0 := (mul_eq_zero.mp (hAB k)).resolve_left ha
      simp [za,zb,eventMask,ha,hb]
  rw [h]
  exact hg 2 3

/-- If each masked-off coordinate has zero cross mass atomwise, its total cross mass is unchanged. -/
theorem mask_cross_ip (z : Fin 6 → κ → ℚ) (e x : κ → ℚ)
    (h : ∀ k, e k = 0 → ∀ i, z i k*x k = 0) (i : Fin 6) :
    ip (eventMask z e i) x = ip (z i) x := by
  unfold ip
  apply Finset.sum_congr rfl
  intro k _
  by_cases he : e k = 0 <;> simp [eventMask,he,h k]

theorem witness_mask_xp (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) (i : Fin 6) :
    ip (za f i) (xp f) = ip (zrow f i) (xp f) := by
  apply mask_cross_ip
  intro k ha j
  by_cases hb : f 1 k = 0
  · simp [witness_z_zero_of_events_zero f hg hn k ha hb j]
  · have hy := witness_zero_atoms f hg hn (i:=1) (j:=8) (by norm_num [witness]) k
    have hx : f 8 k = 0 := (mul_eq_zero.mp hy).resolve_left hb
    simp [xp,ha,hx]

theorem witness_mask_yp (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) (i : Fin 6) :
    ip (za f i) (yp f) = ip (zrow f i) (yp f) := by
  apply mask_cross_ip
  intro k ha j
  by_cases hb : f 1 k = 0
  · simp [witness_z_zero_of_events_zero f hg hn k ha hb j]
  · have hy := witness_zero_atoms f hg hn (i:=1) (j:=9) (by norm_num [witness]) k
    have hx : f 9 k = 0 := (mul_eq_zero.mp hy).resolve_left hb
    simp [yp,ha,hx]

theorem witness_mask_xm (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) (i : Fin 6) :
    ip (zb f i) (xm f) = ip (zrow f i) (xm f) := by
  apply mask_cross_ip
  intro k hb j
  by_cases ha : f 0 k = 0
  · simp [witness_z_zero_of_events_zero f hg hn k ha hb j]
  · have hy := witness_zero_atoms f hg hn (i:=0) (j:=10) (by norm_num [witness]) k
    have hx : f 10 k = 0 := (mul_eq_zero.mp hy).resolve_left ha
    simp [xm,hb,hx]

theorem witness_mask_response (f : Fin 11 → κ → ℚ) (hg : IsGram f)
    (hn : ∀ i k, 0 ≤ f i k) :
    ip (vc (za f)) (xp f) = 104 ∧ ip (vc (za f)) (yp f) = -78 ∧
    ip (uc (za f)) (xp f) = -78 ∧ ip (uc (za f)) (yp f) = 312 ∧
    ip (vc (zb f)) (xm f) = 78 ∧ ip (wc (zb f)) (xm f) = 78 := by
  obtain ⟨_,_,_,_,h1,h2,h3,h4,h5,h6⟩ := witness_response_moments f hg
  unfold vc uc wc at *
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | simpa [vc,uc,wc,ip_sub,ip_add,ip_scale,witness_mask_xp f hg hn,witness_mask_yp f hg hn,witness_mask_xm f hg hn] using h1
    | simpa [vc,uc,wc,ip_sub,ip_add,ip_scale,witness_mask_xp f hg hn,witness_mask_yp f hg hn,witness_mask_xm f hg hn] using h2
    | simpa [vc,uc,wc,ip_sub,ip_add,ip_scale,witness_mask_xp f hg hn,witness_mask_yp f hg hn,witness_mask_xm f hg hn] using h3
    | simpa [vc,uc,wc,ip_sub,ip_add,ip_scale,witness_mask_xp f hg hn,witness_mask_yp f hg hn,witness_mask_xm f hg hn] using h4
    | simpa [vc,uc,wc,ip_sub,ip_add,ip_scale,witness_mask_xp f hg hn,witness_mask_yp f hg hn,witness_mask_xm f hg hn] using h5
    | simpa [vc,uc,wc,ip_sub,ip_add,ip_scale,witness_mask_xp f hg hn,witness_mask_yp f hg hn,witness_mask_xm f hg hn] using h6

theorem cycle_contrasts (z : Fin 6 → κ → ℚ) (m : ℚ)
    (h : ∀ i j, ip (z i) (z j) = cycleGram m i j) :
    ip (vc z) (vc z) = 2*m ∧ ip (uc z) (uc z) = 6*m ∧
    ip (vc z) (uc z) = 0 ∧ ip (wc z) (wc z) = 208-2*m ∧ ip (vc z) (wc z) = 0 := by
  unfold vc uc wc
  simp only [ip_sub,ip_add,ip_scale,ip_sub_right,ip_add_right,ip_scale_right,h]
  norm_num [cycleGram]
  repeat' constructor
  all_goals ring


theorem ip_two_square (a b : κ → ℚ) (x y : ℚ) :
    0 ≤ x^2*ip a a + 2*x*y*ip a b + y^2*ip b b := by
  have h := ip_self_nonneg (fun k => x*a k + y*b k)
  simp only [ip_add,ip_scale,ip_add_right,ip_scale_right] at h
  rw [ip_comm b a] at h
  convert h using 1; ring

theorem ip_three_square (a b c : κ → ℚ) (x y z : ℚ) :
    0 ≤ x^2*ip a a + y^2*ip b b + z^2*ip c c +
       2*x*y*ip a b + 2*x*z*ip a c + 2*y*z*ip b c := by
  have h := ip_self_nonneg (fun k => x*a k + y*b k + z*c k)
  simp only [ip_add,ip_scale,ip_add_right,ip_scale_right] at h
  rw [ip_comm b a,ip_comm c a,ip_comm c b] at h
  convert h using 1; ring

/-- A nonnegative rational Gram for the literal matrix is impossible at every finite width. -/
theorem no_rational_gram (f : Fin 11 → κ → ℚ) (hn : ∀ i k, 0 ≤ f i k) :
    ¬ IsGram f := by
  intro hg
  let m := ip (za f 0) (za f 1)
  let n := ip (zb f 0) (zb f 1)
  let s := m/52-1
  have hmass : m+n = 104 := witness_edge_mass f hg hn
  obtain ⟨hA,hB⟩ := witness_cycle_branch f hg hn
  obtain ⟨hav,hau,havu,_,_⟩ := cycle_contrasts (za f) m hA
  obtain ⟨hbv,_,_,hbw,hbvw⟩ := cycle_contrasts (zb f) n hB
  obtain ⟨hxx,hxy,hyy,hzz,_,_,_,_,_,_⟩ := witness_response_moments f hg
  obtain ⟨hvx,hvy,hux,huy,hvxm,hwxm⟩ := witness_mask_response f hg hn
  let p := fun k => vc (za f) k - xp f k
  let q := fun k => uc (za f) k - yp f k
  have hp : ip p p = 104*s := by
    dsimp [p,s]
    simp only [ip_sub,ip_sub_right]
    rw [ip_comm (xp f) (vc (za f)),hav,hvx,hxx]
    ring
  have hq : ip q q = 312*s := by
    dsimp [q,s]
    simp only [ip_sub,ip_sub_right]
    rw [ip_comm (yp f) (uc (za f)),hau,huy,hyy]
    ring
  have hpq : ip p q = 78 := by
    dsimp [p,q]
    simp only [ip_sub,ip_sub_right]
    rw [ip_comm (xp f) (uc (za f)),havu,hvy,hux,hxy]
    norm_num
  have hbvv : ip (vc (zb f)) (vc (zb f)) = 104*(1-s) := by
    rw [hbv]
    dsimp [s]
    linarith
  have hbww : ip (wc (zb f)) (wc (zb f)) = 104*(1+s) := by
    rw [hbw]
    dsimp [s]
    linarith
  apply rational_covariance_impossible s
  · intro x y
    have h := ip_two_square p q x y
    rw [hp,hq,hpq] at h
    have hs : 0 ≤ 312 * (s/3*x^2 + x*y/2 + s*y^2) := by convert h using 1; ring
    exact nonneg_of_mul_nonneg_right hs (by norm_num)
  · intro x y z
    have h := ip_three_square (vc (zb f)) (wc (zb f)) (xm f) x y z
    rw [hbvv,hbww,hzz,hbvw,hvxm,hwxm] at h
    have hs : 0 ≤ 312 * ((1-s)/3*x^2 + (1+s)/3*y^2 + (x+y)*z/2 + (6/13)*z^2) := by
      convert h using 1; ring
    exact nonneg_of_mul_nonneg_right hs (by norm_num)


/-- The same obstruction in mathlib's matrix multiplication API. -/
theorem no_nonnegative_rational_matrix_factor (F : Matrix (Fin 11) κ ℚ)
    (hn : ∀ i k, 0 ≤ F i k) : F * Fᵀ ≠ witness := by
  intro h
  apply no_rational_gram F hn
  intro i j
  have hentry := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply,Matrix.transpose_apply,ip] using hentry

/-- The matrix is symmetric and entrywise nonnegative. -/
theorem witness_symmetric : witnessᵀ = witness := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [witness,Matrix.transpose_apply]

theorem witness_nonnegative (i j : Fin 11) : 0 ≤ witness i j := by
  fin_cases i <;> fin_cases j <;> norm_num [witness]

end D5.S3.LinearAlgebra.RationalCPOrderEleven
