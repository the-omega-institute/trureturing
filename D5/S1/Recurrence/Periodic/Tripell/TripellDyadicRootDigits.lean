/- GID: D5/S1/Recurrence/Periodic/Tripell/TripellDyadicRootDigits
   generality: I
   mirror-B: D5/B/S1/Recurrence/Periodic/Tripell/TripellDyadicRootDigits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact all-depth dyadic root digits for the previously omitted Tripell progression. -/

import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic

namespace D5.S1.Recurrence.Periodic.Tripell.TripellDyadicRootDigits

abbrev M := Matrix (Fin 3) (Fin 3) ℤ
def mat (a b c d e f g h i : ℤ) : M := Matrix.of fun j k => ![![a,b,c],![d,e,f],![g,h,i]] j k
def A : M := mat 0 1 0 0 0 1 1 1 2
def B : M := mat 1384415852 1928002281 3525855595 3525855595 4910271447 8979713471 8979713471 12505569066 22869698389
def V : M := mat 0 0 0 1 0 0 2 0 0
theorem A2 : A^2 = mat 0 0 1 1 1 2 2 3 5 := by decide
theorem A4 : A^4 = mat 2 3 5 5 7 13 13 18 33 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, A2]
  decide
theorem A8 : A^8 = mat 84 117 214 214 298 545 545 759 1388 := by
  rw [show (8:ℕ) = 4*2 by decide, pow_mul, A4]
  decide
theorem A16 : A^16 = mat 148724 207120 378773 378773 527497 964666 964666 1343439 2456829 := by
  rw [show (16:ℕ) = 8*2 by decide, pow_mul, A8]
  decide
theorem A20 : A^20 = mat 6257097 8713926 15935689 15935689 22192786 40585304 40585304 56520993 103363394 := by
  rw [show (20:ℕ) = 16+4 by decide, pow_add, A16, A4]
  decide
theorem A28 : A^28 = 1 + (8:ℤ) • B := by
  rw [show (28:ℕ) = 20+8 by decide, pow_add, A20, A8]
  decide

theorem square_one_smul (r : ℤ) (D : M) :
    (1 + r • D)^2 = 1 + (2*r) • D + (r*r) • (D*D) := by
  rw [pow_two]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show (2:ℤ)*r = r+r by ring, add_smul]
  abel

theorem square_lift (r : ℤ) (D : M) :
    (1 + (4*r) • D)^2 = 1 + (8*r) • (D + (2*r) • (D*D)) := by
  rw [square_one_smul]
  simp only [smul_add, smul_smul]
  rw [show 2*(4*r)=8*r by ring, show (4*r)*(4*r)=(8*r)*(2*r) by ring]
  abel

theorem dyadic_matrix_lift (k : ℕ) :
    ∃ C : M, A^(28*2^k) = 1 + (2^(k+3):ℤ) • (B + (2:ℤ) • C) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    change A^28 = 1 + (8:ℤ) • (B + (2:ℤ) • (0:M))
    simpa only [smul_zero, add_zero] using A28
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C + (2^(k+1):ℤ) • ((B+(2:ℤ)•C)*(B+(2:ℤ)•C)), ?_⟩
    rw [pow_succ (2:ℕ), ←mul_assoc, pow_mul, hC]
    rw [show (2^(k+3):ℤ) = 4*2^(k+1) by rw [show k+3=k+1+2 by omega,pow_add]; ring]
    rw [square_lift]
    simp only [smul_add, smul_smul]
    rw [show (2^(k+1+3):ℤ) = 8*2^(k+1) by rw [pow_add]; ring]
    ring_nf
    abel


def tripell (n : ℕ) : ℤ := (A^n * V) 0 0

theorem tripell_zero : tripell 0 = 0 := by decide
theorem tripell_one : tripell 1 = 1 := by decide
theorem tripell_two : tripell 2 = 2 := by decide

theorem A_cubic : A^3 = (2:ℤ) • (A^2) + A + 1 := by decide

theorem tripell_recurrence (n : ℕ) :
    tripell (n+3) = 2*tripell (n+2) + tripell (n+1) + tripell n := by
  unfold tripell
  simp only [pow_add]
  rw [A_cubic]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, pow_one]
  simp only [Matrix.add_apply, Matrix.smul_apply]
  simp only [zsmul_eq_mul]
  norm_num

theorem even_matrix_shift (t : ℕ) : ∃ C : M, A^(28*t) = 1 + (2:ℤ) • C := by
  induction t with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ t ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨C + (4:ℤ) • B + (8:ℤ) • (C*B), ?_⟩
    rw [Nat.mul_succ, pow_add, hC, A28]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
    norm_num
    abel

theorem parity_slope (t : ℕ) (C : M) :
    ∃ z : ℤ, (A^(20+28*t) * (B+(2:ℤ)•C) * V) 0 0 = 1+2*z := by
  obtain ⟨D,hD⟩ := even_matrix_shift t
  have hconst : (A^20 * B * V) 0 0 = 1 + 2*591822729564962708 := by
    rw [A20]
    decide
  refine ⟨591822729564962708 + (A^20*C*V) 0 0 + (A^20*D*B*V) 0 0 + 2*(A^20*D*C*V) 0 0, ?_⟩
  rw [pow_add, hD]
  simp only [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply]
  simp only [zsmul_eq_mul]
  rw [hconst]
  norm_num
  ring

theorem dyadic_step (t k : ℕ) :
    ∃ z : ℤ, tripell (20+28*(t+2^k)) = tripell (20+28*t) + (2^(k+3):ℤ)*(1+2*z) := by
  obtain ⟨C,hC⟩ := dyadic_matrix_lift k
  obtain ⟨z,hz⟩ := parity_slope t C
  refine ⟨z, ?_⟩
  unfold tripell
  rw [Nat.mul_add, ←Nat.add_assoc, pow_add, hC]
  rw [←hz, mul_add, mul_one, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply]
  rfl

def chart (t : ℕ) : ℤ := tripell (20+28*t)

theorem chart_step (t k : ℕ) :
    ∃ z : ℤ, chart (t+2^k) = chart t + (2^(k+3):ℤ)*(1+2*z) :=
  dyadic_step t k

theorem chart_period (t k : ℕ) : chart (t+2^k) ≡ chart t [ZMOD 2^(k+3)] := by
  obtain ⟨z,hz⟩ := chart_step t k
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(1+2*z), ?_⟩
  rw [hz]
  ring

theorem chart_period_multiple (t k q : ℕ) :
    chart (t+q*2^k) ≡ chart t [ZMOD 2^(k+3)] := by
  induction q with
  | zero => simp [Int.ModEq]
  | succ q ih =>
    rw [Nat.succ_mul, ←Nat.add_assoc]
    exact (chart_period (t+q*2^k) k).trans ih

theorem chart_reduce (t k : ℕ) :
    chart t ≡ chart (t%2^k) [ZMOD 2^(k+3)] := by
  conv_lhs => rw [← Nat.mod_add_div t (2^k)]
  rw [Nat.mul_comm (2^k)]
  exact chart_period_multiple (t%2^k) k (t/2^k)

theorem chart_toggle (t k : ℕ) (hd : (2^(k+3):ℤ) ∣ chart t) :
    ((2^(k+4):ℤ) ∣ chart (t+2^k)) ↔ ¬ (2^(k+4):ℤ) ∣ chart t := by
  obtain ⟨u,hu⟩ := hd
  obtain ⟨z,hz⟩ := chart_step t k
  have hshift : chart (t+2^k) = (2^(k+3):ℤ)*(u+1+2*z) := by rw [hz,hu]; ring
  have hne : (2^(k+3):ℤ) ≠ 0 := by positivity
  rw [hshift,hu,show (2^(k+4):ℤ)=2^(k+3)*2 by rw [show k+4=k+3+1 by omega,pow_succ],
    Int.mul_dvd_mul_iff_left hne,Int.mul_dvd_mul_iff_left hne]
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

def rootResidue : ℕ → ℕ
  | 0 => 0
  | k+1 => if (2^(k+4):ℤ) ∣ chart (rootResidue k) then rootResidue k
      else rootResidue k + 2^k

theorem chart0_eight : (8:ℤ) ∣ chart 0 := by
  unfold chart tripell
  norm_num
  rw [A20]
  decide

theorem root_valid (k : ℕ) : (2^(k+3):ℤ) ∣ chart (rootResidue k) := by
  induction k with
  | zero => exact chart0_eight
  | succ k ih =>
    change (2^(k+4):ℤ) ∣ chart (rootResidue (k+1))
    rw [rootResidue]
    split
    · assumption
    · exact (chart_toggle (rootResidue k) k ih).mpr ‹_›

theorem root_bound (k : ℕ) : rootResidue k < 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [rootResidue,pow_succ]
    split <;> omega

theorem root_coherent (k : ℕ) : rootResidue (k+1) % 2^k = rootResidue k := by
  rw [rootResidue]
  split
  · exact Nat.mod_eq_of_lt (root_bound k)
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (root_bound k)]

theorem root_unique (k t : ℕ) (hlt : t<2^k)
    (hd : (2^(k+3):ℤ) ∣ chart t) : t = rootResidue k := by
  induction k generalizing t with
  | zero =>
    have ht0 : t=0 := by simpa using hlt
    simp [ht0,rootResidue]
  | succ k ih =>
    change (2^(k+4):ℤ) ∣ chart t at hd
    rw [pow_succ] at hlt
    have hdiv : (2^(k+3):ℤ) ∣ (2^(k+4):ℤ) := by
      rw [show k+4=k+3+1 by omega,pow_succ]
      exact Int.dvd_mul_right (2^(k+3):ℤ) 2
    have hsmall : (2^(k+3):ℤ) ∣ chart t := dvd_trans hdiv hd
    by_cases ht : t<2^k
    · have hr := ih t ht hsmall
      rw [hr] at hd
      rw [rootResidue]
      split
      · exact hr
      · contradiction
    · let s := t-2^k
      have hs : s<2^k := by dsimp [s]; omega
      have heq : t=s+2^k := by dsimp [s]; omega
      rw [heq] at hsmall hd
      have hsmall_s := (chart_period s k).dvd_iff.mp hsmall
      have hr := ih s hs hsmall_s
      have hn := (chart_toggle s k hsmall_s).mp hd
      rw [hr] at hn
      rw [rootResidue]
      split
      · contradiction
      · rw [heq,hr]

theorem chart_dvd_exact (k t : ℕ) :
    ((2^(k+3):ℤ) ∣ chart t) ↔ t%(2^k) = rootResidue k := by
  rw [(chart_reduce t k).dvd_iff]
  constructor
  · intro h
    exact root_unique k (t%2^k) (Nat.mod_lt t (Nat.pow_pos (by decide))) h
  · intro h
    rw [h]
    exact root_valid k


abbrev M1024 := Matrix (Fin 3) (Fin 3) (ZMod 1024)
def cast1024 (X : M) : M1024 := X.map (Int.castRingHom (ZMod 1024))
def A1024 : M1024 := cast1024 A
def mat1024 (a b c d e f g h i : ℤ) : M1024 := cast1024 (mat a b c d e f g h i)
private theorem A1024_pow_2 : A1024^2 = mat1024 0 0 1 1 1 2 2 3 5 := by
  decide
private theorem A1024_pow_4 : A1024^4 = mat1024 2 3 5 5 7 13 13 18 33 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,A1024_pow_2]
  decide
private theorem A1024_pow_8 : A1024^8 = mat1024 84 117 214 214 298 545 545 759 364 := by
  rw [show (8:ℕ) = 4*2 by decide,pow_mul,A1024_pow_4]
  decide
private theorem A1024_pow_16 : A1024^16 = mat1024 244 272 917 917 137 58 58 975 253 := by
  rw [show (16:ℕ) = 8*2 by decide,pow_mul,A1024_pow_8]
  decide
private theorem A1024_pow_32 : A1024^32 = mat1024 674 331 485 485 135 277 277 762 689 := by
  rw [show (32:ℕ) = 16*2 by decide,pow_mul,A1024_pow_16]
  decide
private theorem A1024_pow_64 : A1024^64 = mat1024 612 421 102 102 714 625 625 727 940 := by
  rw [show (64:ℕ) = 32*2 by decide,pow_mul,A1024_pow_32]
  decide
private theorem A1024_pow_128 : A1024^128 = mat1024 980 592 565 565 521 698 698 239 893 := by
  rw [show (128:ℕ) = 64*2 by decide,pow_mul,A1024_pow_64]
  decide
private theorem A1024_pow_256 : A1024^256 = mat1024 674 651 997 997 647 597 597 570 817 := by
  rw [show (256:ℕ) = 128*2 by decide,pow_mul,A1024_pow_128]
  decide
private theorem A1024_pow_512 : A1024^512 = mat1024 740 805 230 230 970 241 241 471 428 := by
  rw [show (512:ℕ) = 256*2 by decide,pow_mul,A1024_pow_256]
  decide
private theorem A1024_pow_1024 : A1024^1024 = mat1024 724 80 821 821 521 698 698 495 893 := by
  have h := congrArg (fun n : ℕ => A1024^n) (show (1024:ℕ)=512*2 by decide)
  rw [h,pow_mul,A1024_pow_512]
  decide

theorem cast_tripell (n : ℕ) :
    (tripell n : ZMod 1024) = (A1024^n * cast1024 V) 0 0 := by
  unfold tripell
  change ((A^n * V).map (Int.castRingHom (ZMod 1024))) 0 0 = _
  rw [Matrix.map_mul, Matrix.map_pow]
  rfl

theorem chart45_dvd : (1024:ℤ) ∣ chart 45 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (chart 45) 1024).mp
  unfold chart
  rw [show (20+28*45:ℕ)=1280 by decide,cast_tripell]
  have h := congrArg (fun n : ℕ => A1024^n) (show (1280:ℕ)=1024+256 by decide)
  rw [h,pow_add,A1024_pow_1024,A1024_pow_256]
  decide

theorem root_seven : rootResidue 7 = 45 := by
  exact (root_unique 7 45 (by decide) chart45_dvd).symm

theorem root_six : rootResidue 6 = 45 := by
  have hd : (512:ℤ) ∣ chart 45 := dvd_trans (by decide : (512:ℤ) ∣ 1024) chart45_dvd
  exact (root_unique 6 45 (by decide) hd).symm

theorem chart_exception_iff (t : ℕ) :
    ((512:ℤ) ∣ chart t) ↔ (20+28*t)%1792=1280 := by
  have h := chart_dvd_exact 6 t
  change ((512:ℤ) ∣ chart t) ↔ t%64 = rootResidue 6 at h
  rw [root_six] at h
  rw [h]
  omega

theorem chart_exception_exact_split (t : ℕ) :
    ((1024:ℤ) ∣ chart t) ↔ (20+28*t)%3584=1280 := by
  have h := chart_dvd_exact 7 t
  change ((1024:ℤ) ∣ chart t) ↔ t%128 = rootResidue 7 at h
  rw [root_seven] at h
  rw [h]
  omega


theorem chart_exception_old_mismatch (t : ℕ) (h : (20+28*t)%1792=1280) :
    ((1024:ℤ) ∣ chart t) ↔ (20+28*t)%512 ≠ 0 := by
  rw [chart_exception_exact_split]
  omega

theorem chart_unbounded (k bound : ℕ) :
    ∃ t : ℕ, bound ≤ t ∧ (2^(k+3):ℤ) ∣ chart t := by
  refine ⟨rootResidue k + bound*2^k, ?_, ?_⟩
  · have h := Nat.le_mul_of_pos_right bound (Nat.pow_pos (a:=2) (n:=k) (by decide))
    omega
  · exact (chart_period_multiple (rootResidue k) k bound).dvd_iff.mpr (root_valid k)

end D5.S1.Recurrence.Periodic.Tripell.TripellDyadicRootDigits
