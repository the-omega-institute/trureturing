import Batteries.Tactic.OpenPrivate
import NativeDyadic
import NativeDriveConstant
import D5.S3.Constants.Irrationality.LogNaturalIrrationality

open private D5.S3.Constants.Irrationality.LogNaturalIrrationality.exp_pos_nat_irrational from D5.S3.Constants.Irrationality.LogNaturalIrrationality

namespace NativeDrive
open NativeWords Real Finset ArithmeticFunction

def LP (x : ℝ) : Prop := ∃ n : ℕ, 0 < n ∧ ∃ q : ℚ, exp (n*x) = q

theorem lp0 : LP 0 := ⟨1,by decide,1,by simp⟩

theorem LP.add {x y : ℝ} (h : LP x) (k : LP y) : LP (x+y) := by
  obtain ⟨a,ha,p,hp⟩ := h
  obtain ⟨b,hb,q,hq⟩ := k
  refine ⟨a*b,by positivity,p^b*q^a,?_⟩
  rw [show ((a*b:ℕ):ℝ)*(x+y) = b*(a*x)+a*(b*y) by push_cast; ring,
    exp_add,exp_nat_mul,hp,exp_nat_mul,hq]
  simp

theorem LP.neg {x : ℝ} (h : LP x) : LP (-x) := by
  obtain ⟨n,hn,q,hq⟩ := h
  exact ⟨n,hn,q⁻¹,by rw [mul_neg,exp_neg,hq,Rat.cast_inv]⟩

theorem LP.sub {x y : ℝ} (h : LP x) (k : LP y) : LP (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem LP.mulN {x : ℝ} (h : LP x) (m : ℕ) : LP (x*m) := by
  obtain ⟨n,hn,q,hq⟩ := h
  refine ⟨n,hn,q^m,?_⟩
  rw [show (n:ℝ)*(x*m) = m*(n*x) by ring,exp_nat_mul,hq,Rat.cast_pow]

theorem LP.divN {x : ℝ} (h : LP x) (m : ℕ) : LP (x/m) := by
  by_cases hm : m = 0
  · simpa [hm] using lp0
  obtain ⟨n,hn,q,hq⟩ := h
  refine ⟨n*m,by positivity,q,?_⟩
  rw [show ((n*m:ℕ):ℝ)*(x/m) = n*x by push_cast; field_simp,hq]

theorem LP.no_pos (a : ℕ) (ha : 0 < a) (h : LP a) : False := by
  obtain ⟨n,hn,q,hq⟩ := h
  apply (D5.S3.Constants.Irrationality.LogNaturalIrrationality.exp_pos_nat_irrational
    (n*a) (by positivity)).ne_rat q
  simpa only [Nat.cast_mul] using hq

theorem LP.int_zero (z : ℤ) (h : LP z) : z = 0 := by
  by_contra hz
  have hp : LP |(z:ℝ)| := by
    rcases le_total 0 (z:ℝ) with he|he
    · rwa [abs_of_nonneg he]
    rw [abs_of_nonpos he]
    exact h.neg
  exact LP.no_pos z.natAbs (Int.natAbs_pos.mpr hz) (by simpa using hp)

theorem lp_sum (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ k ∈ s, LP (f k)) :
    LP (∑ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => simpa using lp0
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (hf a (by simp)).add (ih fun k hk => hf k (by simp [hk]))

theorem lp_mass (S : Finset ℕ) (k : ℕ) : LP (primeMass S k) := by
  unfold primeMass
  split
  · exact lp0
  apply LP.divN
  rw [vonMangoldt_apply]
  split
  · by_cases h : k.minFac = 0
    · simpa [h] using lp0
    refine ⟨1,by decide,k.minFac,?_⟩
    simp [Real.exp_log (show (0:ℝ) < k.minFac by positivity)]
  exact lp0

theorem lp_tail (S : Finset ℕ) (j : ℕ) : LP (leftTail S j) := by
  apply lp_sum
  intro k hk
  have he : ((j:ℝ)+1)^2 - (j:ℝ)^2 = ((2*j+1:ℕ):ℝ) := by push_cast; ring
  rw [he,mul_sub]
  apply LP.divN
  have hu : ((j:ℝ)+1)^2 = (((j+1)^2:ℕ):ℝ) := by simp
  rw [hu]
  exact ((lp_mass S k).mulN _).sub ((lp_mass S k).mulN _)

theorem lp_input (S : Finset ℕ) (j : ℕ) : LP (primeInput S j) := by
  have h : LP (nodeMass S j) :=
    ((lp_sum _ _ (fun k _ => lp_mass S k)).sub (lp_tail S (j-1))).add (lp_tail S j)
  simpa [primeInput] using h.divN 128

#print axioms lp_input
noncomputable section

def zstate (b : ℕ → ℤ) (j : ℕ) : ℤ :=
  if j = 0 then 0 else
    64*zstate b (j-1) - 20*45^3*zstate b (j-4) + 45^15*zstate b (j-16)
      - 45^(j-1)*b j
termination_by j
decreasing_by all_goals omega

theorem zstep (b : ℕ → ℤ) (j : ℕ) (hj : 0 < j) :
    zstate b j = feedback (zstate b) j - 45^(j-1)*b j := by
  rw [zstate,ite_eq_right hj.ne']
  rfl

theorem lag (e : ℕ → ℝ) (z : ℕ → ℤ) (he : e 0 = 0) (hz : z 0 = 0)
    (j d : ℕ) (hd : 0 < d)
    (h : LP (45^(j-d-1)*e (j-d) - (z (j-d):ℝ))) :
    LP (45^(j-2)*e (j-d) - 45^(d-1)*(z (j-d):ℝ)) := by
  by_cases hj : j ≤ d
  · simpa [Nat.sub_eq_zero_of_le hj,he,hz] using lp0
  have hh := h.mulN (45^(d-1))
  push_cast at hh
  rw [show j-2 = (j-d-1)+(d-1) by omega,pow_add]
  convert hh using 1
  ring

def digit (x : ℕ → ℝ) (j : ℕ) : ℤ :=
  if 0 ≤ drive x (bitState x) j then 1 else -1

theorem digit_cast (x : ℕ → ℝ) (j : ℕ) :
    (digit x j : ℝ) = bitSign (drive x (bitState x) j) := by
  unfold digit bitSign
  split <;> simp

end
theorem decompose (x : ℕ → ℝ) (hx : ∀ j, LP (x j)) (j : ℕ) (hj : 0 < j) :
    LP (45^(j-1)*drive x (bitState x) j - (feedback (zstate (digit x)) j : ℝ)) := by
  let e := bitState x
  let z := zstate (digit x)
  have he : e 0 = 0 := by unfold e; rw [bitState]; simp
  have hz : z 0 = 0 := by unfold z; rw [zstate]; simp
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have prev (i : ℕ) (hi : i < j) : LP (45^(i-1)*e i - (z i:ℝ)) := by
      by_cases h0 : i = 0
      · simpa [h0,he,hz] using lp0
      have hi' := Nat.pos_of_ne_zero h0
      unfold e z
      rw [bitState_step x i hi', zstep _ _ hi']
      push_cast
      rw [digit_cast]
      convert ih i hi hi' using 1
      ring
    change LP (45^(j-1)*drive x e j - (feedback z j : ℝ))
    by_cases h1 : j = 1
    · simpa [h1,drive,feedback,he,hz] using hx 1
    have A := (lag e z he hz j 1 (by decide) (prev _ (by omega))).mulN 64
    have B := (lag e z he hz j 4 (by decide) (prev _ (by omega))).mulN 20
    have C := lag e z he hz j 16 (by decide) (prev _ (by omega))
    have D := (hx j).mulN (45^(j-1))
    push_cast at A B D
    convert D.add ((A.sub B).add C) using 1
    unfold drive feedback
    push_cast
    rw [show j-1 = j-2+1 by omega,pow_succ]
    norm_num
    ring

theorem drive_ne (S : Finset ℕ) (j : ℕ) (hj : 2 ≤ j) :
    drive (primeInput S) (bitState (primeInput S)) j ≠ 0 := by
  let x := primeInput S
  have he : bitState x 0 = 0 := by rw [bitState]; simp
  have hp : 0 ≤ x 1 := div_nonneg (node_bound S 1 (by decide)).1 (by norm_num)
  have hd : digit x 1 = 1 := by simp [digit,drive,he,hp]
  have h1 : zstate (digit x) 1 = -1 := by
    have hz : zstate (digit x) 0 = 0 := by rw [zstate]; simp
    rw [zstep _ _ (by decide)]
    simp [feedback,hz,hd]
  have hf := feedback_ne _ _ h1 (fun i hi => zstep _ i (by omega)) j hj
  intro h
  have hl := decompose _ (lp_input S) j (by omega)
  rw [h,mul_zero,zero_sub] at hl
  exact hf (LP.int_zero _ (by simpa using hl.neg))

#print axioms drive_ne
#print axioms LP.int_zero
end NativeDrive
