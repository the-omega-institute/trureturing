/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPSharpLowerFace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A sharp algebraic lower envelope for the true hyperideal angle cosine supplies a dyadic lower face with strict cone deficit. -/

import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalCorner
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CFMPSharpLowerFace

open CFMPPhysicalCorner

theorem qEnvelope (x a b : ℝ) (hx : 1 ≤ x) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < linkQ x a b ∧ linkQ x a b ≤ (a+b)^2 * ((x+1)/2)^2 := by
  have hs : 2 ≤ a+b := by linarith
  have hs2 : 4 ≤ (a+b)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ a+b+2 by linarith)]
  have h_ab : 0 ≤ a*b := mul_nonneg (by linarith) (by linarith)
  have hf : linkQ x a b = (a+b)^2 + (x-1)*(x+1+2*a*b) := by unfold linkQ; ring
  have hm : x+1+2*a*b ≤ (a+b)^2*(x+3)/4 := by
    have hh₁ := mul_nonneg (sub_nonneg.mpr hs2) (show 0 ≤ x+1 by linarith)
    nlinarith [sq_nonneg (a-b)]
  constructor
  · exact linkQ_pos x a b hx ha hb
  · rw [hf]
    nlinarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hx)]

theorem sharpLower (x o a b d e O : ℝ)
    (hx : 1 ≤ x) (hO : 1 ≤ O) (ho : o ≤ O) (hn : 0 ≤ 2-(x-1)*O)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    (2-(x-1)*O)/(x+1) ≤
      linP x o a b d e / Real.sqrt (linkQ x a b * linkQ x d e) := by
  let S := (a+b)*(d+e)
  let A := (x+1)*O
  let J := ((x+1)/2)^2
  have hx1 : 0 < x+1 := by linarith
  have hx2 : 0 ≤ x^2-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hx1.le]
  have hs : 4 ≤ S := by
    dsimp [S]; nlinarith [mul_nonneg (show 0 ≤ a+b-2 by linarith) (show 0 ≤ d+e-2 by linarith)]
  have hA : 2 ≤ A := by
    dsimp [A]; nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hO)]
  have hab : 2 ≤ a*e+b*d := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr he),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]
  have haux : (2-A)*S ≤ 4*(a*e+b*d-A) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hs)]
  have hp1 : S*(x+1)*(2-(x-1)*O)/4 ≤ linP x O a b d e := by
    have heq : linP x O a b d e = S+(x-1)*(a*e+b*d-A) := by dsimp [linP,S,A]; ring
    rw [heq]
    have hm := mul_le_mul_of_nonneg_left haux (sub_nonneg.mpr hx)
    dsimp [A] at hm
    nlinarith only [hm]
  have hp2 : linP x O a b d e ≤ linP x o a b d e := by
    unfold linP; nlinarith [mul_nonneg hx2 (sub_nonneg.mpr ho)]
  have hq1 := qEnvelope x a b hx ha hb
  have hq2 := qEnvelope x d e hx hd he
  have hq : 0 < linkQ x a b * linkQ x d e := mul_pos hq1.1 hq2.1
  have hSQ : 0 ≤ S*J := mul_nonneg (by linarith) (sq_nonneg _)
  have hProd : linkQ x a b * linkQ x d e ≤ (S*J)^2 := by
    calc
      linkQ x a b * linkQ x d e ≤ ((a+b)^2*J)*((d+e)^2*J) :=
        mul_le_mul hq1.2 hq2.2 hq2.1.le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = (S*J)^2 := by dsimp [S,J]; ring
  have hD : Real.sqrt (linkQ x a b * linkQ x d e) ≤ S*J := by
    apply le_of_not_gt
    intro h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (linkQ x a b * linkQ x d e) + S*J by
      exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hq) hSQ)
    nlinarith only [hh, hProd, Real.sq_sqrt hq.le]
  apply (le_div_iff₀ (Real.sqrt_pos.2 hq)).2
  calc
    ((2-(x-1)*O)/(x+1)) * Real.sqrt (linkQ x a b * linkQ x d e) ≤
      ((2-(x-1)*O)/(x+1)) * (S*J) :=
        mul_le_mul_of_nonneg_left hD (div_nonneg hn hx1.le)
    _ = S*(x+1)*(2-(x-1)*O)/4 := by dsimp [J]; field_simp; ring
    _ ≤ linP x o a b d e := hp1.trans hp2

theorem sharpLower_attained (x O : ℝ) (hx : 1 ≤ x) :
    linP x O 1 1 1 1 / Real.sqrt (linkQ x 1 1 * linkQ x 1 1) =
      (2-(x-1)*O)/(x+1) := by
  have hh : linkQ x 1 1 = (x+1)^2 := by unfold linkQ; ring
  have hx1 : 0 < x+1 := by linarith
  rw [← sq, Real.sqrt_sq (by rw [hh]; positivity), hh]
  unfold linP
  field_simp
  ring


theorem sin_dyadic (k : ℕ) :
    (1:ℝ)/2^k ≤ Real.sin (Real.pi/2^(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let t := Real.pi/2^(k+2)
    have hp : 0 < (2:ℝ)^k := by positivity
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    have ht1 : t ≤ Real.pi := by
      dsimp [t]
      apply (div_le_iff₀ (show 0 < (2:ℝ)^(k+2) by positivity)).2
      have hn : 1 ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_right Real.pi_pos.le hn
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht0 ht1
    have he : 2*t = Real.pi/2^(k+1) := by dsimp [t]; rw [show k+2=k+1+1 by omega, pow_succ]; ring
    rw [← he, Real.sin_two_mul] at ih
    have hm := mul_le_mul_of_nonneg_left (Real.cos_le_one t) (show 0 ≤ 2*Real.sin t by positivity)
    change 1/(2:ℝ)^(k+1) ≤ Real.sin t
    rw [pow_succ]
    have hh := ih.trans hm
    rw [mul_one] at hh
    apply (div_le_iff₀ (show 0 < (2:ℝ)^k*2 by positivity)).2
    have hi := (div_le_iff₀ hp).mp hh
    nlinarith only [hi]

theorem arccos_dyadic_lower_face (c : ℝ) (k : ℕ)
    (hK : 3 ≤ (2:ℝ)^(k+1))
    (hc : (2-3*(4/((2:ℝ)^(k+1))^2))/(2+4/((2:ℝ)^(k+1))^2) ≤ c) :
    Real.arccos c < Real.pi / 2^k := by
  let n : ℝ := 2^(k+1)
  have hn : 3 ≤ n := hK
  have hn0 : 0 < n := by linarith
  have hN : 0 < n^2 := sq_pos_of_pos hn0
  let u := 4/n^2
  have hu : 0 < u := div_pos (by norm_num) hN
  change (2-3*u)/(2+u) ≤ c at hc
  by_cases hc1 : 1 < c
  · rw [Real.arccos_eq_zero.mpr hc1.le]
    positivity
  have hU : 0 < 2+u := by linarith
  have hc0 : -1 ≤ c := by
    have hh : -1 ≤ (2-3*u)/(2+u) := by
      apply (le_div_iff₀ hU).2
      have h2 : u ≤ 2 := (div_le_iff₀ hN).2 (by nlinarith [sq_nonneg (n-3)])
      linarith
    exact hh.trans hc
  let θ := Real.arccos c
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθ1 : θ ≤ Real.pi := Real.arccos_le_pi _
  have hf : Real.cos θ = c := Real.cos_arccos hc0 (le_of_not_gt hc1)
  have hsin : Real.sin (θ/2)^2 = (1-c)/2 := by
    rw [Real.sin_sq_eq_half_sub]
    rw [show 2*(θ/2)=θ by ring, hf]
    ring
  have hh : (1-c)/2 < u := by
    have hp : 1-2*u < (2-3*u)/(2+u) := by
      apply (lt_div_iff₀ hU).2
      nlinarith only [sq_pos_of_pos hu]
    linarith only [hp,hc]
  have hsinlt : Real.sin (θ/2) < 2/n := by
    by_contra! H
    have hx := mul_nonneg (sub_nonneg.mpr H)
      (show 0 ≤ Real.sin (θ/2) + 2/n by
        have hp : 0 < 2/n := by positivity
        linarith)
    have heq : (2/n)^2 = u := by dsimp [u]; ring
    nlinarith only [hx,heq,hsin,hh]
  have hsin0 := sin_dyadic k
  have hn2 : 2/n = 1/(2:ℝ)^k := by
    dsimp [n]; rw [pow_succ]; ring
  have hlt : Real.sin (θ/2) < Real.sin (Real.pi/2^(k+1)) :=
    (hn2 ▸ hsinlt).trans_le hsin0
  apply lt_of_not_ge
  intro hx
  have hcπ2 : -(Real.pi/2) ≤ Real.pi/2^(k+1) := by
    have hp : 0 ≤ Real.pi/2^(k+1) := by positivity
    linarith [Real.pi_pos]
  have hle : Real.pi/2^(k+1) ≤ θ/2 := by
    rw [pow_succ]
    have hp : 0 < (2:ℝ)^k := by positivity
    have ht : Real.pi/((2:ℝ)^k*2) = (Real.pi/(2:ℝ)^k)/2 := by ring
    rw [ht]
    linarith only [hx]
  have hss := Real.strictMonoOn_sin.monotoneOn
    ⟨hcπ2, hle.trans (show θ/2 ≤ Real.pi/2 by linarith)⟩
    ⟨by linarith [Real.pi_pos], by linarith⟩ hle
  exact (not_lt_of_ge hss) hlt


theorem arccos_raw_dyadic_lower_face (k : ℕ) (o a b d e : ℝ)
    (hK : 3 ≤ (2:ℝ)^(k+1)) (ho : o ≤ 3)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (he : 1 ≤ e) :
    let x : ℝ := 1+4/((2:ℝ)^(k+1))^2
    Real.arccos (linP x o a b d e / Real.sqrt (linkQ x a b * linkQ x d e)) <
      Real.pi / 2^k := by
  dsimp only
  apply arccos_dyadic_lower_face _ k hK
  let n : ℝ := 2^(k+1)
  let u : ℝ := 4/n^2
  have hn : 3 ≤ n := hK
  have hN : 0 < n^2 := sq_pos_of_pos (by linarith)
  have hu : 0 ≤ u := by positivity
  have hum : u ≤ 2/3 := (div_le_iff₀ hN).2 (by nlinarith [sq_nonneg (n-3)])
  have hu1 : 1 ≤ 1+u := by linarith
  have hu2 : 0 ≤ 2-(1+u-1)*(3:ℝ) := by linarith
  have hh := sharpLower (1+u) o a b d e 3 hu1 (by norm_num) ho hu2 ha hb hd he
  convert hh using 2 <;> ring

theorem sum_dyadic_angle_lt_full_turn (k : ℕ) (xs : List ℝ)
    (hcap : xs.length ≤ 2^(k+1))
    (hb : ∀ x ∈ xs, x < Real.pi/2^k) :
    xs.sum < 2*Real.pi := by
  have hp : 0 < Real.pi/(2:ℝ)^k := by positivity
  cases xs with
  | nil => simp [Real.pi_pos]
  | cons x xs =>
    have ht : x < Real.pi/2^k := hb x (List.mem_cons_self ..)
    have hxs : xs.sum ≤ (xs.length:ℝ)*(Real.pi/2^k) := by
      have hLe : ∀ ys : List ℝ, (∀ y ∈ ys, y ≤ Real.pi/2^k) →
          ys.sum ≤ (ys.length:ℝ)*(Real.pi/2^k) := by
        intro ys
        induction ys with
        | nil => simp
        | cons z zs ih =>
          intro hB
          have hZ := hB z (List.mem_cons_self ..)
          have hZS := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
          simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          nlinarith only [hZ,hZS]
      exact hLe xs (fun y hy => (hb y (List.mem_cons_of_mem _ hy)).le)
    have hlt : (x::xs).sum < ((x::xs).length:ℝ)*(Real.pi/2^k) := by
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith only [ht,hxs]
    have hB : ((x::xs).length:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast hcap
    have hAlg : (2:ℝ)^(k+1)*(Real.pi/2^k) = 2*Real.pi := by rw [pow_succ]; field_simp
    exact hlt.trans_le ((mul_le_mul_of_nonneg_right hB hp.le).trans_eq hAlg)

#print axioms arccos_raw_dyadic_lower_face
#print axioms sum_dyadic_angle_lt_full_turn

#print axioms sin_dyadic
#print axioms arccos_dyadic_lower_face

#print axioms sharpLower
#print axioms sharpLower_attained

/-- A list of at most 2^(k+1) actual face-cofactor sectors lies strictly below
one full turn at the same explicit positive lower coordinate. -/
theorem shared_lower_face_sum_lt {ι : Type} (k : ℕ) (sectors : List ι)
    (hK : 3 ≤ (2:ℝ)^(k+1)) (hcap : sectors.length ≤ 2^(k+1))
    (o a b d e : ι → ℝ)
    (h : ∀ i ∈ sectors, o i ≤ 3 ∧ 1 ≤ a i ∧ 1 ≤ b i ∧ 1 ≤ d i ∧ 1 ≤ e i) :
    let x : ℝ := 1+4/((2:ℝ)^(k+1))^2
    (sectors.map (fun i => Real.arccos (linP x (o i) (a i) (b i) (d i) (e i) /
      Real.sqrt (linkQ x (a i) (b i) * linkQ x (d i) (e i))))).sum < 2*Real.pi := by
  dsimp only
  apply sum_dyadic_angle_lt_full_turn k _ (by simpa using hcap)
  intro y hy
  rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩
  obtain ⟨ho,ha,hb,hd,he⟩ := h i hi
  exact arccos_raw_dyadic_lower_face k (o i) (a i) (b i) (d i) (e i) hK ho ha hb hd he

#print axioms shared_lower_face_sum_lt
end CFMPSharpLowerFace
