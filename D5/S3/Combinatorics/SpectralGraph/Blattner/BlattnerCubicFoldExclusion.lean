/- GID: D5/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicFoldExclusion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Blattner/BlattnerCubicFoldExclusion
   mirror-E: none(waiver:consumed-proof)
   anchors: []
   utility: none
   digest: Trace arithmetic and root bounds exclude the remaining cubic ordinary fold. -/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerQuadraticFold
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerWordEndpoint
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerCubicFoldBounds

section

namespace BlattnerAffine

private def realCubic (t u v x : ℝ) : ℝ := x^3+t*x^2+u*x+v

private theorem realCubic_eventually_pos (t u v x : ℝ) :
    ∃ a > x, 0 < realCubic t u v a := by
  let a := |t|+|u|+|v|+|x|+2
  have ha : 1 ≤ a := by dsimp [a]; linarith [abs_nonneg t, abs_nonneg u, abs_nonneg v, abs_nonneg x]
  refine ⟨a, by dsimp [a]; linarith [le_abs_self x, abs_nonneg t, abs_nonneg u, abs_nonneg v], ?_⟩
  have hv : 0 ≤ |v| := abs_nonneg _
  have hqa : a ≤ a^2 := by nlinarith [mul_nonneg (show 0 ≤ a by linarith) (show 0 ≤ a-1 by linarith)]
  have hta := mul_le_mul_of_nonneg_right (neg_abs_le t) (sq_nonneg a)
  have hua := mul_le_mul_of_nonneg_right (neg_abs_le u) (show 0 ≤ a by linarith)
  have hu' := mul_le_mul_of_nonneg_left hqa (abs_nonneg u)
  have hv' := mul_le_mul_of_nonneg_left (show 1 ≤ a^2 by linarith) hv
  have hM := mul_le_mul_of_nonneg_right
    (show |t|+|u|+|v|+1 ≤ a by dsimp [a]; linarith [abs_nonneg x]) (sq_nonneg a)
  have hL : 0 < a^2 := by positivity
  dsimp [realCubic]
  nlinarith [neg_abs_le v]

private theorem realCubic_continuous (t u v : ℝ) : Continuous (realCubic t u v) := by
  unfold realCubic
  fun_prop

theorem real_cubic_nonneg_of_roots_le (t u v x : ℝ)
    (h : ∀ y, y^3+t*y^2+u*y+v = 0 → y ≤ x) :
    0 ≤ x^3+t*x^2+u*x+v := by
  change 0 ≤ realCubic t u v x
  by_contra! hn
  obtain ⟨a, ha, hp⟩ := realCubic_eventually_pos t u v x
  obtain ⟨y, hy, hz⟩ := intermediate_value_Icc ha.le (realCubic_continuous t u v).continuousOn
    (show (0:ℝ) ∈ Set.Icc (realCubic t u v x) (realCubic t u v a) from ⟨hn.le, hp.le⟩)
  have h' := h y hz
  have hy' : y = x := le_antisymm h' hy.1
  subst y
  exact hn.ne hz

theorem real_cubic_pos_of_roots_lt (t u v x : ℝ)
    (h : ∀ y, y^3+t*y^2+u*y+v = 0 → y < x) :
    0 < x^3+t*x^2+u*x+v :=
  lt_of_le_of_ne (real_cubic_nonneg_of_roots_le t u v x (fun y hy => (h y hy).le))
    (fun he => (lt_irrefl x) (h x he.symm))

theorem real_cubic_nonpos_of_le_roots (t u v x : ℝ)
    (h : ∀ y, y^3+t*y^2+u*y+v = 0 → x ≤ y) :
    x^3+t*x^2+u*x+v ≤ 0 := by
  have h' := real_cubic_nonneg_of_roots_le (-t) u (-v) (-x) (fun y hy => by
    have eq : (-y)^3+t*(-y)^2+u*(-y)+v = 0 := by linear_combination -hy
    linarith [h (-y) eq])
  linarith

theorem real_cubic_neg_of_lt_roots (t u v x : ℝ)
    (h : ∀ y, y^3+t*y^2+u*y+v = 0 → x < y) :
    x^3+t*x^2+u*x+v < 0 :=
  lt_of_le_of_ne (real_cubic_nonpos_of_le_roots t u v x (fun y hy => (h y hy).le))
    (fun he => (lt_irrefl x) (h x he))

end BlattnerAffine

end

section

namespace BlattnerAffine

/-- Integer arithmetic for the ordinary fold when an even-indexed left diagonal is nonzero.
The final two pairs of inequalities are root bounds scaled to clear denominators. -/
theorem ordinary_fold_cubic_arithmetic
    (t c₂ c₃ N b : ℤ)
    (ht : t = -8 ∨ t = 0 ∨ t = 8)
    (hN : N = 2 ∨ N = 4 ∨ N = 6)
    (hb : b = -1 ∨ b = 1)
    (hN' : t ≠ 0 → 4 ≤ N)
    (h₂ : 2*c₂ = t^2 - 8*N - 4*b)
    (h₈ : (8 : ℤ) ∣ c₃)
    (hprod_neg : t = -8 → 0 < c₃)
    (hprod_pos : t = 8 → c₃ < 0)
    (hneg4 : -64 - 16*t - 4*c₂ + c₃ < 0)
    (hpos4 : 0 < 64 - 16*t + 4*c₂ + c₃)
    (hsmall_pos : N = 2 → b = 1 → t = 0 →
      -27 - 3*c₂ + c₃ ≤ 0 ∧ 0 ≤ 27 + 3*c₂ + c₃)
    (hsmall_neg : N = 2 → b = -1 → t = 0 →
      -1331 - 176*c₂ + 64*c₃ ≤ 0 ∧ 0 ≤ 1331 + 176*c₂ + 64*c₃) :
    c₃ = 0 := by
  obtain ⟨z, hz⟩ := h₈
  rcases ht with ht | ht | ht
  · have h4 := hN' (by omega)
    have h3 := hprod_neg ht
    rw [ht] at h₂ hneg4
    norm_num at h₂ hneg4
    omega
  · rw [ht] at h₂ hneg4 hpos4
    norm_num at h₂ hneg4 hpos4
    rcases hN with h2 | h4 | h6
    · rcases hb with hneg | hpos
      · obtain ⟨hL, hR⟩ := hsmall_neg h2 hneg ht
        omega
      · obtain ⟨hL, hR⟩ := hsmall_pos h2 hpos ht
        omega
    · omega
    · omega
  · have h4 := hN' (by omega)
    have h3 := hprod_pos ht
    rw [ht] at h₂ hpos4
    norm_num at h₂ hpos4
    omega

end BlattnerAffine

end

section

namespace BlattnerAffine

/-- Real evaluations suffice even when the three roots are complex. -/
theorem ordinary_fold_spectral_arithmetic
    (t c₂ c₃ N b : ℤ)
    (ht₈ : (8 : ℤ) ∣ t)
    (hN : N = 2 ∨ N = 4 ∨ N = 6)
    (hb : b = -1 ∨ b = 1)
    (hN' : t ≠ 0 → 4 ≤ N)
    (h₂ : 2*c₂ = t^2 - 8*N - 4*b)
    (h₈ : (8 : ℤ) ∣ c₃)
    (z v w : ℂ) (hsum : z.re+v.re+w.re = (t : ℝ))
    (hz : |z.re| < 4) (hv : |v.re| < 4) (hw : |w.re| < 4)
    (hroot : ∀ x : ℝ, x^3-(t : ℝ)*x^2+(c₂ : ℝ)*x+c₃=0 →
      x=z.re ∨ x=v.re ∨ x=w.re)
    (hthree : N = 2 → ∀ x : ℝ, x^3-(t : ℝ)*x^2+(c₂ : ℝ)*x+c₃=0 → |x| ≤ 3)
    (heleven : N = 2 → b = -1 →
      ∀ x : ℝ, x^3-(t : ℝ)*x^2+(c₂ : ℝ)*x+c₃=0 → |x| ≤ 11/4) :
    c₃ = 0 := by
  obtain ⟨hzL,hzR⟩ := abs_lt.mp hz
  obtain ⟨hvL,hvR⟩ := abs_lt.mp hv
  obtain ⟨hwL,hwR⟩ := abs_lt.mp hw
  have htL : (-12 : ℝ) < t := by linarith
  have htR : (t : ℝ) < 12 := by linarith
  have htL' : -12 < t := by exact_mod_cast htL
  have htR' : t < 12 := by exact_mod_cast htR
  have ht : t = -8 ∨ t = 0 ∨ t = 8 := by omega
  have bounds (x : ℝ) (hx : x^3 + (-(t : ℝ))*x^2+(c₂ : ℝ)*x+c₃=0) :
      -4 < x ∧ x < 4 := by
    rcases hroot x (by simpa only [sub_eq_add_neg, neg_mul] using hx) with h | h | h
    · rw [h]; exact ⟨hzL,hzR⟩
    · rw [h]; exact ⟨hvL,hvR⟩
    · rw [h]; exact ⟨hwL,hwR⟩
  apply ordinary_fold_cubic_arithmetic t c₂ c₃ N b ht hN hb hN' h₂ h₈
  · intro he
    have he' : (t : ℝ) = -8 := by exact_mod_cast he
    have hp := real_cubic_pos_of_roots_lt (-(t : ℝ)) c₂ c₃ 0 (fun x hx => by
      rcases hroot x (by simpa only [sub_eq_add_neg, neg_mul] using hx) with h | h | h <;>
        linarith)
    have hc : (0 : ℝ) < c₃ := by simpa using hp
    exact_mod_cast hc
  · intro he
    have he' : (t : ℝ) = 8 := by exact_mod_cast he
    have hp := real_cubic_neg_of_lt_roots (-(t : ℝ)) c₂ c₃ 0 (fun x hx => by
      rcases hroot x (by simpa only [sub_eq_add_neg, neg_mul] using hx) with h | h | h <;>
        linarith)
    have hc : (c₃ : ℝ) < 0 := by simpa using hp
    exact_mod_cast hc
  · have hp := real_cubic_neg_of_lt_roots (-(t : ℝ)) c₂ c₃ (-4) (fun x hx =>
      (bounds x hx).1)
    have hc : (-64 : ℝ) - 16*t - 4*c₂ + c₃ < 0 := by linarith
    exact_mod_cast hc
  · have hp := real_cubic_pos_of_roots_lt (-(t : ℝ)) c₂ c₃ 4 (fun x hx =>
      (bounds x hx).2)
    have hc : (0 : ℝ) < 64 - 16*t + 4*c₂ + c₃ := by linarith
    exact_mod_cast hc
  · intro hN₂ _ ht₀
    have ht₀' : (t : ℝ) = 0 := by exact_mod_cast ht₀
    have hr x (hx : x^3 + (-(t : ℝ))*x^2+(c₂ : ℝ)*x+c₃=0) :=
      abs_le.mp (hthree hN₂ x (by simpa only [sub_eq_add_neg, neg_mul] using hx))
    have hL := real_cubic_nonpos_of_le_roots (-(t : ℝ)) c₂ c₃ (-3) (fun x hx => (hr x hx).1)
    have hR := real_cubic_nonneg_of_roots_le (-(t : ℝ)) c₂ c₃ 3 (fun x hx => (hr x hx).2)
    have hL' : (-27 : ℝ) - 3*c₂ + c₃ ≤ 0 := by rw [ht₀'] at hL; linarith
    have hR' : (0 : ℝ) ≤ 27 + 3*c₂ + c₃ := by rw [ht₀'] at hR; linarith
    exact ⟨by exact_mod_cast hL', by exact_mod_cast hR'⟩
  · intro hN₂ hbneg ht₀
    have ht₀' : (t : ℝ) = 0 := by exact_mod_cast ht₀
    have hr x (hx : x^3 + (-(t : ℝ))*x^2+(c₂ : ℝ)*x+c₃=0) :=
      abs_le.mp (heleven hN₂ hbneg x (by simpa only [sub_eq_add_neg, neg_mul] using hx))
    have hL := real_cubic_nonpos_of_le_roots (-(t : ℝ)) c₂ c₃ (-(11/4)) (fun x hx => (hr x hx).1)
    have hR := real_cubic_nonneg_of_roots_le (-(t : ℝ)) c₂ c₃ (11/4) (fun x hx => (hr x hx).2)
    have hL' : (-1331 : ℝ) - 176*c₂ + 64*c₃ ≤ 0 := by rw [ht₀'] at hL; linarith
    have hR' : (0 : ℝ) ≤ 1331 + 176*c₂ + 64*c₃ := by rw [ht₀'] at hR; linarith
    exact ⟨by exact_mod_cast hL', by exact_mod_cast hR'⟩

end BlattnerAffine

end

section

open Polynomial Matrix BlattnerContinuants BlattnerDecimation BlattnerBounds
open BlattnerDefects BlattnerOrdered

namespace BlattnerAffine

theorem ordinary_fold_cubic_exclusion : OrdinaryFoldCubicExclusion := by
  intro s k hk hs hl hf hp hO hd
  let G : ℕ := 2^k
  let q : ℕ := G-1
  have hG : 2 ≤ G := by
    change 2^1 ≤ 2^k
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hGe : G%2 = 0 := by
    dsimp [G]
    rw [show k=k-1+1 by omega, pow_succ]
    omega
  have hq : q%2=1 := by dsimp [q]; omega
  have hpow : 2^(k+3) = 8*G := by rw [pow_add, Nat.mul_comm]; rfl
  have hsize : 2*(4*q+3)+1 = 2^(k+3)-1 := by rw [hpow]; dsimp [q]; omega
  have hnm : 4*q+3=4*G-1 := by dsimp [q]; omega
  have hleft : 2*q+1=2*G-1 := by dsimp [q]; omega
  have hmid : 2*q=2*G-2 := by dsimp [q]; omega
  have hright : 4*q+2=4*G-2 := by dsimp [q]; omega
  have hedges : 4*q+1=4*G-3 := by dsimp [q]; omega
  have hs' : EdgeSigns s (k+3) := fun i _ => hs i
  obtain ⟨hm, hc⟩ := quadratic_label_mirror s (k+3) false (by omega) hs' hl
  rw [show 2^(k+3-3)=G by simp [G]] at hm hc
  obtain ⟨hcen, hr, hedge, _⟩ := quadratic_reduced_reflection s G false (by omega) hm hc
  have hcent : diagonalWeight s (2*q+1)=0 := by simpa [hleft] using hcen
  have hglobal : ∀ i < 2*q+1, diagonalWeight s (4*q+2-i) =
      if i%2=0 then -diagonalWeight s i else diagonalWeight s i := by
    intro i hi
    simpa [hright] using hr i (by omega)
  have hfold : ∀ e < 2*q, s (4*q+1-e)=s e := by simpa only [hmid, hedges, G] using hf
  have hpair : ∀ j < q, edgeProduct s (2*j)+edgeProduct s (2*j+1)=0 := hp
  have hnz : ∃ j < q+1, diagonalWeight s (2*j) ≠ 0 := by
    simpa only [show q+1=2^k by change q+1=G; dsimp [q]; omega] using hO
  have hpaired (j : ℕ) (hj : j ≤ 2*q) (hne : j ≠ q) :
      edgeProduct s (2*j) + edgeProduct s (2*j+1) = 0 := by
    by_cases h : j < q
    · exact hpair j h
    · let p := 2*q-j
      have h₀ := hedge (2*p) (by dsimp [p]; omega)
      have h₁ := hedge (2*p+1) (by dsimp [p]; omega)
      rw [show 4*G-3-2*p=2*j+1 by dsimp [p]; omega] at h₀
      rw [show 4*G-3-(2*p+1)=2*j by dsimp [p]; omega] at h₁
      linarith [hpair p (by dsimp [p]; omega)]
  obtain ⟨t, ht, ht₈, hN₂, hNe, hNt, hzero⟩ :=
    ordinary_fold_trace_data s q hq hs hcent hglobal hfold hpair hnz
  let N := defectCount s (2*q+1)
  let b := edgeProduct s (2*q)
  let D := matchingPolynomial s (k+3)
  let E := decimated (pathWeight s) (4*q+3)
  let c₂ := D.coeff 2
  let c₃ := D.coeff 3
  have hd' : (signed s 0 (8*G-1)).natDegree ≤ 3 := by
    simpa only [matchingPolynomial, hpow] using hd.le
  have hNmax : N ≤ 6 := by
    simpa only [N, hleft] using defects_le_six_of_quadratic_mirror s hs G false (by omega) hm hc hd'
  have hN : (N : ℤ)=2 ∨ (N : ℤ)=4 ∨ (N : ℤ)=6 := by dsimp [N] at hNmax ⊢; omega
  have hb : b = -1 ∨ b = 1 := (product_sign_cases s hs (2*q)).symm
  have htr₂ : (E^2).trace = 8*(N:ℂ)+4*(b:ℂ) := by
    change (decimated (pathWeight s) (4*q+3) ^ 2).trace =
      8*(defectCount s (2*q+1) : ℂ)+4*((edgeProduct s (2*q) : ℤ) : ℂ)
    rw [hnm, hleft, hmid]
    simpa [bit] using trace_sq_of_quadratic_mirror s hs G false (by omega) hm hc
  have hD : D.map (Int.castRingHom ℂ) = E.charpolyRev := by
    simpa only [D, E, matchingPolynomial, hsize] using signed_int_eq_charpolyRev s hs (4*q+3)
  have hdeg : E.charpolyRev.natDegree = 3 := by
    rw [← hD, natDegree_map_eq_of_injective Int.cast_injective]
    exact hd
  have hc₂ : E.charpolyRev.coeff 2 = (c₂ : ℂ) := by rw [← hD, coeff_map]; rfl
  have hc₃ : E.charpolyRev.coeff 3 = (c₃ : ℂ) := by rw [← hD, coeff_map]; rfl
  have h₈ : (8 : ℤ) ∣ c₃ := quadratic_false_coeff_three_dvd_eight s (k+3) (by omega) hs' hl hd.le
  obtain ⟨z, v, w, hz, hv, hw, hsum, hprod, _, hsq, hroots⟩ := cubic_root_data E hdeg
  rw [coeff_charpolyRev_eq_neg_trace, neg_neg, ht] at hsum
  rw [hc₂] at hprod
  rw [htr₂] at hsq
  have h₂C : 2*(c₂ : ℂ) = (t : ℂ)^2-8*(N : ℂ)-4*(b : ℂ) := by
    linear_combination -2*hprod - hsq + (z+v+w+(t:ℂ))*hsum
  have h₂ : 2*c₂ = t^2-8*(N : ℤ)-4*b := by exact_mod_cast h₂C
  have hsumR : z.re+v.re+w.re = (t : ℝ) := by
    simpa using congrArg Complex.re hsum
  have hroot (x : ℝ) (hx : x^3-(t : ℝ)*x^2+(c₂ : ℝ)*x+c₃=0) :
      (x : ℂ)=z ∨ (x : ℂ)=v ∨ (x : ℂ)=w := by
    apply hroots
    rw [coeff_charpolyRev_eq_neg_trace, ht, hc₂, hc₃]
    have hxc := congrArg (fun y : ℝ => (y : ℂ)) hx
    push_cast at hxc
    simpa only [sub_eq_add_neg, neg_mul] using hxc
  have hrootR (x : ℝ) (hx : x^3-(t : ℝ)*x^2+(c₂ : ℝ)*x+c₃=0) :
      x=z.re ∨ x=v.re ∨ x=w.re := by
    rcases hroot x hx with h | h | h
    · exact Or.inl (by simpa using congrArg Complex.re h)
    · exact Or.inr (Or.inl (by simpa using congrArg Complex.re h))
    · exact Or.inr (Or.inr (by simpa using congrArg Complex.re h))
  have absRoot (u : ℂ) (hu : E.charpoly.IsRoot u) : |u.re| < 4 :=
    (Complex.abs_re_le_norm u).trans_lt (decimated_root_norm_lt_four _ (pathWeight_norm s) _ u hu)
  have realRoot (x : ℝ) (hx : x^3-(t : ℝ)*x^2+(c₂ : ℝ)*x+c₃=0) :
      E.charpoly.IsRoot (x : ℂ) := by
    rcases hroot x hx with h | h | h <;> simp only [h, hz, hv, hw]
  have small (a : Bool) (n : N = 2) (x : ℝ) (hx : x^3-(t : ℝ)*x^2+(c₂ : ℝ)*x+c₃=0) :=
    fold_root_bound_three s hs q hpaired (diagonal_sign_cases s hs) (hzero n) a (x : ℂ) (realRoot x hx)
  have smaller (a : Bool) (n : N = 2) (hbneg : b = -1) (x : ℝ)
      (hx : x^3-(t : ℝ)*x^2+(c₂ : ℝ)*x+c₃=0) :=
    fold_root_bound_eleven_fourths s hs q hpaired hbneg (diagonal_sign_cases s hs) (hzero n)
      a (x : ℂ) (realRoot x hx)
  have hc₃zero := ordinary_fold_spectral_arithmetic t c₂ c₃ (N : ℤ) b ht₈ hN hb
    (fun ht₀ => by exact_mod_cast hNt ht₀) h₂ h₈ z v w hsumR
    (absRoot z hz) (absRoot v hv) (absRoot w hw) hrootR
    (fun n x hx => by
      have n' : N=2 := by exact_mod_cast n
      exact abs_le.mpr ⟨by simpa using (neg_le_neg (small true n' x hx)),
        by simpa using (small false n' x hx)⟩)
    (fun n hbneg x hx => by
      have n' : N=2 := by exact_mod_cast n
      exact abs_le.mpr ⟨by simpa using (neg_le_neg (smaller true n' hbneg x hx)),
        by simpa using (smaller false n' hbneg x hx)⟩)
  have hnonzero := leadingCoeff_ne_zero.mpr (show D ≠ 0 by
    intro h
    have : D.natDegree = 3 := hd
    simp [h] at this)
  have hdegD : D.natDegree = 3 := hd
  exact hnonzero (by simpa only [leadingCoeff, hdegD] using hc₃zero)

theorem degree_three_exclusion
    (s : ℕ → ℤ) (K : ℕ) (hK : 4 ≤ K) (hs : EdgeSigns s K) :
    (matchingPolynomial s K).natDegree ≠ 3 :=
  degree_three_exclusion_of_ordinary_fold ordinary_fold_cubic_exclusion s K hK hs

theorem corless_cubic_multiplicity_exclusion
    (s : ℕ → ℤ) (u : ℕ → ℂ) (K : ℕ) (hK : 4 ≤ K) (hs : EdgeSigns s K)
    (hu : ∀ i < 2^K-2, u i ^ 2 = (s i : ℂ)) :
    ((corlessMatrix (2^K-1) u).charpoly).rootMultiplicity 0 ≠ (2^K-1)-6 :=
  corless_cubic_multiplicity_exclusion_of_ordinary_fold ordinary_fold_cubic_exclusion s u K hK hs hu

end BlattnerAffine

end
