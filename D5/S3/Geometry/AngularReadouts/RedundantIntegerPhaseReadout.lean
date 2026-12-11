/- GID: D5/S3/Geometry/AngularReadouts/RedundantIntegerPhaseReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RedundantIntegerPhaseReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Group.AddCircle]
   utility: none
   digest: Exact metric inverse factors for two coprime phase multipliers and for 3, 5, 7. -/

module

public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith

/-! # Sharp inverse factors for redundant integer phase readouts -/

public section

set_option autoImplicit false

namespace D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout

private theorem centered_bezout {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) :
    ∃ u v : ℤ, (p : ℤ) * u + (q : ℤ) * v = 1 ∧
      2 * |u - v| ≤ (p : ℤ) + (q : ℤ) ∧ |u| + |v| = |u - v| := by
  let a := Nat.gcdA p q
  let b := Nat.gcdB p q
  have hab : (p : ℤ) * a + (q : ℤ) * b = 1 := by
    simpa [a, b, hc.gcd_eq_one] using (Nat.gcd_eq_gcd_ab p q).symm
  let N : ℤ := (p : ℤ) + (q : ℤ)
  have hN : 0 < N := by dsimp [N]; omega
  -- Shift along the kernel row so the difference lies in a centered residue interval.
  let t := a - b + N / 2
  let k := t / N
  let u := a - (q : ℤ) * k
  let v := b + (p : ℤ) * k
  have huv : (p : ℤ) * u + (q : ℤ) * v = 1 := by
    dsimp [u, v]
    linarith only [hab, show (p : ℤ) * ((q : ℤ) * k) = (q : ℤ) * ((p : ℤ) * k) by ring]
  have hs : u - v = t % N - N / 2 := by
    have hdiv : t % N + N * k = t := Int.emod_add_mul_ediv t N
    calc
      u - v = a - b - N * k := by dsimp [u, v, N]; ring
      _ = t % N - N / 2 := by linarith only [hdiv, show t = a - b + N / 2 from rfl]
  refine ⟨u, v, huv, ?_, ?_⟩
  · rw [hs, ← show N = (p : ℤ) + (q : ℤ) from rfl]
    have hlo := Int.emod_nonneg t hN.ne'
    have hhi := Int.emod_lt_of_pos t hN
    have hhalf : |t % N - N / 2| ≤ N / 2 := abs_le.mpr ⟨by omega, by omega⟩
    omega
  · have hpu : ((p : ℤ) - 1) * u = (p : ℤ) * u - u := by ring
    have hqv : ((q : ℤ) - 1) * v = (q : ℤ) * v - v := by ring
    have hp' : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
    have hq' : (0 : ℤ) ≤ (q : ℤ) - 1 := by omega
    by_cases hu : 0 ≤ u
    · by_cases hv : v ≤ 0
      · rw [abs_of_nonneg hu, abs_of_nonpos hv, abs_of_nonneg (sub_nonneg.mpr (hv.trans hu))]
        ring
      · have hpu' := mul_nonneg hp' hu
        have hqv' := mul_nonneg hq' (le_of_not_ge hv)
        have hu0 : u = 0 := by
          linarith only [hu, show 1 ≤ v by omega, hpu, hqv, hpu', hqv', huv]
        simp [hu0]
    · by_cases hv : 0 ≤ v
      · rw [abs_of_nonpos (le_of_not_ge hu), abs_of_nonneg hv,
          abs_of_nonpos (sub_nonpos.mpr ((le_of_not_ge hu).trans hv))]
        ring
      · have hpu' := mul_nonpos_of_nonneg_of_nonpos hp' (le_of_not_ge hu)
        have hqv' := mul_nonpos_of_nonneg_of_nonpos hq' (le_of_not_ge hv)
        linarith only [show u ≤ 0 by omega, show v ≤ 0 by omega, hpu, hqv, hpu', hqv', huv]

private theorem norm_centered {r : ℝ} (hr : |r| ≤ 1 / 2) : ‖(r : UnitAddCircle)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using hr)

private theorem norm_nat_smul_sub_int (m : ℕ) (r : ℝ) (b : ℤ) :
    ‖m • (r : UnitAddCircle)‖ = ‖(↑((m : ℝ) * r - (b : ℝ)) : UnitAddCircle)‖ := by
  have hb : ((b : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨b, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_sub, hb, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]

private theorem bezout_bound {p q : ℕ} {u v : ℤ}
    (h : (p : ℤ) * u + (q : ℤ) * v = 1) (x : UnitAddCircle) :
    ‖x‖ ≤ (↑(|u| + |v|) : ℝ) * max ‖p • x‖ ‖q • x‖ := by
  have recover : u • (p • x) + v • (q • x) = x := by
    simp only [← natCast_zsmul, ← mul_smul, ← add_smul, mul_comm u, mul_comm v, h, one_smul]
  calc
    ‖x‖ = ‖u • (p • x) + v • (q • x)‖ := congrArg norm recover.symm
    _ ≤ ‖u • (p • x)‖ + ‖v • (q • x)‖ := norm_add_le _ _
    _ ≤ ‖u‖ * ‖p • x‖ + ‖v‖ * ‖q • x‖ := add_le_add (norm_zsmul_le _ _) (norm_zsmul_le _ _)
    _ ≤ (‖u‖ + ‖v‖) * max ‖p • x‖ ‖q • x‖ := by
      rw [add_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
    _ = _ := by simp [Int.norm_eq_abs]

/-- For two positive coprime multipliers, a centered Bézout row attains both the least
integer reconstruction cost and the least inverse factor in the maximum norm. The positive
phase represented by its cost divided by the sum of the multipliers attains equality. -/
theorem coprime_pair_sharp_inverse_factor {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hc : p.Coprime q) :
    ∃ u v : ℤ, (p : ℤ) * u + (q : ℤ) * v = 1 ∧
      2 * |u - v| ≤ (p : ℤ) + (q : ℤ) ∧ |u| + |v| = |u - v| ∧
      IsLeast {C : ℤ | ∃ a b : ℤ, (p : ℤ) * a + (q : ℤ) * b = 1 ∧ |a| + |b| = C}
        |u - v| ∧
      IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x : UnitAddCircle, ‖x‖ ≤ C * max ‖p • x‖ ‖q • x‖}
        (↑(|u - v|) : ℝ) ∧
      let x : UnitAddCircle := ((↑(|u - v|) : ℝ) / ((p : ℝ) + (q : ℝ)) : ℝ)
      x ≠ 0 ∧ ‖x‖ = (↑(|u - v|) : ℝ) / ((p : ℝ) + (q : ℝ)) ∧
        ‖p • x‖ = 1 / ((p : ℝ) + (q : ℝ)) ∧ ‖q • x‖ = 1 / ((p : ℝ) + (q : ℝ)) := by
  obtain ⟨u, v, huv, hcenter, hcost⟩ := centered_bezout hp hq hc
  let s := u - v
  let N : ℝ := (p : ℝ) + (q : ℝ)
  have hN₂ : 2 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 2 ≤ p + q by omega)
  have hN : 0 < N := by linarith
  have hscale : 0 < 1 / N := one_div_pos.mpr hN
  have hs : s ≠ 0 := by
    intro hs0
    have huv' : u = v := sub_eq_zero.mp hs0
    rw [huv', ← add_mul] at huv
    have hN₂' : 2 ≤ (p : ℤ) + (q : ℤ) := by omega
    have hd : (p : ℤ) + (q : ℤ) ∣ 1 := ⟨v, huv.symm⟩
    have he : ((p : ℤ) + (q : ℤ)).natAbs = 1 := Nat.dvd_one.mp (Int.natAbs_dvd_natAbs.mpr hd)
    omega
  let r : ℝ := (s : ℝ) / N
  have hcenter' : (↑(|s|) : ℝ) / N ≤ 1 / 2 := by
    apply (div_le_iff₀ hN).2
    have h : (2 : ℝ) * (↑(|s|) : ℝ) ≤ (p : ℝ) + (q : ℝ) := by
      exact_mod_cast hcenter
    dsimp [N]
    linarith
  have hscale' : (1 : ℝ) / N ≤ 1 / 2 := (div_le_iff₀ hN).2 (by linarith)
  have hr : |r| = (↑(|s|) : ℝ) / N := by
    rw [show r = (s : ℝ) / N from rfl, abs_div, abs_of_pos hN, Int.cast_abs]
  have hp_id : (p : ℤ) * s = 1 - ((p : ℤ) + (q : ℤ)) * v := by
    dsimp [s]
    linarith only [huv]
  have hq_id : (q : ℤ) * s = ((p : ℤ) + (q : ℤ)) * u - 1 := by
    dsimp [s]
    linarith only [huv]
  have hp_mul : (p : ℝ) * r - ((-v : ℤ) : ℝ) = 1 / N := by
    have h : (p : ℝ) * (s : ℝ) = 1 - ((p : ℝ) + (q : ℝ)) * (v : ℝ) := by
      exact_mod_cast hp_id
    dsimp [r]
    rw [mul_div_assoc', h, ← show N = (p : ℝ) + (q : ℝ) from rfl, sub_div,
      mul_div_cancel_left₀ _ hN.ne', Int.cast_neg, sub_neg_eq_add, sub_add_cancel]
  have hq_mul : (q : ℝ) * r - (u : ℝ) = -(1 / N) := by
    have h : (q : ℝ) * (s : ℝ) = ((p : ℝ) + (q : ℝ)) * (u : ℝ) - 1 := by
      exact_mod_cast hq_id
    dsimp [r]
    rw [mul_div_assoc', h, ← show N = (p : ℝ) + (q : ℝ) from rfl, sub_div,
      mul_div_cancel_left₀ _ hN.ne']
    ring
  have hp_r : ‖p • (r : UnitAddCircle)‖ = 1 / N := by
    rw [norm_nat_smul_sub_int p r (-v), hp_mul, norm_centered, abs_of_pos hscale]
    rwa [abs_of_pos hscale]
  have hq_r : ‖q • (r : UnitAddCircle)‖ = 1 / N := by
    rw [norm_nat_smul_sub_int q r u, hq_mul, norm_centered, abs_neg, abs_of_pos hscale]
    rwa [abs_neg, abs_of_pos hscale]
  have observe (m : ℕ) : ‖m • (↑|r| : UnitAddCircle)‖ = ‖m • (r : UnitAddCircle)‖ := by
    rcases abs_choice r with hr' | hr'
    · rw [hr']
    · rw [hr', AddCircle.coe_neg, smul_neg, norm_neg]
  have hx_norm : ‖(↑|r| : UnitAddCircle)‖ = (↑(|s|) : ℝ) / N := by
    rw [hr, norm_centered, abs_of_nonneg (div_nonneg (by positivity) hN.le)]
    rwa [abs_of_nonneg (div_nonneg (by positivity) hN.le)]
  have least (C : ℝ) (h : ∀ x : UnitAddCircle, ‖x‖ ≤ C * max ‖p • x‖ ‖q • x‖) :
      (↑(|s|) : ℝ) ≤ C := by
    have bound := h (↑|r| : UnitAddCircle)
    rw [hx_norm, observe p, observe q, hp_r, hq_r, max_self, div_eq_mul_inv, one_div] at bound
    exact (mul_le_mul_iff_of_pos_right (inv_pos.mpr hN)).1 bound
  refine ⟨u, v, huv, hcenter, hcost, ⟨⟨u, v, huv, hcost⟩, ?_⟩, ⟨⟨by positivity, ?_⟩, ?_⟩, ?_⟩
  · rintro C ⟨a, b, hab, rfl⟩
    exact_mod_cast least (↑(|a| + |b|) : ℝ) (bezout_bound hab)
  · intro x
    rw [← hcost]
    exact bezout_bound huv x
  · exact fun C h => least C h.2
  · change (↑((↑(|s|) : ℝ) / N) : UnitAddCircle) ≠ 0 ∧ _
    rw [← hr]
    refine ⟨?_, hx_norm.trans hr.symm, (observe p).trans hp_r, (observe q).trans hq_r⟩
    intro hx
    have hs_pos : (0 : ℝ) < (↑(|s|) : ℝ) := by exact_mod_cast abs_pos.mpr hs
    rw [hx, norm_zero] at hx_norm
    exact (div_pos hs_pos hN).ne' hx_norm.symm

private theorem three_readout_bound_pos {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    r ≤ 2 * max ‖3 • (r : UnitAddCircle)‖ (max ‖5 • (r : UnitAddCircle)‖ ‖7 • (r : UnitAddCircle)‖) := by
  by_contra! h
  have interval (m : ℕ) (hm : ‖m • (r : UnitAddCircle)‖ ≤
      max ‖3 • (r : UnitAddCircle)‖ (max ‖5 • (r : UnitAddCircle)‖ ‖7 • (r : UnitAddCircle)‖)) :
      ∃ b : ℤ, ((m : ℝ) - 1 / 2) * r < (b : ℝ) ∧ (b : ℝ) < ((m : ℝ) + 1 / 2) * r := by
    refine ⟨round ((m : ℝ) * r), ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] at hm
    have hdist : |(m : ℝ) * r - (round ((m : ℝ) * r) : ℝ)| < r / 2 := by linarith only [h, hm]
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hdist
    constructor <;> linarith only [hlo, hhi]
  obtain ⟨b₃, hlo₃, hhi₃⟩ := interval 3 (le_max_left _ _)
  obtain ⟨b₅, hlo₅, hhi₅⟩ := interval 5 ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨b₇, hlo₇, hhi₇⟩ := interval 7 ((le_max_right _ _).trans (le_max_right _ _))
  norm_num at hlo₃ hhi₃ hlo₅ hhi₅ hlo₇ hhi₇
  have b₃_lo : 0 < b₃ := by exact_mod_cast (show (0 : ℝ) < (b₃ : ℝ) by linarith)
  have b₃_hi : b₃ < 2 := by exact_mod_cast (show (b₃ : ℝ) < 2 by linarith)
  have b₃_eq : b₃ = 1 := by omega
  rw [b₃_eq, Int.cast_one] at hlo₃ hhi₃
  have b₅_lo : 1 < b₅ := by exact_mod_cast (show (1 : ℝ) < (b₅ : ℝ) by linarith)
  have b₅_hi : b₅ < 3 := by exact_mod_cast (show (b₅ : ℝ) < 3 by linarith)
  have b₅_eq : b₅ = 2 := by omega
  rw [b₅_eq] at hhi₅
  norm_num at hhi₅
  have b₇_lo : 2 < b₇ := by exact_mod_cast (show (2 : ℝ) < (b₇ : ℝ) by linarith)
  have b₇_hi : b₇ < 3 := by exact_mod_cast (show (b₇ : ℝ) < 3 by linarith)
  omega

private theorem three_readout_bound (x : UnitAddCircle) :
    ‖x‖ ≤ 2 * max ‖3 • x‖ (max ‖5 • x‖ ‖7 • x‖) := by
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) x).1
  have hx : (r : UnitAddCircle) = x := AddCircle.coe_equivIco
  have hr : |r| ≤ 1 / 2 := by
    have hm := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) x).2
    exact abs_le.2 ⟨hm.1, by linarith [hm.2]⟩
  rw [← hx, norm_centered hr]
  rcases lt_trichotomy r 0 with hneg | hzero | hpos
  · have he := three_readout_bound_pos (neg_pos.mpr hneg) (by rwa [abs_of_neg hneg] at hr)
    simpa only [abs_of_neg hneg, AddCircle.coe_neg, smul_neg, norm_neg] using he
  · simp [hzero]
  · rw [abs_of_pos hpos] at hr ⊢
    exact three_readout_bound_pos hpos hr

private theorem three_row_cost {a b c : ℤ} (h : 3 * a + 5 * b + 7 * c = 1) :
    3 ≤ |a| + |b| + |c| := by
  have parity (z : ℤ) : |z| % 2 = z % 2 := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_neg hz]
      omega
  have hodd : (|a| + |b| + |c|) % 2 = 1 := by
    have ha := parity a
    have hb := parity b
    have hc := parity c
    omega
  by_contra! hlt
  have hone : |a| + |b| + |c| = 1 := by
    have ha := abs_nonneg a
    have hb := abs_nonneg b
    have hc := abs_nonneg c
    omega
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg] at hone
  omega

/-- The multipliers 3, 5 and 7 have least metric inverse factor 2, attained at phase
2/5. Their least integer reconstruction cost is 3. -/
theorem three_five_seven_sharp_inverse_factor :
    IsLeast {C : ℝ | 0 ≤ C ∧ ∀ x : UnitAddCircle,
      ‖x‖ ≤ C * max ‖3 • x‖ (max ‖5 • x‖ ‖7 • x‖)} 2 ∧
    IsLeast {C : ℤ | ∃ a b c : ℤ, 3 * a + 5 * b + 7 * c = 1 ∧ |a| + |b| + |c| = C} 3 ∧
    let x : UnitAddCircle := ((2 : ℝ) / 5 : ℝ)
    x ≠ 0 ∧ ‖x‖ = 2 / 5 ∧ ‖3 • x‖ = 1 / 5 ∧ ‖5 • x‖ = 0 ∧ ‖7 • x‖ = 1 / 5 := by
  let r : ℝ := 2 / 5
  let x : UnitAddCircle := (r : UnitAddCircle)
  have hx : ‖x‖ = 2 / 5 := by rw [norm_centered] <;> norm_num [r]
  have h₃ : ‖3 • x‖ = 1 / 5 := by
    rw [norm_nat_smul_sub_int 3 r 1]
    norm_num [r]
    rw [norm_centered] <;> norm_num
  have h₅ : ‖5 • x‖ = 0 := by
    rw [norm_nat_smul_sub_int 5 r 2]
    norm_num [r, AddCircle.coe_zero]
  have h₇ : ‖7 • x‖ = 1 / 5 := by
    rw [norm_nat_smul_sub_int 7 r 3]
    norm_num [r]
    rw [norm_centered] <;> norm_num
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    norm_num at hx
  refine ⟨⟨⟨by norm_num, three_readout_bound⟩, ?_⟩, ⟨⟨2, -1, 0, by norm_num, by norm_num⟩, ?_⟩,
    hx0, hx, h₃, h₅, h₇⟩
  · intro C h
    have bound := h.2 x
    rw [hx, h₃, h₅, h₇, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 5), max_self] at bound
    linarith only [bound]
  · rintro C ⟨a, b, c, h, rfl⟩
    exact three_row_cost h

end D5.S3.Geometry.AngularReadouts.RedundantIntegerPhaseReadout
