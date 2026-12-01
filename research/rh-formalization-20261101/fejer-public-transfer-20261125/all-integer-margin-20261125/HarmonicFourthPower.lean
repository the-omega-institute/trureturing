import HarmonicAllIntegerCriterion
import Mathlib.Data.Nat.Sqrt

open Filter Finset Set
open scoped BigOperators Topology

namespace HarmonicEndpointCertificate

private noncomputable def upperCutoffLog (N : ℕ) : ℝ → ℝ :=
  thresholdLog ((Finset.Icc 1 N) ×ˢ Nat.primesLE N)
    (fun i => HarmonicTent.threshold i.2 i.1 - 1)
    (fun i => Real.log i.2)

private theorem convex_upperCutoffLog (N : ℕ) :
    ConvexOn ℝ univ (upperCutoffLog N) := by
  apply convexOn_thresholdLog
  intro i hi
  apply Real.log_nonneg
  have hp := (Nat.prime_of_mem_primesLE (mem_product.mp hi).2).one_le
  exact_mod_cast hp

private theorem threshold_ge_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (p : ℝ)^a ≤ HarmonicTent.threshold p a := by
  obtain ⟨t, rfl⟩ : ∃ t, a=t+1 := ⟨a-1,by omega⟩
  unfold HarmonicTent.threshold
  rw [Nat.add_sub_cancel, pow_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have ht : (0:ℝ) ≤ t := by positivity
  push_cast
  nlinarith only [mul_nonneg (sub_nonneg.mpr hp') ht]

private theorem log_graphIndex_eq_upperCutoffLog {n N : ℕ} (hn : n ≤ N) :
    Real.log (ToeplitzGraph.graphIndex n) = upperCutoffLog N n := by
  rw [HarmonicGraphExact.log_graphIndex_eq_threshold_rectangle]
  let f : ℕ × ℕ → ℝ := fun i =>
    Real.log i.2 * max ((n : ℝ) - (HarmonicTent.threshold i.2 i.1 - 1)) 0
  have heq :
      (∑ a ∈ Finset.Icc 1 n, ∑ p ∈ Nat.primesLE n,
        max ((n : ℝ)+1-HarmonicTent.threshold p a) 0 * Real.log p) =
        ∑ i ∈ (Finset.Icc 1 n) ×ˢ Nat.primesLE n, f i := by
    rw [sum_product]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro p _
    dsimp [f]
    rw [mul_comm]
    congr 2
    ring
  rw [heq]
  change _ = ∑ i ∈ (Finset.Icc 1 N) ×ˢ Nat.primesLE N, f i
  apply sum_subset
  · intro i hi
    have ha := Finset.mem_Icc.mp (mem_product.mp hi).1
    obtain ⟨hpn, hp⟩ := Nat.mem_primesLE.mp (mem_product.mp hi).2
    exact mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha.1, ha.2.trans hn⟩,
      Nat.mem_primesLE.mpr ⟨hpn.trans hn, hp⟩⟩
  · intro i hi hnot
    have ha := (Finset.mem_Icc.mp (mem_product.mp hi).1).1
    have hp := Nat.prime_of_mem_primesLE (mem_product.mp hi).2
    have hb : (n : ℝ) + 1 ≤ HarmonicTent.threshold i.2 i.1 := by
      by_contra! h
      have hw := (threshold_ge_pow hp ha).trans_lt h
      have hwN : i.2 ^ i.1 ≤ n := by
        have hw' : i.2 ^ i.1 < n + 1 := by exact_mod_cast hw
        omega
      have haN : i.1 ≤ n := i.1.lt_two_pow_self.le.trans
        ((Nat.pow_le_pow_left hp.two_le _).trans hwN)
      have hpN : i.2 ≤ n :=
        (show i.2 ≤ i.2 ^ i.1 by simpa using pow_le_pow_right' hp.one_le ha).trans hwN
      exact hnot (mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, by omega⟩, Nat.mem_primesLE.mpr ⟨hpN, hp⟩⟩)
    dsimp [f]
    rw [max_eq_right (by linarith), mul_zero]

private theorem convex_le_quad_add_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {a b x : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (ha : f a ≤ a^2/2) (hb : f b ≤ b^2/2) :
    f x ≤ x^2/2 + (b-a)^2/8 := by
  let t : ℝ := (x-a)/(b-a)
  have hd := sub_pos.mpr hab
  have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) hd.le
  have ht₁ : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hmix : (1-t)*a+t*b = x := by
    calc
      _ = a+t*(b-a) := by ring
      _ = x := by rw [show t*(b-a)=x-a from div_mul_cancel₀ _ hd.ne']; ring
  have hconv := hf.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr ht₁) ht₀
    (by ring : (1-t)+t=1)
  rw [smul_eq_mul, smul_eq_mul, hmix, smul_eq_mul, smul_eq_mul] at hconv
  have hupper : f x ≤ (1-t)*(a^2/2)+t*(b^2/2) := hconv.trans
    (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht₁))
      (mul_le_mul_of_nonneg_left hb ht₀))
  have hchord :
      (1-t)*(a^2/2)+t*(b^2/2)-x^2/2 = (b-a)^2/2*(t*(1-t)) := by
    rw [← hmix]
    ring
  have hvar : t*(1-t) ≤ 1/4 := by nlinarith [sq_nonneg (t-1/2)]
  have herr := mul_le_mul_of_nonneg_left hvar (show 0 ≤ (b-a)^2/2 by positivity)
  linarith only [hupper,hchord,herr]

private theorem fourth_gap (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ)+1)^4-(k : ℝ)^4 ≤ 15*(k : ℝ)^3 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (k : ℝ)^2 ≤ (k : ℝ)^3 := by
    calc
      _ ≤ (k : ℝ)^2 * k := le_mul_of_one_le_right (by positivity) hk'
      _ = _ := by ring
  have h₁ : (k : ℝ) ≤ (k : ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (sub_nonneg.mpr hk')]
  linarith only [h₂,h₁,hk']

private theorem fourth_cover (n : ℕ) :
    Nat.sqrt (Nat.sqrt n)^4 ≤ n ∧ n < (Nat.sqrt (Nat.sqrt n)+1)^4 := by
  constructor
  · simpa only [← pow_mul] using Nat.le_sqrt'.mp (Nat.sqrt_le' (Nat.sqrt n))
  · simpa only [Nat.succ_eq_add_one, ← pow_mul] using
      Nat.sqrt_lt'.mp (Nat.lt_succ_sqrt' (Nat.sqrt n))

private theorem log_graphIndex_le_on_interval (n k : ℕ) (hk : 1 ≤ k)
    (hlo : k^4 ≤ n) (hhi : n ≤ (k+1)^4)
    (ha : Real.log (ToeplitzGraph.graphIndex (k^4)) ≤ ((k^4 : ℕ) : ℝ)^2/2)
    (hb : Real.log (ToeplitzGraph.graphIndex ((k+1)^4)) ≤ (((k+1)^4 : ℕ) : ℝ)^2/2) :
    Real.log (ToeplitzGraph.graphIndex n) ≤ (n : ℝ)^2/2 +
      (225/8 : ℝ) * (n : ℝ)^((3 : ℝ)/2) := by
  have hab : k^4 < (k+1)^4 := Nat.pow_lt_pow_left (by omega) (by decide)
  let N := (k+1)^4
  rw [log_graphIndex_eq_upperCutoffLog (N := N) hab.le] at ha
  rw [log_graphIndex_eq_upperCutoffLog (N := N) le_rfl] at hb
  have hnN : n ≤ N := hhi
  have habR : ((k^4 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hab
  have hloR : ((k^4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlo
  have hhiR : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
  have hch := convex_le_quad_add_chord (convex_upperCutoffLog N)
    habR hloR hhiR ha hb
  rw [← log_graphIndex_eq_upperCutoffLog hnN] at hch
  dsimp only [N] at hch
  push_cast at hch
  have hgap := fourth_gap k hk
  have hgn : 0 ≤ ((k : ℝ)+1)^4-(k : ℝ)^4 := by
    apply sub_nonneg.mpr
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hsq := pow_le_pow_left₀ hgn hgap 2
  have hp : ((k : ℝ)^4)^((3 : ℝ)/2) = (k : ℝ)^6 := by
    rw [← Real.rpow_natCast (k : ℝ) 4, ← Real.rpow_mul (by positivity)]
    rw [show ((4 : ℕ) : ℝ) * (3 / 2) = ((6 : ℕ) : ℝ) by norm_num]
    exact Real.rpow_natCast (k : ℝ) 6
  have hlo' : (k : ℝ)^4 ≤ n := by exact_mod_cast hlo
  have hm := Real.rpow_le_rpow (show 0 ≤ (k : ℝ)^4 by positivity) hlo' (by norm_num : 0 ≤ (3 : ℝ)/2)
  rw [hp] at hm
  nlinarith only [hch,hsq,hm]

/-- An eventual check at fourth-power dimensions suffices for the integer graph criterion. -/
theorem rh_iff_eventually_fourth_power_comparison :
    RiemannHypothesis ↔ ∀ᶠ k : ℕ in atTop,
      ToeplitzGraph.graphIndex (k^4)^2 * (k^4)^((k^4)^3) <
        (k^4+1)^((k^4)^3) := by
  constructor
  · intro h
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    exact rh_iff_harmonic_integer_comparison.mp h (k^4) (pow_pos hk 4)
  · intro h
    obtain ⟨K,hK⟩ := eventually_atTop.mp h
    let J := max 1 K
    apply ToeplitzGraph.rh_iff_upper_graph_bound.mpr
    intro ε hε
    refine ⟨225/2, ?_⟩
    filter_upwards [eventually_ge_atTop (J^4)] with r hr
    let n := 2*r
    let k := Nat.sqrt (Nat.sqrt n)
    have hn : r ≤ n := by dsimp [n]; omega
    have hcover := fourth_cover n
    have hJk : J ≤ k := by
      apply Nat.le_sqrt'.mpr
      apply Nat.le_sqrt'.mpr
      rw [← pow_mul]
      exact hr.trans hn
    have hk : 1 ≤ k := (le_max_left _ _).trans hJk
    have hlog (j : ℕ) (hj : k ≤ j) :
        Real.log (ToeplitzGraph.graphIndex (j^4)) ≤ ((j^4 : ℕ) : ℝ)^2/2 := by
      have hpos : 0 < j^4 := pow_pos (by omega) 4
      exact ((strict_integer_iff_log hpos (ToeplitzGraph.graphIndex_pos _)).mp
        (hK j ((le_max_right _ _).trans (hJk.trans hj)))).le.trans
        (integer_cut_between hpos).2
    have hU := log_graphIndex_le_on_interval n k hk hcover.1 hcover.2.le
      (hlog k le_rfl) (hlog (k+1) (Nat.le_succ _))
    have hJ : 1 ≤ J := le_max_left _ _
    have hr₁ : (1 : ℝ) ≤ r := by
      exact_mod_cast (show 1 ≤ r from (one_le_pow₀ hJ).trans hr)
    have hmul : ((n : ℝ)^((3:ℝ)/2)) ≤ 4*(r:ℝ)^((3:ℝ)/2+ε) := by
      dsimp only [n]
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
      have h2 : (2 : ℝ)^((3:ℝ)/2) ≤ 4 := by
        calc
          _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 4 := by norm_num
      exact mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith)) (by positivity) (by norm_num)
    change Real.log (ToeplitzGraph.graphIndex (2*r)) - 2*(r:ℝ)^2 ≤ _
    dsimp only [n] at hU
    have hcenter : ((↑(2*r) : ℝ)^2/2) = 2*(r:ℝ)^2 := by push_cast; ring
    rw [hcenter] at hU
    linarith only [hU,hmul]

end HarmonicEndpointCertificate

#print axioms HarmonicEndpointCertificate.rh_iff_eventually_fourth_power_comparison
