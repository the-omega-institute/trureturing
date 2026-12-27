/- GID: D5/S3/LatticeGauge/KleinGrid/WeightClasses
   generality: G
   mirror-B: D5/B/S3/LatticeGauge/KleinGrid/WeightClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gauge classes of flux-pi weights on Klein-bottle and torus grids by holonomies. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.LatticeGauge.KleinGrid.HoppingOperator
import D5.S3.LatticeGauge.KleinGrid.GaugeForm

/-!
# Gauge classes of flux-`π` weights

Let `S` be a group of phases containing `-1`, for instance the unit circle or `{1, -1}`. Flux-`π`
weights with values in `S` are considered modulo vertex functions with values in `S`. The product
of a flux-`π` weight along row `v` is `(-1)^{nv}` times the product `h` along row `0`. On the
Klein-bottle grid the gluing map reverses rows, so `conj h = (-1)^{nm} h`, that is
`h² = (-1)^{nm}`. On the torus one gets `(-1)^{nm} = 1`. These are the only restrictions, and the
two holonomies determine the class.

For `S = {1, -1}` this gives four real classes on both surfaces if `n m` is even. If `n m` is odd
there is no real flux-`π` weight on the Klein-bottle grid, and no flux-`π` weight at all on the
torus. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset ComplexConjugate

namespace D5.S3.LatticeGauge.KleinGrid.WeightClasses

open HoppingOperator GaugeForm
open private sgn_add_one sgn_mul_self sgn_conj sgn_norm refHor_ref
  from D5.S3.LatticeGauge.KleinGrid.HoppingOperator
open private IsPhaseGroup.one mul_conj_one conj_mul_one conj_eq_inv' ne_zero_of_norm_one
  int_periodic_induction exists_gauge rowHol_ref colHol_ref rowHol_norm colHol_norm klein_twist
  torus_twist from D5.S3.LatticeGauge.KleinGrid.GaugeForm

variable {n m : ℕ}

private lemma rowHol_succ {a b : ℤ → ℤ → ℂ} (hs : IsPiFlux a b)
    (hb : ∀ u v, b (u + n) v = b u v) (v : ℤ) :
    rowHol n a (v + 1) = (-1) ^ n * rowHol n a v := by
  have key : ∀ N : ℕ, rowHol N a (v + 1) = (-1) ^ N * rowHol N a v * (b N v * conj (b 0 v)) := by
    intro N
    induction N with
    | zero => simp [rowHol, mul_conj_one (hs.norm_ver 0 v)]
    | succ N ih =>
      have e : a N (v + 1) = -(a N v * b (N + 1) v * conj (b N v)) := by
        have f := hs.flux N v
        have n1 := conj_mul_one (hs.norm_hor N (v + 1))
        linear_combination a N (v + 1) * f - a N v * b (N + 1) v * conj (b N v) * n1
      have n2 := conj_mul_one (hs.norm_ver N v)
      unfold rowHol at ih ⊢
      rw [prod_range_succ, prod_range_succ, ih, e, pow_succ]
      push_cast
      linear_combination (-(-1) ^ N * (∏ u ∈ range N, a u v) * conj (b 0 v) * a N v *
        b (N + 1) v) * n2
  have h1 := hb 0 v
  rw [zero_add] at h1
  rw [key n, h1, mul_conj_one (hs.norm_ver 0 v), mul_one]

private lemma rowHol_eq_of_periodic {a b : ℤ → ℤ → ℂ} (hs : IsPiFlux a b)
    (hb : ∀ u v, b (u + n) v = b u v) (v : ℤ) :
    rowHol n a v = (-1) ^ ((n : ℤ) * v) * rowHol n a 0 := by
  refine int_periodic_induction (N := 1)
    (P := fun v => rowHol n a v = (-1) ^ ((n : ℤ) * v) * rowHol n a 0) one_pos ?_ ?_ v
  · intro x hx hx'
    obtain rfl : x = 0 := by push_cast at hx'; omega
    simp
  · intro x
    push_cast
    have hne : ((-1 : ℂ) ^ n) ≠ 0 := by simp
    rw [rowHol_succ hs hb, mul_add, mul_one, zpow_add₀ (by norm_num), zpow_natCast,
      mul_right_comm, mul_comm _ ((-1 : ℂ) ^ n), mul_right_inj' hne]

private lemma klein_rowHol_conj (s : KleinFluxWeight n m) :
    conj (rowHol n s.hor 0) = (-1) ^ (n * m) * rowHol n s.hor 0 := by
  have h1 := rowHol_eq_of_periodic s.isPiFlux s.ver_t m
  rw [← Int.natCast_mul, zpow_natCast] at h1
  rw [← h1]
  unfold rowHol
  rw [map_prod, ← prod_range_reflect (fun u : ℕ => s.hor u m)]
  refine prod_congr rfl fun u hu => ?_
  have hu' := mem_range.mp hu
  rw [← s.hor_g u 0, ← s.hor_t (-(u : ℤ) - 1), zero_add]
  congr 1
  omega

/-- The square of the row holonomy is `(-1)^{nm}`. -/
private lemma klein_rowHol_sq (s : KleinFluxWeight n m) :
    rowHol n s.hor 0 ^ 2 = (-1) ^ (n * m) := by
  have h1 := klein_rowHol_conj s
  have h2 := mul_conj_one (rowHol_norm (n := n) s.isPiFlux 0)
  have h3 : ((-1 : ℂ) ^ (n * m)) * (-1) ^ (n * m) = 1 := by
    rw [← mul_pow]; norm_num
  rw [h1] at h2
  linear_combination (-1 : ℂ) ^ (n * m) * h2 - rowHol n s.hor 0 ^ 2 * h3

/-- The row holonomy is a sign when `n m` is even. -/
private lemma klein_rowHol_sign (s : KleinFluxWeight n m) (hnm : Even (n * m)) :
    rowHol n s.hor 0 = 1 ∨ rowHol n s.hor 0 = -1 := by
  have h := klein_rowHol_sq s
  rw [hnm.neg_one_pow] at h
  exact sq_eq_one_iff.mp h

private lemma prod_mem_phaseGroup {S : Set ℂ} (hS : IsPhaseGroup S) {F : ℕ → ℂ}
    (hF : ∀ i, F i ∈ S) (N : ℕ) : ∏ i ∈ range N, F i ∈ S := by
  induction N with
  | zero => simpa using IsPhaseGroup.one hS
  | succ N ih => rw [prod_range_succ]; exact hS.mul _ ih _ (hF N)

private lemma gauge_prod_hor {μ a b a' b' : ℤ → ℤ → ℂ} (hg : IsGauge μ a b a' b')
    (hμ : ∀ u v, ‖μ u v‖ = 1) (N : ℕ) :
    rowHol N a' 0 = μ 0 0 * rowHol N a 0 * conj (μ N 0) := by
  induction N with
  | zero => simp [rowHol, mul_conj_one (hμ 0 0)]
  | succ N ih =>
    unfold rowHol at ih ⊢
    rw [prod_range_succ, prod_range_succ, ih, (hg N 0).1]
    push_cast
    linear_combination (μ 0 0 * (∏ u ∈ range N, a u 0) * a N 0 * conj (μ (N + 1) 0)) *
      conj_mul_one (hμ N 0)

private lemma gauge_prod_ver {μ a b a' b' : ℤ → ℤ → ℂ} (hg : IsGauge μ a b a' b')
    (hμ : ∀ u v, ‖μ u v‖ = 1) (N : ℕ) :
    colHol N b' = μ 0 0 * colHol N b * conj (μ 0 N) := by
  induction N with
  | zero => simp [colHol, mul_conj_one (hμ 0 0)]
  | succ N ih =>
    unfold colHol at ih ⊢
    rw [prod_range_succ, prod_range_succ, ih, (hg 0 N).2]
    push_cast
    linear_combination (μ 0 0 * (∏ v ∈ range N, b 0 v) * b 0 N * conj (μ 0 (N + 1))) *
      conj_mul_one (hμ 0 N)

/-! ### The Klein-bottle grid -/

private lemma klein_gauge_of_hol {S : Set ℂ} (hS : IsPhaseGroup S) (s s' : KleinFluxWeight n m)
    (ha : ∀ u v, s.hor u v ∈ S) (hb : ∀ u v, s.ver u v ∈ S)
    (ha' : ∀ u v, s'.hor u v ∈ S) (hb' : ∀ u v, s'.ver u v ∈ S)
    (h1 : rowHol n s.hor 0 = rowHol n s'.hor 0) (h2 : colHol m s.ver = colHol m s'.ver) :
    ∃ μ ∈ kleinSpace n m 1 1, (∀ u v, μ u v ∈ S) ∧ IsGauge μ s.hor s.ver s'.hor s'.ver := by
  obtain ⟨μ, h0, hμ, hg⟩ := exists_gauge hS s.isPiFlux s'.isPiFlux ha hb ha' hb'
  obtain ⟨t1, t2⟩ := klein_twist s s' hg (fun u v => hS.norm _ (hμ u v)) h0
  rw [h1, mul_conj_one (rowHol_norm s'.isPiFlux 0)] at t1
  rw [h2, mul_conj_one (colHol_norm s'.isPiFlux)] at t2
  exact ⟨μ, ⟨t1, t2⟩, hμ, hg⟩

private lemma klein_hol_of_gauge {s s' : KleinFluxWeight n m} {μ : ℤ → ℤ → ℂ}
    (hK : μ ∈ kleinSpace n m 1 1) (hμ : ∀ u v, ‖μ u v‖ = 1)
    (hg : IsGauge μ s.hor s.ver s'.hor s'.ver) :
    rowHol n s.hor 0 = rowHol n s'.hor 0 ∧ colHol m s.ver = colHol m s'.ver := by
  have e1 := hK.1 0 0
  have e2 := hK.2 0 0
  simp only [zero_add, neg_zero, one_mul] at e1 e2
  rw [gauge_prod_hor hg hμ n, gauge_prod_ver hg hμ m, e1, e2]
  have := mul_conj_one (hμ 0 0)
  constructor
  · linear_combination -(rowHol n s.hor 0) * this
  · linear_combination -(colHol m s.ver) * this

private lemma klein_equiv_iff {S : Set ℂ} [hS : IsPhaseGroup S]
    (s s' : {s : KleinFluxWeight n m // ∀ u v, s.hor u v ∈ S ∧ s.ver u v ∈ S}) :
    (∃ μ ∈ kleinSpace n m 1 1, (∀ u v, μ u v ∈ S) ∧ IsGauge μ s.1.hor s.1.ver s'.1.hor s'.1.ver) ↔
      rowHol n s.1.hor 0 = rowHol n s'.1.hor 0 ∧ colHol m s.1.ver = colHol m s'.1.ver :=
  ⟨fun ⟨_, hK, hμ, hg⟩ => klein_hol_of_gauge hK (fun u v => hS.norm _ (hμ u v)) hg,
    fun ⟨h1, h2⟩ => klein_gauge_of_hol hS s.1 s'.1 (fun u v => (s.2 u v).1)
      (fun u v => (s.2 u v).2) (fun u v => (s'.2 u v).1) (fun u v => (s'.2 u v).2) h1 h2⟩

/-- The flux-`π` weights on `K_{n,m}` with values in `S`, modulo `s'(p,q) = μ(p) s(p,q) conj μ(q)`
for functions `μ` on the vertices of `K_{n,m}` with values in `S`. -/
def kleinSetoid (S : Set ℂ) [hS : IsPhaseGroup S] (n m : ℕ) :
    Setoid {s : KleinFluxWeight n m // ∀ u v, s.hor u v ∈ S ∧ s.ver u v ∈ S} where
  r s s' := ∃ μ ∈ kleinSpace n m 1 1, (∀ u v, μ u v ∈ S) ∧
    IsGauge μ s.1.hor s.1.ver s'.1.hor s'.1.ver
  iseqv := by
    refine ⟨fun s => ?_, fun {s s'} h => ?_, fun {s s' s''} h h' => ?_⟩ <;>
      rw [klein_equiv_iff] at *
    · exact ⟨rfl, rfl⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

private lemma zpow_mem_phaseGroup {S : Set ℂ} (hS : IsPhaseGroup S) {z : ℂ} (hz : z ∈ S) (q : ℤ) :
    z ^ q ∈ S := by
  have h : ∀ N : ℕ, z ^ N ∈ S := by
    intro N
    induction N with
    | zero => simpa using IsPhaseGroup.one hS
    | succ N ih => rw [pow_succ]; exact hS.mul _ ih _ hz
  cases q with
  | ofNat N => simpa using h N
  | negSucc N => rw [zpow_negSucc]; exact hS.inv _ (h _)

private lemma isPiFlux_gauge {μ a b : ℤ → ℤ → ℂ} (hμ : ∀ u v, ‖μ u v‖ = 1) (hs : IsPiFlux a b) :
    IsPiFlux (fun u v => μ u v * a u v * conj (μ (u + 1) v))
      (fun u v => μ u v * b u v * conj (μ u (v + 1))) := by
  constructor
  · intro u v; simp [hμ, hs.norm_hor]
  · intro u v; simp [hμ, hs.norm_ver]
  · intro u v
    have n1 := conj_mul_one (hμ (u + 1) v)
    have n2 := conj_mul_one (hμ (u + 1) (v + 1))
    have n3 := mul_conj_one (hμ u v)
    have n4 := conj_mul_one (hμ u (v + 1))
    simp only [map_mul, Complex.conj_conj]
    have f := hs.flux u v
    calc _ = (a u v * b (u + 1) v * conj (a u (v + 1)) * conj (b u v)) *
          (conj (μ (u + 1) v) * μ (u + 1) v) * (conj (μ (u + 1) (v + 1)) * μ (u + 1) (v + 1)) *
          (μ u v * conj (μ u v)) * (conj (μ u (v + 1)) * μ u (v + 1)) := by ring
      _ = -1 := by rw [f, n1, n2, n3, n4]; ring

/-- A weight with trivial column holonomy can be changed by a sign `h` along rows and by any phase
`κ ∈ S` along columns. -/
private lemma exists_klein_twist [NeZero n] [NeZero m] {S : Set ℂ} (hS : IsPhaseGroup S)
    (r : KleinFluxWeight n m) (hr : ∀ u v, r.hor u v ∈ S ∧ r.ver u v ∈ S)
    (hrc : colHol m r.ver = 1) {h κ : ℂ} (hh : h = 1 ∨ h = -1) (hκ : κ ∈ S) :
    ∃ s : KleinFluxWeight n m, rowHol n s.hor 0 = h * rowHol n r.hor 0 ∧ colHol m s.ver = κ ∧
      ∀ u v, s.hor u v ∈ S ∧ s.ver u v ∈ S := by
  classical
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hhS : h ∈ S := by rcases hh with rfl | rfl; exacts [IsPhaseGroup.one hS, hS.neg_one]
  have hκn := hS.norm _ hκ
  have hκc : conj κ ∈ S := by rw [conj_eq_inv' hκn]; exact hS.inv _ hκ
  have hh0 : h ≠ 0 := ne_zero_of_norm_one (hS.norm _ hhS)
  have hκ0 : conj κ ≠ 0 := ne_zero_of_norm_one (hS.norm _ hκc)
  have hhh : h * h = 1 := by rcases hh with rfl | rfl <;> norm_num
  have hhi : h⁻¹ = h := inv_eq_of_mul_eq_one_left hhh
  have hhc : conj h = h := by rcases hh with rfl | rfl <;> simp
  let μ : ℤ → ℤ → ℂ := fun u v =>
    conj κ ^ (v / m) * h ^ ((if Even (v / m) then u else -u) / (n : ℤ))
  have hμS : ∀ u v, μ u v ∈ S := fun u v =>
    hS.mul _ (zpow_mem_phaseGroup hS hκc _) _ (zpow_mem_phaseGroup hS hhS _)
  have hμ : ∀ u v, ‖μ u v‖ = 1 := fun u v => hS.norm _ (hμS u v)
  have t1 : ∀ u v, μ (u + n) v = h * μ u v := by
    intro u v
    simp only [μ]
    split_ifs
    · rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hn, zpow_add_one₀ hh0]; ring
    · rw [neg_add, Int.add_ediv_of_dvd_right (Int.dvd_neg.mpr (dvd_refl _)), Int.neg_ediv_self _ hn,
        ← sub_eq_add_neg, zpow_sub_one₀ hh0, hhi]; ring
  have t2 : ∀ u v, μ (-u) (v + m) = conj κ * μ u v := by
    intro u v
    simp only [μ]
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hm, zpow_add_one₀ hκ0]
    by_cases he : Even (v / (m : ℤ))
    · have : ¬ Even (v / (m : ℤ) + 1) := by simp [parity_simps, he]
      simp only [he, this, ite_true, ite_false, neg_neg]; ring
    · have : Even (v / (m : ℤ) + 1) := by simp only [parity_simps]; simpa using he
      simp only [he, this, ite_true, ite_false]; ring
  have nk := mul_conj_one hκn
  refine ⟨⟨⟨fun u v => μ u v * r.hor u v * conj (μ (u + 1) v),
    fun u v => μ u v * r.ver u v * conj (μ u (v + 1)), ?_, ?_, ?_, ?_⟩,
    isPiFlux_gauge hμ r.isPiFlux⟩, ?_, ?_, ?_⟩
  · intro u v
    rw [show u + (n : ℤ) + 1 = u + 1 + n by ring, t1, t1, r.hor_t, map_mul, hhc]
    linear_combination (μ u v * r.hor u v * conj (μ (u + 1) v)) * hhh
  · intro u v
    rw [t1, t1, r.ver_t, map_mul, hhc]
    linear_combination (μ u v * r.ver u v * conj (μ u (v + 1))) * hhh
  · intro u v
    rw [show -u - 1 + 1 = -u by ring, show -u - 1 = -(u + 1) by ring, t2, t2,
      show -(u + 1) = -u - 1 by ring, r.hor_g]
    simp only [map_mul, Complex.conj_conj]
    linear_combination (μ (u + 1) v * conj (r.hor u v) * conj (μ u v)) * nk
  · intro u v
    rw [show v + (m : ℤ) + 1 = v + 1 + m by ring, t2, t2, r.ver_g]
    simp only [map_mul, Complex.conj_conj]
    linear_combination (μ u v * r.ver u v * conj (μ u (v + 1))) * nk
  · have h0 := t1 0 0
    rw [zero_add] at h0
    rw [gauge_prod_hor (μ := μ) (a := r.hor) (b := r.ver) (fun _ _ => ⟨rfl, rfl⟩) hμ n, h0, map_mul,
      hhc]
    linear_combination h * rowHol n r.hor 0 * mul_conj_one (hμ 0 0)
  · have h0 := t2 0 0
    rw [zero_add, neg_zero] at h0
    rw [gauge_prod_ver (μ := μ) (a := r.hor) (b := r.ver) (fun _ _ => ⟨rfl, rfl⟩) hμ m, h0, map_mul,
      Complex.conj_conj, hrc]
    linear_combination κ * mul_conj_one (hμ 0 0)
  · intro u v
    have hc : ∀ u v, conj (μ u v) ∈ S := fun u v => by
      rw [conj_eq_inv' (hμ u v)]; exact hS.inv _ (hμS u v)
    exact ⟨hS.mul _ (hS.mul _ (hμS u v) _ (hr u v).1) _ (hc _ _),
      hS.mul _ (hS.mul _ (hμS u v) _ (hr u v).2) _ (hc _ _)⟩

/-- For odd `n m` and `i² = -1`, the weight `i (-1)^v` on horizontal and `1` on vertical edges. -/
private noncomputable def oddWeight (n m : ℕ) (hnm : Odd (n * m)) {i : ℂ}
    (hi : ‖i‖ = 1) (hi2 : i ^ 2 = -1) : KleinFluxWeight n m where
  hor _ v := i * (-1) ^ v
  ver _ _ := 1
  hor_t _ _ := rfl
  ver_t _ _ := rfl
  hor_g u v := by
    have hm : Odd m := (Nat.odd_mul.mp hnm).2
    have hc : conj i = -i := by
      have := mul_conj_one hi
      linear_combination (-i) * this + conj i * hi2
    have e : (-1 : ℂ) ^ (v + (m : ℤ)) = -(-1) ^ v := by
      rw [zpow_add₀ (by norm_num), zpow_natCast, hm.neg_one_pow]; ring
    rw [e, map_mul, hc, sgn_conj]; ring
  ver_g _ _ := rfl
  isPiFlux := by
    constructor
    · intro u v; rw [norm_mul, hi, sgn_norm, one_mul]
    · intro u v; simp
    · intro u v
      have := mul_conj_one hi
      rw [map_mul, sgn_conj, sgn_add_one, map_one]
      linear_combination (-(-1 : ℂ) ^ v * (-1) ^ v) * this - sgn_mul_self v

/-- Every admissible pair of holonomies occurs. -/
private lemma exists_klein_weight [NeZero n] [NeZero m] {S : Set ℂ} (hS : IsPhaseGroup S) {h κ : ℂ}
    (hh : h ∈ S) (hh2 : h ^ 2 = (-1) ^ (n * m)) (hκ : κ ∈ S) :
    ∃ s : KleinFluxWeight n m, rowHol n s.hor 0 = h ∧ colHol m s.ver = κ ∧
      ∀ u v, s.hor u v ∈ S ∧ s.ver u v ∈ S := by
  rcases Nat.even_or_odd (n * m) with hnm | hnm
  · have hs : ∀ z : ℂ, z = 1 ∨ z = -1 → z ∈ S := by
      rintro z (rfl | rfl); exacts [IsPhaseGroup.one hS, hS.neg_one]
    rw [hnm.neg_one_pow] at hh2
    obtain ⟨s, h1, h2, h3⟩ := exists_klein_twist hS (refWeight n m hnm)
      (fun u v => ⟨hs _ (refHor_ref n u v).1, hs _ (refHor_ref n u v).2⟩) colHol_ref
      (sq_eq_one_iff.mp hh2) hκ
    rw [show rowHol n (refWeight n m hnm).hor 0 = 1 from rowHol_ref, mul_one] at h1
    exact ⟨s, h1, h2, h3⟩
  · rw [hnm.neg_one_pow] at hh2
    obtain ⟨k, hk⟩ := (Nat.odd_mul.mp hnm).1
    have hsgn : ∀ j : ℕ, ((-1 : ℂ) ^ j) ^ 2 = 1 := fun j => by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    have hpow : ∀ (z : ℂ) (_ : z ∈ S) (N : ℕ), z ^ N ∈ S := fun z hz N => by
      simpa using zpow_mem_phaseGroup hS hz N
    have hi : h * (-1) ^ k ∈ S := hS.mul _ hh _ (hpow _ hS.neg_one k)
    have hi2 : (h * (-1) ^ k) ^ 2 = -1 := by rw [mul_pow, hh2, hsgn, mul_one]
    have hsv : ∀ v : ℤ, (-1 : ℂ) ^ v ∈ S := fun v => zpow_mem_phaseGroup hS hS.neg_one v
    obtain ⟨s, h1, h2, h3⟩ := exists_klein_twist hS (oddWeight n m hnm (hS.norm _ hi) hi2)
      (fun u v => ⟨hS.mul _ hi _ (hsv v), IsPhaseGroup.one hS⟩)
      (by simp [colHol, oddWeight]) (Or.inl rfl) hκ
    refine ⟨s, ?_, h2, h3⟩
    rw [h1, one_mul]
    simp only [rowHol, oddWeight, zpow_zero, mul_one, prod_const, card_range]
    rw [hk, pow_succ, pow_mul, hi2]
    linear_combination h * hsgn k

/-- **Classification on the Klein-bottle grid.** Let `S` be a group of phases containing `-1`. The
gauge classes of flux-`π` weights on `K_{n,m}` with values in `S` correspond bijectively to the
pairs `(h, κ)` in `S × S` with `h² = (-1)^{nm}`. Here `h` is the product along row `0` and `κ` the
product along column `0`; the product along row `v` is `(-1)^{nv} h`. -/
theorem klein_classes (S : Set ℂ) [hS : IsPhaseGroup S] (n m : ℕ) [NeZero n] [NeZero m] :
    (∀ (s : KleinFluxWeight n m) (v : ℤ),
      rowHol n s.hor v = (-1) ^ ((n : ℤ) * v) * rowHol n s.hor 0) ∧
    ∃ e : Quotient (kleinSetoid S n m) ≃ {h : S // (h : ℂ) ^ 2 = (-1) ^ (n * m)} × S,
      ∀ s, ((e (Quotient.mk _ s)).1 : ℂ) = rowHol n s.1.hor 0 ∧
        ((e (Quotient.mk _ s)).2 : ℂ) = colHol m s.1.ver := by
  refine ⟨fun s v => rowHol_eq_of_periodic s.isPiFlux s.ver_t v, ?_⟩
  let F : Quotient (kleinSetoid S n m) → {h : S // (h : ℂ) ^ 2 = (-1) ^ (n * m)} × S :=
    Quotient.lift (fun s => (⟨⟨rowHol n s.1.hor 0,
      prod_mem_phaseGroup hS (fun i => (s.2 i 0).1) n⟩, klein_rowHol_sq s.1⟩,
      ⟨colHol m s.1.ver, prod_mem_phaseGroup hS (fun i => (s.2 0 i).2) m⟩)) (by
        intro s s' h
        obtain ⟨h1, h2⟩ := (klein_equiv_iff s s').mp h
        exact Prod.ext (Subtype.ext (Subtype.ext h1)) (Subtype.ext h2))
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨s⟩ ⟨s'⟩ h
      refine Quotient.sound ((klein_equiv_iff s s').mpr ⟨?_, ?_⟩)
      · exact congrArg (fun p => (p.1 : ℂ)) h
      · exact congrArg (fun p => (p.2 : ℂ)) h
    · rintro ⟨⟨⟨h, hh⟩, hh2⟩, ⟨κ, hκ⟩⟩
      obtain ⟨s, h1, h2, h3⟩ := exists_klein_weight hS hh hh2 hκ
      exact ⟨Quotient.mk _ ⟨s, h3⟩, Prod.ext (Subtype.ext (Subtype.ext h1)) (Subtype.ext h2)⟩
  exact ⟨Equiv.ofBijective F hF, fun s => ⟨rfl, rfl⟩⟩

/-! ### The torus grid -/

private lemma torus_equiv_iff {S : Set ℂ} [hS : IsPhaseGroup S]
    (s s' : {s : TorusFluxWeight n m // ∀ u v, s.hor u v ∈ S ∧ s.ver u v ∈ S}) :
    (∃ μ ∈ torusSpace n m 1 1, (∀ u v, μ u v ∈ S) ∧ IsGauge μ s.1.hor s.1.ver s'.1.hor s'.1.ver) ↔
      rowHol n s.1.hor 0 = rowHol n s'.1.hor 0 ∧ colHol m s.1.ver = colHol m s'.1.ver := by
  constructor
  · rintro ⟨μ, hK, hμ', hg⟩
    have hμ : ∀ u v, ‖μ u v‖ = 1 := fun u v => hS.norm _ (hμ' u v)
    have e1 := hK.1 0 0
    have e2 := hK.2 0 0
    simp only [zero_add, one_mul] at e1 e2
    rw [gauge_prod_hor hg hμ n, gauge_prod_ver hg hμ m, e1, e2]
    have := mul_conj_one (hμ 0 0)
    constructor
    · linear_combination -(rowHol n s.1.hor 0) * this
    · linear_combination -(colHol m s.1.ver) * this
  · rintro ⟨h1, h2⟩
    obtain ⟨μ, h0, hμ, hg⟩ := exists_gauge hS s.1.isPiFlux s'.1.isPiFlux
      (fun u v => (s.2 u v).1) (fun u v => (s.2 u v).2) (fun u v => (s'.2 u v).1)
      (fun u v => (s'.2 u v).2)
    obtain ⟨t1, t2⟩ := torus_twist s.1 s'.1 hg (fun u v => hS.norm _ (hμ u v)) h0
    rw [h1, mul_conj_one (rowHol_norm s'.1.isPiFlux 0)] at t1
    rw [h2, mul_conj_one (colHol_norm s'.1.isPiFlux)] at t2
    exact ⟨μ, ⟨t1, t2⟩, hμ, hg⟩

/-- The flux-`π` weights on the `n × m` torus with values in `S`, modulo vertex functions on the
torus with values in `S`. -/
def torusSetoid (S : Set ℂ) [hS : IsPhaseGroup S] (n m : ℕ) :
    Setoid {s : TorusFluxWeight n m // ∀ u v, s.hor u v ∈ S ∧ s.ver u v ∈ S} where
  r s s' := ∃ μ ∈ torusSpace n m 1 1, (∀ u v, μ u v ∈ S) ∧
    IsGauge μ s.1.hor s.1.ver s'.1.hor s'.1.ver
  iseqv := by
    refine ⟨fun s => ?_, fun {s s'} h => ?_, fun {s s' s''} h h' => ?_⟩ <;>
      rw [torus_equiv_iff] at *
    · exact ⟨rfl, rfl⟩
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

private lemma exists_torus_weight [NeZero n] [NeZero m] {S : Set ℂ} (hS : IsPhaseGroup S)
    (hnm : Even (n * m)) {h h' : ℂ} (hh : h ∈ S) (hh' : h' ∈ S) :
    ∃ s : TorusFluxWeight n m, rowHol n s.hor 0 = h ∧ colHol m s.ver = h' ∧
      ∀ u v, s.hor u v ∈ S ∧ s.ver u v ∈ S := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hc : ∀ {z : ℂ}, z ∈ S → conj z ∈ S := fun {z} hz => by
    rw [conj_eq_inv' (hS.norm _ hz)]; exact hS.inv _ hz
  have hh0 : conj h ≠ 0 := ne_zero_of_norm_one (hS.norm _ (hc hh))
  have hh0' : conj h' ≠ 0 := ne_zero_of_norm_one (hS.norm _ (hc hh'))
  have hhh := mul_conj_one (hS.norm _ hh)
  have hhh' := mul_conj_one (hS.norm _ hh')
  let μ : ℤ → ℤ → ℂ := fun u v => conj h ^ (u / (n : ℤ)) * conj h' ^ (v / (m : ℤ))
  have hμS : ∀ u v, μ u v ∈ S := fun u v =>
    hS.mul _ (zpow_mem_phaseGroup hS (hc hh) _) _ (zpow_mem_phaseGroup hS (hc hh') _)
  have hμ : ∀ u v, ‖μ u v‖ = 1 := fun u v => hS.norm _ (hμS u v)
  have t1 : ∀ u v, μ (u + n) v = conj h * μ u v := by
    intro u v
    simp only [μ]
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hn, zpow_add_one₀ hh0]; ring
  have t2 : ∀ u v, μ u (v + m) = conj h' * μ u v := by
    intro u v
    simp only [μ]
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hm, zpow_add_one₀ hh0']; ring
  let r := refTorusWeight n m hnm
  refine ⟨⟨⟨fun u v => μ u v * r.hor u v * conj (μ (u + 1) v),
    fun u v => μ u v * r.ver u v * conj (μ u (v + 1)), ?_, ?_, ?_, ?_⟩,
    isPiFlux_gauge hμ r.isPiFlux⟩, ?_, ?_, ?_⟩
  · intro u v
    rw [show u + (n : ℤ) + 1 = u + 1 + n by ring, t1, t1, r.hor_t, map_mul, Complex.conj_conj]
    linear_combination (μ u v * r.hor u v * conj (μ (u + 1) v)) * hhh
  · intro u v
    rw [t1, t1, r.ver_t, map_mul, Complex.conj_conj]
    linear_combination (μ u v * r.ver u v * conj (μ u (v + 1))) * hhh
  · intro u v
    rw [t2, t2, r.hor_t', map_mul, Complex.conj_conj]
    linear_combination (μ u v * r.hor u v * conj (μ (u + 1) v)) * hhh'
  · intro u v
    rw [show v + (m : ℤ) + 1 = v + 1 + m by ring, t2, t2, r.ver_t', map_mul, Complex.conj_conj]
    linear_combination (μ u v * r.ver u v * conj (μ u (v + 1))) * hhh'
  · have h0 := t1 0 0
    rw [zero_add] at h0
    rw [gauge_prod_hor (μ := μ) (a := r.hor) (b := r.ver) (fun _ _ => ⟨rfl, rfl⟩) hμ n, h0, map_mul,
      Complex.conj_conj, show rowHol n r.hor 0 = 1 from rowHol_ref]
    linear_combination h * mul_conj_one (hμ 0 0)
  · have h0 := t2 0 0
    rw [zero_add] at h0
    rw [gauge_prod_ver (μ := μ) (a := r.hor) (b := r.ver) (fun _ _ => ⟨rfl, rfl⟩) hμ m, h0, map_mul,
      Complex.conj_conj, show colHol m r.ver = 1 from colHol_ref]
    linear_combination h' * mul_conj_one (hμ 0 0)
  · intro u v
    have hs : ∀ z : ℂ, z = 1 ∨ z = -1 → z ∈ S := by
      rintro z (rfl | rfl); exacts [IsPhaseGroup.one hS, hS.neg_one]
    exact ⟨hS.mul _ (hS.mul _ (hμS u v) _ (hs _ (refHor_ref n u v).1)) _ (hc (hμS _ _)),
      hS.mul _ (hS.mul _ (hμS u v) _ (hs _ (refHor_ref n u v).2)) _ (hc (hμS _ _))⟩

/-- **Classification on the torus.** The `n × m` torus has no flux-`π` weight if `n m` is odd. If
`n m` is even and `S` is a group of phases containing `-1`, the gauge classes of flux-`π` weights
with values in `S` correspond bijectively to the pairs `(h, h')` in `S × S`, the products along row
`0` and column `0`; the product along row `v` is `(-1)^{nv} h`. -/
theorem torus_classes (S : Set ℂ) [hS : IsPhaseGroup S] (n m : ℕ) [NeZero n] [NeZero m] :
    (Odd (n * m) → IsEmpty (TorusFluxWeight n m)) ∧
    (∀ (s : TorusFluxWeight n m) (v : ℤ),
      rowHol n s.hor v = (-1) ^ ((n : ℤ) * v) * rowHol n s.hor 0) ∧
    (Even (n * m) → ∃ e : Quotient (torusSetoid S n m) ≃ S × S,
      ∀ s, ((e (Quotient.mk _ s)).1 : ℂ) = rowHol n s.1.hor 0 ∧
        ((e (Quotient.mk _ s)).2 : ℂ) = colHol m s.1.ver) := by
  refine ⟨fun hnm => ⟨fun s => ?_⟩, fun s v => rowHol_eq_of_periodic s.isPiFlux s.ver_t v,
    fun hnm => ?_⟩
  · have h1 := rowHol_eq_of_periodic s.isPiFlux s.ver_t m
    have h2 : rowHol n s.hor m = rowHol n s.hor 0 := by
      unfold rowHol
      exact prod_congr rfl fun u _ => by have := s.hor_t' u 0; rwa [zero_add] at this
    have h3 := ne_zero_of_norm_one (rowHol_norm (n := n) s.isPiFlux 0)
    rw [← Int.natCast_mul, zpow_natCast, hnm.neg_one_pow, h2] at h1
    exact h3 (by linear_combination h1 / 2)
  · let F : Quotient (torusSetoid S n m) → S × S :=
      Quotient.lift (fun s => (⟨rowHol n s.1.hor 0,
        prod_mem_phaseGroup hS (fun i => (s.2 i 0).1) n⟩,
        ⟨colHol m s.1.ver, prod_mem_phaseGroup hS (fun i => (s.2 0 i).2) m⟩)) (by
          intro s s' h
          obtain ⟨h1, h2⟩ := (torus_equiv_iff s s').mp h
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2))
    have hF : Function.Bijective F := by
      constructor
      · rintro ⟨s⟩ ⟨s'⟩ h
        refine Quotient.sound ((torus_equiv_iff s s').mpr ⟨?_, ?_⟩)
        · exact congrArg (fun p => (p.1 : ℂ)) h
        · exact congrArg (fun p => (p.2 : ℂ)) h
      · rintro ⟨⟨h, hh⟩, ⟨κ, hκ⟩⟩
        obtain ⟨s, h1, h2, h3⟩ := exists_torus_weight hS hnm hh hκ
        exact ⟨Quotient.mk _ ⟨s, h3⟩, Prod.ext (Subtype.ext h1) (Subtype.ext h2)⟩
    exact ⟨Equiv.ofBijective F hF, fun s => ⟨rfl, rfl⟩⟩

private lemma card_signs : Nat.card signs = 2 := by
  have e : signs = {1, -1} := by ext; simp [signs]
  rw [e, Nat.card_coe_set_eq, Set.ncard_pair (by norm_num)]

/-- **Number of real classes.** Modulo vertex signs there are exactly four real flux-`π` weights on
`K_{n,m}`, and exactly four on the `n × m` torus, if `n m` is even. There are none if `n m` is odd.
-/
theorem card_real_classes (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (Quotient (kleinSetoid signs n m)) = (if Even (n * m) then 4 else 0) ∧
    Nat.card (Quotient (torusSetoid signs n m)) = (if Even (n * m) then 4 else 0) := by
  obtain ⟨-, e, -⟩ := klein_classes signs n m
  obtain ⟨h1, -, h2⟩ := torus_classes signs n m
  split_ifs with hnm
  · obtain ⟨e', -⟩ := h2 hnm
    have he : ∀ h : signs, (h : ℂ) ^ 2 = (-1) ^ (n * m) := by
      rintro ⟨h, rfl | rfl⟩ <;> simp [hnm.neg_one_pow]
    refine ⟨?_, ?_⟩
    · rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr (Equiv.subtypeUnivEquiv he), card_signs]
    · rw [Nat.card_congr e', Nat.card_prod, card_signs]
  · rw [Nat.not_even_iff_odd] at hnm
    have := h1 hnm
    have he : IsEmpty {h : signs // (h : ℂ) ^ 2 = (-1) ^ (n * m)} := by
      refine ⟨fun h => ?_⟩
      obtain ⟨⟨h, hs⟩, h2⟩ := h
      rw [hnm.neg_one_pow] at h2
      rcases hs with rfl | rfl <;> norm_num at h2
    constructor
    · rw [Nat.card_congr e, Nat.card_prod, Nat.card_of_isEmpty, zero_mul]
    · have : IsEmpty (Quotient (torusSetoid signs n m)) := ⟨fun q => by
        obtain ⟨s, -⟩ := Quotient.exists_rep q
        exact this.false s.1⟩
      exact Nat.card_of_isEmpty

end D5.S3.LatticeGauge.KleinGrid.WeightClasses
