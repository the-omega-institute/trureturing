/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/DistantRoots
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/DistantRoots
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Negative roots and simple finite fibers of the distant-root pencil. -/

import D5.S3.LinearAlgebra.Matrix.Toeplitz.EulerianSymbol
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open Polynomial Set Filter
open scoped Polynomial Topology

namespace EulerianToeplitz

/-- Eulerian recurrence in the coordinate z = -t/(1-t). -/
private noncomputable def logistic : ℕ → ℝ[X]
  | 0 => X * (1 - X)
  | k + 1 => X * (1 - X) * (logistic k).derivative

private theorem eval_logistic (k : ℕ) {t : ℝ} (ht : t ≠ 1) :
    (logistic k).eval t = t * (1 - t) ^ (k + 1) * (eulerian k).eval (-t / (1 - t)) := by
  induction k generalizing t with
  | zero => simp [logistic, eulerian]
  | succ k ih =>
    have hsub : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    have ht' : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hu : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun s => s) (-1) t
      simpa using (hasDerivAt_const t (1 : ℝ)).sub ht'
    have hz : HasDerivAt (fun s : ℝ => -s / (1 - s)) (-1 / (1 - t) ^ 2) t := by
      convert ht'.neg.div hu hsub using 1
      simp only [Pi.neg_apply]
      field_simp
      ring
    have hA := ((eulerian (K := ℝ) k).hasDerivAt (-t / (1 - t))).comp t hz
    have hF := (ht'.mul (hu.pow (k + 1))).mul hA
    have hEq :
        (fun s : ℝ => s * (1 - s) ^ (k + 1) * (eulerian k).eval (-s / (1 - s))) =ᶠ[𝓝 t]
          (fun s : ℝ => (logistic k).eval s) :=
      (eventually_ne_nhds ht).mono fun s hs => (ih hs).symm
    have h := ((hF.congr_of_eventuallyEq hEq.symm).unique ((logistic k).hasDerivAt t)).symm
    rw [logistic, eulerian]
    simp only [eval_mul, eval_add, eval_sub, eval_one, eval_X, eval_C]
    rw [h]
    simp only [Function.comp_apply, Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply, one_mul]
    rw [show k + 1 + 1 = k + 2 by omega, pow_succ _ (k + 1), pow_succ _ k]
    field_simp
    ring

@[simp] private theorem logistic_zero (k : ℕ) : (logistic k).eval 0 = 0 := by
  cases k <;> simp [logistic]

@[simp] private theorem logistic_one (k : ℕ) : (logistic k).eval 1 = 0 := by
  cases k <;> simp [logistic]

@[simp] private theorem derivative_logistic_zero (k : ℕ) :
    (logistic k).derivative.eval 0 = 1 := by
  induction k with
  | zero => simp [logistic, derivative_mul]
  | succ k ih => simp [logistic, derivative_mul, ih]

@[simp] private theorem derivative_logistic_one (k : ℕ) :
    (logistic k).derivative.eval 1 = (-1 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => simp [logistic, derivative_mul]
  | succ k ih => simp [logistic, derivative_mul, ih, pow_succ, neg_mul]

private theorem logistic_ne_zero (k : ℕ) : logistic k ≠ 0 := by
  intro h
  have hz := derivative_logistic_zero k
  rw [h, derivative_zero, eval_zero] at hz
  norm_num at hz

private theorem natDegree_logistic_le (k : ℕ) : (logistic k).natDegree ≤ k + 2 := by
  have hb : (X * (1 - X) : ℝ[X]).natDegree ≤ 2 := by
    apply natDegree_mul_le.trans
    have h := (natDegree_sub_le (1 : ℝ[X]) X)
    simp at h ⊢
    omega
  induction k with
  | zero => exact hb
  | succ k ih =>
    rw [logistic]
    have hd := natDegree_derivative_le (logistic k)
    exact natDegree_mul_le.trans (by omega)

private theorem logistic_roots (k : ℕ) :
    ∃ s : Finset ℝ, s.card = k + 2 ∧
      ∀ t ∈ s, t ∈ Icc 0 1 ∧ (logistic k).IsRoot t := by
  classical
  induction k with
  | zero =>
    refine ⟨{0, 1}, by norm_num, ?_⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> simp [IsRoot]
  | succ k ih =>
    obtain ⟨s, hcard, hs⟩ := ih
    let p := logistic (k + 1)
    let u := p.roots.toFinset.filter (fun t => t ∈ Ioo (0 : ℝ) 1)
    have hcount : s.card ≤ u.card + 1 := by
      apply Finset.card_le_of_interleaved
      intro a ha b hb hab _
      have ha' := hs a ha
      have hb' := hs b hb
      obtain ⟨c, hc, hd⟩ :=
        exists_hasDerivAt_eq_zero hab (logistic k).continuousOn
          (ha'.2.trans hb'.2.symm) (fun x _ => (logistic k).hasDerivAt x)
      have hcu : c ∈ Ioo (0 : ℝ) 1 := ⟨ha'.1.1.trans_lt hc.1, hc.2.trans_le hb'.1.2⟩
      have hpc : p.IsRoot c := by simp [p, logistic, IsRoot, hd]
      exact ⟨c, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        ((mem_roots (logistic_ne_zero _)).mpr hpc), hcu⟩, hc.1, hc.2⟩
    have hu0 : (0 : ℝ) ∉ u := by simp [u]
    have hu1 : (1 : ℝ) ∉ u := by simp [u]
    let v := insert (0 : ℝ) (insert 1 u)
    have hvcard : v.card = u.card + 2 := by
      simp [v, Finset.card_insert_of_notMem, hu0, hu1]
    have hv : ∀ t ∈ v, t ∈ Icc 0 1 ∧ p.IsRoot t := by
      intro t ht
      simp only [v, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | ht
      · simp [p, IsRoot]
      · simp [p, IsRoot]
      obtain ⟨hr, hi⟩ := Finset.mem_filter.mp ht
      exact ⟨Ioo_subset_Icc_self hi,
        isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)⟩
    have hbound : v.card ≤ k + 1 + 2 := by
      have hsub : v ⊆ p.roots.toFinset := by
        intro t ht
        exact Multiset.mem_toFinset.mpr ((mem_roots (logistic_ne_zero _)).mpr (hv t ht).2)
      exact ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
        ((card_roots' p).trans (natDegree_logistic_le _))
    exact ⟨v, by omega, hv⟩

private theorem eval_distantFactor_logistic (k : ℕ) (x : ℝ) {t : ℝ} (ht : t ≠ 1) :
    (1 - t) ^ (k + 2) * (distantFactor k x).eval (-t / (1 - t)) =
      x - 2 * (logistic k).eval t := by
  have hs : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hz : 1 - -t / (1 - t) = (1 - t)⁻¹ := by field_simp; ring
  simp only [distantFactor, eval_mul, eval_add, eval_pow, eval_sub, eval_one,
    eval_C, eval_X, eval_ofNat, hz, mul_add, inv_pow,
    ← mul_assoc _ x, mul_comm _ x, mul_assoc x, mul_inv_cancel₀ (pow_ne_zero _ hs), mul_one]
  rw [eval_logistic k ht, pow_succ' _ (k + 1)]
  field_simp
  ring

private theorem exists_logistic_pos_near (k : ℕ) (hk : Even (k + 2)) {t δ : ℝ}
    (ht : t ∈ Icc 0 1) (hr : (logistic k).IsRoot t)
    (hd : (logistic k).derivative.eval t ≠ 0) (hδ : 0 < δ) :
    ∃ b ∈ Ioo (0 : ℝ) 1, |b - t| < δ ∧ 0 < (logistic k).eval b := by
  have hD := hasDerivAt_iff_tendsto_slope_left_right.mp ((logistic k).hasDerivAt t)
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have ht₀ : 0 < t := by
      rcases ht.1.eq_or_lt with h | h
      · subst t
        norm_num at hneg
      · exact h
    have hlow : max 0 (t - δ) < t := max_lt_iff.mpr ⟨ht₀, by linarith⟩
    have hslope := hD.1.eventually (Iio_mem_nhds hneg)
    have hlo : ∀ᶠ b in 𝓝[<] t, b ∈ Ioi (max 0 (t - δ)) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlow)
    obtain ⟨b, hs, hb, hbt⟩ := (hslope.and (hlo.and
      (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[<] t, b ∈ Iio t))).exists
    have htb : b < t := hbt
    have h₁ := max_lt_iff.mp (show max 0 (t - δ) < b from hb)
    have hval := (slope_neg_iff_of_le (f := fun b => (logistic k).eval b) htb.le).mp
      (by rwa [slope_comm] : slope (fun b => (logistic k).eval b) b t < 0)
    rw [show (logistic k).eval t = 0 from hr] at hval
    exact ⟨b, ⟨h₁.1, htb.trans_le ht.2⟩, abs_lt.mpr ⟨by linarith [h₁.2], by linarith⟩, hval⟩
  · have ht₁ : t < 1 := by
      rcases ht.2.eq_or_lt with h | h
      · subst t
        have hodd : Odd (k + 1) := by
          obtain ⟨n, hn⟩ := hk
          exact ⟨n - 1, by omega⟩
        rw [derivative_logistic_one, hodd.neg_one_pow] at hpos
        norm_num at hpos
      · exact h
    have hhigh : t < min 1 (t + δ) := lt_min_iff.mpr ⟨ht₁, by linarith⟩
    have hslope := hD.2.eventually (Ioi_mem_nhds hpos)
    have hhi : ∀ᶠ b in 𝓝[>] t, b ∈ Iio (min 1 (t + δ)) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hhigh)
    obtain ⟨b, hs, hb, hbt⟩ := (hslope.and (hhi.and
      (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] t, b ∈ Ioi t))).exists
    have htb : t < b := hbt
    have h₁ := lt_min_iff.mp (show b < min 1 (t + δ) from hb)
    have hval := (slope_pos_iff_of_le (f := fun b => (logistic k).eval b) htb.le).mp hs
    rw [show (logistic k).eval t = 0 from hr] at hval
    exact ⟨b, ⟨ht.1.trans_lt htb, h₁.1⟩, abs_lt.mpr ⟨by linarith, by linarith [h₁.2]⟩, hval⟩

private theorem invert_logistic_injective : Function.Injective (fun t : Ioo (0 : ℝ) 1 =>
    -(t : ℝ) / (1 - t)) := by
  intro s t h
  have hs : 1 - (s : ℝ) ≠ 0 := by linarith [s.property.2]
  have ht : 1 - (t : ℝ) ≠ 0 := by linarith [t.property.2]
  change -(s : ℝ) / (1 - s) = -(t : ℝ) / (1 - t) at h
  apply Subtype.ext
  have he := (div_eq_div_iff hs ht).mp h
  linarith

private theorem natDegree_distantFactor_le (k : ℕ) (x : ℝ) :
    (distantFactor k x).natDegree ≤ k + 2 := by
  have hv : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  have hpow : ((1 - X : ℝ[X]) ^ (k + 2)).natDegree ≤ k + 2 :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (k + 2) hv)
  have htail : (2 * X * eulerian (K := ℝ) k).natDegree ≤ k + 1 := by
    have hmon : (2 * X : ℝ[X]).natDegree ≤ 1 :=
      natDegree_mul_le.trans (by simp)
    exact natDegree_mul_le.trans (by have := natDegree_eulerian_le (K := ℝ) k; omega)
  unfold distantFactor
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (by simpa using hpow)) (htail.trans (by omega)))

/-- For a whole small positive interval in x, Qₓ has r distinct real roots,
all strictly negative. The implicit bound may depend on r. -/
theorem distantFactor_small_pos_roots (k : ℕ) (hk : Even (k + 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ioo 0 ε,
      (distantFactor k x).roots.card = k + 2 ∧
      (distantFactor k x).roots.Nodup ∧
      ∀ z ∈ (distantFactor k x).roots, z < 0 := by
  classical
  obtain ⟨s, hcard, hs⟩ := logistic_roots k
  have hsub : s ⊆ (logistic k).roots.toFinset := by
    intro t ht
    exact Multiset.mem_toFinset.mpr ((mem_roots (logistic_ne_zero k)).mpr (hs t ht).2)
  have hcounts : s.card ≤ (logistic k).roots.toFinset.card ∧
      (logistic k).roots.toFinset.card ≤ (logistic k).roots.card ∧
      (logistic k).roots.card ≤ k + 2 :=
    ⟨Finset.card_le_card hsub, Multiset.toFinset_card_le _,
      (card_roots' _).trans (natDegree_logistic_le k)⟩
  have hsimple : ∀ t ∈ s, (logistic k).derivative.eval t ≠ 0 := by
    have hnd : (logistic k).roots.Nodup := by
      apply Multiset.toFinset_card_eq_card_iff_nodup.mp
      obtain ⟨_, _, _⟩ := hcounts
      omega
    intro t ht hd
    have hh := (one_lt_rootMultiplicity_iff_isRoot (logistic_ne_zero k)).mpr ⟨(hs t ht).2, hd⟩
    rw [Multiset.nodup_iff_count_le_one] at hnd
    have ht' := hnd t
    rw [count_roots] at ht'
    omega
  have hsep : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ t ∈ s, ∀ u ∈ s, t ≠ u → 2 * δ < |t - u| := by
    simp only [eventually_all_finset]
    intro t ht u hu
    by_cases h : t = u
    · exact Eventually.of_forall fun δ hne => (hne h).elim
    · have hz : 0 < |t - u| / 2 := by positivity
      have hn : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Iio (|t - u| / 2) :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz)
      exact hn.mono fun δ hδ _ => by have hδ' : δ < |t - u| / 2 := hδ; linarith
  obtain ⟨δ, hsepδ, hδ⟩ := (hsep.and
    (self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0)).exists
  have hsample (t : {t // t ∈ s}) :
      ∃ b ∈ Ioo (0 : ℝ) 1, |b - t| < δ ∧ 0 < (logistic k).eval b :=
    exists_logistic_pos_near k hk (hs t t.property).1 (hs t t.property).2
      (hsimple t t.property) hδ
  choose b hb hclose hpos using hsample
  have hε : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      ∀ t ∈ s.attach, x < 2 * (logistic k).eval (b t) := by
    rw [eventually_all_finset]
    intro t _
    apply mem_nhdsWithin_of_mem_nhds
    exact Iio_mem_nhds (by linarith [hpos t])
  have he : ∃ ε > (0 : ℝ), ∀ x ∈ Ioo 0 ε, ∀ t ∈ s.attach,
      x < 2 * (logistic k).eval (b t) := by
    have hbasis := (nhdsGT_basis_of_exists_gt (show ∃ a : ℝ, 0 < a from ⟨1, by norm_num⟩))
    exact hbasis.eventually_iff.mp hε
  obtain ⟨ε, hε₀, hε⟩ := he
  refine ⟨ε, hε₀, ?_⟩
  intro x hx
  have hlevel (t : {t // t ∈ s}) :
      ∃ c ∈ Ioo (0 : ℝ) 1, |c - t| < δ ∧ (logistic k).eval c = x / 2 := by
    have ht0 : (logistic k).eval (t : ℝ) = 0 := (hs t t.property).2
    have hx' := hε x hx t (Finset.mem_attach _ _)
    have hx₀ : 0 < x := hx.1
    have hm : x / 2 ∈ uIcc ((logistic k).eval (t : ℝ)) ((logistic k).eval (b t)) := by
      rw [ht0, uIcc_of_le (hpos t).le]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨c, hc, hval⟩ := intermediate_value_uIcc (logistic k).continuousOn hm
    have hne : c ≠ (t : ℝ) := by
      intro h
      change (logistic k).eval c = x / 2 at hval
      rw [h, ht0] at hval
      linarith
    have hunit : c ∈ Ioo (0 : ℝ) 1 := by
      have ht := (hs t t.property).1
      rcases le_total (t : ℝ) (b t) with h | h
      · rw [uIcc_of_le h] at hc
        exact ⟨ht.1.trans_lt (lt_of_le_of_ne hc.1 (Ne.symm hne)), hc.2.trans_lt (hb t).2⟩
      · rw [uIcc_comm, uIcc_of_le h] at hc
        exact ⟨(hb t).1.trans_le hc.1, (lt_of_le_of_ne hc.2 hne).trans_le ht.2⟩
    exact ⟨c, hunit, (abs_sub_left_of_mem_uIcc hc).trans_lt (hclose t), hval⟩
  choose c hc hdist hcval using hlevel
  let root (t : {t // t ∈ s}) := -(c t) / (1 - c t)
  let qs := s.attach.image root
  have hinj : Function.Injective root := by
    intro t u h
    have hh : c t = c u := congrArg Subtype.val
      (invert_logistic_injective (a₁ := ⟨c t, hc t⟩) (a₂ := ⟨c u, hc u⟩) h)
    apply Subtype.ext
    by_contra hne
    have hh' := hsepδ t t.property u u.property hne
    have habs : |(t : ℝ) - (u : ℝ)| ≤ |c t - t| + |c u - u| := by
      have hct : c t = c u := hh
      rw [← hct, abs_sub_comm (c t) t]
      exact abs_sub_le _ _ _
    linarith [hdist t, hdist u]
  have hqs : qs.card = k + 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard]
  let Q := distantFactor k x
  have hQ : Q ≠ 0 := by
    intro h
    have heval : Q.eval 0 = x := by simp [Q, distantFactor]
    rw [h, eval_zero] at heval
    exact hx.1.ne heval
  have hroot : ∀ z ∈ qs, z ∈ Q.roots.toFinset ∧ z < 0 := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    have he := eval_distantFactor_logistic k x (ne_of_lt (hc t).2)
    rw [hcval t, show x - 2 * (x / 2) = 0 by ring] at he
    have hz : (1 - c t) ^ (k + 2) ≠ 0 := pow_ne_zero _ (by linarith [(hc t).2])
    refine ⟨Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr ((mul_eq_zero.mp he).resolve_left hz)), ?_⟩
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hc t).1) (by linarith [(hc t).2])
  have hle := card_roots' Q |>.trans (natDegree_distantFactor_le k x)
  have hc₁ := Multiset.toFinset_card_le Q.roots
  have hc₂ : qs.card ≤ Q.roots.toFinset.card := Finset.card_le_card fun z hz => (hroot z hz).1
  have heq : qs = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le (fun z hz => (hroot z hz).1) (by omega)
  change Q.roots.card = k + 2 ∧ Q.roots.Nodup ∧ ∀ z ∈ Q.roots, z < 0
  refine ⟨by omega, Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega), ?_⟩
  intro z hz
  exact (hroot z (heq ▸ Multiset.mem_toFinset.mpr hz)).2

end EulerianToeplitz

end

section

open Polynomial
open scoped Polynomial
namespace EulerianToeplitz

/-- The compact-coordinate argument already checked for the distant roots gives all
finite roots of the special fiber at zero in the same coordinate. -/
theorem distantFactor_zero_simple_roots (k : ℕ) :
    ∃ s : Finset ℝ, s.card = k + 1 ∧ 0 ∈ s ∧
      ∀ z ∈ s, (distantFactor k (0 : ℝ)).IsRoot z ∧
        (distantFactor k (0 : ℝ)).derivative.eval z ≠ 0 := by
  classical
  obtain ⟨s, hs, hr⟩ := logistic_roots k
  let T := logistic k
  have hT : T ≠ 0 := logistic_ne_zero k
  have hdegree : T.natDegree ≤ k + 2 := natDegree_logistic_le k
  have hsub : s ⊆ T.roots.toFinset := fun t ht =>
    Multiset.mem_toFinset.mpr ((mem_roots hT).mpr (hr t ht).2)
  have hfull : T.roots.toFinset.card = k + 2 := le_antisymm
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdegree))
    (hs ▸ Finset.card_le_card hsub)
  have hroot_mem (z : ℝ) (hz : T.IsRoot z) : z ∈ s := by
    rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
    exact Multiset.mem_toFinset.mpr ((mem_roots hT).mpr hz)
  have h0 : (0 : ℝ) ∈ s := hroot_mem 0 (logistic_zero k)
  have h1 : (1 : ℝ) ∈ s := hroot_mem 1 (logistic_one k)
  let u := s.erase 1
  let g : ℝ → ℝ := fun t => -t / (1 - t)
  have hu (t : ℝ) (ht : t ∈ u) : t ≠ 1 := (Finset.mem_erase.mp ht).1
  have hg : Set.InjOn g ↑u := by
    intro a ha b hb hab
    have hna := sub_ne_zero.mpr (Ne.symm (hu a ha))
    have hnb := sub_ne_zero.mpr (Ne.symm (hu b hb))
    have hh := (div_eq_div_iff hna hnb).mp hab
    linarith
  let v := u.image g
  have hv : v.card = k + 1 := by
    rw [Finset.card_image_of_injOn hg, Finset.card_erase_of_mem h1, hs]
    omega
  have hv0 : (0 : ℝ) ∈ v := by
    change 0 ∈ u.image g
    have h0u : (0 : ℝ) ∈ u := Finset.mem_erase.mpr ⟨zero_ne_one, h0⟩
    exact Finset.mem_image.mpr ⟨0, h0u, by simp [g]⟩
  let q := distantFactor k (0 : ℝ)
  have hq (z : ℝ) (hz : z ∈ v) : q.IsRoot z := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    have he := eval_distantFactor_logistic k 0 (hu t ht)
    rw [show T.eval t = 0 from (hr t (Finset.mem_erase.mp ht).2).2] at he
    simp only [mul_zero, sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm (hu t ht))))
  have hqdeg : q.natDegree ≤ k + 1 := by
    simp only [q, distantFactor, C_0, zero_mul, zero_add]
    have hu' : (2 * X : ℝ[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    exact natDegree_mul_le.trans (by have := natDegree_eulerian_le (K := ℝ) k; omega)
  have hqnz : q ≠ 0 := by
    simp [q, distantFactor, show eulerian (K := ℝ) k ≠ 0 from
      fun h => by have hh := coeff_zero_eulerian (K := ℝ) k; rw [h, coeff_zero] at hh; norm_num at hh]
  have hsubv : v ⊆ q.roots.toFinset := fun z hz =>
    Multiset.mem_toFinset.mpr ((mem_roots hqnz).mpr (hq z hz))
  have hlow := Finset.card_le_card hsubv
  have hmid := Multiset.toFinset_card_le q.roots
  have hhi := card_roots' q
  have hnd : q.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  refine ⟨v, hv, hv0, fun z hz => ⟨hq z hz, ?_⟩⟩
  intro hd
  have hmul := (one_lt_rootMultiplicity_iff_isRoot hqnz).mpr ⟨hq z hz, hd⟩
  have hcount := Multiset.nodup_iff_count_le_one.mp hnd z
  rw [count_roots] at hcount
  omega

end EulerianToeplitz

end
