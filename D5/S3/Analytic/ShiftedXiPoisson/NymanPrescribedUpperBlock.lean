/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanPrescribedUpperBlock
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Lagrange]
   utility: none
   digest: Classify singular Nyman grids below a fixed upper block. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth
import Mathlib.Order.Interval.Set.Infinite

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Polynomial

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock

open D5.S3.Analytic.Interpolation.UniformCoefficientBudget (interpolate_coeff_mean)
open D5.S3.Analytic.ShiftedXiPoisson.PositiveMultiplicitySamples (kernel contDiffAt_kernel)
open D5.S3.Analytic.ShiftedXiPoisson.TranslatedSamplingCoefficient
  (fixed_tail_slope odd_coeff_closed_right)
open D5.S3.Analytic.ShiftedXiPoisson.NymanConfluentFirstDepth (confluent_fixed_tail)

private theorem coefficient_union_eq_residual (B U : Finset ℝ)
    (hBU : Disjoint B U) (k : ℕ) (hU : U.card = k + 1) (f : ℝ → ℝ) :
    let p := Lagrange.interpolate B id f
    let q := Lagrange.nodal B id
    (Lagrange.interpolate (B ∪ U) id f).coeff (B.card + k) =
      (Lagrange.interpolate U id (fun x => (f x - p.eval x) / q.eval x)).coeff k := by
  classical
  let p := Lagrange.interpolate B id f
  let q := Lagrange.nodal B id
  let g (x : ℝ) := (f x - p.eval x) / q.eval x
  let r := Lagrange.interpolate U id g
  change (Lagrange.interpolate (B ∪ U) id f).coeff (B.card + k) = r.coeff k
  have hp := Lagrange.degree_interpolate_lt f (s := B) Function.injective_id.injOn
  have hq : q.natDegree = B.card := Lagrange.natDegree_nodal
  have hr : r.natDegree ≤ k := by
    apply natDegree_le_of_degree_le
    simpa only [hU, Nat.add_sub_cancel] using
      (Lagrange.degree_interpolate_le g (s := U) Function.injective_id.injOn)
  have hcard : (B ∪ U).card = B.card + k + 1 := by
    rw [Finset.card_union_of_disjoint hBU, hU, Nat.add_assoc]
  have hprod : (q * r).degree ≤ (B.card + k : ℕ) := by
    apply degree_le_of_natDegree_le
    exact natDegree_mul_le.trans (by omega)
  have hp' : p.degree ≤ (B.card + k : ℕ) := by
    apply hp.le.trans
    exact_mod_cast Nat.le_add_right B.card k
  have hEq : p + q * r = Lagrange.interpolate (B ∪ U) id f := by
    refine Lagrange.eq_interpolate_of_eval_eq (s := B ∪ U) (v := id) (r := f)
      (f := p + q * r) Function.injective_id.injOn ?_ ?_
    · rw [hcard]
      exact (degree_add_le_of_degree_le hp' hprod).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · intro x hx
      rw [id_eq, eval_add, eval_mul]
      rcases Finset.mem_union.mp hx with hxB | hxU
      · have hq0 : q.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hxB
        rw [hq0, zero_mul, add_zero]
        exact Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hxB
      · have hq0 : q.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node fun y hy hxy =>
          (Finset.disjoint_left.mp hBU hy) (by
            change x = y at hxy
            exact hxy ▸ hxU)
        have he : r.eval x = g x :=
          Lagrange.eval_interpolate_at_node g Function.injective_id.injOn hxU
        rw [he]
        dsimp only [g]
        field_simp [hq0]
        ring
  rw [← hEq, coeff_add, coeff_eq_zero_of_degree_lt (hp.trans_le (by
      exact_mod_cast Nat.le_add_right B.card k)), zero_add,
    coeff_mul_add_eq_of_natDegree_le hq.le hr, ← hq,
    coeff_natDegree, (Lagrange.nodal_monic (s := B) (v := id)).leadingCoeff, one_mul]

/-- The local interpolation residual after removing the prescribed nodes. -/
def residual (B : Finset ℝ) (x : ℝ) : ℝ :=
  (kernel x - (Lagrange.interpolate B id kernel).eval x) / (Lagrange.nodal B id).eval x

private theorem residual_smooth {B : Finset ℝ} {a x : ℝ} {m : ℕ}
    (hB : ∀ b ∈ B, a < b) (hx : x ∈ Ioo (0 : ℝ) 1) (hxa : x ≤ a) :
    ContDiffAt ℝ m (residual B) x := by
  let p := Lagrange.interpolate B id kernel
  let q := Lagrange.nodal B id
  have hp : ContDiff ℝ m (fun t => p.eval t) := by
    simpa only [coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) m
  have hq : ContDiff ℝ m (fun t => q.eval t) := by
    simpa only [coe_aeval_eq_eval] using q.contDiff_aeval (𝕜 := ℝ) m
  have hne : q.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node fun y hy => by
    change x ≠ y
    exact (hxa.trans_lt (hB y hy)).ne
  exact ((contDiffAt_kernel hx).sub hp.contDiffAt).div hq.contDiffAt hne

private theorem local_cluster (f : ℝ → ℝ) (m : ℕ) {x ε : ℝ}
    (hx : 0 < x) (hε : 0 < ε)
    (hf : ∀ y ∈ Ioc (0 : ℝ) x, ContDiffAt ℝ m f y) :
    ∃ S : Finset ℝ, S.card = m ∧
      (∀ y ∈ S, y ∈ Ioo (0 : ℝ) x) ∧
      |(m.factorial : ℝ) * (Lagrange.interpolate (insert x S) id f).coeff m -
         iteratedDeriv m f x| < ε := by
  have hc : ContinuousAt (iteratedDeriv m f) x := by
    rw [iteratedDeriv_eq_equiv_comp]
    exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) ℝ).symm.continuous.continuousAt.comp
      ((hf x ⟨hx, le_rfl⟩).continuousAt_iteratedFDeriv le_rfl)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc ε hε
  let b := max (x / 2) (x - δ / 2)
  have hb₀ : 0 < b := (half_pos hx).trans_le (le_max_left _ _)
  have hbx : b < x := max_lt (by linarith) (by linarith)
  obtain ⟨S, hS, hcS⟩ := (Ioo_infinite hbx).exists_subset_card_eq m
  have hfree (y : ℝ) (hy : y ∈ S) : y ∈ Ioo (0 : ℝ) x :=
    ⟨hb₀.trans (hS hy).1, (hS hy).2⟩
  have hnot : x ∉ S := fun hm => (hfree x hm).2.false
  have hcard : (insert x S).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hnot, hcS]
  have hnodes (y : ℝ) (hy : y ∈ insert x S) : y ∈ Icc b x := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨hbx.le, le_rfl⟩
    · exact ⟨(hS hy).1.le, (hS hy).2.le⟩
  obtain ⟨y, hy, heq⟩ := interpolate_coeff_mean (insert x S) m hcard b x f
    hnodes (fun y hy => hf y ⟨hb₀.trans_le hy.1, hy.2⟩)
  have hdist : dist y x < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]
    have hl : x - δ / 2 ≤ y := (le_max_right _ _).trans hy.1
    linarith
  refine ⟨S, hcS, hfree, ?_⟩
  rw [heq, ← Real.dist_eq]
  exact hclose hdist

private theorem residual_odd_bound {B : Finset ℝ} {a x : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ b ∈ B, a < b ∧ b ≤ 1) (hx : x ∈ Ioc (0 : ℝ) a)
    (m : ℕ) (hodd : Odd (B.card + m)) :
    iteratedDeriv m (residual B) x ≤ -2 * (m.factorial : ℝ) := by
  by_contra! h
  let ε := iteratedDeriv m (residual B) x + 2 * (m.factorial : ℝ)
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨S, hS, hfree, hnear⟩ := local_cluster (residual B) m hx.1 hε
    (fun y hy => residual_smooth (fun z hz => (hB z hz).1)
      ⟨hy.1, (hy.2.trans hx.2).trans_lt ha.2⟩ (hy.2.trans hx.2))
  let U := insert x S
  have hu (y : ℝ) (hy : y ∈ U) : y ∈ Ioc (0 : ℝ) a := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact ⟨(hfree y hy).1, (hfree y hy).2.le.trans hx.2⟩
  have hBU : Disjoint B U := Finset.disjoint_left.mpr fun y hb hy =>
    (not_lt_of_ge (hu y hy).2) (hB y hb).1
  have hnot : x ∉ S := fun hm => (hfree x hm).2.false
  have hcU : U.card = m + 1 := by
    rw [Finset.card_insert_of_notMem hnot, hS]
  have hcard : (B ∪ U).card = B.card + m + 1 := by
    rw [Finset.card_union_of_disjoint hBU, hcU, Nat.add_assoc]
  obtain ⟨d, hd, hnodes⟩ : ∃ d : ℝ, 0 < d ∧ ∀ y ∈ B ∪ U, y ∈ Icc d 1 := by
    let d := (B ∪ U).min' ⟨x, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
    have hd : d ∈ B ∪ U := Finset.min'_mem _ _
    refine ⟨d, ?_, fun y hy => ⟨Finset.min'_le _ y hy, ?_⟩⟩
    · rcases Finset.mem_union.mp hd with hb | hu'
      · exact ha.1.trans (hB d hb).1
      · exact (hu d hu').1
    · rcases Finset.mem_union.mp hy with hb | hu'
      · exact (hB y hb).2
      · exact (hu y hu').2.trans ha.2.le
  have hle := odd_coeff_closed_right (B ∪ U) (B.card + m) hodd hcard d hd hnodes
  rw [coefficient_union_eq_residual B U hBU m hcU kernel] at hle
  change (Lagrange.interpolate U id (residual B)).coeff m ≤ -2 at hle
  have hfac : 0 ≤ (m.factorial : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hfac
  have hcl := (abs_lt.mp hnear).1
  change -ε < (m.factorial : ℝ) * (Lagrange.interpolate U id (residual B)).coeff m -
    iteratedDeriv m (residual B) x at hcl
  dsimp [ε] at hcl
  linarith



/-- The confluent residual gives the sharp unattained infimum and the exact
criterion for singularity with a prescribed upper block. -/
theorem prescribed_upper_block (B : Finset ℝ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hB : ∀ b ∈ B, a < b ∧ b ≤ 1) (k : ℕ) (hk : 0 < k) (heven : Even (B.card + k)) :
    let D (x : ℝ) (j : ℕ) (T : Finset ℝ) :=
      (Lagrange.interpolate (B ∪ insert x T) id kernel).coeff (B.card + j)
    let C := iteratedDeriv k (residual B) a / (k.factorial : ℝ)
    (∀ T : Finset ℝ, T.card = k → (∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) → C < D a k T) ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : Finset ℝ, T.card = k ∧ (∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) ∧
      D a k T < C + ε) ∧
    ((∃ T : Finset ℝ, T.card = k ∧ (∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) ∧ D a k T = 0) ↔ C < 0) := by
  let D (T : Finset ℝ) := (Lagrange.interpolate (B ∪ insert a T) id kernel).coeff (B.card + k)
  let C := iteratedDeriv k (residual B) a / (k.factorial : ℝ)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hC : (k.factorial : ℝ) * C = iteratedDeriv k (residual B) a := by
    dsimp [C]
    field_simp
  have hsmooth (m : ℕ) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) a) :
      ContDiffAt ℝ m (residual B) x :=
    residual_smooth (fun b hb => (hB b hb).1) ⟨hx.1, hx.2.trans_lt ha.2⟩ hx.2
  have hfactor (T : Finset ℝ) (hc : T.card = k) (hfree : ∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) :
      D T = (Lagrange.interpolate (insert a T) id (residual B)).coeff k := by
    have hdisj : Disjoint B (insert a T) := Finset.disjoint_left.mpr fun x hb hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hB x hb).1.false
      · exact ((hB x hb).1.trans (hfree x hx).2).false
    have hnot : a ∉ T := fun hx => (hfree a hx).2.false
    have hcard : (insert a T).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hc]
    exact coefficient_union_eq_residual B (insert a T) hdisj k hcard kernel
  have hodd : Odd (B.card + k + 1) := Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr heven)
  have hderiv : StrictAntiOn (iteratedDeriv k (residual B)) (Ioc (0 : ℝ) a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · intro x hx
      have hf := (hsmooth k x hx).continuousAt_iteratedFDeriv le_rfl
      rw [iteratedDeriv_eq_equiv_comp]
      exact ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.continuous.continuousAt.comp
        hf).continuousWithinAt
    · intro x hx
      rw [← iteratedDeriv_succ]
      have h := residual_odd_bound ha hB (interior_subset hx) (k + 1) (by rwa [← Nat.add_assoc])
      have hpos : (0 : ℝ) < (k + 1).factorial := by positivity
      linarith
  have hbelow (T : Finset ℝ) (hc : T.card = k) (hfree : ∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) :
      C ≤ D T := by
    let U := insert a T
    have hU : U.Nonempty := ⟨a, Finset.mem_insert_self _ _⟩
    let d := U.min' hU
    have hnodes (x : ℝ) (hx : x ∈ U) : x ∈ Ioc (0 : ℝ) a := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨ha.1, le_rfl⟩
      · exact ⟨(hfree x hx).1, (hfree x hx).2.le⟩
    have hd : 0 < d := (hnodes d (Finset.min'_mem _ _)).1
    have hcard : U.card = k + 1 := by
      have hnot : a ∉ T := fun hx => (hfree a hx).2.false
      rw [Finset.card_insert_of_notMem hnot, hc]
    obtain ⟨x, hx, heq⟩ := interpolate_coeff_mean U k hcard d a _
      (fun x hx => ⟨Finset.min'_le _ x hx, (hnodes x hx).2⟩)
      (fun x hx => hsmooth k x ⟨hd.trans_le hx.1, hx.2⟩)
    have hval := hderiv.antitoneOn ⟨hd.trans_le hx.1, hx.2⟩ ⟨ha.1, le_rfl⟩ hx.2
    rw [← hC, ← heq, ← hfactor T hc hfree] at hval
    exact le_of_mul_le_mul_left hval hfac
  have hminimal (T : Finset ℝ) (hc : T.card = k) (hfree : ∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) :
      ∃ t : ℝ, t ∈ Ioo (0 : ℝ) a ∧ t ∈ T ∧ ∀ y ∈ T.erase t, t < y := by
    have hne : T.Nonempty := Finset.card_pos.mp (hc ▸ hk)
    let t := T.min' hne
    have ht : t ∈ T := Finset.min'_mem _ _
    exact ⟨t, hfree t ht, ht, fun y hy =>
      lt_of_le_of_ne (Finset.min'_le _ y (Finset.mem_of_mem_erase hy))
        (Finset.ne_of_mem_erase hy).symm⟩
  have hsplit (T : Finset ℝ) (hc : T.card = k) (hfree : ∀ x ∈ T, x ∈ Ioo (0 : ℝ) a)
      (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) a) (htT : t ∈ T)
      (hmin : ∀ x ∈ T.erase t, t < x) :
      let R := B ∪ insert a (T.erase t)
      R.card = B.card + k ∧ a ∈ R ∧ (∀ x ∈ R, t < x ∧ x ≤ 1) ∧
      (∀ u : ℝ, (Lagrange.interpolate (insert u R) id kernel).coeff R.card =
        D (insert u (T.erase t))) := by
    let S := T.erase t
    let R := B ∪ insert a S
    have haS : a ∉ S := fun hx => (hfree a (Finset.mem_of_mem_erase hx)).2.false
    have hdisj : Disjoint B (insert a S) := Finset.disjoint_left.mpr fun x hb hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (hB x hb).1.false
      · exact ((hB x hb).1.trans (hfree x (Finset.mem_of_mem_erase hx)).2).false
    have hcS : S.card + 1 = k := by
      rw [Finset.card_erase_of_mem htT, hc]
      omega
    have hcR : R.card = B.card + k := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem haS, hcS]
    have htail (x : ℝ) (hx : x ∈ R) : t < x ∧ x ≤ 1 := by
      rcases Finset.mem_union.mp hx with hb | hx
      · exact ⟨ht.2.trans (hB x hb).1, (hB x hb).2⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨ht.2, ha.2.le⟩
        · exact ⟨hmin x hx, (hfree x (Finset.mem_of_mem_erase hx)).2.le.trans ha.2.le⟩
    refine ⟨hcR, Finset.mem_union_right _ (Finset.mem_insert_self _ _), htail, fun u => ?_⟩
    have hgrid : insert u R = B ∪ insert a (insert u S) := by
      ext x
      simp only [R, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hcR, hgrid]
  have hstrict (T : Finset ℝ) (hc : T.card = k) (hfree : ∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) :
      C < D T := by
    obtain ⟨t, ht, htT, hmin⟩ := hminimal T hc hfree
    let S := T.erase t
    let R := B ∪ insert a S
    obtain ⟨hcR, haR, hR, heq⟩ := hsplit T hc hfree t ht htT hmin
    let d := R.min' ⟨a, haR⟩
    let s := (t + d) / 2
    have htd : t < d := (hR d (Finset.min'_mem _ _)).1
    have hts : t < s := by dsimp [s]; linarith
    have hsd : s < d := by dsimp [s]; linarith
    have hsx (x : ℝ) (hx : x ∈ R) : s < x ∧ x ≤ 1 :=
      ⟨hsd.trans_le (Finset.min'_le _ x hx), (hR x hx).2⟩
    have hs : s ∈ Ioo (0 : ℝ) a := ⟨ht.1.trans hts, (hsx a haR).1⟩
    have hnot : s ∉ S := fun hx => (hsx s
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem hx))).1.false
    have hcard : (insert s S).card = k := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem htT, hc]
      omega
    have hD := hbelow (insert s S) hcard (fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hs
      · exact hfree x (Finset.mem_of_mem_erase hx))
    have h := fixed_tail_slope R (by rwa [hcR]) ht.1 hts (hs.2.le.trans ha.2.le) hsx
    dsimp only at h
    rw [heq s, heq t, Finset.insert_erase htT] at h
    linarith
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∃ T : Finset ℝ, T.card = k ∧ (∀ x ∈ T, x ∈ Ioo (0 : ℝ) a) ∧ D T < C + ε := by
    obtain ⟨T, hc, hfree, herror⟩ :=
      local_cluster (residual B) k ha.1 (mul_pos hfac hε) (hsmooth k)
    refine ⟨T, hc, hfree, ?_⟩
    have h := (abs_lt.mp herror).2
    rw [← hfactor T hc hfree, ← hC] at h
    exact lt_of_mul_lt_mul_left (by linarith : (k.factorial : ℝ) * D T <
      (k.factorial : ℝ) * (C + ε)) hfac.le
  refine ⟨hstrict, hnear, ⟨?_, ?_⟩⟩
  · rintro ⟨T, hc, hfree, hzero⟩
    change C < 0
    change D T = 0 at hzero
    exact hzero ▸ hstrict T hc hfree
  · intro hneg
    obtain ⟨T, hc, hfree, hval⟩ := hnear (-C) (neg_pos.mpr hneg)
    have hval : D T < 0 := by linarith
    obtain ⟨t, ht, htT, hmin⟩ := hminimal T hc hfree
    let S := T.erase t
    let R := B ∪ insert a S
    obtain ⟨hcR, haR, htR, heq⟩ := hsplit T hc hfree t ht htT hmin
    let u := R.min' ⟨a, haR⟩
    let B' := R.erase u
    have huR : u ∈ R := Finset.min'_mem _ _
    have hua : u ≤ a := Finset.min'_le _ _ haR
    have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans (htR u huR).1, hua.trans_lt ha.2⟩
    have hB' (x : ℝ) (hx : x ∈ B') : u < x ∧ x ≤ 1 :=
      ⟨lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx).symm, (htR x (Finset.mem_of_mem_erase hx)).2⟩
    have hcoe : insert u B' = R := Finset.insert_erase huR
    have h₁ := confluent_fixed_tail B' hu hB' (by rwa [hcoe, hcR])
    dsimp only at h₁
    rw [hcoe] at h₁
    have hlim := h₁.2.1.mpr
    obtain ⟨s, ⟨hs, hz⟩, _⟩ := hlim (by
      by_contra! hnonneg
      have hp := h₁.2.2 hnonneg t ⟨ht.1, (htR u huR).1⟩
      rw [heq t, Finset.insert_erase htT] at hp
      linarith)
    have hsR : s ∉ R := fun hx => (hs.2.trans_le (Finset.min'_le _ _ hx)).false
    have hsS : s ∉ S := fun hx => hsR (Finset.mem_union_right _ (Finset.mem_insert_of_mem hx))
    have hc' : (insert s S).card = k := by
      rw [Finset.card_insert_of_notMem hsS, Finset.card_erase_of_mem htT, hc]
      omega
    refine ⟨insert s S, hc', (fun x hx => ?_), (heq s).symm.trans hz⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨hs.1, hs.2.trans_le hua⟩
    · exact hfree x (Finset.mem_of_mem_erase hx)

end D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock
