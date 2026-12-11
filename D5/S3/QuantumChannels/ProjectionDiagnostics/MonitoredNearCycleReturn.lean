/- GID: D5/S3/QuantumChannels/ProjectionDiagnostics/MonitoredNearCycleReturn
   generality: G
   mirror-B: D5/B/S3/QuantumChannels/ProjectionDiagnostics/MonitoredNearCycleReturn
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: One unconstrained moment before the cyclic dimension gives a delayed geometric survival law. -/

import D5.S3.QuantumChannels.ProjectionDiagnostics.CyclicMonitoredContraction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Delayed geometric first return in the actual monitored cyclic space. -/

noncomputable section

open scoped InnerProductSpace

namespace D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn

open MonitoredReturnConservation CyclicMonitoredContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- With the first positive moments below `m` zero and cyclic dimension `m+1`,
the monitored survival law is delayed geometric, including the clock at `r=0`. -/
theorem survival_of_vanishing_overlaps (U : E ≃ₗᵢ[ℂ] E) (v : E) (hv : ‖v‖ = 1)
    (m : ℕ) (hm : 1 ≤ m) (hd : m + 1 = Module.finrank ℂ (cyclicSpace U v))
    (hvan : ∀ j : ℕ, 0 < j → j < m → inner ℂ v ((U.toLinearMap ^ j) v) = 0) :
    let r := ‖inner ℂ v ((U.toLinearMap ^ m) v)‖ ^ 2
    0 ≤ r ∧ r < 1 ∧
      (∀ N : ℕ, N < m → survivalProbability U v N = 1) ∧
      (∀ k : ℕ, survivalProbability U v (m + k) = (1 - r) * r ^ k) ∧
      (∀ N : ℕ, 0 < N → N < m → returnProbability U v N = 0) ∧
      returnProbability U v m = r ∧
      ∀ k : ℕ, returnProbability U v (m + k + 1) = (1 - r) ^ 2 * r ^ k := by
  let e := fun j : ℕ => (U.toLinearMap ^ j) v
  let T := monitoredStep U v
  let C := cyclicSpace U v
  have e0 : e 0 = v := rfl
  have es (j : ℕ) : e (j + 1) = U (e j) := by
    simp [e, pow_succ']
  have enorm (j : ℕ) : ‖e j‖ = 1 := by
    induction j with
    | zero => rwa [e0]
    | succ j ih => rwa [es, U.norm_map]
  have emem (j : ℕ) : e j ∈ C := Submodule.subset_span ⟨j, rfl⟩
  have eip (i k : ℕ) : inner ℂ (e i) (e (i + k)) = inner ℂ v (e k) := by
    induction i with
    | zero => rw [Nat.zero_add, e0]
    | succ i ih => rw [show i + 1 + k = (i + k) + 1 by omega, es, es, U.inner_map_map, ih]
  have eorth (i j : ℕ) (hi : i < j) (hj : j - i < m) :
      inner ℂ (e i) (e j) = 0 := by
    have he := eip i (j - i)
    rw [show i + (j - i) = j by omega] at he
    exact he.trans (hvan _ (by omega) hj)
  let F := Submodule.span ℂ (Set.range fun i : Fin m => e i)
  have eF {j : ℕ} (hj : j < m) : e j ∈ F := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have vF : v ∈ F := e0 ▸ eF (by omega : 0 < m)
  have hFC : F ≤ C := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact emem i)
  have hon : Orthonormal ℂ (fun i : Fin m => e i) := by
    refine ⟨fun i => enorm i, ?_⟩
    intro i j hij
    have hn : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hn with h | h
    · exact eorth _ _ h (by have := j.isLt; omega)
    · exact (inner_eq_zero_symm).mp (eorth _ _ h (by have := i.isLt; omega))
  have hFd : Module.finrank ℂ F = m := by
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
  let L := Fᗮ ⊓ C
  have hLd : Module.finrank ℂ L = 1 :=
    Submodule.finrank_add_inf_finrank_orthogonal' hFC (by simpa only [hFd] using hd)
  have Tapply (x : E) : T x = U x - inner ℂ v (U x) • v := by
    change U x - (ℂ ∙ v).starProjection (U x) = _
    simp [Submodule.starProjection_singleton, hv]
  have Tvorth (x : E) : inner ℂ v (T x) = 0 := by
    have hvv : inner ℂ v v = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
    rw [Tapply, inner_sub_right, inner_smul_right, hvv, mul_one, sub_self]
  have hnext (n : ℕ) :
      monitoredHistory U v (n + 1) = T (monitoredHistory U v n) := by
    simp [monitoredHistory, T, pow_succ', mul_apply_eq_comp]
  have hhead (n : ℕ) (hn : n < m) : monitoredHistory U v n = e n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hnext, ih (by omega), Tapply, ← es, hvan _ (by omega) hn, zero_smul, sub_zero]
  let a := inner ℂ v (e m)
  let r := ‖a‖ ^ 2
  let w := T (e (m - 1))
  have heend : e m = U (e (m - 1)) := by rw [← es, Nat.sub_add_cancel hm]
  have hw : w = e m - a • v := by rw [show w = T (e (m - 1)) from rfl, Tapply, ← heend]
  have hmw : monitoredHistory U v m = w := by
    rw [← Nat.sub_add_cancel hm, hnext, hhead _ (by omega)]
  have inL {x : E} (hx : x ∈ C) (ho : ∀ j : ℕ, j < m → inner ℂ (e j) x = 0) : x ∈ L := by
    refine ⟨?_, hx⟩
    apply (Submodule.mem_orthogonal F x).2
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ho _ i.isLt
    | zero => simp
    | add y z _ _ hy hz => simp [inner_add_left, hy, hz]
    | smul b y _ hy => simp [inner_smul_left, hy]
  have hwL : w ∈ L := by
    refine inL (((cyclicStep U v) ⟨e (m - 1), emem _⟩).2) ?_
    intro j hj
    by_cases hz : j = 0
    · rw [hz, e0]; exact Tvorth _
    · have ho : inner ℂ (e j) v = 0 := by
        rw [← e0]
        exact (inner_eq_zero_symm).mp (eorth 0 j (by omega) (by omega))
      rw [hw, inner_sub_right, inner_smul_right, eorth j m hj (by omega), ho]
      simp
  have hwnz : w ≠ 0 := by
    intro hz
    have hlast : e m ∈ F := by
      have h := sub_eq_zero.mp (hw.symm.trans hz)
      rw [h]
      exact F.smul_mem _ vF
    have hUF : Set.MapsTo U F F := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [← es]
        rcases lt_or_eq_of_le (show i.val + 1 ≤ m by have := i.isLt; omega) with hi | hi
        · exact eF hi
        · rw [hi]; exact hlast
      | zero => simp
      | add x y _ _ hx hy => simpa using F.add_mem hx hy
      | smul b x _ hx => simpa using F.smul_mem b hx
    have hCF : C ≤ F := by
      apply Submodule.span_le.2
      rintro _ ⟨n, rfl⟩
      change e n ∈ F
      induction n with
      | zero => rwa [e0]
      | succ n ih => rw [es]; exact hUF ih
    have hle := Submodule.finrank_mono hCF
    change Module.finrank ℂ C ≤ Module.finrank ℂ F at hle
    rw [show Module.finrank ℂ C = m + 1 from hd.symm, hFd] at hle
    omega
  have hTwL : T w ∈ L := by
    apply inL (((cyclicStep U v) ⟨w, hwL.2⟩).2)
    change ∀ j < m, inner ℂ (e j) (T w) = 0
    intro j hj
    by_cases hz : j = 0
    · rw [hz, e0]; exact Tvorth _
    · have ho : inner ℂ (e j) v = 0 := by
        rw [← e0]
        exact (inner_eq_zero_symm).mp (eorth 0 j (by omega) (by omega))
      rw [Tapply, inner_sub_right, inner_smul_right, ho, mul_zero, sub_zero]
      rw [← Nat.sub_add_cancel (show 1 ≤ j by omega), es, U.inner_map_map]
      exact (Submodule.mem_orthogonal F w).mp hwL.1 _ (eF (by omega))
  have hline : (ℂ ∙ w) = L :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem w L).2 hwL)
      (by rw [hLd, finrank_span_singleton hwnz])
  obtain ⟨δ, hδ⟩ := Submodule.mem_span_singleton.mp (by rwa [hline])
  let b := inner ℂ v (U w)
  have hUw : U w = b • v + δ • w := by
    have hh : U w - b • v = δ • w := (Tapply w).symm.trans hδ.symm
    calc
      U w = b • v + (U w - b • v) := by abel
      _ = b • v + δ • w := by rw [hh]
  have hsep (x : E) : ‖x‖ ^ 2 = ‖inner ℂ v x‖ ^ 2 +
      ‖x - inner ℂ v x • v‖ ^ 2 := by
    simpa [Submodule.starProjection_orthogonal, Submodule.starProjection_singleton,
      hv, norm_smul] using Submodule.norm_sq_eq_add_norm_sq_starProjection x (ℂ ∙ v)
  have hw2 : ‖w‖ ^ 2 = 1 - r := by
    have hh := hsep (e m)
    rw [enorm] at hh
    change (1 : ℝ) ^ 2 = r + ‖e m - a • v‖ ^ 2 at hh
    rw [← hw] at hh
    linarith
  have hwpos : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hwnz) _
  have hr : r < 1 := by linarith
  have hnorm : ‖w‖ ^ 2 = ‖b‖ ^ 2 + ‖δ‖ ^ 2 * ‖w‖ ^ 2 := by
    have hh := hsep (U w)
    rw [U.norm_map, ← Tapply, ← hδ, norm_smul, mul_pow] at hh
    exact hh
  have hvw : inner ℂ v w = 0 := Tvorth _
  have hcross : (star a) * b + δ * ((‖w‖ ^ 2 : ℝ) : ℂ) = 0 := by
    have hh : inner ℂ (U (e (m - 1))) (U w) = 0 := by
      rw [U.inner_map_map]
      exact (Submodule.mem_orthogonal F w).mp hwL.1 _ (eF (by omega))
    have hew : e m = a • v + w := by rw [hw]; abel
    rw [← heend, hew, hUw] at hh
    simpa [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, hv, hvw,
      (inner_eq_zero_symm).mp hvw, inner_self_eq_norm_sq_to_K, mul_comm] using hh
  have hcross2 : r * ‖b‖ ^ 2 = ‖δ‖ ^ 2 * (‖w‖ ^ 2) ^ 2 := by
    have hh := congrArg (fun z : ℂ => ‖z‖ ^ 2) (eq_neg_of_add_eq_zero_left hcross)
    simpa [r, norm_mul, mul_pow, norm_neg, Complex.norm_real, abs_of_nonneg hwpos.le,
      Complex.norm_conj] using hh
  have hδ2 : ‖δ‖ ^ 2 = r := by
    apply (mul_right_cancel₀ (ne_of_gt hwpos))
    calc
      ‖δ‖ ^ 2 * ‖w‖ ^ 2 =
          r * (‖δ‖ ^ 2 * ‖w‖ ^ 2) + ‖δ‖ ^ 2 * (‖w‖ ^ 2) ^ 2 := by
            linear_combination -(‖δ‖ ^ 2 * ‖w‖ ^ 2) * hw2
      _ = r * ‖w‖ ^ 2 := by rw [← hcross2, ← mul_add, add_comm, ← hnorm]
  have htailvec (k : ℕ) : monitoredHistory U v (m + k) = δ ^ k • w := by
    induction k with
    | zero => simpa using hmw
    | succ k ih => rw [← Nat.add_assoc, hnext, ih, map_smul, ← hδ, smul_smul, pow_succ]
  have hbefore (N : ℕ) (hN : N < m) : survivalProbability U v N = 1 := by
    simp [survivalProbability, hhead N hN, enorm]
  have htail (k : ℕ) : survivalProbability U v (m + k) = (1 - r) * r ^ k := by
    rw [survivalProbability, htailvec, norm_smul, mul_pow, norm_pow, ← pow_mul, mul_comm k 2,
      pow_mul, hδ2, hw2, mul_comm]
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hmass := (monitored_return_conservation U v hv).2.1
  exact ⟨sq_nonneg _, hr, hbefore, htail, by
      intro N hN hNm
      rw [show N = (N - 1) + 1 by omega, hmass, hbefore (N - 1) (by omega),
        hbefore _ (by omega), sub_self],
    by
      rw [show returnProbability U v m = returnProbability U v (m - 1 + 1) by
        rw [Nat.sub_add_cancel hm], hmass, Nat.sub_add_cancel hm, hbefore _ (by omega)]
      have h := htail 0
      simp only [Nat.add_zero, pow_zero, mul_one] at h
      rw [h]
      ring,
    by
      intro k
      rw [hmass, htail k, Nat.add_assoc, htail (k + 1), pow_succ]
      ring⟩

#print axioms survival_of_vanishing_overlaps

/-- Every squared first allowed overlap in `[0,1)` is attained, in exactly
the stated cyclic dimension, by a complex unitary and a unit preparation. -/
theorem realize_vanishing_overlaps (m : ℕ) (hm : 1 ≤ m) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ (U : EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)))
      (v : EuclideanSpace ℂ (Fin (m + 1))), ‖v‖ = 1 ∧
      m + 1 = Module.finrank ℂ (cyclicSpace U v) ∧
      (∀ j : ℕ, 0 < j → j < m → inner ℂ v ((U.toLinearMap ^ j) v) = 0) ∧
      ‖inner ℂ v ((U.toLinearMap ^ m) v)‖ ^ 2 = r := by
  classical
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℂ
  let p : Fin (m + 1) := ⟨m - 1, by omega⟩
  let q : Fin (m + 1) := Fin.last m
  let a : ℂ := Real.sqrt r
  let c : ℂ := Real.sqrt (1 - r)
  let next (i : Fin (m + 1)) : Fin (m + 1) := ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hpq : p ≠ q := by
    intro h
    have hh := congrArg Fin.val h
    change m - 1 = m at hh
    omega
  have hq0 : q ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change m = 0 at hh
    omega
  have nextval (i : Fin (m + 1)) (hi : i ≠ q) : (next i).val = i.val + 1 := by
    have hne : i.val ≠ m := fun h => hi (Fin.ext h)
    exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have next0 (i : Fin (m + 1)) (hi : i ≠ q) : next i ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    change (next i).val = 0 at hh
    rw [nextval i hi] at hh
    omega
  have nextq (i : Fin (m + 1)) (hp : i ≠ p) (hq : i ≠ q) : next i ≠ q := by
    intro h
    have hh := congrArg Fin.val h
    change (next i).val = m at hh
    rw [nextval i hq] at hh
    exact hp (Fin.ext (by change i.val = m - 1; omega))
  have nextinj (i j : Fin (m + 1)) (hi : i ≠ q) (hj : j ≠ q) :
      next i = next j ↔ i = j := by
    constructor
    · intro h
      have hh := congrArg Fin.val h
      rw [nextval i hi, nextval j hj] at hh
      exact Fin.ext (by omega)
    · rintro rfl
      rfl
  have ha : star a = a := Complex.conj_ofReal _
  have hc : star c = c := Complex.conj_ofReal _
  have hs : a ^ 2 + c ^ 2 = 1 := by
    dsimp [a, c]
    exact_mod_cast (show (Real.sqrt r) ^ 2 + (Real.sqrt (1 - r)) ^ 2 = 1 by
      rw [Real.sq_sqrt hr0, Real.sq_sqrt (sub_nonneg.mpr hr1.le)]
      ring)
  let f (i : Fin (m + 1)) :=
    if i = q then c • b 0 - a • b q
    else if i = p then a • b 0 + c • b q
    else b (next i)
  have hb (i j : Fin (m + 1)) : inner ℂ (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  have fp : f p = a • b 0 + c • b q := by simp [f, hpq]
  have fq : f q = c • b 0 - a • b q := by simp [f]
  have hf : Orthonormal ℂ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    rcases eq_or_ne i q with rfl | hiq
    · rcases eq_or_ne j q with rfl | hjq
      · simp only [fq, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          hb, eq_self, ite_true, ite_eq_right hq0, ite_eq_right (Ne.symm hq0),
          starRingEnd_apply, ha, hc]
        linear_combination hs
      · rcases eq_or_ne j p with rfl | hjp
        · simp [fq, fp, hb, Ne.symm hpq, hq0, Ne.symm hq0, inner_sub_left, inner_add_right,
            inner_smul_left, inner_smul_right, starRingEnd_apply, ha, hc, mul_comm]
        · simp [f, hjq, Ne.symm hjq, hjp, hb, inner_sub_left, inner_smul_left,
            Ne.symm (next0 j hjq), Ne.symm (nextq j hjp hjq)]
    · rcases eq_or_ne i p with rfl | hip
      · rcases eq_or_ne j q with rfl | hjq
        · simp [fq, fp, hb, hpq, hq0, Ne.symm hq0, inner_add_left, inner_sub_right,
            inner_smul_left, inner_smul_right, starRingEnd_apply, ha, hc, mul_comm]
        · rcases eq_or_ne j p with rfl | hjp
          · simp only [fp, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              hb, eq_self, ite_true, ite_eq_right hq0, ite_eq_right (Ne.symm hq0),
              starRingEnd_apply, ha, hc]
            linear_combination hs
          · simp [f, hpq, hjq, hjp, hb, inner_add_left, inner_smul_left,
              Ne.symm hjp, Ne.symm (next0 j hjq), Ne.symm (nextq j hjp hjq)]
      · rcases eq_or_ne j q with rfl | hjq
        · simp [f, hiq, hip, hb, inner_sub_right, inner_smul_right,
            next0 i hiq, nextq i hip hiq]
        · rcases eq_or_ne j p with rfl | hjp
          · simp [f, hiq, hip, hpq, hb, inner_add_right, inner_smul_right,
              next0 i hiq, nextq i hip hiq]
          · simp [f, hiq, hip, hjq, hjp, hb, nextinj i j hiq hjq]
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range f) :=
    by
      apply (Submodule.eq_of_le_of_finrank_le le_top ?_).ge
      rw [finrank_span_eq_card hf.linearIndependent, Fintype.card_fin,
        finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  let b' := OrthonormalBasis.mk hf hspan
  let U := b.equiv b' (Equiv.refl _)
  have hU (i : Fin (m + 1)) : U (b i) = f i := by
    simp [U, b', OrthonormalBasis.coe_mk]
  let v := b 0
  let e := fun j : ℕ => (U.toLinearMap ^ j) v
  have es (j : ℕ) : e (j + 1) = U (e j) := by simp [e, pow_succ']
  have hhead (j : ℕ) (hj : j < m) : e j = b ⟨j, by omega⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [es, ih (by omega), hU]
      have hp : (⟨j, by omega⟩ : Fin (m + 1)) ≠ p := by
        intro h
        have hh := congrArg Fin.val h
        change j = m - 1 at hh
        omega
      have hq : (⟨j, by omega⟩ : Fin (m + 1)) ≠ q := by
        intro h
        have hh := congrArg Fin.val h
        change j = m at hh
        omega
      simp only [f, ite_eq_right hp, ite_eq_right hq]
      congr 1
      exact Fin.ext (nextval _ hq)
  have hend : e m = a • v + c • b q := by
    calc
      e m = U (e (m - 1)) := by rw [← es, Nat.sub_add_cancel hm]
      _ = a • v + c • b q := by
        rw [hhead _ (by omega), hU]
        simp [f, p, v, hpq]
  have hC : cyclicSpace U v = ⊤ := by
    apply top_unique
    rw [← b.toBasis.span_eq]
    apply Submodule.span_le.2
    rintro _ ⟨i, rfl⟩
    change b i ∈ cyclicSpace U v
    by_cases hi : i = q
    · subst i
      have he : e m ∈ cyclicSpace U v := Submodule.subset_span ⟨m, rfl⟩
      have hmem := (cyclicSpace U v).sub_mem he
        ((cyclicSpace U v).smul_mem a (initial_mem U v))
      rw [hend, add_sub_cancel_left] at hmem
      have hcnz : c ≠ 0 := by
        change ((Real.sqrt (1 - r) : ℝ) : ℂ) ≠ 0
        exact_mod_cast (Real.sqrt_pos.2 (sub_pos.mpr hr1)).ne'
      have h := (cyclicSpace U v).smul_mem c⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hcnz, one_smul] at h
    · have hit : i.val < m := by
        have h := i.isLt
        have hn : i.val ≠ m := fun h => hi (Fin.ext h)
        omega
      exact Submodule.subset_span ⟨i.val, hhead i.val hit⟩
  refine ⟨U, v, b.orthonormal.norm_eq_one _, ?_, ?_, ?_⟩
  · rw [hC, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
  · intro j hj hjm
    change inner ℂ (b 0) (e j) = 0
    rw [hhead j hjm, hb, ite_eq_right]
    intro h
    have hh := congrArg Fin.val h
    change 0 = j at hh
    omega
  · change ‖inner ℂ (b 0) (e m)‖ ^ 2 = r
    rw [hend]
    have h : inner ℂ (b 0) (a • v + c • b q) = a := by
      simp only [v, inner_add_right, inner_smul_right, hb, eq_self, ite_true,
        ite_eq_right (Ne.symm hq0), mul_one, mul_zero, add_zero]
    rw [h]
    simp [a, Complex.norm_real, abs_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr0]

#print axioms realize_vanishing_overlaps

end D5.S3.QuantumChannels.ProjectionDiagnostics.MonitoredNearCycleReturn
