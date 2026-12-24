/- GID: D5/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/OptimalFillShiftCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite profile of optimal fill times determines every eventual shift and onset. -/
import D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
import Mathlib.Data.Nat.Periodic
import Mathlib.Dynamics.PeriodicPts.Defs

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate

open Function
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod

/-- Extend the score profile at one known tail period to every width. -/
def tailWord {α : Type*} (f : ℕ → α) (K q n : ℕ) : α :=
  f (K + ((n + (K * q - K)) % q))

private theorem tailWord_periodic {α : Type*} (f : ℕ → α) (K q : ℕ) :
    Periodic (tailWord f K q) q := by
  intro n
  simp only [tailWord]
  rw [show n + q + (K * q - K) = n + (K * q - K) + q by omega, Nat.add_mod_right]

private theorem tailWord_on_tail {α : Type*} (f : ℕ → α) {K q : ℕ} (hq : 0 < q)
    (hf : ∀ n ≥ K, f (n + q) = f n) {n : ℕ} (hn : K ≤ n) :
    tailWord f K q n = f n := by
  let F : ℕ → α := fun j => f (K + j)
  have hF : Periodic F q := by
    intro j
    simp only [F, ← Nat.add_assoc]
    exact hf _ (Nat.le_add_right _ _)
  have hKq : K ≤ K * q := by simpa using Nat.mul_le_mul_left K hq
  have hmod : (n + (K*q-K)) % q = (n-K) % q := by
    have hsum : n + (K*q-K) = (n-K) + K*q := by omega
    rw [hsum, Nat.add_mul_mod_self_right]
  change F ((n + (K*q-K)) % q) = f n
  rw [hmod, hF.map_mod_nat]
  change f (K + (n-K)) = f n
  congr 1
  omega

private theorem tailWord_eventual_iff {α : Type*} (f : ℕ → α) {K q p B : ℕ}
    (hq : 0 < q) (hp : 0 < p)
    (hf : ∀ n ≥ K, f (n + q) = f n) :
    (∀ n ≥ B, f (n + p) = f n) ↔
      Periodic (tailWord f K q) p ∧ ∀ n, B ≤ n → n < K → f n = tailWord f K q n := by
  let T := tailWord f K q
  have hTq := tailWord_periodic f K q
  have htail {n} (hn : K ≤ n) : T n = f n := tailWord_on_tail f hq hf hn
  constructor
  · intro hpB
    have hTp : Periodic T p := by
      intro n
      let a := (B+K)*q
      have ha : B+K ≤ a := by simpa [a] using Nat.mul_le_mul_left (B+K) hq
      have hA (i : ℕ) : T (i+a) = T i := hTq.nat_mul (B+K) i
      calc
        T (n+p) = T (n+p+a) := (hA _).symm
        _ = f (n+p+a) := htail (by omega)
        _ = f (n+a) := by rw [show n+p+a = n+a+p by omega, hpB _ (by omega)]
        _ = T (n+a) := (htail (by omega)).symm
        _ = T n := hA _
    refine ⟨hTp, ?_⟩
    intro n hn _
    have shiftF (j : ℕ) : f (n+j*p) = f n := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, hpB _ (by omega), ih]
    have ha : K ≤ K*p := by simpa using Nat.mul_le_mul_left K hp
    exact (shiftF K).symm.trans ((htail (by omega)).symm.trans (hTp.nat_mul K n))
  · rintro ⟨hTp, hpre⟩ n hn
    have he (j : ℕ) (hj : B ≤ j) : f j = T j := by
      by_cases hk : K ≤ j
      · exact (htail hk).symm
      · exact hpre j hj (by omega)
    rw [he n hn, he (n+p) (by omega)]
    exact hTp n

private theorem affine_iterate (F : ℕ → ℕ) {B p c : ℕ}
    (h : ∀ n ≥ B, F (n+p) = F n+c) {n : ℕ} (hn : B ≤ n) (a : ℕ) :
    F (n+a*p) = F n+a*c := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih, Nat.add_assoc]

/-- Multiply by the certified period and subtract its integer linear increment. -/
def detrend (F : ℕ → ℕ) (q c b : ℕ) : ℤ := (q : ℤ)*F b-(c : ℤ)*b

private theorem detrend_eq_iff (F : ℕ → ℕ) {q c n p a : ℕ}
    (hq : 0 < q) (hgain : q*a = c*p) :
    detrend F q c (n+p) = detrend F q c n ↔ F (n+p) = F n+a := by
  have hg : (q : ℤ)*a = (c : ℤ)*p := by exact_mod_cast hgain
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [detrend, Nat.cast_add, mul_add]
  constructor
  · intro h
    have hmul : (q : ℤ) * (↑(F (n+p)) - (↑(F n) + ↑a)) = 0 := by linarith only [h, hg]
    have hz := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hqz)
    exact_mod_cast hz
  · intro h
    rw [h, Nat.cast_add, mul_add, hg]
    ring

private theorem affine_finite_inputs (F : ℕ → ℕ) {K q c p B a : ℕ}
    (hq : 0 < q) (hp : 0 < p)
    (h : ∀ n ≥ K, F (n+q) = F n+c) :
    (∀ n ≥ B, F (n+p) = F n+a) ↔
      q*a = c*p ∧ Periodic (tailWord (detrend F q c) K q) p ∧
      ∀ n, B ≤ n → n < K →
      detrend F q c n = tailWord (detrend F q c) K q n := by
  have htail : ∀ n ≥ K, detrend F q c (n+q) = detrend F q c n := by
    intro n hn
    exact (detrend_eq_iff F hq (Nat.mul_comm q c)).2 (h _ hn)
  constructor
  · intro hpB
    have h1 := affine_iterate F h (n := max B K) (le_max_right B K) p
    have h2 := affine_iterate F hpB (n := max B K) (le_max_left B K) q
    rw [Nat.mul_comm p q, h2] at h1
    have hgain : q*a = c*p := by rw [Nat.mul_comm c p]; omega
    exact ⟨hgain, (tailWord_eventual_iff _ hq hp htail).mp
      (fun n hn => (detrend_eq_iff F hq hgain).2 (hpB _ hn))⟩
  · rintro ⟨hgain, hword⟩ n hn
    exact (detrend_eq_iff F hq hgain).1
      ((tailWord_eventual_iff _ hq hp htail).mpr hword n hn)

private theorem period_iff_check_word {α : Type*} {T : ℕ → α} {K q p : ℕ}
    (hq : 0 < q) (hT : Periodic T q) :
    Periodic T p ↔ ∀ i < q, T (K+i+p) = T (K+i) := by
  constructor
  · intro h i _
    exact h (K+i)
  · intro h n
    have hKq : K ≤ K*q := by simpa using Nat.mul_le_mul_left K hq
    let j := n+K*q-K
    have hj : K+j = n+K*q := by dsimp [j]; omega
    let T₁ : ℕ → α := fun i => T (K+i)
    let T₂ : ℕ → α := fun i => T (K+i+p)
    have h₁ : Periodic T₁ q := fun i => by
      simpa only [T₁, Nat.add_assoc] using hT (K+i)
    have h₂ : Periodic T₂ q := fun i => by
      change T (K+(i+q)+p) = T (K+i+p)
      rw [show K+(i+q)+p = (K+i+p)+q by omega, hT]
    have he : T₂ (j%q) = T₁ (j%q) := h _ (Nat.mod_lt _ hq)
    rw [h₁.map_mod_nat, h₂.map_mod_nat] at he
    change T (K+j+p) = T (K+j) at he
    rw [hj, (show n+K*q+p = (n+p)+K*q by omega)] at he
    have hadd (i : ℕ) : T (i+K*q) = T i := hT.nat_mul K i
    rw [hadd, hadd] at he
    exact he

/-- One plus the last positive width whose score disagrees with the tail word. -/
def onset {α : Type*} [DecidableEq α] (f T : ℕ → α) (K : ℕ) : ℕ :=
  1 + ((Finset.Ico 1 K).filter fun b => f b ≠ T b).sup id

private theorem onset_iff {α : Type*} [DecidableEq α] (f T : ℕ → α) {K B : ℕ}
    (hB : 0 < B) :
    onset f T K ≤ B ↔ ∀ n, B ≤ n → n < K → f n = T n := by
  classical
  constructor
  · intro h n hn hK
    by_contra hneq
    have hmem : n ∈ (Finset.Ico 1 K).filter (fun b => f b ≠ T b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,hK⟩,hneq⟩
    have hsup := Finset.le_sup (f := id) hmem
    change n ≤ _ at hsup
    unfold onset at h
    omega
  · intro h
    have hsup : ((Finset.Ico 1 K).filter fun b => f b ≠ T b).sup id ≤ B-1 := by
      apply Finset.sup_le
      intro n hn
      obtain ⟨hr, hneq⟩ := Finset.mem_filter.mp hn
      have hK := (Finset.mem_Ico.mp hr).2
      by_contra! hbad
      have hbad' : B-1 < n := hbad
      exact hneq (h n (by omega) hK)
    unfold onset
    omega

private def shiftNat {α : Type*} (f : ℕ → α) (n : ℕ) : α := f (n+1)

private theorem shiftNat_iterate {α : Type*} (f : ℕ → α) (p n : ℕ) :
    (shiftNat^[p] f) n = f (n+p) := by
  induction p generalizing n with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', shiftNat, ih]
    congr 1
    omega

private theorem periodicPt_shiftNat {α : Type*} (f : ℕ → α) (p : ℕ) :
    IsPeriodicPt shiftNat p f ↔ Periodic f p := by
  constructor
  · intro h n
    rw [← shiftNat_iterate f p n, h.eq]
  · intro h
    apply funext
    intro n
    rw [shiftNat_iterate, h n]

private theorem periodic_gain_from_window (F : ℕ → ℕ) {K q c p : ℕ}
    (hq : 0 < q) (h : ∀ n ≥ K, F (n+q) = F n+c)
    (hperiod : Periodic (tailWord (detrend F q c) K q) p) :
    q*(F (K+p)-F K) = c*p := by
  let H := detrend F q c
  have hH : ∀ n ≥ K, H (n+q) = H n :=
    fun n hn => (detrend_eq_iff F hq (Nat.mul_comm q c)).2 (h n hn)
  have he := hperiod K
  rw [tailWord_on_tail H hq hH (Nat.le_add_right K p),
    tailWord_on_tail H hq hH le_rfl] at he
  simp only [H, detrend, Nat.cast_add, mul_add] at he
  have hz : (q : ℤ) * ((F (K+p) : ℤ) - F K) = (c : ℤ)*p := by linarith only [he]
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hn : F K ≤ F (K+p) := by
    have hmul : 0 ≤ (q : ℤ) * ((F (K+p) : ℤ) - F K) := by rw [hz]; positivity
    have hr := nonneg_of_mul_nonneg_right hmul hqz
    have he : (F K : ℤ) ≤ F (K+p) := sub_nonneg.mp hr
    exact_mod_cast he
  have hc : (q : ℤ)*(↑(F (K+p)-F K) : ℤ) = (c : ℤ)*p := by
    rw [Nat.cast_sub hn, hz]
  exact_mod_cast hc

private def candidateShifts {α : Type*} [DecidableEq α] (T : ℕ → α) (K q : ℕ) :
    Finset ℕ :=
  (Finset.Icc 1 q).filter fun p => ∀ i : Fin q, T (K+i.val+p) = T (K+i.val)

/-- The least positive rotation preserving the finite tail word, or zero if none exists. -/
def leastShift {α : Type*} [DecidableEq α] (T : ℕ → α) (K q : ℕ) : ℕ :=
  let shifts := candidateShifts T K q
  if h : shifts.Nonempty then shifts.min' h else 0

private theorem candidateShifts_spec {α : Type*} [DecidableEq α] (T : ℕ → α)
    {K q r : ℕ} (hq : 0 < q) (hT : Periodic T q) :
    r ∈ candidateShifts T K q ↔ 1 ≤ r ∧ r ≤ q ∧ Periodic T r := by
  rw [candidateShifts, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hr1, hrq⟩, hword⟩
    exact ⟨hr1, hrq, (period_iff_check_word (K := K) hq hT).2 fun i hi => hword ⟨i,hi⟩⟩
  · rintro ⟨hr1, hrq, hr⟩
    exact ⟨⟨hr1,hrq⟩,fun i => hr (K+i.val)⟩

private theorem leastShift_eq_minimalPeriod {α : Type*} [DecidableEq α] (T : ℕ → α)
    {K q : ℕ} (hq : 0 < q) (hT : Periodic T q) :
    leastShift T K q = minimalPeriod shiftNat T := by
  let p := minimalPeriod shiftNat T
  let shifts := candidateShifts T K q
  have hq' := (periodicPt_shiftNat T q).2 hT
  have hp : p ∈ shifts := (candidateShifts_spec T hq hT).2
    ⟨hq'.minimalPeriod_pos hq, hq'.minimalPeriod_le hq,
      (periodicPt_shiftNat T p).1 (isPeriodicPt_minimalPeriod _ _)⟩
  have hne : shifts.Nonempty := ⟨p,hp⟩
  change (if h : shifts.Nonempty then shifts.min' h else 0) = p
  rw [dite_eq_left hne]
  refine le_antisymm (Finset.min'_le shifts p hp) ?_
  obtain ⟨hmin,_,hper⟩ :=
    (candidateShifts_spec T hq hT).1 (Finset.min'_mem shifts hne)
  exact ((periodicPt_shiftNat T _).2 hper).minimalPeriod_le hmin

/-- One affine tail recurrence gives a finite classifier for all positive shifts, gains and onsets. -/
theorem affine_shift_certificate (F : ℕ → ℕ) {K q c : ℕ}
    (hq : 0 < q) (h : ∀ n ≥ K, F (n+q) = F n+c) :
    let H := detrend F q c
    let T := tailWord H K q
    let p := leastShift T K q
    0 < p ∧ p ∣ q ∧
      (∀ r, p ∣ r → q ∣ c*r) ∧
      ∀ r B a, 0 < r → 0 < B →
        ((∀ n ≥ B, F (n+r) = F n+a) ↔ p ∣ r ∧ onset H T K ≤ B ∧ q*a = c*r) := by
  let H := detrend F q c
  let T := tailWord H K q
  let p := leastShift T K q
  have hT : Periodic T q := tailWord_periodic H K q
  have hq' := (periodicPt_shiftNat T q).2 hT
  have hp : p = minimalPeriod shiftNat T := leastShift_eq_minimalPeriod T hq hT
  have hperiod (r : ℕ) : Periodic T r ↔ p ∣ r := by
    rw [hp, ← isPeriodicPt_iff_minimalPeriod_dvd]
    exact (periodicPt_shiftNat T r).symm
  have hppos : 0 < p := by rw [hp]; exact hq'.minimalPeriod_pos hq
  have hpq : p ∣ q := by rw [hp]; exact hq'.minimalPeriod_dvd
  refine ⟨hppos, hpq, ?_, ?_⟩
  · intro r hr
    exact ⟨F (K+r)-F K, (periodic_gain_from_window F hq h ((hperiod r).mpr hr)).symm⟩
  · intro r B a hr hB
    rw [affine_finite_inputs F hq hr h, hperiod r, ← onset_iff H T hB]
    exact ⟨fun ⟨hg, hd, hw⟩ => ⟨hd, hw, hg⟩, fun ⟨hd, hw, hg⟩ => ⟨hg, hd, hw⟩⟩

/-- The least positive shift, every admissible gain and the first stabilization width are finite readouts. -/
theorem optimal_fill_shift_certificate {d : ℕ} (left right : Fin d → ℕ) (D : ℕ)
    (hk : (bilateralAxes left right).card ≤ D)
    (hne : (feasibleVectors left right D).Nonempty) :
    let k := (bilateralAxes left right).card
    let M := denominatorBound (k+1)
    let q := 2*M
    let K := 3*k*M+1
    ∃ N : ℕ → ℕ,
      (∀ w, 0 < w → AttainableBy left right w D (N w) ∧
        ∀ m, AttainableBy left right w D m → N w ≤ m) ∧
      let c := N (K+q)-N K
      let H := detrend N q c
      let T := tailWord H K q
      let p := leastShift T K q
      0 < p ∧ p ∣ q ∧
        (∀ r, p ∣ r → q ∣ c*r) ∧
        ∀ r B a, 0 < r → 0 < B →
          ((∀ n ≥ B, N (n+r) = N n+a) ↔ p ∣ r ∧ onset H T K ≤ B ∧ q*a = c*r) := by
  classical
  let k := (bilateralAxes left right).card
  let M := denominatorBound (k+1)
  let q := 2*M
  let K := 3*k*M+1
  obtain ⟨hq,_,v,_,_,N,hN,_,hrec⟩ := effective_optimal_fill_period left right D hk hne
  let ρ : ℝ := (D : ℝ)-k/2+l1Norm v/2
  let c := N (K+q)-N K
  change 0 < q at hq
  change ∀ w ≥ K, (N (w+q) : ℝ) = N w+(q : ℝ)*ρ at hrec
  have hρ : 0 ≤ ρ := by
    have hkD : (k : ℝ) ≤ D := by exact_mod_cast hk
    have hn : 0 ≤ l1Norm v := Finset.sum_nonneg fun i _ => abs_nonneg _
    dsimp [ρ]
    linarith
  have hEq := hrec K le_rfl
  have hnle : N K ≤ N (K+q) := by
    have hnonneg : (N K : ℝ) ≤ (N (K+q) : ℝ) := by
      rw [hEq]
      exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) hρ)
    exact_mod_cast hnonneg
  have hc : (c : ℝ) = (q : ℝ)*ρ := by
    dsimp [c]
    rw [Nat.cast_sub hnle, hEq]
    ring
  have hrecNat : ∀ w ≥ K, N (w+q) = N w+c := by
    intro w hw
    have ht := hrec w hw
    rw [← hc] at ht
    exact_mod_cast ht
  exact ⟨N,hN,affine_shift_certificate N hq hrecNat⟩

end D5.S3.Combinatorics.Polycubes.OptimalFillShiftCertificate
