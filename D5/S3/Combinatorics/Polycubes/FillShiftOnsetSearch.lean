/- GID: D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FillShiftOnsetSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch.rectangle_four_onset; instance=D5/S3/Combinatorics/Polycubes/FillShiftOnsetSearch.star_and_triple_onset
   digest: Bisection of certified residue blocks finds the first stable four-width shift. -/

import D5.S3.Combinatorics.Polycubes.FourRowCommonWidthShift
import D5.S3.Combinatorics.Polycubes.FamilyFillParity
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-! Exact onset search from a one-sided step bound and an affine tail. -/

namespace D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch

private def tailSteps (K q : ℕ) : ℕ := K / q + 1

private theorem tailSteps_spec (K q : ℕ) (hq : 0 < q) : K ≤ tailSteps K q * q := by
  have hrem := Nat.mod_lt K hq
  have hdiv := Nat.mod_add_div K q
  unfold tailSteps
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q] at *
  omega

private def residueLift (F : ℕ → ℤ) (K q : ℕ) (a : ℤ) (n : ℕ) : ℤ :=
  let j := tailSteps K q
  F (n + j*q) - (j : ℤ)*a

private theorem iterate_lower (F : ℕ → ℤ) (q : ℕ) (a : ℤ)
    (lower : ∀ n > 0, F n + a ≤ F (n+q)) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    F n + (j : ℤ)*a ≤ F (n+j*q) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := lower (n+j*q) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc]
    push_cast
    linarith only [h, ih]

private theorem iterate_equal (F : ℕ → ℤ) (q B : ℕ) (a : ℤ)
    (step : ∀ n ≥ B, F (n+q) = F n + a) {n : ℕ} (hn : B ≤ n) (j : ℕ) :
    F (n+j*q) = F n + (j : ℤ)*a := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, step _ (by omega), ih]
    push_cast
    ring

private theorem residueLift_upper (F : ℕ → ℤ) (K q : ℕ) (a : ℤ)
    (lower : ∀ n > 0, F n + a ≤ F (n+q)) {n : ℕ} (hn : 0 < n) :
    F n ≤ residueLift F K q a n := by
  have h := iterate_lower F q a lower hn (tailSteps K q)
  dsimp [residueLift]
  omega

private theorem residueLift_step (F : ℕ → ℤ) (K q : ℕ) (a : ℤ) (hq : 0 < q)
    (tail : ∀ n ≥ K, F (n+q) = F n + a) (n : ℕ) :
    residueLift F K q a (n+q) = residueLift F K q a n + a := by
  let j := tailSteps K q
  have hkq := tailSteps_spec K q hq
  have h := tail (n+j*q) (by dsimp [j]; omega)
  change F (n+q+j*q) - (j : ℤ)*a = F (n+j*q) - (j : ℤ)*a + a
  rw [show n+q+j*q = n+j*q+q by omega, h]
  ring

private theorem residue_block_iff (F : ℕ → ℤ) (K q : ℕ) (a : ℤ) (hq : 0 < q)
    (lower : ∀ n > 0, F n + a ≤ F (n+q))
    (tail : ∀ n ≥ K, F (n+q) = F n + a) (B : ℕ) (hB : 0 < B) :
    (∀ i < q, F (B+i) = residueLift F K q a (B+i)) ↔
      ∀ n ≥ B, F (n+q) = F n + a := by
  constructor
  · intro h n hn
    let i := (n-B)%q
    let j := (n-B)/q
    have hi : i < q := Nat.mod_lt _ hq
    have hj : B+i+j*q = n := by
      have he := Nat.mod_add_div (n-B) q
      dsimp [i, j]
      rw [Nat.mul_comm q] at he
      omega
    have hinit := h i hi
    have hlow := iterate_lower F q a lower (n := B+i) (by omega) j
    have hL (m : ℕ) :
        residueLift F K q a (B+i+m*q) =
          residueLift F K q a (B+i) + (m : ℤ)*a :=
      iterate_equal _ q 0 a (fun z _ => residueLift_step F K q a hq tail z)
        (Nat.zero_le _) m
    have hnow : F n = residueLift F K q a n := by
      have hu := residueLift_upper F K q a lower (n := n) (by omega)
      have ht := hL j
      rw [hj] at hlow ht
      omega
    have hnxt := residueLift_upper F K q a lower (n := n+q) (by omega)
    have hstep := residueLift_step F K q a hq tail n
    have hnlow := lower n (by omega)
    omega
  · intro h i _
    have ht := iterate_equal F q B a h (n := B+i) (by omega) (tailSteps K q)
    dsimp [residueLift]
    omega

private def blockStable (F : ℕ → ℤ) (K q : ℕ) (a : ℤ) (B : ℕ) : Bool :=
  (List.range q).all fun i => F (B+i) == residueLift F K q a (B+i)

private theorem blockStable_correct (F : ℕ → ℤ) (K q : ℕ) (a : ℤ) (hq : 0 < q)
    (lower : ∀ n > 0, F n + a ≤ F (n+q))
    (tail : ∀ n ≥ K, F (n+q) = F n + a) (B : ℕ) (hB : 0 < B) :
    blockStable F K q a B = true ↔ ∀ n ≥ B, F (n+q) = F n + a := by
  simp only [blockStable, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact residue_block_iff F K q a hq lower tail B hB

private def firstTrue (test : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  if lo < hi then
    let mid := (lo+hi)/2
    let (first, probes) := if test mid then firstTrue test lo mid else firstTrue test (mid+1) hi
    (first, probes+1)
  else (lo, 0)
termination_by hi-lo

private theorem firstTrue_spec (test : ℕ → Bool)
    (mono : ∀ l h, l ≤ h → test l = true → test h = true)
    (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : test hi = true) :
    lo ≤ (firstTrue test lo hi).1 ∧ (firstTrue test lo hi).1 ≤ hi ∧
      ∀ n ≥ lo, test n = true ↔ (firstTrue test lo hi).1 ≤ n := by
  rw [firstTrue]
  split
  · rename_i hlt
    dsimp
    split
    · rename_i hmid
      obtain ⟨h₁, h₂, h₃⟩ := firstTrue_spec test mono lo ((lo+hi)/2) (by omega) hmid
      exact ⟨h₁, by omega, h₃⟩
    · rename_i hmid
      obtain ⟨h₁, h₂, h₃⟩ := firstTrue_spec test mono (((lo+hi)/2)+1) hi (by omega) hhi
      refine ⟨by omega, h₂, fun n hn => ?_⟩
      by_cases hnm : n ≤ (lo+hi)/2
      · have hfalse : test n ≠ true := fun ht => hmid (mono n _ hnm ht)
        exact iff_of_false hfalse (by omega)
      · exact h₃ n (by omega)
  · have he : lo = hi := by omega
    subst hi
    exact ⟨le_rfl, le_rfl, fun n h => iff_of_true (mono lo n h hhi) h⟩
termination_by hi-lo

private theorem firstTrue_query_bound (budget : ℕ) (test : ℕ → Bool) (lo hi : ℕ)
    (hcap : hi-lo+1 ≤ 2^budget) : (firstTrue test lo hi).2 ≤ budget := by
  induction budget generalizing lo hi with
  | zero =>
    have hnlt : ¬ lo < hi := by simp at hcap; omega
    simp [firstTrue, hnlt]
  | succ f ih =>
    rw [firstTrue]
    split
    · rename_i hlt
      simp only [pow_succ] at hcap
      dsimp
      split
      · have h := ih lo ((lo+hi)/2) (by omega)
        omega
      · have h := ih (((lo+hi)/2)+1) hi (by omega)
        omega
    · exact Nat.zero_le _

/-- Return the first stable width and the number of block tests. Correctness requires a
positive shift, the given gain as a lower bound for every positive-width increment,
and equality with that gain at all widths at or above the cutoff. -/
def onset (F : ℕ → ℤ) (K q : ℕ) (a : ℤ) : ℕ × ℕ :=
  firstTrue (fun b => (0 < b) && blockStable F K q a b) 1 (max 1 K)

private theorem onset_correct (F : ℕ → ℤ) (K q : ℕ) (a : ℤ) (hq : 0 < q)
    (lower : ∀ n > 0, F n + a ≤ F (n+q))
    (tail : ∀ n ≥ K, F (n+q) = F n + a) :
    0 < (onset F K q a).1 ∧ (onset F K q a).2 ≤ Nat.clog 2 (max 1 K) ∧
      ∀ B > 0, (onset F K q a).1 ≤ B ↔ ∀ n ≥ B, F (n+q) = F n + a := by
  let test (b : ℕ) := (0 < b) && blockStable F K q a b
  let hi := max 1 K
  have hcorrect (B : ℕ) (hB : 0 < B) :
      test B = true ↔ ∀ n ≥ B, F (n+q) = F n + a :=
    by simpa [test, hB] using blockStable_correct F K q a hq lower tail B hB
  have htestHi := (hcorrect hi (by dsimp [hi]; omega)).mpr
    (fun n hn => tail n (by dsimp [hi] at hn; omega))
  have mono (l h : ℕ) (hle : l ≤ h) (hl : test l = true) : test h = true := by
    have hlpos : 0 < l := by
      simp [test] at hl
      exact hl.1
    exact (hcorrect h (by omega)).mpr fun n hn => (hcorrect l hlpos).mp hl n (by omega)
  obtain ⟨hlo, _, hiff⟩ := firstTrue_spec test mono 1 hi (by dsimp [hi]; omega) htestHi
  refine ⟨hlo, ?_, fun B hB => (hiff B hB).symm.trans (hcorrect B hB)⟩
  exact firstTrue_query_bound _ test 1 hi (by
    have hcap := Nat.le_pow_clog (b := 2) (by decide) hi
    dsimp [hi] at *
    omega)

open D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.EffectiveFillPeriod
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FourRowCommonWidthShift
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

/-- The search using exact least ticks finds the earliest stable four-width shift for the cover. -/
theorem rectangle_four_onset {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (hk : (bilateralAxes L R).card ≤ D)
    (M : Finset (Finset (Fin k))) (hM : M.Nonempty) (hm : M.card ≤ 4)
    (hsub : M ⊆ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ M, U ⊆ S) :
    let K := 3 * (bilateralAxes L R).card * denominatorBound ((bilateralAxes L R).card + 1) + 1
    ∃ N : ℕ → ℕ, (∀ w > 0, AttainableBy L R w D (N w) ∧
      ∀ n, AttainableBy L R w D n → N w ≤ n) ∧
      let a := (N 5 : ℤ) - N 1
      let answer := onset (fun w => (N w : ℤ)) K 4 a
      0 < answer.1 ∧ answer.2 ≤ Nat.clog 2 K ∧
      ∀ B > 0, answer.1 ≤ B ↔ ∀ w ≥ B, (N (w + 4) : ℤ) = N w + a := by
  classical
  dsimp only
  obtain ⟨N, hN, a, hOdd, hTail⟩ := common_step_four L R D e hk M hM hm hsub hcover
  let K := 3 * (bilateralAxes L R).card * denominatorBound ((bilateralAxes L R).card + 1) + 1
  have hK : 1 ≤ K := by dsimp [K]; omega
  have ha : a = (N 5 : ℤ) - N 1 := by
    have h := hOdd 0
    norm_num at h
    omega
  obtain ⟨hA, _, _⟩ := rectangle_even_radius L R D 2 e M hM hm (by decide) hsub hcover
  let A := signFamily L R D
  let P := gridLevel A hA
  have hZero : P 0 = 0 := by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := 0))))
    change probeMin A hA t = P 0 at ht
    have hb := probeMin_bound A hA (signFamily_coeff L R D) t
    rw [← ht]
    exact abs_eq_zero.mp (le_antisymm (by simpa using hb) (abs_nonneg _))
  have hTick (r : ℕ) :
      2 * (N (r + 1) : ℤ) = (2 * (D : ℤ) - (bilateralAxes L R).card) * r + 2 * (D : ℤ) + P r := by
    have hn := hN _ (by omega : 0 < r+1)
    have h := least_tick_grid_identity L R D r _ hk hA hn.1 hn.2
    linear_combination h
  have hDiff (r : ℕ) : 2 * ((N (r+1+4) : ℤ) - N (r+1)) =
      (2 * (D : ℤ) - (bilateralAxes L R).card) * 4 + P (r+4) - P r := by
    have h := hTick (r+4)
    rw [show r+4+1 = r+1+4 by omega, Nat.cast_add, mul_add] at h
    linear_combination h - hTick r
  have hGain : 2*a = (2 * (D : ℤ) - (bilateralAxes L R).card) * 4 + P 4 := by
    have h := hDiff 0
    rw [show 0+1+4=5 by decide, show 0+1=1 by decide, Nat.zero_add, hZero, sub_zero] at h
    omega
  have lower (w : ℕ) (hw : 0 < w) : (N w : ℤ) + a ≤ N (w+4) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := 4))))
    change probeMin A hA t = P 4 at ht
    have hb : P r + P 4 ≤ P (r+4) :=
      grid_shift A hA r 4 (P 4) t (fun σ hσ => ht ▸ probeMin_le_dot A hA t hσ)
    have h := hDiff r
    change (N (r+1) : ℤ) + a ≤ N (r+1+4)
    omega
  refine ⟨N, hN, ?_⟩
  rw [← ha]
  simpa only [max_eq_right hK] using
    onset_correct (fun w => (N w : ℤ)) K 4 a (by decide) lower hTail

open D5.S3.Combinatorics.Polycubes.FamilyFillParity

/-- The asymmetric star-and-triple rectangle is stable from width one. -/
theorem star_and_triple_onset :
    (onset (fun w => (tickFormula 3 w : ℤ)) 33 4 21).1 = 1 := by
  let f (w : ℕ) := (tickFormula 3 w : ℤ)
  have step (w : ℕ) (hw : 0 < w) : f (w+4) = f w + 21 := by
    have hp (b : ℕ) (hb : 0 < b) :
        parityLevel 3 (b-1) = 2 * ((b-1)/4 : ℕ) := by
      unfold parityLevel
      split
      · congr 1
        omega
      · rename_i ho
        rw [Nat.even_iff] at ho
        have hx : ¬ b-1 < 3-2 := by omega
        rw [ite_eq_right hx, ite_eq_right (by decide : ¬ Even 3)]
        congr 1
        omega
    have form (b : ℕ) (hb : 0 < b) :
        f b = 7 + 5 * ((b : ℤ)-1) + ((b-1)/4 : ℕ) := by
      dsimp [f, tickFormula]
      rw [hp b hb]
      omega
    rw [form (w+4) (by omega), form w hw]
    omega
  have h := onset_correct f 33 4 21 (by decide)
    (fun w hw => (step w hw).symm.le) (fun w hw => step w (by omega))
  exact Nat.le_antisymm ((h.2.2 1 (by decide)).mpr (fun w hw => step w (by omega))) h.1

end D5.S3.Combinatorics.Polycubes.FillShiftOnsetSearch
