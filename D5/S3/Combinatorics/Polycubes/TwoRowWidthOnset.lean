/- GID: D5/S3/Combinatorics/Polycubes/TwoRowWidthOnset
    generality: I
    mirror-B: D5/B/S3/Combinatorics/Polycubes/TwoRowWidthOnset
    mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
    anchors: []
    utility: none
    digest: Exact width recurrence onset for incomparable two-row covers. -/
import D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
import D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
import D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

open Finset
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
open D5.S3.Combinatorics.Polycubes.MembershipParityFill

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset

private theorem two_row_threshold {k : ℕ} (w : Fin k → ℤ) (hw : ∀ i, 0 ≤ w i) (H : ℤ)
    (A B : Finset (Fin k))
    (hsub : ({A, B} : Finset (Finset (Fin k))) ⊆ (thresholdSigns w H).image posSet)
    (hcover : ∀ S ∈ (thresholdSigns w H).image posSet,
      ∃ U ∈ ({A, B} : Finset (Finset (Fin k))), U ⊆ S) (S : Finset (Fin k)) :
    H ≤ 2 * (∑ i ∈ S, w i) - ∑ i, w i ↔ A ⊆ S ∨ B ⊆ S := by
  have hpos (T : Finset (Fin k)) : posSet (coalSign T) = T := by
    ext i
    by_cases hi : i ∈ T <;> simp [posSet, coalSign, hi]
  constructor
  · intro h
    have hS := mem_image.mpr ⟨coalSign S, (coalSign_threshold w H S).mpr h, hpos S⟩
    obtain ⟨U, hU, hUS⟩ := hcover S hS
    rcases mem_insert.mp hU with rfl | he
    · exact Or.inl hUS
    · simpa only [mem_singleton.mp he] using Or.inr (a := A ⊆ S) hUS
  · intro h
    have hbound {U : Finset (Fin k)} (hU : U ∈ ({A, B} : Finset (Finset (Fin k))))
        (hUS : U ⊆ S) : H ≤ 2 * (∑ i ∈ S, w i) - ∑ i, w i := by
      obtain ⟨s, hs, hUpos⟩ := mem_image.mp (hsub hU)
      obtain ⟨T, hT⟩ := every_coalSign w H hs
      rw [← hT] at hs hUpos
      rw [hpos] at hUpos
      subst T
      have hUbound := (coalSign_threshold w H U).mp hs
      have hsum := sum_le_sum_of_subset_of_nonneg hUS (fun i _ _ => hw i)
      omega
    rcases h with h | h
    · exact hbound (by simp) h
    · exact hbound (by simp) h

private theorem reuse_two_row_odd {d k : ℕ} (L R : Fin d → ℕ) (D h : ℕ)
    (e : Fin k ≃ Axis L R) (hA : (signFamily L R D).Nonempty)
    (S T : Finset (Fin k)) (hST : ¬ S ⊆ T) (hsize : (S \ T).card ≤ (T \ S).card)
    (hsub : ({S, T} : Finset (Finset (Fin k))) ⊆
      (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ U ∈
      (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ V ∈ ({S, T} : Finset (Finset (Fin k))), V ⊆ U) :
    let r : ℤ := 2 * (h : ℤ) + 1
    let b : ℤ := (T \ S).card
    (S \ T).card = 1 ∧
      gridLevel (signFamily L R D) hA (2 * h + 1) =
        (S ∩ T).card * r - (univ \ (S ∪ T)).card - max (b - r) ((1 + b) % 2) := by
  intro r b
  have hgap (i : Fin k) : 0 ≤ (marginGap L R ∘ e) i := abs_nonneg _
  have hF := two_row_threshold (marginGap L R ∘ e) hgap _ S T hsub hcover
  obtain ⟨_, hSign, ha, hp, _⟩ := odd_rectangle_cutoffs L R D h e S T hST hsize hF
  have hsame : hSign = hA := Subsingleton.elim _ _
  rw [hsame] at hp
  have hpar : (b - 1) % 2 = (1 + b) % 2 := by omega
  refine ⟨ha, ?_⟩
  change gridLevel (signFamily L R D) hA (2 * h + 1) =
      (S ∩ T).card * r - (univ \ (S ∪ T)).card - max (b - r) ((b - 1) % 2) at hp
  simpa only [hpar] using hp

open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open D5.S3.Combinatorics.Polycubes.ComplementaryFillShift

private theorem two_row_mask {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Finset ι) (i : ι) :
    mask ({S,T} : Finset (Finset ι)) i =
      if i ∈ S then (if i ∈ T then {S,T} else {S}) else (if i ∈ T then {T} else ∅) := by
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [mask, Finset.filter_insert, Finset.filter_singleton, hs, ht]

private theorem axesAt_two_row_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Finset ι) :
    axesAt ({S,T} : Finset (Finset ι)) {S,T} = S ∩ T := by
  ext i
  simp only [axesAt, mem_filter, mem_univ, true_and, mem_inter]
  constructor
  · intro h
    have hs : S ∈ mask ({S,T} : Finset (Finset ι)) i := by rw [h]; simp
    have ht : T ∈ mask ({S,T} : Finset (Finset ι)) i := by rw [h]; simp
    simpa [mask] using And.intro hs ht
  · rintro ⟨hs, ht⟩
    simp [two_row_mask, hs, ht]

private theorem axesAt_absent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (W : Finset (Finset ι)) (hW : W ∉ groups M) :
    axesAt M W = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact hW (mem_image.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩)

private theorem full_aggregate_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (r : ℕ) (W : Finset (Finset ι)) :
    (high M r W - low M r W) % 2 = 0 := by
  have h : (r : ℤ) - (r : ℤ)%2 = 2 * ((r : ℤ)/2) := by omega
  dsimp [high, low]
  rw [← mul_sub, h, show ((axesAt M W).card : ℤ) * (2 * ((r : ℤ)/2)) =
    ((axesAt M W).card : ℤ) * ((r : ℤ)/2) * 2 by ring]
  omega

private theorem aggregate_lo_le_hi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Finset (Finset ι)) (r : ℕ) (W : Finset (Finset ι)) : low M r W ≤ high M r W := by
  dsimp [low, high]
  apply mul_le_mul_of_nonneg_left
  · omega
  · positivity

private theorem even_grid_by_two_rows {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (hA : (signFamily L R D).Nonempty)
    (S T : Finset (Fin k)) (hr : r % 2 = 0) :
    let M : Finset (Finset (Fin k)) := {S, T}
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ U ∈ F, ∃ V ∈ M, V ⊆ U) →
    gridLevel (signFamily L R D) hA r = (S ∩ T).card * (r : ℤ) := by
  intro M F hsub hcover
  have test (p : ℤ) := rectangle_score_test L R D r e M hA hsub hcover p
  have hlo (W : Finset (Finset (Fin k))) : low M r W = 0 := by simp [low, hr]
  have hcap : high M r M = (S ∩ T).card * (r : ℤ) := by
    dsimp [high, M]
    rw [axesAt_two_row_both]
  have hS : S ∈ M := by simp [M]
  have hT : T ∈ M := by simp [M]
  have hnonneg : 0 ≤ high M r M := by
    simpa only [hlo] using aggregate_lo_le_hi M r M
  rw [← hcap]
  apply le_antisymm
  · obtain ⟨f, hf, hrows⟩ := (test _).mp le_rfl
    have hbounds : (∑ W ∈ groups M, (coefficient S W * f W + coefficient T W * f W)) ≤
        ∑ W ∈ groups M, if W = M then 2 * high M r M else 0 := by
      apply sum_le_sum
      intro W hW
      have hb := hf W hW
      have hlow := hb.1
      have hupper := hb.2.1
      rw [hlo] at hlow
      by_cases hWM : W = M
      · subst W
        simpa [coefficient, hS, hT] using (show f M + f M ≤ 2 * high M r M from by omega)
      · have hsubM : W ⊆ M := by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hW
          exact filter_subset _ _
        have hnot : ¬ (S ∈ W ∧ T ∈ W) := by
          rintro ⟨hSW, hTW⟩
          exact hWM (Subset.antisymm hsubM (by simpa [M, insert_subset_iff] using ⟨hSW, hTW⟩))
        by_cases hSW : S ∈ W <;> by_cases hTW : T ∈ W
        · exact (hnot ⟨hSW, hTW⟩).elim
        · simp [coefficient, hSW, hTW, hWM]
        · simp [coefficient, hSW, hTW, hWM]
        · simpa [coefficient, hSW, hTW, hWM] using (show -f W + -f W ≤ 0 by omega)
    have honly : (∑ W ∈ groups M, if W = M then 2 * high M r M else 0) ≤ 2 * high M r M := by
      by_cases hM : M ∈ groups M
      · rw [sum_eq_single_of_mem _ hM]
        · simp
        · intro W _ hWM
          simp [hWM]
      · have hzero : ∀ W ∈ groups M, W ≠ M := fun W hW hWM => hM (hWM ▸ hW)
        have hs : (∑ W ∈ groups M, if W = M then 2 * high M r M else 0) = 0 :=
          sum_eq_zero (fun W hW => ite_eq_right (hzero W hW))
        rw [hs]
        omega
    rw [sum_add_distrib] at hbounds
    have hSrow := hrows S hS
    have hTrow := hrows T hT
    exact le_of_add_le_add_left (by omega : high M r M + gridLevel (signFamily L R D) hA r ≤
      high M r M + high M r M)
  · let f (W : Finset (Finset (Fin k))) := if W = M then high M r M else 0
    apply (test _).mpr
    refine ⟨f, ?_, ?_⟩
    · intro W _
      by_cases h : W = M
      · subst W
        simpa only [f, ite_eq_left rfl] using
          (show parityOK (low M r M) (high M r M) (high M r M) from
            ⟨aggregate_lo_le_hi M r M, le_rfl, full_aggregate_parity M r M⟩)
      · rw [hlo]
        have hupper := aggregate_lo_le_hi M r W
        rw [hlo] at hupper
        simpa [f, h, parityOK] using hupper
    · intro U hU
      by_cases hM : M ∈ groups M
      · rw [sum_eq_single_of_mem M hM]
        · simp [coefficient, hU, f]
        · intro W _ hWM
          simp [f, hWM]
      · have hzero : high M r M = 0 := by simp [high, axesAt_absent M M hM]
        have hf : ∀ W, f W = 0 := by simp [f, hzero]
        simp [hf, hzero]

private theorem two_cover_score_reuse {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (hA : (signFamily L R D).Nonempty)
    (S T : Finset (Fin k)) (ha : 0 < (S \ T).card)
    (hsize : (S \ T).card ≤ (T \ S).card) :
    let M : Finset (Finset (Fin k)) := {S,T}
    let F := (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ U ∈ F, ∃ V ∈ M, V ⊆ U) →
    let a := ((S \ T).card : ℤ)
    let b := ((T \ S).card : ℤ)
    let c := ((S ∩ T).card : ℤ)
    let n := ((univ \ (S ∪ T)).card : ℤ)
    let ε := ((r % 2 : ℕ) : ℤ)
    gridLevel (signFamily L R D) hA r =
      c * r - n * ε - max (b * ε - a * r) (((a + b) % 2) * ε) := by
  intro M F hsub hcover a b c n ε
  have hnS : ¬ S ⊆ T := by
    intro h
    simp [sdiff_eq_empty_iff_subset.mpr h] at ha
  by_cases hr : r % 2 = 0
  · have hV := even_grid_by_two_rows L R D r e hA S T hr hsub hcover
    have hε : ε = 0 := by
      change ((r % 2 : ℕ) : ℤ) = 0
      exact_mod_cast hr
    have hn : a*r ≥ 0 := by dsimp [a]; positivity
    rw [hV, hε, mul_zero, mul_zero, mul_zero, sub_zero, zero_sub, max_eq_right (by omega)]
    simp [c]
  · have hε : ε = 1 := by dsimp [ε]; omega
    have href : r = 2 * (r / 2) + 1 := by omega
    have hcast : (r : ℤ) = 2 * ((r / 2 : ℕ) : ℤ) + 1 := by exact_mod_cast href
    obtain ⟨ha₁, hv⟩ := reuse_two_row_odd L R D (r / 2) e hA S T hnS hsize hsub hcover
    have haZ : a = 1 := by simp [a, ha₁]
    change gridLevel (signFamily L R D) hA (2 * (r / 2) + 1) =
      c * (2 * ((r / 2 : ℕ) : ℤ) + 1) - n -
        max (b - (2 * ((r / 2 : ℕ) : ℤ) + 1)) ((1 + b) % 2) at hv
    rw [← hcast] at hv
    rw [← href] at hv
    simpa only [hε, haZ, one_mul, mul_one] using hv

private theorem odd_penalty_changes_iff (a b p r q : ℤ) (ha : 0 < a) (hq : 0 < q) :
    max (b-r*a) p = max (b-(r+q)*a) p ↔ b-r*a ≤ p := by
  have hpos : 0 < q*a := mul_pos hq ha
  have hlt : b - (r+q)*a < b-r*a := by nlinarith only [hpos]
  constructor
  · intro h
    by_contra! hbad
    rw [max_eq_left hbad.le] at h
    have hh := max_lt hlt hbad
    omega
  · intro h
    rw [max_eq_right h, max_eq_right (hlt.le.trans h)]

theorem two_cover_even_shift_iff {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R) (hA : (signFamily L R D).Nonempty)
    (hD : (bilateralAxes L R).card ≤ D)
    (S T : Finset (Fin k)) (ha : 0 < (S \ T).card)
    (hsize : (S \ T).card ≤ (T \ S).card)
    (hsub : ({S,T} : Finset (Finset (Fin k))) ⊆
      (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ U ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ V ∈ ({S,T} : Finset (Finset (Fin k))), V ⊆ U)
    (F : ℕ → ℕ) (hF : ∀ w > 0, AttainableBy L R w D (F w) ∧
      ∀ n, AttainableBy L R w D n → F w ≤ n)
    (q r : ℕ) (hq₀ : 0 < q) (hq : Even q) :
    let a := ((S \ T).card : ℤ)
    let b := ((T \ S).card : ℤ)
    let c := ((S ∩ T).card : ℤ)
    let ε := ((r%2 : ℕ) : ℤ)
    let g := ((q/2 : ℕ) : ℤ) * (2*(D : ℤ) - (bilateralAxes L R).card + c)
    (F (r+1+q) : ℤ) = F (r+1) + g ↔ b*ε - a*r ≤ (a+b)%2 * ε := by
  intro a b c ε g
  have hST : S ≠ T := by intro h; subst T; simp at ha
  let n := ((univ \ (S ∪ T)).card : ℤ)
  let p : ℤ := (a+b)%2 * ε
  let P := gridLevel (signFamily L R D) hA
  let k' := ((bilateralAxes L R).card : ℤ)
  have hq2 : q = 2*(q/2) := by obtain ⟨j,hj⟩ := hq; omega
  have hqZ : (q : ℤ) = 2 * ((q/2 : ℕ) : ℤ) := by exact_mod_cast hq2
  have hrq : (r+q)%2 = r%2 := by omega
  have h₀ := two_cover_score_reuse L R D r e hA S T ha hsize hsub hcover
  have h₁ := two_cover_score_reuse L R D (r+q) e hA S T ha hsize hsub hcover
  change P r = c*r - n*ε - max (b*ε - a*r) p at h₀
  change P (r+q) = c*(r+q : ℕ) - n*((r+q)%2 : ℕ) -
    max (b*((r+q)%2 : ℕ) - a*(r+q : ℕ)) (((a+b)%2)*((r+q)%2 : ℕ)) at h₁
  rw [hrq] at h₁
  change P (r+q) = c*(r+q : ℕ) - n*ε - max (b*ε - a*(r+q : ℕ)) p at h₁
  have ht₀ := least_tick_grid_identity L R D r _ hD hA (hF _ (by omega)).1 (hF _ (by omega)).2
  have ht₁ := least_tick_grid_identity L R D (r+q) _ hD hA (hF _ (by omega)).1 (hF _ (by omega)).2
  rw [show r+q+1 = r+1+q by omega] at ht₁
  change 2*(F (r+1+q) : ℤ) = 2*((r+q : ℕ)+1 : ℤ)*D - k' * (r+q : ℕ) +
    P (r+q) at ht₁
  change 2*(F (r+1) : ℤ) = 2*((r : ℤ)+1)*D - k'*r + P r at ht₀
  have balan : 2*(F (r+1+q) : ℤ) - 2*(F (r+1) : ℤ) - 2*g =
      max (b*ε - a*r) p - max (b*ε - a*((r:ℤ)+q)) p := by
    rw [ht₁,ht₀,h₁,h₀]
    dsimp only [g]
    simp only [Nat.cast_add]
    rw [hqZ]
    ring
  have ha₀ : 0 < a := by dsimp only [a]; exact_mod_cast ha
  have hq₀Z : 0 < (q:ℤ) := by exact_mod_cast hq₀
  have hIff : (max (b*ε-a*r) p = max (b*ε-a*((r:ℤ)+q)) p) ↔ b*ε-a*r ≤ p := by
    simpa only [mul_comm (r:ℤ) a, mul_comm ((r:ℤ)+q) a] using
      (odd_penalty_changes_iff a (b*ε) p r q ha₀ hq₀Z)
  change _ ↔ b*ε-a*r ≤ p
  constructor
  · intro he
    rw [he] at balan
    have heq : max (b*ε-a*r) p = max (b*ε-a*((r:ℤ)+q)) p := by linarith only [balan]
    exact hIff.mp heq
  · intro he
    have heq := hIff.mpr he
    linarith only [balan,heq]



open Finset
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe


private theorem least_cutoff_iff (m K : ℕ) (hm : 0 < m) (hK : 0 < K) :
    (∀ r : ℕ, K ≤ r + 1 → r % 2 = 0 ∨ (m : ℤ) ≤ (r : ℤ) + ((m + 1) % 2 : ℕ)) ↔
      m - (m + 1) % 2 ≤ K := by
  constructor
  · intro h
    by_contra! hlt
    let r := m - (m + 1) % 2 - 2
    have hr : K ≤ r + 1 := by dsimp [r]; omega
    have hodd : r % 2 = 1 := by dsimp [r]; omega
    have hbad : (r : ℤ) + ((m + 1) % 2 : ℕ) < m := by dsimp [r]; omega
    rcases h r hr with he | he <;> omega
  · intro h r hr
    by_cases he : r % 2 = 0
    · exact Or.inl he
    · exact Or.inr (by omega)

theorem two_row_exact_width_onset {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R)
    (S T : Finset (Fin k)) (ha : 0 < (S \ T).card)
    (hsize : (S \ T).card ≤ (T \ S).card)
    (hsub : ({S,T} : Finset (Finset (Fin k))) ⊆
      (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet)
    (hcover : ∀ U ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (D : ℤ) - baseCapacity L R)).image posSet,
      ∃ V ∈ ({S,T} : Finset (Finset (Fin k))), V ⊆ U)
    (F : ℕ → ℕ) (hF : ∀ w > 0, AttainableBy L R w D (F w) ∧
      ∀ n, AttainableBy L R w D n → F w ≤ n)
    (q K : ℕ) (hq₀ : 0 < q) (hq : Even q) (hK : 0 < K) :
    let m := (T \ S).card
    (∃ g : ℤ, ∀ w ≥ K, (F (w + q) : ℤ) = F w + g) ↔ m - (m + 1) % 2 ≤ K := by
  intro m
  have hnS : ¬ S ⊆ T := by
    intro h
    simp [sdiff_eq_empty_iff_subset.mpr h] at ha
  have hgap (i : Fin k) : 0 ≤ (marginGap L R ∘ e) i := abs_nonneg _
  have hthreshold := two_row_threshold (marginGap L R ∘ e) hgap _ S T hsub hcover
  obtain ⟨hD, hA, ha₁, _⟩ := odd_rectangle_cutoffs L R D 0 e S T hnS hsize hthreshold
  have hm : 0 < m := ha.trans_le hsize
  let gain : ℤ := ((q/2 : ℕ) : ℤ) * (2 * (D : ℤ) - (bilateralAxes L R).card + (S ∩ T).card)
  have htest (r : ℕ) :
      (F (r + 1 + q) : ℤ) = F (r + 1) + gain ↔
        r % 2 = 0 ∨ (m : ℤ) ≤ (r : ℤ) + ((m + 1) % 2 : ℕ) := by
    have h := two_cover_even_shift_iff L R D e hA hD.le S T ha hsize hsub hcover F hF q r hq₀ hq
    change ((F (r + 1 + q) : ℤ) = F (r + 1) + gain ↔
      (m : ℤ) * ((r % 2 : ℕ) : ℤ) - ((S \ T).card : ℤ) * r ≤
      (((S \ T).card : ℤ) + m) % 2 * ((r % 2 : ℕ) : ℤ)) at h
    rw [h, ha₁]
    have hpar : (((1 : ℕ) : ℤ) + m) % 2 = ((m + 1) % 2 : ℕ) := by omega
    rw [hpar]
    rcases Nat.mod_two_eq_zero_or_one r with he | ho
    · simp only [he, Nat.cast_zero, mul_zero, zero_sub, Nat.cast_one, one_mul, true_or,
        neg_nonpos, Nat.cast_nonneg]
    · simp only [ho, Nat.cast_one, mul_one, one_mul, one_ne_zero, false_or]
      omega
  rw [← least_cutoff_iff m K hm hK]
  constructor
  · rintro ⟨g, hg⟩ r hr
    have hw : K ≤ 2 * K + 1 := by omega
    have hreference := (htest (2 * K)).mpr (Or.inl (by omega))
    have heq : g = gain := by
      have hgiven := hg (2 * K + 1) hw
      omega
    apply (htest r).mp
    simpa only [heq] using hg (r + 1) hr
  · intro h
    refine ⟨gain, fun w hw => ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    exact (htest r).mpr (h r hw)

end D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset
