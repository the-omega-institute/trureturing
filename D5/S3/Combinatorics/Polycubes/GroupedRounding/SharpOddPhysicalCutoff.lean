/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SharpOddPhysicalCutoff
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SharpOddPhysicalCutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For odd axis counts at least seven, the least physical cutoff is twice the count minus eight. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPriceEnvelope
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff
import D5.S3.Combinatorics.Polycubes.GroupedRounding.AxisCountCutoff
import Batteries.Tactic.OpenPrivate

/-! Read the real and grid price profiles in the same physical quotient.
A common minimum slope across the three envelopes preserves the floor gap. -/

open Finset D5.S3.Combinatorics.Polycubes.GroupedRounding.OddPriceEnvelope
namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOddPhysicalCutoff

open D5.S3.Combinatorics.Polycubes
open IntervalRowFiber IntervalGroupedScore MembershipParityFill
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.OneExceptionOptima
open GroupedRounding.SevenAxisCutoffDetails.SevenCatalog
open GroupedRounding.SevenAxisCutoffDetails.SevenExactGap
open GroupedRounding.SixAxisEndpointArithmetic.Certificate
open GroupedRounding.SharpOneExceptionPriceEnvelope
open private part_sizes exceptional_positive rowClass class_inside class_antichain cross_not_subset
  classes_nonempty rowLoss rowLoss_le residueDebit picked_pair_cost layer_parity NatPrices
  NatPrices.toInt NatPrices.lines NatPrices.a NatPrices.b NatPrices.c
  NatPrices.da NatPrices.db NatPrices.dc ProfileFit ProfileFit.low ProfileFit.mid ProfileFit.high
  profile_exists common_slopes real_affine_readout from
    D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpEvenPhysicalCutoff

variable {k m : ℕ}

private theorem odd_price_parity {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {e : ℤ} {p : NatPrices} (fit : ProfileFit M rows ex (some e) p)
    (dim : k % 2 = 1) (r : ℤ) (odd : r % 2 = 1) :
    let s := ((axesAt M ex.val).card : ℤ)
    (((NatPrices.a p) : ℤ) * r - (NatPrices.da p) - s) % 2 = 1 ∧
    (((NatPrices.b p) : ℤ) * r - (NatPrices.db p)) % 2 = 1 ∧
    (((NatPrices.c p) : ℤ) * r - (NatPrices.dc p) + s) % 2 = 1 := by
  intro s
  have total := part_sizes M ex
  have lo := layer_parity e (NatPrices.a p) (NatPrices.da p) (ProfileFit.low fit) r odd
  have hi := layer_parity e (NatPrices.c p) (NatPrices.dc p) (ProfileFit.high fit) r odd
  have mix := layer_parity e (NatPrices.b p) (NatPrices.db p) (ProfileFit.mid fit) r odd
  simp only [Bool.false_eq_true, ite_true, ite_false, add_zero] at lo hi mix
  dsimp only [s]
  omega

private theorem odd_profile_quotient_tail
    {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} {layer : Option ℤ} {p : NatPrices}
    (fit : ProfileFit M rows ex layer p) (dim : k % 2 = 1) (big : 5 ≤ k)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin k))))
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex) :
    let s : ℤ := (axesAt M ex.val).card
    let keep := active (rowClass M rows ex false) (rowClass M rows ex true)
    ∃ i : Fin 4, keep i ∧ (∀ j, keep j → slopes (NatPrices.toInt p) s i ≤ slopes (NatPrices.toInt p) s j) ∧
      ∀ r, max (k : ℤ) (2 * (k : ℤ) - 7) ≤ r → r % 2 = 1 →
        quotient (affineMin (NatPrices.toInt p) s r) = quotient (slopes (NatPrices.toInt p) s i * r - deficits (NatPrices.toInt p) s i) := by
  intro s keep
  have total := part_sizes M ex
  have pos := exceptional_positive M ex
  refine active_quotient_minimum (NatPrices.toInt p) s _ keep trivial ?_ ?_
  · intro r large odd i j h₁ h₂ slope
    apply odd_active_order (fun _ h => class_inside h) (fun _ h => class_inside h)
      (class_antichain anti false) (class_antichain anti true) (cross_not_subset anti)
      _ _ (fun a _ => rowLoss_le _ _ _ a) (fun a _ => rowLoss_le _ _ _ a)
      (NatPrices.a p) (NatPrices.b p) (NatPrices.c p) (NatPrices.da p) (NatPrices.db p) (NatPrices.dc p) _ k total pos big (ProfileFit.low fit) (ProfileFit.mid fit) (ProfileFit.high fit)
      r (by omega) (by omega) odd ?_ i j h₁ h₂ slope
    cases layer with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some e =>
      obtain ⟨lo,mid,hi⟩ := odd_price_parity fit dim r odd
      have product : (s*r) % 2 = s % 2 := by rw [Int.mul_emod, odd, mul_one, Int.emod_emod]
      have two (t : Fin 4) (diag : t ≠ 3) : (value (NatPrices.toInt p) s r t - 2) % 4 = 0 := by
        fin_cases t
        · change (2 * ((NatPrices.b p) : ℤ) * r - 2 * (NatPrices.db p) - 2) % 4 = 0
          rw [mul_assoc, ← mul_sub]
          omega
        · change (2 * ((NatPrices.a p) : ℤ) * r - 2 * (((NatPrices.da p) : ℤ) + s) - 2) % 4 = 0
          rw [mul_assoc, ← mul_sub]
          omega
        · change (2 * (((NatPrices.c p) : ℤ) + s) * r - 2 * (NatPrices.dc p) - 2) % 4 = 0
          rw [mul_assoc, ← mul_sub, add_mul]
          omega
        · exact (diag rfl).elim
      right
      refine ⟨?_,two⟩
      intro t
      by_cases eq : t = 3
      · subst t
        have hm : (((NatPrices.a p) : ℤ) + (NatPrices.c p)) * r - (((NatPrices.da p) : ℤ) + (NatPrices.dc p)) =
            (((NatPrices.a p) : ℤ) * r - (NatPrices.da p) - s) + (((NatPrices.c p) : ℤ) * r - (NatPrices.dc p) + s) := by ring
        change ((((NatPrices.a p) : ℤ) + (NatPrices.c p)) * r - (((NatPrices.da p) : ℤ) + (NatPrices.dc p))) % 2 = 0
        rw [hm, Int.add_emod, lo, hi]
        decide
      · have div := two t eq
        change (value (NatPrices.toInt p) s r t - 2) % 4 = 0 at div
        change value (NatPrices.toInt p) s r t % 2 = 0
        omega
  · intro r large _ i unused
    apply quotient_mono
    exact inactive_dominated (classes_nonempty varies false) (classes_nonempty varies true)
      (fun _ h => class_inside h) (fun _ h => class_inside h) (cross_not_subset anti)
      _ _ (fun a _ => rowLoss_le _ _ _ a) (fun a _ => rowLoss_le _ _ _ a)
      (NatPrices.a p) (NatPrices.b p) (NatPrices.c p) (NatPrices.da p) (NatPrices.db p) (NatPrices.dc p) _ pos (ProfileFit.low fit) (ProfileFit.mid fit) (ProfileFit.high fit) r (by omega) i unused

private def oddLines (p : NatPrices) (side : Fin 3) : ℤ × ℤ :=
  (((NatPrices.lines p) side).1, ((NatPrices.lines p) side).2 - 1)

private theorem odd_grid_affine_readout {M : Finset (Finset (Fin k))}
    {rows : Fin (m + 1) → ↥M} {ex : ↥(groups M)} {ps : Fin 2 → NatPrices}
    (fits : ∀ e : Fin 2, ProfileFit M rows ex (some (e.val : ℤ)) (ps e))
    (dim : k % 2 = 1) (r : ℕ) (odd : r % 2 = 1) (e : Fin 2) :
    let s := ((axesAt M ex.val).card : ℤ)
    leastBound (profileGrid s (fun i => oddLines (ps i)) r e) / 2 =
      quotient (affineMin (NatPrices.toInt (ps e)) s r) := by
  intro s
  let p := ps e
  have divEq : (r : ℤ) = 2 * ((r / 2 : ℕ) : ℤ) + 1 := by omega
  have parity := odd_price_parity (fits e) dim r (by omega)
  let B := value (NatPrices.toInt p) s r
  have h (i : Fin 4) : 2 * profileGrid s (fun j => oddLines (ps j)) r e i = B i - 2 := by
    fin_cases i <;> dsimp [profileGrid, gridBounds, priceAt, oddLines, NatPrices.lines,
      B, value, slopes, deficits, NatPrices.toInt, p]
    · ring_nf at parity ⊢
      omega
    · ring_nf at parity ⊢
      omega
    · have cap : (s * (r : ℤ)) = 2 * (s * ((r / 2 : ℕ) : ℤ)) + s := by
        calc
          _ = s * (2 * ((r / 2 : ℕ) : ℤ) + 1) := congrArg (s * ·) divEq
          _ = _ := by ring
      push_cast at cap
      ring_nf at cap parity ⊢
      omega
    · ring_nf at parity ⊢
      omega
  obtain ⟨i, _, best⟩ := Finset.exists_min_image Finset.univ B
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  have leAll (j : Fin 4) : B i ≤ B j := best j (Finset.mem_univ j)
  have gridMin : IsLeast (Set.range (profileGrid s (fun j => oddLines (ps j)) r e))
      (profileGrid s (fun j => oddLines (ps j)) r e i) := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    have le := leAll j
    have hi := h i
    have hj := h j
    omega
  rw [(leastBound_spec _).unique gridMin, affineMin, minimum_is_value _ i leAll, quotient, ← h i]
  omega

private theorem odd_sharp_profile_step {M : Finset (Finset (Fin k))} {rows : Fin (m + 1) → ↥M}
    {ex : ↥(groups M)} (p : NatPrices) (ps : Fin 2 → NatPrices)
    (real : ProfileFit M rows ex none p)
    (grid : ∀ e : Fin 2, ProfileFit M rows ex (some (e.val : ℤ)) (ps e))
    (dim : k % 2 = 1) (big : 5 ≤ k)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin k))))
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (r : ℕ) (large : max (k : ℤ) (2 * (k : ℤ) - 7) ≤ r) (odd : r % 2 = 1) :
    let s := ((axesAt M ex.val).card : ℤ)
    profileGap s (NatPrices.lines p) (fun e => oddLines (ps e)) (r + 4) =
      profileGap s (NatPrices.lines p) (fun e => oddLines (ps e)) r := by
  intro s
  obtain ⟨i, keep, minimum, first⟩ := odd_profile_quotient_tail real dim big anti varies
  choose j kept minima rest using fun e => odd_profile_quotient_tail (grid e) dim big anti varies
  have eqs (e : Fin 2) : slopes (NatPrices.toInt (ps e)) s (j e) = slopes (NatPrices.toInt p) s i := by
    apply le_antisymm
    · have left := minima e i keep
      change slopes (NatPrices.toInt (ps e)) s (j e) ≤ slopes (NatPrices.toInt (ps e)) s i at left
      simpa only [common_slopes (grid e) real s] using left
    · have right := minimum (j e) (kept e)
      change slopes (NatPrices.toInt p) s i ≤ slopes (NatPrices.toInt p) s (j e) at right
      simpa only [common_slopes (grid e) real s] using right
  have conv (x y : ℤ) : (x - 4*y - 2)/4 = quotient x - y := by unfold quotient; omega
  have pattern (t : ℕ) (ht : max (k : ℤ) (2 * (k : ℤ) - 7) ≤ t) (ot : t % 2 = 1) :
      profileGap s (NatPrices.lines p) (fun e => oddLines (ps e)) t =
      quotient (slopes (NatPrices.toInt p) s i * t - deficits (NatPrices.toInt p) s i) -
        max (quotient (slopes (NatPrices.toInt p) s i * t - deficits (NatPrices.toInt (ps 0)) s (j 0)))
            (quotient (slopes (NatPrices.toInt p) s i * t - deficits (NatPrices.toInt (ps 1)) s (j 1))) := by
    unfold profileGap gridMaximum
    rw [conv, real_affine_readout, odd_grid_affine_readout grid dim t ot,
      odd_grid_affine_readout grid dim t ot, first _ ht (by omega),
      rest 0 _ ht (by omega), rest 1 _ ht (by omega), eqs 0, eqs 1]
  rw [pattern _ (by omega) (by omega), pattern _ large odd, Nat.cast_add, Nat.cast_ofNat]
  let a := slopes (NatPrices.toInt p) s i
  have divStep (b : ℤ) : quotient (a * ((r : ℤ) + 4) - b) = quotient (a * r - b) + a := by
    unfold quotient
    rw [mul_add]
    omega
  change quotient (a * ((r : ℤ) + 4) - _) -
    max (quotient (a*(r+4)-_)) (quotient (a*(r+4)-_)) = _
  rw [divStep, divStep, divStep, max_add_add_right]
  ring

set_option maxHeartbeats 1500000 in
private theorem sharp_odd_physical_cutoff (k : ℕ) (dimension : k % 2 = 1) (big : 5 ≤ k) :
    PhysicalCutoff k (max (k - 1) (2 * k - 8)) := by
  apply (GroupedRounding.MinimalCoverCutoff.cutoff_window_minimal_rows k _).2
  intro M m rows ex anti _ _ _ bij regular varies r lower _ odd
  obtain ⟨p, real⟩ := profile_exists varies none
  choose ps grid using fun e : Fin 2 => profile_exists varies (some (e.val : ℤ))
  have exactGap (t : ℕ) (large : k ≤ t) (ot : t % 2 = 1) :
      floorGap M rows t =
        profileGap (axesAt M ex.val).card (NatPrices.lines p) (fun e => oddLines (ps e)) t := by
    apply odd_gap_from_prices dimension M rows t ot bij.surjective ex regular varies _ rfl
    · intro i
      fin_cases i
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, sub_eq_add_neg] using
          picked_pair_cost none _ _ (ProfileFit.low real) t large
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, sub_eq_add_neg] using
          picked_pair_cost none _ _ (ProfileFit.mid real) t large
      · simpa [NatPrices.lines, sides, priceAt, residueDebit, sub_eq_add_neg] using
          picked_pair_cost none _ _ (ProfileFit.high real) t large
    · intro e i
      have bridge (n d : ℕ) (a b : Bool)
          (sel : PairMinimum (SevenAxisCutoffDetails.SevenRegularPrice.regularAxes M ex)
            (rowClass M rows ex a) (rowClass M rows ex b)
            (rowLoss (axesAt M ex.val).card (some (e.val : ℤ)) a)
            (rowLoss (axesAt M ex.val).card (some (e.val : ℤ)) b) n d) :
          IsLeast (pairCostsWithBits (fun i j => (SevenAxisCutoffDetails.SevenExactGap.OddAxisRowParityProbe.oddGridPrice M rows t ex (e.val : ℤ) i j : ℝ))
            (fun i => groupMember rows i ex) a b) ((((n : ℤ) * t - d - 1) : ℤ) : ℝ) := by
        have chosen := picked_pair_cost (some (e.val : ℤ)) n d sel t large
        constructor
        · obtain ⟨i,j,hi,hj,heq⟩ := chosen.1
          refine ⟨i,j,hi,hj,?_⟩
          simp only [residueDebit] at heq
          simp only [SevenAxisCutoffDetails.SevenExactGap.OddAxisRowParityProbe.oddGridPrice, sub_sub, Int.cast_sub]
          push_cast at heq ⊢

          linarith
        · rintro _ ⟨i,j,hi,hj,rfl⟩
          have le := chosen.2 ⟨i,j,hi,hj,rfl⟩
          simp only [residueDebit] at le
          simp only [SevenAxisCutoffDetails.SevenExactGap.OddAxisRowParityProbe.oddGridPrice, sub_sub, Int.cast_sub] at le ⊢
          push_cast at le ⊢

          linarith
      fin_cases i
      · simpa [oddLines, NatPrices.lines, sides, priceAt, sub_eq_add_neg, add_assoc] using
          bridge _ _ false false (ProfileFit.low (grid e))
      · simpa [oddLines, NatPrices.lines, sides, priceAt, sub_eq_add_neg, add_assoc] using
          bridge _ _ false true (ProfileFit.mid (grid e))
      · simpa [oddLines, NatPrices.lines, sides, priceAt, sub_eq_add_neg, add_assoc] using
          bridge _ _ true true (ProfileFit.high (grid e))
  rw [exactGap (r+4) (by omega) (by omega), exactGap r (by omega) odd]
  exact odd_sharp_profile_step p ps real grid dimension big anti varies r (by omega) odd

open GroupedRounding.AxisCountCutoff GroupedRounding.EvenAxisCutoffLowerBound

theorem sharp_odd_least_cutoff (k : ℕ) (odd : k % 2 = 1) (big : 7 ≤ k) :
    IsLeast {c : ℕ | PhysicalCutoff k c} (2 * k - 8) := by
  have bound := sharp_odd_physical_cutoff k odd (by omega)
  rw [max_eq_right (by omega : k - 1 ≤ 2*k-8)] at bound
  refine ⟨bound, ?_⟩
  intro c hc
  have axes : k - 5 + 4 + 1 = k := by omega
  have prev := physical_cutoff_of_succ (k-5+4) c (axes.symm ▸ hc)
  have lower := physical_cutoff_lower_bound (k-5) (by omega) (by omega) c prev
  change 2 * k - 8 ≤ c
  omega

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SharpOddPhysicalCutoff
