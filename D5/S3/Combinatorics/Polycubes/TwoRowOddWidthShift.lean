/- GID: D5/S3/Combinatorics/Polycubes/TwoRowOddWidthShift
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/TwoRowOddWidthShift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact odd-width shift criteria for incomparable two-row covers. -/
import D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset

/-! The two residue classes of the least tick determine every odd width shift. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift

private theorem stabilized_ticks
    (F : ℕ → ℕ) (m d : ℕ) (base slope : ℤ)
    (hscore : ∀ r : ℕ, 2 * (F (r + 1) : ℤ) =
      base + slope * r - (d : ℤ) * ((r % 2 : ℕ) : ℤ) -
        max ((m : ℤ) * ((r % 2 : ℕ) : ℤ) - r)
          ((((m + 1) % 2 : ℕ) : ℤ) * ((r % 2 : ℕ) : ℤ)))
    (r : ℕ) (hr : m - (m + 1) % 2 ≤ r + 1) :
    2 * (F (r + 1) : ℤ) = base + slope * r -
      ((d : ℤ) + (((m + 1) % 2 : ℕ) : ℤ)) * ((r % 2 : ℕ) : ℤ) := by
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · rw [hscore, he]
    simp
  · rw [hscore, ho]
    have hbound : (m : ℤ) - (r : ℤ) ≤ (((m + 1) % 2 : ℕ) : ℤ) := by omega
    simp only [Nat.cast_one, mul_one, max_eq_right hbound]
    ring

private theorem stabilized_shift_difference
    (F : ℕ → ℕ) (K : ℕ) (base slope loss : ℤ)
    (htail : ∀ r : ℕ, K ≤ r + 1 →
      2 * (F (r + 1) : ℤ) = base + slope * r - loss * ((r % 2 : ℕ) : ℤ))
    (r q : ℕ) (hr : K ≤ r + 1) :
    2 * ((F (r + 1 + q) : ℤ) - F (r + 1)) =
      slope * q + loss * (((r % 2 : ℕ) : ℤ) - (((r + q) % 2 : ℕ) : ℤ)) := by
  have first := htail r hr
  have second := htail (r + q) (by omega)
  rw [show r + q + 1 = r + 1 + q by omega] at second
  calc
    _ = 2 * (F (r + 1 + q) : ℤ) - 2 * (F (r + 1) : ℤ) := by ring
    _ = _ := by rw [second, first]; simp only [Nat.cast_add]; ring

private theorem odd_shift_from_two_row_score
    (F : ℕ → ℕ) (m d : ℕ) (base slope : ℤ)
    (hscore : ∀ r : ℕ, 2 * (F (r + 1) : ℤ) =
      base + slope * r - (d : ℤ) * ((r % 2 : ℕ) : ℤ) -
        max ((m : ℤ) * ((r % 2 : ℕ) : ℤ) - r)
          ((((m + 1) % 2 : ℕ) : ℤ) * ((r % 2 : ℕ) : ℤ)))
    (evenOnset : ∀ q K : ℕ, 0 < q → Even q → 0 < K →
      ((∃ g : ℤ, ∀ w ≥ K, (F (w + q) : ℤ) = F w + g) ↔ m - (m + 1) % 2 ≤ K))
    (q K : ℕ) (g : ℤ) (hq : Odd q) (hK : 0 < K) :
    (∀ w ≥ K, (F (w + q) : ℤ) = F w + g) ↔
      d = 0 ∧ Odd m ∧ m ≤ K ∧ 2 * g = slope * q := by
  let cutoff := m - (m + 1) % 2
  let loss : ℤ := (d : ℤ) + (((m + 1) % 2 : ℕ) : ℤ)
  have htail := stabilized_ticks F m d base slope hscore
  have hdiff := stabilized_shift_difference F cutoff base slope loss htail
  constructor
  · intro h
    have hdouble : ∀ w ≥ K, (F (w + (q + q)) : ℤ) = F w + (g + g) := by
      intro w hw
      rw [← Nat.add_assoc, h (w + q) (by omega), h w hw]
      ring
    have hcut := (evenOnset (q + q) K (by obtain ⟨j,hj⟩ := hq; omega)
      ⟨q, rfl⟩ hK).mp ⟨g + g, hdouble⟩
    let r := 2 * (m + K)
    have hr : K ≤ r + 1 := by omega
    have hpar := Nat.odd_iff.mp hq
    have he : r % 2 = 0 := by omega
    have ho : (r + 1) % 2 = 1 := by omega
    have hqe : (r + q) % 2 = 1 := by omega
    have hqo : ((r + 1) + q) % 2 = 0 := by omega
    have h₀ := hdiff r q (by omega)
    have h₁ := hdiff (r + 1) q (by omega)
    rw [he, hqe, h (r + 1) hr] at h₀
    rw [ho, hqo, h (r + 1 + 1) (by omega)] at h₁
    norm_num at h₀ h₁
    have hl : loss = 0 := by linarith only [h₀, h₁]
    have hd : d = 0 := by dsimp [loss] at hl; omega
    have hm : m % 2 = 1 := by dsimp [loss] at hl; omega
    exact ⟨hd, Nat.odd_iff.mpr hm, by omega, by linarith only [h₀, h₁]⟩
  · rintro ⟨hd, hm, hcut, hg⟩ w hw
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
    have hp : (m + 1) % 2 = 0 := by
      have hm' := Nat.odd_iff.mp hm
      omega
    have hl : loss = 0 := by simp [loss, hd, hp]
    have h := hdiff r q (by dsimp [cutoff]; omega)
    rw [hl, zero_mul, add_zero, ← hg] at h
    linarith only [h]

open Finset
open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OddClassBoundaryFill
open D5.S3.Combinatorics.Polycubes.ComplementaryFillShift
open D5.S3.Combinatorics.Polycubes.TwoRowWidthOnset

/-- In a fixed whole-block rectangle with two incomparable minimal feasible
positive sets, the odd-step classification is determined by the stabilized
difference of the odd and even tick branches. -/
theorem two_row_odd_width_shift_iff {d k : ℕ} (L R : Fin d → ℕ) (D : ℕ)
    (e : Fin k ≃ Axis L R)
    (S T : Finset (Fin k)) (ha : ¬ S ⊆ T)
    (hsize : (S \ T).card ≤ (T \ S).card)
    (hcover : ∀ U, 2 * (D : ℤ) - baseCapacity L R ≤
        2 * (∑ i ∈ U, marginGap L R (e i)) - ∑ i, marginGap L R (e i) ↔
      S ⊆ U ∨ T ⊆ U)
    (F : ℕ → ℕ) (hF : ∀ w > 0, AttainableBy L R w D (F w) ∧
      ∀ n, AttainableBy L R w D n → F w ≤ n)
    (q K : ℕ) (g : ℤ) (hq : Odd q) (hK : 0 < K) :
    let m := (T \ S).card
    let n := (univ \ (S ∪ T)).card
    let slope := 2 * (D : ℤ) - (bilateralAxes L R).card + (S ∩ T).card
    (∀ w ≥ K, (F (w + q) : ℤ) = F w + g) ↔
      n = 0 ∧ Odd m ∧ m ≤ K ∧ 2 * g = slope * q := by
  classical
  intro m n slope
  let w := marginGap L R ∘ e
  let H := 2 * (D : ℤ) - baseCapacity L R
  let rows := (thresholdSigns w H).image posSet
  have hsupport (U : Finset (Fin k)) : posSet (coalSign U) = U := by
    ext i
    by_cases hi : i ∈ U <;> simp [posSet, coalSign, hi]
  have hrows (U : Finset (Fin k)) : U ∈ rows ↔ S ⊆ U ∨ T ⊆ U := by
    constructor
    · intro h
      obtain ⟨s, hs, rfl⟩ := mem_image.mp h
      obtain ⟨V, rfl⟩ := every_coalSign w H hs
      rw [hsupport]
      exact (hcover V).mp ((coalSign_threshold w H V).mp hs)
    · intro h
      exact mem_image.mpr ⟨coalSign U, (coalSign_threshold w H U).mpr ((hcover U).mpr h), hsupport U⟩
  have hsub : ({S,T} : Finset (Finset (Fin k))) ⊆ rows := by
    intro U hU
    rcases mem_insert.mp hU with rfl | h
    · exact (hrows _).mpr (Or.inl Subset.rfl)
    · rw [mem_singleton.mp h]
      exact (hrows _).mpr (Or.inr Subset.rfl)
  have hall : ∀ U ∈ rows, ∃ V ∈ ({S,T} : Finset (Finset (Fin k))), V ⊆ U := by
    intro U hU
    rcases (hrows U).mp hU with h | h
    · exact ⟨S, by simp, h⟩
    · exact ⟨T, by simp, h⟩
  obtain ⟨hD, hA, ha₁, _⟩ := odd_rectangle_cutoffs L R D 0 e S T ha hsize hcover
  have ha₀ : 0 < (S \ T).card := by omega
  have hTick (r : ℕ) := least_tick_grid_identity L R D r _ hD.le hA
    (hF _ (by omega)).1 (hF _ (by omega)).2
  have hzero : gridLevel (signFamily L R D) hA 0 = 0 := by
    let A := signFamily L R D
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (probeMin A hA (r := 0))))
    change probeMin A hA t = gridLevel A hA 0 at ht
    have hb := probeMin_bound A hA (signFamily_coeff L R D) t
    rw [← ht]
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    simpa using hb
  have heven (j : ℕ) : 2 * (F (2 * j + 1) : ℤ) = 2 * (D : ℤ) + slope * (2 * (j : ℤ)) := by
    induction j with
    | zero =>
      simpa [hzero] using hTick 0
    | succ j ih =>
      have hi := (two_cover_even_shift_iff L R D e hA hD.le S T ha₀ hsize
        hsub hall F hF 2 (2*j) (by decide) (by decide)).mpr (by simp; positivity)
      norm_num at hi
      change (F (2 * j + 1 + 2) : ℤ) = F (2 * j + 1) + slope at hi
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, hi]
      push_cast
      linarith only [ih]
  have hscore (r : ℕ) :
      2 * (F (r + 1) : ℤ) =
        2 * (D : ℤ) + slope * r - (n : ℤ) * ((r % 2 : ℕ) : ℤ) -
          max ((m : ℤ) * ((r % 2 : ℕ) : ℤ) - r)
            ((((m + 1) % 2 : ℕ) : ℤ) * ((r % 2 : ℕ) : ℤ)) := by
    rcases Nat.mod_two_eq_zero_or_one r with hz | ho
    · have hrepr : r = 2 * (r / 2) := by omega
      have h := heven (r / 2)
      simp only [hz, Nat.cast_zero, mul_zero, zero_sub, sub_zero]
      rw [max_eq_right (by omega), sub_zero]
      rw [show 2 * ((r / 2 : ℕ) : ℤ) = (r : ℤ) by omega] at h
      rwa [← hrepr] at h
    · have hrepr : r = 2 * (r / 2) + 1 := by omega
      obtain ⟨_, hA', _, hs, _⟩ := odd_rectangle_cutoffs L R D (r / 2) e S T ha hsize hcover
      have hsame : hA' = hA := Subsingleton.elim _ _
      rw [hsame, ← hrepr] at hs
      change gridLevel (signFamily L R D) hA r =
        ((S ∩ T).card : ℤ) * (2 * (((r / 2 : ℕ)) : ℤ) + 1) - n -
          max ((m : ℤ) - (2 * (((r / 2 : ℕ)) : ℤ) + 1)) (((m : ℤ) - 1) % 2) at hs
      rw [show 2 * (((r / 2 : ℕ)) : ℤ) + 1 = (r : ℤ) by omega,
        show (((m : ℤ) - 1) % 2) = (((m + 1) % 2 : ℕ) : ℤ) by omega] at hs
      rw [hTick, hs, ho]
      dsimp only [slope]
      simp only [Nat.cast_one, mul_one]
      ring
  exact odd_shift_from_two_row_score F m n (2 * (D : ℤ)) slope hscore
    (fun j B hj₀ hj hB =>
      two_row_exact_width_onset L R D e S T ha₀ hsize hsub hall F hF j B hj₀ hj hB)
    q K g hq hK

end D5.S3.Combinatorics.Polycubes.TwoRowOddWidthShift
