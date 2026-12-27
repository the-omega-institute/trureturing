/- GID: D5/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusClass
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedTwoExceptionRadiusClass
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All positive even radii with a two-point gap are odd multiples of the first admissible radius. -/

import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples
import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open GroupedTwoExceptionRadiusMultiples
open private real_scale grid_threshold actual_even row_scale cap_scale zero_offset cast_rows
  from D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusMultiples

private def evenScale (base : ℝ) (h : ℕ) : Prop :=
  ∃ u : ℤ, (h : ℝ) * base = 2 * (u : ℝ)

private theorem divisible_of_least (base : ℝ) (d h : ℕ)
    (hd : evenScale base d)
    (least : ∀ n, 0 < n → evenScale base n → d ≤ n)
    (hh : evenScale base h) (positive : 0 < d) : d ∣ h := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨u, hu⟩ := hh
  have modEven : evenScale base (h % d) := by
    refine ⟨u - (h / d : ℕ) * v, ?_⟩
    have dEq : ((h % d : ℕ) : ℝ) + (d : ℝ) * ((h / d : ℕ) : ℝ) = h := by
      exact_mod_cast Nat.mod_add_div h d
    have prod := congrArg (fun x : ℝ => x * base) dEq
    push_cast only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [add_mul, mul_assoc, mul_comm (↑(h / d) : ℝ) base, ← mul_assoc, hv, hu] at prod
    linarith
  apply Nat.dvd_of_mod_eq_zero
  by_contra hmod
  exact (not_le_of_gt (Nat.mod_lt _ positive)) (least _ (Nat.pos_of_ne_zero hmod) modEven)

private theorem scaledBest {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (h n : ℕ) (hn : 0 < n) (s : ℝ)
    (hs : IsGreatest (realScores M (2*h) rows) s) :
    IsGreatest (realScores M (2*(n*h)) rows) ((n : ℝ) * s) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  refine ⟨(real_scale M rows h n hn s).2 hs.1, ?_⟩
  intro t ht
  have eq : (n : ℝ) * (t / n) = t := by field_simp [pos.ne']
  have fe := (real_scale M rows h n hn (t / n)).1 (eq.symm ▸ ht)
  calc
    t = (n : ℝ) * (t / n) := eq.symm
    _ ≤ (n : ℝ) * s := mul_le_mul_of_nonneg_left (hs.2 fe) pos.le

private theorem gapBounds {k m h : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (regular : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (p : ℤ) (grid : groupedBest M (2*h) rows = some p) (s : ℝ)
    (best : IsGreatest (realScores M (2*h) rows) s) :
    (p : ℝ) ≤ s ∧ s ≤ (p : ℝ) + 2 := by
  have even : (2*h) % 2 = 0 := by omega
  obtain ⟨z, hz, hscore⟩ := (grid_threshold M rows onto even p).1 ⟨p, grid, le_rfl⟩
  refine ⟨best.2 ⟨fun g => (z g : ℝ), ?_, ?_⟩, ?_⟩
  · intro g
    change 0 ≤ (z g : ℝ) ∧ (z g : ℝ) ≤ (groupCapacity (2*h) g : ℝ)
    exact ⟨by exact_mod_cast (hz g).1, by exact_mod_cast (hz g).2⟩
  · intro i
    rw [zero_offset, ← cast_rows]
    exact_mod_cast hscore i
  · by_contra! gt
    obtain ⟨x, hx, hscore⟩ := best.1
    obtain ⟨i, _, _, eq⟩ := GroupedTwoExceptionTightRows.tight_exception_rows
      M rows onto a b ab regular even p grid ((p : ℝ) + 2) le_rfl x hx
      (fun i => gt.le.trans (hscore i)) false false
    linarith [hscore i]

private theorem scaleIntegralBest {k m h n : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows) (hn : 0 < n)
    (p : ℤ) (grid : groupedBest M (2*h) rows = some p)
    (best : IsGreatest (realScores M (2*h) rows) (p : ℝ)) :
    groupedBest M (2*(n*h)) rows = some ((n : ℤ)*p) := by
  have even : (2*h) % 2 = 0 := by omega
  have bigEven : (2*(n*h)) % 2 = 0 := by omega
  obtain ⟨z, hz, hscore⟩ := (grid_threshold M rows onto even p).1 ⟨p, grid, le_rfl⟩
  let w := fun g => (n : ℤ) * z g
  have hbox (g : ↥(groups M)) : 0 ≤ w g ∧ w g ≤ groupCapacity (2*(n*h)) g := by
    rw [cap_scale]
    exact ⟨mul_nonneg (by positivity) (hz g).1,
      mul_le_mul_of_nonneg_left (hz g).2 (by positivity)⟩
  have hrows (i : Fin (m+1)) :
      (n : ℤ)*p ≤ originalRows (groupMember rows) (fun _ => 0) w i := by
    change (n : ℤ)*p ≤ originalRows _ _ (fun g => (n : ℤ)*z g) i
    rw [row_scale]
    exact mul_le_mul_of_nonneg_left (hscore i) (by positivity)
  obtain ⟨q, qgrid, leq⟩ :=
    (grid_threshold M rows onto bigEven ((n : ℤ)*p)).2 ⟨w,hbox,hrows⟩
  obtain ⟨v, hv, hvrows⟩ := (grid_threshold M rows onto bigEven q).1 ⟨q,qgrid,le_rfl⟩
  have qreal : (q : ℝ) ∈ realScores M (2*(n*h)) rows := by
    refine ⟨fun g => (v g : ℝ), fun g => ?_, ?_⟩
    · change 0 ≤ (v g : ℝ) ∧ (v g : ℝ) ≤ (groupCapacity (2*(n*h)) g : ℝ)
      exact ⟨by exact_mod_cast (hv g).1, by exact_mod_cast (hv g).2⟩
    · intro i
      rw [zero_offset, ← cast_rows]
      exact_mod_cast hvrows i
  have upper : q ≤ (n : ℤ)*p := by
    exact_mod_cast (scaledBest M rows h n hn (p : ℝ) best).2 qreal
  rw [qgrid, le_antisymm upper leq]

private theorem classified {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (regular : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (base : ℝ) (best : IsGreatest (realScores M 2 rows) base)
    (d : ℕ) (positive : 0 < d) (hd : evenScale base d)
    (least : ∀ n, 0 < n → evenScale base n → d ≤ n)
    (p : ℤ) (gd : groupedBest M (2*d) rows = some p)
    (h : ℕ) (hp : 0 < h) (q : ℤ) (gh : groupedBest M (2*h) rows = some q) :
    (h : ℝ)*base = (q : ℝ) + 2 ↔
      (d : ℝ)*base = (p : ℝ) + 2 ∧ ∃ n : ℕ, h = n*d ∧ n % 2 = 1 := by
  have opt (j : ℕ) (hj : 0 < j) :
      IsGreatest (realScores M (2*j) rows) ((j : ℝ)*base) := by
    simpa using scaledBest M rows 1 j hj base best
  have pe := actual_even M rows onto (by omega : (2*d)%2=0) p gd
  have qe := actual_even M rows onto (by omega : (2*h)%2=0) q gh
  have possibilities : (d : ℝ)*base = (p : ℝ) ∨ (d : ℝ)*base = (p : ℝ) + 2 := by
    obtain ⟨v,hv⟩ := hd
    have ⟨lo,hi⟩ := gapBounds M rows onto a b ab regular p gd _ (opt d positive)
    rw [hv] at lo hi
    have lo' : p ≤ 2*v := by exact_mod_cast lo
    have hi' : 2*v ≤ p+2 := by exact_mod_cast hi
    have choice : 2*v = p ∨ 2*v = p+2 := by omega
    rw [hv]
    exact choice.imp (fun eq => by exact_mod_cast eq) (fun eq => by exact_mod_cast eq)
  have scaledGap (gap : (d : ℝ)*base = (p : ℝ) + 2) (n : ℕ) (hn : 0 < n) :
      groupedBest M (2*(n*d)) rows = some ((n : ℤ)*(p+2)-2*(n%2 : ℕ)) :=
    (grouped_gap_at_radius_multiples M rows onto a b ab regular p gd
      (gap ▸ opt d positive) n hn).1
  constructor
  · intro occurs
    have he : evenScale base h := by
      refine ⟨q/2+1, ?_⟩
      rw [occurs]
      exact_mod_cast (show q + 2 = 2*(q/2+1) by omega)
    obtain ⟨n, hn⟩ := divisible_of_least base d h hd least he positive
    have eq : h = n*d := hn.trans (mul_comm _ _)
    have np : 0 < n := by
      by_contra! z
      have ez : n = 0 := by omega
      simp [ez] at eq
      omega
    have read : ((h : ℝ)*base) = (n : ℝ)*((d : ℝ)*base) := by rw [eq, Nat.cast_mul, mul_assoc]
    rcases possibilities with exactBase | gap
    · have same := scaleIntegralBest M rows onto np p gd (exactBase ▸ opt d positive)
      rw [← eq, gh] at same
      have qeq := Option.some.inj same
      have read' := read.trans (congrArg (fun t : ℝ => (n : ℝ)*t) exactBase)
      rw [occurs, qeq, Int.cast_mul, Int.cast_natCast] at read'
      linarith
    · have same := scaledGap gap n np
      rw [← eq, gh] at same
      have qeq := Option.some.inj same
      have read' := read.trans (congrArg (fun t : ℝ => (n : ℝ)*t) gap)
      rw [occurs, qeq] at read'
      push_cast only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_ofNat] at read'
      have ris : ((n % 2 : ℕ) : ℝ) = 1 := by linarith
      exact ⟨gap,n,eq,by exact_mod_cast ris⟩
  · rintro ⟨gap,n,eq,odd⟩
    have np : 0 < n := by omega
    have same := scaledGap gap n np
    rw [← eq, gh, odd] at same
    have qeq := Option.some.inj same
    rw [eq, Nat.cast_mul, mul_assoc, gap, qeq]
    push_cast
    ring

/-- The exact lattice score is two below the scaled real optimum. -/
private def twoPointGap {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (base : ℝ) (h : ℕ) : Prop :=
  ∃ q : ℤ, groupedBest M (2*h) rows = some q ∧ (h : ℝ)*base = (q : ℝ) + 2

private theorem someGrid {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m+1) → ↥M) (onto : Function.Surjective rows) (h : ℕ) :
    ∃ p : ℤ, groupedBest M (2*h) rows = some p := by
  have even : (2*h)%2 = 0 := by omega
  obtain ⟨q,g,_⟩ := (grid_threshold M rows onto even 0).2
    ⟨fun _ => (0 : ℤ), fun g => ⟨le_rfl, by unfold groupCapacity; positivity⟩,
      fun i => by simp [originalRows]⟩
  exact ⟨q,g⟩

/-- The positive even gap radii are empty or are exactly the odd multiples of an even radius. -/
theorem gap_period {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (regular : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (base : ℝ) (best : IsGreatest (realScores M 2 rows) base) :
    (∀ h, 0 < h → ¬ twoPointGap M rows base h) ∨
      ∃ d : ℕ, IsLeast {j : ℕ | 0 < j ∧ evenScale base j} d ∧ ∀ h, 0 < h →
        (twoPointGap M rows base h ↔ ∃ n : ℕ, h = n*d ∧ n % 2 = 1) := by
  classical
  by_cases occurs : ∃ h, 0 < h ∧ twoPointGap M rows base h
  · obtain ⟨h,hp,q,qg,hgap⟩ := occurs
    have qe := actual_even M rows onto (by omega : (2*h)%2=0) q qg
    have hh : evenScale base h := by
      refine ⟨q/2+1, ?_⟩
      rw [hgap]
      exact_mod_cast (show q+2 = 2*(q/2+1) by omega)
    let existsEven : ∃ n, 0 < n ∧ evenScale base n := ⟨h,hp,hh⟩
    let d := Nat.find existsEven
    have ⟨dp,de⟩ := Nat.find_spec existsEven
    have least : ∀ n, 0 < n → evenScale base n → d ≤ n :=
      fun n np ne => Nat.find_min' existsEven ⟨np,ne⟩
    obtain ⟨p,pg⟩ := someGrid M rows onto d
    have period := (classified M rows onto a b ab regular base best d dp de least p pg h hp q qg).1 hgap
    refine Or.inr ⟨d, ⟨⟨dp, de⟩, fun _ hu => least _ hu.1 hu.2⟩, fun u up => ?_⟩
    obtain ⟨v,vg⟩ := someGrid M rows onto u
    have equivalence := classified M rows onto a b ab regular base best d dp de least p pg u up v vg
    constructor
    · rintro ⟨w,wg,wgap⟩
      have equal : v = w := Option.some.inj (vg.symm.trans wg)
      exact ((equivalence).1 (equal.symm ▸ wgap)).2
    · intro hu
      exact ⟨v,vg,equivalence.2 ⟨period.1,hu⟩⟩
  · exact Or.inl (fun h hp gap => occurs ⟨h,hp,gap⟩)

end D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionRadiusClass
