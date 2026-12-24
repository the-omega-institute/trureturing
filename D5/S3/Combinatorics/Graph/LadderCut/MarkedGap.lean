/- GID: D5/S3/Combinatorics/Graph/LadderCut/MarkedGap
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/MarkedGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Capped gap profiles characterize and transfer ordered marks in homogeneous intervals. -/

import Lean.Elab.Tactic.Omega

/-! Placement of marked columns in a homogeneous interval. A saturated gap can
absorb surplus columns while preserving the clipped profile and the order of
the marks. See
<https://github.com/the-omega-institute/trureturing/issues/43678#issuecomment-7658826583>.
-/

set_option autoImplicit false

namespace BipartiteLadder.MarkedGap

/-- The gaps before, between and after the marked columns, in order. -/
def Realizes (a B N : Nat) (profile : List Nat) : Prop :=
  a ≤ N ∧ ∃ gaps : List Nat,
    gaps.length = a + 1 ∧ gaps.sum = N - a ∧ gaps.map (min B) = profile

private theorem cap_eq_self {B : Nat} {xs : List Nat}
    (h : ∀ g ∈ xs, g ≤ B) : xs.map (min B) = xs := by
  calc
    xs.map (min B) = xs.map id :=
      List.map_congr_left (fun g hg => Nat.min_eq_right (h g hg))
    _ = xs := List.map_id xs

private theorem cap_sum_le (B : Nat) (xs : List Nat) :
    (xs.map (min B)).sum ≤ xs.sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.add_le_add (Nat.min_le_right B g) ih

private theorem cap_sum_eq_of_not_mem {B : Nat} {xs : List Nat}
    (h : B ∉ xs.map (min B)) : (xs.map (min B)).sum = xs.sum := by
  have hbound (g : Nat) (hg : g ∈ xs) : g ≤ B := by
    by_cases hle : g ≤ B
    · exact hle
    · exact False.elim (h (List.mem_map.mpr ⟨g, hg, Nat.min_eq_left (by omega)⟩))
  rw [cap_eq_self hbound]

private theorem add_surplus {B : Nat} {profile : List Nat}
    (hcap : ∀ g ∈ profile, g ≤ B) (hmem : B ∈ profile) (surplus : Nat) :
    ∃ gaps : List Nat, gaps.length = profile.length ∧
      gaps.sum = profile.sum + surplus ∧ gaps.map (min B) = profile := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem hmem
  have hb : before.map (min B) = before :=
    cap_eq_self (fun g hg => hcap g (List.mem_append_left _ hg))
  have ha : after.map (min B) = after :=
    cap_eq_self (fun g hg => hcap g (List.mem_append_right _ (List.mem_cons_of_mem _ hg)))
  refine ⟨before ++ (B + surplus) :: after, ?_, ?_, ?_⟩
  · simp
  · simp only [List.sum_append_nat, List.sum_cons]
    omega
  · simp [hb, ha, Nat.min_eq_left (Nat.le_add_right B surplus)]

theorem realizes_iff {a B N : Nat} {profile : List Nat}
    (hlen : profile.length = a + 1) (hcap : ∀ g ∈ profile, g ≤ B) :
    Realizes a B N profile ↔
      a + profile.sum ≤ N ∧ (B ∉ profile → N = a + profile.sum) := by
  constructor
  · rintro ⟨hNa, gaps, _, hsum, rfl⟩
    constructor
    · have hle := cap_sum_le B gaps
      omega
    · intro h
      have heq := cap_sum_eq_of_not_mem h
      omega
  · rintro ⟨hmin, hexact⟩
    refine ⟨by omega, ?_⟩
    by_cases hmem : B ∈ profile
    · obtain ⟨gaps, hlength, hsum, hmap⟩ :=
        add_surplus hcap hmem (N - (a + profile.sum))
      exact ⟨gaps, hlength.trans hlen, by omega, hmap⟩
    · have heq := hexact hmem
      exact ⟨profile, hlen, by omega, cap_eq_self hcap⟩

private theorem sum_le_cap_mul_length {B : Nat} {profile : List Nat}
    (hcap : ∀ g ∈ profile, g ≤ B) : profile.sum ≤ B * profile.length := by
  by_cases h : profile = []
  · simp [h]
  exact Nat.le_trans (List.sum_le_max_mul_length_nat h)
    (Nat.mul_le_mul_right _ ((List.max_le_iff h).mpr hcap))

private theorem realizes_iff_mem_cap_of_large {a B N : Nat} {profile : List Nat}
    (hN : a + B * (a + 1) ≤ N) :
    Realizes a B N profile ↔
      profile.length = a + 1 ∧ (∀ g ∈ profile, g ≤ B) ∧ B ∈ profile := by
  constructor
  · intro h
    rcases h with ⟨hNa, gaps, hlength, hsum, hmap⟩
    have hlen : profile.length = a + 1 := by
      simpa only [← hmap, List.length_map] using hlength
    have hcap (g : Nat) (hg : g ∈ profile) : g ≤ B := by
      rw [← hmap] at hg
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
      exact Nat.min_le_left _ _
    refine ⟨hlen, hcap, ?_⟩
    by_cases hmem : B ∈ profile
    · exact hmem
    · have hexact := ((realizes_iff hlen hcap).mp ⟨hNa, gaps, hlength, hsum, hmap⟩).2 hmem
      cases profile with
      | nil => simp at hlen
      | cons g gs =>
        have hhead : g < B := by
          have hle := hcap g List.mem_cons_self
          have hne : g ≠ B := fun heq => hmem (heq ▸ List.mem_cons_self)
          omega
        have htail := sum_le_cap_mul_length (fun x hx => hcap x (List.mem_cons_of_mem _ hx))
        have hstrict : (g :: gs).sum < B * (g :: gs).length := by
          simp only [List.sum_cons, List.length_cons, Nat.mul_succ]
          omega
        rw [hlen] at hstrict
        omega
  · rintro ⟨hlen, hcap, hmem⟩
    have hsum := sum_le_cap_mul_length hcap
    rw [hlen] at hsum
    exact (realizes_iff hlen hcap).mpr ⟨by omega, fun h => (h hmem).elim⟩

theorem realizes_transfer {a B N M : Nat} {profile : List Nat}
    (hN : a + B * (a + 1) ≤ N) (hM : a + B * (a + 1) ≤ M) :
    Realizes a B N profile ↔ Realizes a B M profile :=
  (realizes_iff_mem_cap_of_large hN).trans (realizes_iff_mem_cap_of_large hM).symm

/-- Half-open intervals of unmarked columns, one interval per gap. -/
def gapIntervals (start : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | g :: gs => (start, start + g) :: gapIntervals (start + g + 1) gs

/-- Every gap except the last ends at a marked column. -/
def markedOffsets (start : Nat) (gaps : List Nat) : List Nat :=
  (gapIntervals start gaps).dropLast.map Prod.snd

def intervalsFromOffsets (start stop : Nat) : List Nat → List (Nat × Nat)
  | [] => [(start, stop)]
  | o :: os => (start, o) :: intervalsFromOffsets (o + 1) stop os

private def OrderedOffsets (start stop : Nat) : List Nat → Prop
  | [] => start ≤ stop
  | o :: os => start ≤ o ∧ OrderedOffsets (o + 1) stop os

private theorem orderedOffsets_iff {start stop : Nat} {offsets : List Nat} :
    OrderedOffsets start stop offsets ↔
      start ≤ stop ∧ offsets.Pairwise (· < ·) ∧
        (∀ o ∈ offsets, start ≤ o ∧ o < stop) := by
  induction offsets generalizing start with
  | nil => simp [OrderedOffsets]
  | cons o os ih =>
    simp only [OrderedOffsets, ih, List.pairwise_cons, List.mem_cons]
    constructor
    · rintro ⟨hstart, hstop, hpair, hrest⟩
      refine ⟨by omega, ⟨?_, hpair⟩, ?_⟩
      · intro x hx
        have := (hrest x hx).1
        omega
      · rintro x (rfl | hx)
        · exact ⟨hstart, by omega⟩
        · obtain ⟨hxstart, hxstop⟩ := hrest x hx
          exact ⟨by omega, hxstop⟩
    · rintro ⟨_, ⟨hhead, hpair⟩, hall⟩
      obtain ⟨hstart, hstop⟩ := hall o (Or.inl rfl)
      refine ⟨hstart, by omega, hpair, ?_⟩
      intro x hx
      exact ⟨hhead x hx, (hall x (Or.inr hx)).2⟩

private theorem gapIntervals_widths (start : Nat) (gaps : List Nat) :
    (gapIntervals start gaps).map (fun p => p.2 - p.1) = gaps := by
  induction gaps generalizing start with
  | nil => rfl
  | cons g gs ih => simp [gapIntervals, ih]

private theorem markedOffsets_spec (start : Nat) (gaps : List Nat) (hne : gaps ≠ []) :
    (markedOffsets start gaps).length = gaps.length - 1 ∧
    OrderedOffsets start (start + gaps.sum + (gaps.length - 1)) (markedOffsets start gaps) ∧
    intervalsFromOffsets start (start + gaps.sum + (gaps.length - 1)) (markedOffsets start gaps) =
      gapIntervals start gaps := by
  induction gaps generalizing start with
  | nil => exact (hne rfl).elim
  | cons g gs ih =>
    cases gs with
    | nil =>
      simp [markedOffsets, gapIntervals, OrderedOffsets, intervalsFromOffsets]
    | cons h hs =>
      have hrec := ih (start + g + 1) (List.cons_ne_nil h hs)
      have hlen : (g :: h :: hs).length - 1 = (h :: hs).length - 1 + 1 := by
        simp
      have hstop : start + (g :: h :: hs).sum + ((g :: h :: hs).length - 1) =
          (start + g + 1) + (h :: hs).sum + ((h :: hs).length - 1) := by
        simp only [List.sum_cons, List.length_cons]
        omega
      have hoff : markedOffsets start (g :: h :: hs) =
          (start + g) :: markedOffsets (start + g + 1) (h :: hs) := rfl
      rw [hoff, hstop]
      refine ⟨?_, ⟨Nat.le_add_right _ _, hrec.2.1⟩, ?_⟩
      · rw [List.length_cons, hrec.1, hlen]
      · exact congrArg ((start, start + g) :: ·) hrec.2.2

private theorem intervalsFromOffsets_widths {start stop : Nat} {offsets : List Nat}
    (h : OrderedOffsets start stop offsets) :
    let gaps := (intervalsFromOffsets start stop offsets).map (fun p => p.2 - p.1)
    gaps.length = offsets.length + 1 ∧ gaps.sum + offsets.length = stop - start := by
  induction offsets generalizing start with
  | nil => simp [intervalsFromOffsets]
  | cons o os ih =>
    obtain ⟨hstart, htail⟩ := h
    have hstop := (orderedOffsets_iff.mp htail).1
    obtain ⟨hlen, hsum⟩ := ih htail
    simp only [intervalsFromOffsets, List.map_cons, List.length_cons, List.sum_cons]
    exact ⟨by omega, by omega⟩

theorem realizes_iff_ordered_offsets {a B N : Nat} {profile : List Nat} :
    Realizes a B N profile ↔
      ∃ offsets : List Nat, offsets.length = a ∧ offsets.Pairwise (· < ·) ∧
        (∀ o ∈ offsets, o < N) ∧
        (intervalsFromOffsets 0 N offsets).map (fun p => min B (p.2 - p.1)) = profile := by
  constructor
  · rintro ⟨hNa, gaps, hlen, hsum, hmap⟩
    have hne : gaps ≠ [] := by
      rintro rfl
      simp at hlen
    have hstop : 0 + gaps.sum + (gaps.length - 1) = N := by omega
    obtain ⟨hoff, hord, hint⟩ := markedOffsets_spec 0 gaps hne
    rw [hstop] at hord hint
    have ⟨_, hpair, hbounds⟩ := orderedOffsets_iff.mp hord
    refine ⟨markedOffsets 0 gaps, by omega, hpair, fun o ho => (hbounds o ho).2, ?_⟩
    change (intervalsFromOffsets 0 N (markedOffsets 0 gaps)).map
      (min B ∘ fun p => p.2 - p.1) = profile
    rw [← List.map_map, hint, gapIntervals_widths]
    exact hmap
  · rintro ⟨offsets, hlen, hpair, hbounds, hmap⟩
    have hord : OrderedOffsets 0 N offsets :=
      orderedOffsets_iff.mpr ⟨Nat.zero_le _, hpair, fun o ho => ⟨Nat.zero_le _, hbounds o ho⟩⟩
    obtain ⟨hgaplen, hsum⟩ := intervalsFromOffsets_widths hord
    refine ⟨by omega, (intervalsFromOffsets 0 N offsets).map (fun p => p.2 - p.1),
      by omega, by omega, ?_⟩
    rwa [List.map_map]

end BipartiteLadder.MarkedGap
