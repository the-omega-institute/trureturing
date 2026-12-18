/- GID: D5/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DomaticGame/EnglishSwanDomatic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Dist]
   utility: none
   digest: Changing the starter changes the domatic game number by at most one. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic
import Mathlib.Data.Nat.Dist

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# English–Swan Conjecture 3.8

In the domatic game, either player may assign any palette color to an uncolored vertex.
Alice wins if every closed neighborhood contains every color at the end of play.
-/

namespace D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic

inductive Player where
  | alice
  | bob

def Player.other : Player → Player
  | .alice => .bob
  | .bob => .alice

open D5.S3.Combinatorics.Graph.BalancedDoubleStars.ChuetSplitDomatic (IsDomatic)

variable {V C D : Type*}

/-- An uncolored vertex has value `none`. -/
abbrev Board (V C : Type*) := V → Option C

private def empty : Board V C := fun _ => none

private def Covered (G : SimpleGraph V) (p : Board V C) : Prop :=
  ∀ x i, ∃ y, (y = x ∨ G.Adj x y) ∧ p y = some i

variable [DecidableEq V]

private def place (p : Board V C) (v : V) (c : C) : Board V C :=
  Function.update p v (some c)

@[simp] private theorem place_same (p : Board V C) (v : V) (c : C) :
    place p v c v = some c :=
  Function.update_self v _ p

@[simp] private theorem place_of_ne (p : Board V C) {v w : V} (h : w ≠ v) (c : C) :
    place p v c w = p w :=
  Function.update_of_ne h _ _

private theorem covered_place {G : SimpleGraph V} {p : Board V C} {v : V}
    (hc : Covered G p) (hv : p v = none) (c : C) : Covered G (place p v c) := by
  intro x i
  obtain ⟨y, hy, hyi⟩ := hc x i
  have hne : y ≠ v := by
    rintro rfl
    simp [hv] at hyi
  exact ⟨y, hy, (place_of_ne p hne c).trans hyi⟩

/-- Backward induction with a supplied move count. The game uses the exact count
of uncolored vertices, as in `Wins`. -/
private def WinsIn (G : SimpleGraph V) : ℕ → Player → Board V C → Prop
  | 0, _, p => Covered G p
  | n + 1, .alice, p => ∃ v, p v = none ∧ ∃ c, WinsIn G n .bob (place p v c)
  | n + 1, .bob, p => ∀ v, p v = none → ∀ c, WinsIn G n .alice (place p v c)

variable [Fintype V]

private def uncolored (p : Board V C) : Finset V := Finset.univ.filter (fun v => (p v).isNone)

omit [DecidableEq V] in
@[simp] private theorem mem_uncolored {p : Board V C} {v : V} :
    v ∈ uncolored p ↔ p v = none := by
  cases h : p v <;> simp [uncolored, h]

omit [DecidableEq V] in
@[simp] private theorem uncolored_empty : uncolored (empty : Board V C) = Finset.univ := by
  ext v
  simp [empty]

@[simp] private theorem uncolored_place (p : Board V C) (v : V) (c : C) :
    uncolored (place p v c) = (uncolored p).erase v := by
  ext w
  by_cases h : w = v
  · subst w
    simp
  · simp [h]

private theorem uncolored_place_card {p : Board V C} {v : V} (hv : p v = none) (c : C) :
    (uncolored (place p v c)).card + 1 = (uncolored p).card := by
  rw [uncolored_place]
  exact Finset.card_erase_add_one (mem_uncolored.mpr hv)

omit [DecidableEq V] in
private theorem exists_uncolored_of_card_succ {p : Board V C} {n : ℕ}
    (hn : (uncolored p).card = n + 1) : ∃ v, p v = none := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (uncolored p).card)
  exact ⟨v, mem_uncolored.mp hv⟩

/-- Alice can force a covered full board from this partial board and turn. -/
def Wins (G : SimpleGraph V) (turn : Player) (p : Board V C) : Prop :=
  WinsIn G (uncolored p).card turn p

/-- Winning from the empty board with the given palette and starter. -/
def WinsFromStart (G : SimpleGraph V) (turn : Player) (C : Type*) : Prop :=
  Wins G turn (empty : Board V C)

omit [Fintype V] in
private def relabel (e : C ≃ D) (p : Board V C) : Board V D :=
  fun v => (p v).map e

omit [DecidableEq V] [Fintype V] in
@[simp] private theorem relabel_empty (e : C ≃ D) : relabel e (empty : Board V C) = empty := rfl

omit [DecidableEq V] [Fintype V] in
@[simp] private theorem relabel_none_iff (e : C ≃ D) (p : Board V C) (v : V) :
    relabel e p v = none ↔ p v = none := by
  cases h : p v <;> simp [relabel, h]

omit [Fintype V] in
@[simp] private theorem relabel_place (e : C ≃ D) (p : Board V C) (v : V) (c : C) :
    relabel e (place p v c) = place (relabel e p) v (e c) := by
  funext w
  by_cases h : w = v
  · subst w
    simp [relabel]
  · simp [relabel, h]

omit [Fintype V] in
private theorem winsIn_relabel (G : SimpleGraph V) (e : C ≃ D) (n : ℕ)
    (turn : Player) (p : Board V C) (h : WinsIn G n turn p) :
    WinsIn G n turn (relabel e p) := by
  induction n generalizing p turn with
  | zero =>
      intro x d
      obtain ⟨y, hy, hyc⟩ := h x (e.symm d)
      exact ⟨y, hy, by simp [relabel, hyc]⟩
  | succ n ih =>
      cases turn with
      | alice =>
          obtain ⟨v, hv, c, hc⟩ := h
          exact ⟨v, (relabel_none_iff e p v).mpr hv, e c, by
            simpa only [relabel_place] using ih .bob (place p v c) hc⟩
      | bob =>
          intro v hv d
          have hc := h v ((relabel_none_iff e p v).mp hv) (e.symm d)
          simpa only [relabel_place, Equiv.apply_symm_apply] using
            ih .alice (place p v (e.symm d)) hc

/-- The auxiliary board uses inner `none` for the dummy color. The special vertex
is uncolored in the real board and dummy-colored in the auxiliary board. -/
private structure Matching {k : ℕ} (p : Board V (Fin k)) (q : Board V (Option (Fin k)))
    (s : V) : Prop where
  real_uncolored : p s = none
  aux_zero : q s = some none
  uncolored_iff : ∀ v, q v = none ↔ p v = none ∧ v ≠ s
  contains : ∀ v i, q v = some (some i) → p v = some i

namespace Matching

variable {k : ℕ} {p : Board V (Fin k)} {q : Board V (Option (Fin k))} {s : V}

private theorem uncolored_eq_erase (h : Matching p q s) :
    uncolored q = (uncolored p).erase s := by
  ext v
  simp [h.uncolored_iff v, and_comm]

private theorem card_eq (h : Matching p q s) : (uncolored q).card + 1 = (uncolored p).card := by
  rw [h.uncolored_eq_erase]
  exact Finset.card_erase_add_one (mem_uncolored.mpr h.real_uncolored)

omit [DecidableEq V] [Fintype V] in
private theorem covered {G : SimpleGraph V} (h : Matching p q s) (hq : Covered G q) :
    Covered G p := by
  intro x i
  obtain ⟨y, hy, hyi⟩ := hq x (some i)
  exact ⟨y, hy, h.contains y i hyi⟩

omit [Fintype V] in
private theorem opening (s : V) :
    Matching (empty : Board V (Fin k)) (place empty s (none : Option (Fin k))) s := by
  refine ⟨rfl, by simp, ?_, ?_⟩
  · intro v
    by_cases h : v = s
    · subst v
      simp
    · simp [h, empty]
  · intro v i
    by_cases h : v = s
    · subst v
      simp
    · simp [h, empty]

omit [Fintype V] in
/-- The two players color the same vertex in the paired moves. A positive auxiliary
color must be copied. A dummy color allows any real color. -/
private theorem place_both (h : Matching p q s) {v : V} (hv : v ≠ s)
    {a : Option (Fin k)} {c : Fin k} (hc : ∀ i, a = some i → c = i) :
    Matching (place p v c) (place q v a) s := by
  refine ⟨by simpa [hv.symm] using h.real_uncolored,
    by simpa [hv.symm] using h.aux_zero, ?_, ?_⟩
  · intro w
    by_cases hw : w = v
    · subst w
      simp
    · simpa only [place_of_ne _ hw] using h.uncolored_iff w
  · intro w i
    by_cases hw : w = v
    · subst w
      simpa using hc i
    · simpa only [place_of_ne _ hw] using h.contains w i

omit [Fintype V] in
/-- When real Bob colors the special vertex, auxiliary Bob colors a fresh vertex
with the dummy color. The fresh vertex becomes the new special vertex. -/
private theorem place_special (h : Matching p q s) {u : V} (hu : q u = none) (c : Fin k) :
    Matching (place p s c) (place q u (none : Option (Fin k))) u := by
  obtain ⟨hpu, hus⟩ := (h.uncolored_iff u).mp hu
  refine ⟨by simpa [hus] using hpu, by simp, ?_, ?_⟩
  · intro w
    by_cases hwu : w = u
    · subst w
      simp
    · by_cases hws : w = s
      · subst w
        simp [hus.symm, h.aux_zero]
      · simp [hwu, hws, h.uncolored_iff]
  · intro w i
    by_cases hwu : w = u
    · subst w
      simp
    · by_cases hws : w = s
      · subst w
        simp [hus.symm, h.aux_zero]
      · simpa only [place_of_ne _ hwu, place_of_ne _ hws] using h.contains w i

end Matching

/-- The extra auxiliary move has already occurred. A winning auxiliary position
with `n` moves left gives a real win with `n + 1` moves left. -/
private theorem winsIn_of_matching (G : SimpleGraph V) {k : ℕ} (fallback : Fin k)
    (n : ℕ) (turn : Player) (p : Board V (Fin k)) (q : Board V (Option (Fin k)))
    (s : V) (h : Matching p q s) (hn : (uncolored q).card = n)
    (hq : WinsIn G n turn q) : WinsIn G (n + 1) turn p := by
  induction n generalizing turn p q s with
  | zero =>
      have hp := h.covered (show Covered G q from hq)
      cases turn with
      | alice => exact ⟨s, h.real_uncolored, fallback, covered_place hp h.real_uncolored _⟩
      | bob => exact fun v hv c => covered_place hp hv c
  | succ n ih =>
      have nextCount (v : V) (hv : q v = none) (a : Option (Fin k)) :
          (uncolored (place q v a)).card = n := by
        have := uncolored_place_card hv a
        omega
      cases turn with
      | alice =>
          obtain ⟨v, hv, a, ha⟩ := hq
          obtain ⟨hpv, hvs⟩ := (h.uncolored_iff v).mp hv
          let c := a.getD fallback
          have hc (i : Fin k) (hi : a = some i) : c = i := by simp [c, hi]
          exact ⟨v, hpv, c, ih .bob _ _ s (h.place_both hvs hc) (nextCount v hv a) ha⟩
      | bob =>
          intro v hv c
          by_cases hvs : v = s
          · subst v
            obtain ⟨u, hu⟩ := exists_uncolored_of_card_succ hn
            exact ih .alice _ _ u (h.place_special hu c) (nextCount u hu none) (hq u hu none)
          · have hqv := (h.uncolored_iff v).mpr ⟨hv, hvs⟩
            have hc (i : Fin k) (hi : some c = some i) : c = i := Option.some.inj hi
            exact ih .alice _ _ s (h.place_both hvs hc) (nextCount v hqv (some c))
              (hq v hqv (some c))

private theorem wins_of_matching (G : SimpleGraph V) {k : ℕ} (fallback : Fin k)
    {turn : Player} {p : Board V (Fin k)} {q : Board V (Option (Fin k))}
    {s : V} (h : Matching p q s) (hq : Wins G turn q) : Wins G turn p := by
  unfold Wins at hq ⊢
  rw [← h.card_eq]
  exact winsIn_of_matching G fallback _ turn p q s h rfl hq

variable (G : SimpleGraph V)

/-- A win with one extra color transfers to the opposite starter. -/
theorem transfer [Nonempty V] {k : ℕ} (hk : 0 < k) (turn : Player)
    (h : WinsFromStart G turn (Fin (k + 1))) :
    WinsFromStart G turn.other (Fin k) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have count (s : V) (a : Option (Fin k)) :
      (uncolored (place (empty : Board V (Option (Fin k))) s a)).card = n := by
    have hcard := uncolored_place_card (p := (empty : Board V (Option (Fin k))))
      (v := s) rfl a
    rw [uncolored_empty, Finset.card_univ, hn] at hcard
    exact Nat.succ.inj hcard
  have start : WinsIn G (n + 1) turn (empty : Board V (Fin (k + 1))) := by
    simpa [WinsFromStart, Wins, hn] using h
  have finish (t : Player) (s : V)
      (hw : WinsIn G n t (place (empty : Board V (Option (Fin k))) s none)) :
      WinsFromStart G t (Fin k) :=
    wins_of_matching G ⟨0, hk⟩ (Matching.opening s) (by
      simpa only [Wins, count s none] using hw)
  cases turn with
  | alice =>
      obtain ⟨s, _, c, hc⟩ := start
      apply finish .bob s
      simpa only [relabel_place, relabel_empty, finSuccEquiv'_at] using
        winsIn_relabel G (finSuccEquiv' c) n .bob (place empty s c) hc
  | bob =>
      obtain ⟨s⟩ := ‹Nonempty V›
      have hc := start s rfl 0
      apply finish .alice s
      simpa only [relabel_place, relabel_empty, finSuccEquiv_zero] using
        winsIn_relabel G (finSuccEquiv k) n .alice (place empty s 0) hc

private theorem winsIn_one_color (n : ℕ) (turn : Player) (p : Board V (Fin 1))
    (hn : (uncolored p).card = n) : WinsIn G n turn p := by
  induction n generalizing turn p with
  | zero =>
      intro x i
      refine ⟨x, Or.inl rfl, ?_⟩
      cases hx : p x with
      | none =>
          have hempty := Finset.card_eq_zero.mp hn
          have hmem := mem_uncolored.mpr hx
          rw [hempty] at hmem
          exact (Finset.notMem_empty x hmem).elim
      | some c => exact congrArg some (Subsingleton.elim c i)
  | succ n ih =>
      have nextCount (v : V) (hv : p v = none) (c : Fin 1) :
          (uncolored (place p v c)).card = n :=
        Nat.succ.inj ((uncolored_place_card hv c).trans hn)
      cases turn with
      | alice =>
          obtain ⟨v, hv⟩ := exists_uncolored_of_card_succ hn
          exact ⟨v, hv, 0, ih .bob _ (nextCount v hv 0)⟩
      | bob =>
          intro v hv c
          exact ih .alice _ (nextCount v hv c)

private theorem wins_one_color (turn : Player) : WinsFromStart G turn (Fin 1) :=
  winsIn_one_color G _ turn _ rfl

private theorem winsIn_exists_covered_full (fallback : C) (n : ℕ)
    (turn : Player) (p : Board V C) (hn : (uncolored p).card = n)
    (h : WinsIn G n turn p) : ∃ q : Board V C, uncolored q = ∅ ∧ Covered G q := by
  induction n generalizing turn p with
  | zero => exact ⟨p, Finset.card_eq_zero.mp hn, h⟩
  | succ n ih =>
      have nextCount (v : V) (hv : p v = none) (c : C) :
          (uncolored (place p v c)).card = n :=
        Nat.succ.inj ((uncolored_place_card hv c).trans hn)
      cases turn with
      | alice =>
          obtain ⟨v, hv, c, hc⟩ := h
          exact ih .bob _ (nextCount v hv c) hc
      | bob =>
          obtain ⟨v, hv⟩ := exists_uncolored_of_card_succ hn
          exact ih .alice _ (nextCount v hv fallback) (h v hv fallback)

private theorem exists_covered_full_of_wins (fallback : C) {turn : Player} {p : Board V C}
    (h : Wins G turn p) : ∃ q : Board V C, uncolored q = ∅ ∧ Covered G q :=
  winsIn_exists_covered_full G fallback _ turn p rfl h

/-- The terminal domination witnesses require distinct vertices for distinct colors. -/
private theorem card_palette_le_closedNeighborhood [DecidableRel G.Adj] {k : ℕ}
    {color : V → Fin k} (h : IsDomatic G color) (x : V) :
    k ≤ (insert x (G.neighborFinset x)).card := by
  have witnesses (i : Fin k) :
      ∃ y : ↥(insert x (G.neighborFinset x)), color y = i := by
    obtain ⟨y, hy, hi⟩ := h x i
    exact ⟨⟨y, hy⟩, hi⟩
  choose f hf using witnesses
  have inj : Function.Injective f := by
    intro i j hij
    exact (hf i).symm.trans ((congrArg (fun y => color y.val) hij).trans (hf j))
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f inj

private theorem palette_le_card [Nonempty V] {k : ℕ} (hk : 0 < k) {turn : Player}
    (h : WinsFromStart G turn (Fin k)) : k ≤ Fintype.card V := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  let fallback : Fin k := ⟨0, hk⟩
  obtain ⟨p, _, hp⟩ := exists_covered_full_of_wins G fallback h
  have hdom : IsDomatic G (fun v => (p v).getD fallback) := by
    intro v i
    obtain ⟨w, hw, hi⟩ := hp v i
    exact ⟨w, by simpa only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] using hw,
      by simp [hi]⟩
  exact (card_palette_le_closedNeighborhood G hdom x).trans (Finset.card_le_univ _)

/-- Positive winning palette sizes. The vertex bound makes this a finite set. -/
private noncomputable def winningPalettes (turn : Player) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 1)).filter
    (fun k => 0 < k ∧ WinsFromStart G turn (Fin k))

private theorem mem_winningPalettes [Nonempty V] {turn : Player} {k : ℕ} :
    k ∈ winningPalettes G turn ↔ 0 < k ∧ WinsFromStart G turn (Fin k) := by
  classical
  simp only [winningPalettes, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (palette_le_card G h.1 h.2), h⟩⟩

private theorem winningPalettes_nonempty [Nonempty V] (turn : Player) :
    (winningPalettes G turn).Nonempty :=
  ⟨1, (mem_winningPalettes G).mpr ⟨Nat.one_pos, wins_one_color G turn⟩⟩

/-- The maximum positive palette size for which Alice wins with this starter. -/
noncomputable def domaticGameNumber [Nonempty V] (turn : Player) : ℕ :=
  (winningPalettes G turn).max' (winningPalettes_nonempty G turn)

private theorem domaticGameNumber_wins [Nonempty V] (turn : Player) :
    0 < domaticGameNumber G turn ∧ WinsFromStart G turn (Fin (domaticGameNumber G turn)) :=
  (mem_winningPalettes G).mp (Finset.max'_mem _ _)

private theorem le_domaticGameNumber [Nonempty V] {turn : Player} {k : ℕ} (hk : 0 < k)
    (h : WinsFromStart G turn (Fin k)) : k ≤ domaticGameNumber G turn :=
  Finset.le_max' _ _ ((mem_winningPalettes G).mpr ⟨hk, h⟩)

private theorem domaticGameNumber_le_other_add_one [Nonempty V] (turn : Player) :
    domaticGameNumber G turn ≤ domaticGameNumber G turn.other + 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (domaticGameNumber_wins G turn).1)
  rw [hk]
  by_cases hpos : 0 < k
  · have hw := (domaticGameNumber_wins G turn).2
    rw [hk] at hw
    exact Nat.succ_le_succ (le_domaticGameNumber G hpos (transfer G hpos turn hw))
  · omega

/-- English–Swan Conjecture 3.8 for every nonempty finite simple graph. -/
theorem conjecture_3_8 [Nonempty V] :
    Nat.dist (domaticGameNumber G .alice) (domaticGameNumber G .bob) ≤ 1 := by
  have ha := domaticGameNumber_le_other_add_one G .alice
  have hb := domaticGameNumber_le_other_add_one G .bob
  change domaticGameNumber G .alice ≤ domaticGameNumber G .bob + 1 at ha
  change domaticGameNumber G .bob ≤ domaticGameNumber G .alice + 1 at hb
  unfold Nat.dist
  omega

end D5.S3.Combinatorics.Graph.DomaticGame.EnglishSwanDomatic
