/- GID: D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Hypercube/LiminalBurning
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq; instance=D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.tableStrategy; result=D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.burning_time_eq
   digest: Define persistent liminal burning and verify the exact two-liminal times on small cubes. -/

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat

/-!
# Persistent liminal burning on the hypercube

A round propagates fire once, reveals up to the menu capacity in fresh vertices, and ignites one
unburned vertex from the accumulated reveals. This is the persistent-eligibility
variant of liminal burning on the subset model of the Boolean cube.
-/

set_option autoImplicit false

open Finset
open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning

abbrev Vertex (n : ℕ) := Finset (Fin n)

def distance {n : ℕ} (a b : Vertex n) : ℕ := (a ∆ b).card

def Adjacent {n : ℕ} (a b : Vertex n) : Prop := distance a b = 1

structure State (n : ℕ) where
  burned : Finset (Vertex n)
  revealed : Finset (Vertex n)

def initial (n : ℕ) : State n := ⟨∅, ∅⟩

/-- Closed one-step neighborhood of the previously burned set. -/
def spread {n : ℕ} (burned : Finset (Vertex n)) : Finset (Vertex n) :=
  burned ∪ burned.biUnion (fun a => (univ : Finset (Fin n)).image fun i => a ∆ {i})

def fresh {n : ℕ} (s : State n) : Finset (Vertex n) :=
  univ \ (spread s.burned ∪ s.revealed)

/-- Exactly `k` fresh vertices, or all fresh vertices if there are fewer than `k`. -/
def LegalMenu {n : ℕ} (k : ℕ) (s : State n) (menu : Finset (Vertex n)) : Prop :=
  menu ⊆ fresh s ∧ menu.card = min k (fresh s).card

def eligible {n : ℕ} (s : State n) (menu : Finset (Vertex n)) : Finset (Vertex n) :=
  (s.revealed ∪ menu) \ spread s.burned

def ignite {n : ℕ} (s : State n) (menu : Finset (Vertex n)) (a : Vertex n) : State n :=
  ⟨insert a (spread s.burned), s.revealed ∪ menu⟩

/-- At zero rounds the board must be fully burned. In each further round,
the Arsonist must handle every legal Saboteur menu. If the propagation
completes the board, the round ends without ignition. -/
def Wins {n : ℕ} (k : ℕ) : ℕ → State n → Prop
  | 0, s => s.burned = univ
  | t + 1, s =>
      spread s.burned = univ ∨
        ∀ menu, LegalMenu k s menu → ∃ a ∈ eligible s menu, Wins k t (ignite s menu a)

private theorem adjacent_iff_flip {n : ℕ} (a b : Vertex n) :
    Adjacent a b ↔ ∃ i : Fin n, b = a ∆ {i} := by
  change (a ∆ b).card = 1 ↔ _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := card_eq_one.mp h
    exact ⟨i, by rw [← hi, symmDiff_symmDiff_cancel_left]⟩
  · rintro ⟨i, rfl⟩
    rw [symmDiff_symmDiff_cancel_left, card_singleton]

theorem mem_spread {n : ℕ} (s : Finset (Vertex n)) (b : Vertex n) :
    b ∈ spread s ↔ b ∈ s ∨ ∃ a ∈ s, Adjacent a b := by
  simp only [spread, mem_union, mem_biUnion, mem_image, mem_univ, true_and,
    adjacent_iff_flip]
  exact or_congr_right (exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => eq_comm)

private theorem distance_triangle {n : ℕ} (a b c : Vertex n) :
    distance a c ≤ distance a b + distance b c :=
  (card_le_card (symmDiff_triangle (a := a) (b := b) (c := c))).trans (card_union_le _ _)

private theorem distance_flip_toward {n : ℕ} {a b : Vertex n} {i : Fin n}
    (hi : i ∈ a ∆ b) : distance a (b ∆ {i}) + 1 = distance a b := by
  rw [distance, ← symmDiff_assoc]
  have hs : ({i} : Vertex n) ⊆ a ∆ b := singleton_subset_iff.mpr hi
  change ((a ∆ b) ∆ ({i} : Vertex n)).card + 1 = (a ∆ b).card
  rw [symmDiff_of_ge hs, sdiff_singleton_eq_erase]
  exact card_erase_add_one hi

/-- One graph propagation step increases the radius of a Hamming ball by one. -/
theorem distance_succ_iff {n : ℕ} (a b : Vertex n) (r : ℕ) :
    distance a b ≤ r + 1 ↔
      distance a b ≤ r ∨ ∃ c, distance a c ≤ r ∧ Adjacent c b := by
  constructor
  · intro hab
    by_cases h : distance a b ≤ r
    · exact Or.inl h
    · have hpos : 0 < (a ∆ b).card := by
        change ¬ (a ∆ b).card ≤ r at h
        omega
      obtain ⟨i, hi⟩ := card_pos.mp hpos
      refine Or.inr ⟨b ∆ {i}, ?_, (adjacent_iff_flip _ _).mpr ⟨i, ?_⟩⟩
      · have := distance_flip_toward hi
        omega
      · rw [symmDiff_symmDiff_cancel_right]
  · rintro (h | ⟨c, hac, hcb⟩)
    · omega
    · exact (distance_triangle a c b).trans (by unfold Adjacent at hcb; omega)

theorem eligible_nonempty {n k : ℕ} {s : State n} {menu : Finset (Vertex n)}
    (hk : 0 < k) (hm : LegalMenu k s menu) (h : spread s.burned ≠ univ) :
    (eligible s menu).Nonempty := by
  obtain ⟨v, _, hv⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, h⟩)
  by_cases hr : v ∈ s.revealed
  · exact ⟨v, mem_sdiff.mpr ⟨mem_union_left _ hr, hv⟩⟩
  · have hf : v ∈ fresh s := by simp [fresh, hv, hr]
    have hc : 0 < (fresh s).card := card_pos.mpr ⟨v, hf⟩
    have hmc : 0 < menu.card := by rw [hm.2]; omega
    obtain ⟨a, ha⟩ := card_pos.mp hmc
    exact ⟨a, mem_sdiff.mpr ⟨mem_union_right _ ha,
      fun h => (mem_sdiff.mp (hm.1 ha)).2 (mem_union_left _ h)⟩⟩

private theorem antipode_of_not_near {n : ℕ} (hn : 1 ≤ n) {a b : Vertex n}
    (h : ¬ distance a b ≤ n - 1) : b = a ∆ univ := by
  have hc : (a ∆ b).card ≤ n := by simpa using card_le_univ (a ∆ b)
  change ¬ (a ∆ b).card ≤ n - 1 at h
  have he : a ∆ b = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using
    (show n ≤ (a ∆ b).card by omega))
  rw [← he, symmDiff_symmDiff_cancel_left]

/-- If the radius-r ball around a first source is already burned, and r+t=n-1,
the Arsonist can finish within the next t rounds. -/
private theorem wins_with_ball {n k : ℕ} (hk : 0 < k) (hn : 1 ≤ n) (t : ℕ) (ht : 1 ≤ t)
    (s : State n) (a : Vertex n) (r : ℕ) (horizon : r + t = n - 1)
    (hball : ∀ x, distance a x ≤ r → x ∈ s.burned) : Wins k t s := by
  induction t generalizing s r with
  | zero => omega
  | succ t ih =>
    change spread s.burned = univ ∨ _
    by_cases hfull : spread s.burned = univ
    · exact Or.inl hfull
    · refine Or.inr fun menu hm => ?_
      have hball' : ∀ x, distance a x ≤ r + 1 → x ∈ spread s.burned := by
        intro x hx
        rcases (distance_succ_iff a x r).mp hx with h | ⟨c, hc, hcx⟩
        · exact (mem_spread _ _).mpr (Or.inl (hball x h))
        · exact (mem_spread _ _).mpr (Or.inr ⟨c, hball c hc, hcx⟩)
      obtain ⟨b, hb⟩ := eligible_nonempty hk hm hfull
      refine ⟨b, hb, ?_⟩
      cases t with
      | zero =>
        change (ignite s menu b).burned = univ
        apply eq_univ_of_forall
        intro x
        change x ∈ insert b (spread s.burned)
        by_cases hx : x ∈ spread s.burned
        · exact mem_insert_of_mem hx
        · have hb' := (mem_sdiff.mp hb).2
          have hr : r + 1 = n - 1 := by omega
          have ha₁ := antipode_of_not_near hn (a := a)
            (fun h => hx (hball' x (hr.symm ▸ h)))
          have ha₂ := antipode_of_not_near hn (a := a)
            (fun h => hb' (hball' b (hr.symm ▸ h)))
          rw [ha₁.trans ha₂.symm]
          exact mem_insert_self _ _
      | succ t =>
        apply ih (by omega) (ignite s menu b) (r + 1) (by omega)
        exact fun x hx => mem_insert_of_mem (hball' x hx)

theorem wins_dimension {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) : Wins k n (initial n) := by
  have hs : spread (initial n).burned = ∅ := by simp [initial, spread]
  have hfull : spread (initial n).burned ≠ univ := by
    rw [hs]
    exact fun h => Finset.notMem_empty (∅ : Vertex n) (h.symm ▸ mem_univ _)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine Or.inr fun menu hm => ?_
  obtain ⟨a, ha⟩ := eligible_nonempty hk hm hfull
  refine ⟨a, ha, wins_with_ball hk (by omega) t (by omega) _ a 0 (by omega) ?_⟩
  intro x hx
  have he : a = x := Finset.symmDiff_eq_empty.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
  subst x
  exact mem_insert_self _ _

/-- A finite adaptive strategy branches on which member of its pair is ignited.
A leaf specifies one vertex still unburned at the deadline. -/
inductive SaboteurTree (n : ℕ) where
  | leaf (survivor : Vertex n)
  | offer (left right : Vertex n) (ifLeft ifRight : SaboteurTree n)

/-- Table coordinates are numbered from one. -/
private def coords (n : ℕ) (xs : List ℕ) : Vertex n :=
  univ.filter fun i => i.val + 1 ∈ xs

private def swapCoords {n : ℕ} (i j : ℕ) (a : Vertex n) : Vertex n :=
  univ.filter fun c =>
    if c.val + 1 = i then (coords n [j] ∩ a).Nonempty
    else if c.val + 1 = j then (coords n [i] ∩ a).Nonempty
    else c ∈ a

/-- Menus in normalized subset coordinates.
The frame maps the current normalized coordinates back to the original board. -/
def tableStrategy (n : ℕ) : SaboteurTree n :=
  let vertex := coords n
  let terminal := fun (frame : Vertex n → Vertex n) =>
    let a := frame (vertex ((List.range (n - 1)).map (· + 2)))
    let b := frame univ
    SaboteurTree.offer a b (.leaf b) (.leaf a)
  let roundFour := fun (frame : Vertex n → Vertex n) =>
    if n ≤ 5 then terminal frame
    else
      .offer (frame (vertex [1, 4, 5, 6])) (frame (vertex [1, 3, 5, 6]))
        (terminal frame) (terminal frame)
  let roundThree := fun (frame : Vertex n → Vertex n) =>
    if n ≤ 4 then terminal frame
    else
      .offer (frame (vertex [1, 3, 4])) (frame (vertex [1, 3, 5]))
        (roundFour frame) (roundFour (frame ∘ swapCoords 4 5))
  let roundTwo := fun (frame : Vertex n → Vertex n) =>
    if n ≤ 3 then terminal frame
    else
      .offer (frame (vertex [1, 2])) (frame (vertex [1, 3]))
        (roundThree frame) (roundThree (frame ∘ swapCoords 2 3))
  let one := vertex [1]
  if n = 2 then .offer ∅ one (.leaf one) (.leaf ∅)
  else .offer ∅ one (roundTwo id) (roundTwo (fun a => a ∆ one))


/-- Sources are listed newest first. The most recent fire has radius `r`,
and each earlier fire has radius one larger than the fire after it. -/
private def near {n : ℕ} (v : Vertex n) : List (Vertex n) → ℕ → Bool
  | [], _ => false
  | a :: sources, r => decide (distance a v ≤ r) || near v sources (r + 1)

private theorem near_cons {n : ℕ} (v a : Vertex n) (sources : List (Vertex n)) (r : ℕ) :
    near v (a :: sources) r = true ↔
      distance a v ≤ r ∨ near v sources (r + 1) = true := by
  simp [near]

private theorem near_succ {n : ℕ} (v : Vertex n) (sources : List (Vertex n)) (r : ℕ) :
    near v sources (r + 1) = true ↔
      near v sources r = true ∨ ∃ c, near c sources r = true ∧ Adjacent c v := by
  induction sources generalizing r with
  | nil => simp [near]
  | cons a sources ih =>
    rw [near_cons, distance_succ_iff, ih]
    simp only [near_cons]
    constructor
    · rintro ((h | ⟨c, hc, hv⟩) | h | ⟨c, hc, hv⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨c, Or.inl hc, hv⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨c, Or.inr hc, hv⟩
    · rintro ((h | h) | ⟨c, (hc | hc), hv⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨c, hc, hv⟩)
      · exact Or.inr (Or.inr ⟨c, hc, hv⟩)

private theorem near_zero_cons {n : ℕ} (v a : Vertex n) (sources : List (Vertex n)) :
    near v (a :: sources) 0 = true ↔ v = a ∨ near v sources 1 = true := by
  rw [near_cons, Nat.le_zero]
  rw [distance, card_eq_zero, Finset.symmDiff_eq_empty, eq_comm]

private theorem matches_spread {n : ℕ} {s : State n} {sources : List (Vertex n)}
    (h : ∀ v, v ∈ s.burned ↔ near v sources 0 = true) (v : Vertex n) :
    v ∈ spread s.burned ↔ near v sources 1 = true := by
  rw [mem_spread, near_succ]
  simp only [h]

/-- Check the prescribed menus and surviving vertices using the source distances. -/
def SaboteurTree.check {n : ℕ} (tree : SaboteurTree n) (remaining : ℕ)
    (sources revealed : List (Vertex n)) : Bool :=
  match tree, remaining with
  | .leaf v, 0 => !near v sources 0
  | .offer a b left right, t + 1 =>
      decide (a ≠ b) && !decide (a ∈ revealed) && !decide (b ∈ revealed) &&
        !near a sources 1 && !near b sources 1 &&
        (revealed.all fun v => near v sources 1) &&
        left.check t (a :: sources) (a :: b :: revealed) &&
        right.check t (b :: sources) (a :: b :: revealed)
  | _, _ => false

private theorem SaboteurTree.refutes_wins {n : ℕ} (tree : SaboteurTree n)
    {t : ℕ} {s : State n} {sources revealed : List (Vertex n)}
    (hburned : ∀ v, v ∈ s.burned ↔ near v sources 0 = true)
    (hrevealed : ∀ v, v ∈ s.revealed ↔ v ∈ revealed)
    (hcheck : tree.check t sources revealed = true) : ¬ Wins 2 t s := by
  induction tree generalizing t s sources revealed with
  | leaf v =>
    cases t with
    | zero =>
      intro hw
      have hc : near v sources 0 = false := by simpa [SaboteurTree.check] using hcheck
      exact Bool.noConfusion (hc.symm.trans ((hburned v).mp (hw ▸ mem_univ v)))
    | succ t => simp [SaboteurTree.check] at hcheck
  | offer a b left right ihl ihr =>
    cases t with
    | zero => simp [SaboteurTree.check] at hcheck
    | succ t =>
      simp only [SaboteurTree.check, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true] at hcheck
      rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hne, hra⟩, hrb⟩, hba⟩, hbb⟩, hold⟩, hl⟩, hr⟩
      let menu : Finset (Vertex n) := {a, b}
      have hunburned : ∀ v ∈ menu, v ∉ spread s.burned := by
        intro v hv hb
        have hc := (matches_spread hburned v).mp hb
        simp only [menu, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Bool.noConfusion (hba.symm.trans hc)
        · exact Bool.noConfusion (hbb.symm.trans hc)
      have hfresh : menu ⊆ fresh s := by
        intro v hv
        refine mem_sdiff.mpr ⟨mem_univ v, ?_⟩
        rintro hb
        rcases mem_union.mp hb with hb | hv'
        · exact hunburned v hv hb
        · have hv' := (hrevealed v).mp hv'
          simp only [menu, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hra hv'
          · exact hrb hv'
      have hcard : menu.card = 2 := by simp [menu, hne]
      have hlegal : LegalMenu 2 s menu :=
        ⟨hfresh, hcard.trans (min_eq_left (hcard ▸ card_le_card hfresh)).symm⟩
      have hburned' (v : Vertex n) :
          ∀ x, x ∈ (ignite s menu v).burned ↔ near x (v :: sources) 0 = true := by
        intro x
        change x ∈ insert v (spread s.burned) ↔ _
        rw [mem_insert, matches_spread hburned, near_zero_cons]
      have hrevealed' (v : Vertex n) :
          ∀ x, x ∈ (ignite s menu v).revealed ↔ x ∈ a :: b :: revealed := by
        intro x
        change x ∈ s.revealed ∪ menu ↔ _
        simp [hrevealed, menu]
      intro hw
      rcases hw with hf | hreply
      · exact hunburned a (by simp [menu]) (hf ▸ mem_univ a)
      · obtain ⟨v, hv, hw⟩ := hreply menu hlegal
        obtain ⟨hv, hb⟩ := mem_sdiff.mp hv
        have hvMenu := (mem_union.mp hv).resolve_left fun hm =>
          hb ((matches_spread hburned v).mpr (hold v ((hrevealed v).mp hm)))
        simp only [menu, mem_insert, mem_singleton] at hvMenu
        rcases hvMenu with rfl | rfl
        · exact ihl (hburned' _) (hrevealed' _) hl hw
        · exact ihr (hburned' _) (hrevealed' _) hr hw

set_option maxHeartbeats 4000000 in
-- Kernel reduction checks every branch of the five explicit strategies.
set_option maxRecDepth 8192 in
private theorem table_valid (n : ℕ) (hn : 2 ≤ n) (h6 : n ≤ 6) :
    (tableStrategy n).check (n - 1) [] [] = true := by
  have h : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem lower_bound (n : ℕ) (hn : 2 ≤ n) (h6 : n ≤ 6) :
    ¬ Wins 2 (n - 1) (initial n) :=
  (tableStrategy n).refutes_wins (sources := []) (revealed := [])
    (by simp [initial, near]) (by simp [initial]) (table_valid n hn h6)

private theorem wins_succ {k n t : ℕ} {s : State n} (h : Wins k t s) : Wins k (t + 1) s := by
  induction t generalizing s with
  | zero =>
    left
    apply eq_univ_of_forall
    intro v
    exact (mem_spread _ _).mpr (Or.inl (h ▸ mem_univ v))
  | succ t ih =>
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr fun menu hm =>
        let ⟨v, hv, hw⟩ := h menu hm
        ⟨v, hv, ih hw⟩

private theorem wins_mono {k n t u : ℕ} {s : State n} (hle : t ≤ u)
    (hw : Wins k t s) : Wins k u s := by
  induction hle with
  | refl => exact hw
  | step _ ih => exact wins_succ ih

/-- The least horizon at which the Arsonist has a winning strategy under persistent eligibility. -/
noncomputable def burningTime (k n : ℕ) : ℕ :=
  sInf {t | Wins k t (initial n)}

theorem burning_time_eq_of_bounds {k n t : ℕ}
    (hwin : Wins k (t + 1) (initial n)) (hlose : ¬ Wins k t (initial n)) :
    burningTime k n = t + 1 := by
  have hmem : burningTime k n ∈ {u | Wins k u (initial n)} := Nat.sInf_mem ⟨t + 1, hwin⟩
  refine le_antisymm (Nat.sInf_le hwin) ?_
  by_contra! hlt
  exact hlose (wins_mono (by omega) hmem)

/-- The exact two-liminal burning time with persistent ignition eligibility in dimensions 2–6. -/
theorem burning_time_eq (n : ℕ) (h₂ : 2 ≤ n) (h₆ : n ≤ 6) :
    burningTime 2 n = n := by
  have hn : (n - 1) + 1 = n := by omega
  have hwin := wins_dimension (k := 2) (by decide) h₂
  simpa only [hn] using burning_time_eq_of_bounds (hn.symm ▸ hwin) (lower_bound n h₂ h₆)

end D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
