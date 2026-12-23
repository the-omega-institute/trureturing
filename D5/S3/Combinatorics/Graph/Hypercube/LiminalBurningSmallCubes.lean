/- GID: D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.burning_numbers; instance=D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.star; result=D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningSmallCubes.burning_numbers
   digest: Compute persistent three- and four-liminal burning times on the four-, five- and six-cubes. -/

import D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
import Mathlib.Logic.Equiv.Fintype

/-! Local Hamming geometry for the persistent-reveal hypercube game. -/

set_option autoImplicit false



open Finset
open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning.SmallCubeGeometry

open D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning

/-- Vertices outside the three balls immediately after propagation in round `r`. -/
private def survivors {n : ℕ} (r : ℕ) (b c : Vertex n) : Finset (Vertex n) :=
  univ.filter fun x => r - 1 < x.card ∧ r - 2 < distance x b ∧ r - 3 < distance x c

/-- Available round-four sources whose closed unit neighborhoods miss every potential survivor. -/
private def ineffective (b c : Vertex 6) : Finset (Vertex 6) :=
  (survivors 4 b c).filter fun x => ∀ y ∈ survivors 5 b c, 1 < distance x y

private def checkPair (b c : Vertex 6) : Prop :=
  2 ≤ b.card → 3 ≤ c.card → 2 ≤ distance b c →
    (survivors 5 b c).card ≤ 2 ∧
      ((survivors 5 b c).card = 2 → (ineffective b c).card = 2)

private instance (b c : Vertex 6) : Decidable (checkPair b c) := by
  unfold checkPair
  infer_instance

private def rename {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Vertex n) :=
  e.finsetCongr

@[simp] private theorem card_rename {n : ℕ} (e : Equiv.Perm (Fin n)) (a : Vertex n) :
    (rename e a).card = a.card := card_map _

@[simp] private theorem distance_rename {n : ℕ} (e : Equiv.Perm (Fin n))
    (a b : Vertex n) : distance (rename e a) (rename e b) = distance a b := by
  change (a.map e.toEmbedding ∆ b.map e.toEmbedding).card = (a ∆ b).card
  rw [Finset.symmDiff_def, Finset.symmDiff_def, ← map_sdiff, ← map_sdiff, ← map_union, card_map]

private theorem survivors_rename {n : ℕ} (e : Equiv.Perm (Fin n)) (r : ℕ)
    (b c : Vertex n) :
    survivors r (rename e b) (rename e c) = (survivors r b c).map (rename e).toEmbedding := by
  ext x
  obtain ⟨y, rfl⟩ := (rename e).surjective x
  simp [survivors]

private theorem ineffective_rename (e : Equiv.Perm (Fin 6)) (b c : Vertex 6) :
    ineffective (rename e b) (rename e c) = (ineffective b c).map (rename e).toEmbedding := by
  ext x
  obtain ⟨y, rfl⟩ := (rename e).surjective x
  simp only [ineffective, mem_filter, mem_map_equiv, Equiv.symm_apply_apply,
    survivors_rename, and_congr_right_iff]
  intro _
  constructor
  · intro h z hz
    simpa using h (rename e z) (by simpa)
  · intro h z hz
    obtain ⟨w, rfl⟩ := (rename e).surjective z
    simpa using h w (by simpa using hz)

private theorem checkPair_rename (e : Equiv.Perm (Fin 6)) (b c : Vertex 6) :
    checkPair (rename e b) (rename e c) ↔ checkPair b c := by
  simp [checkPair, survivors_rename, ineffective_rename]

/-- One first-source representative for each possible weight of the second source. -/
private def initialSegment (k : ℕ) : Vertex 6 :=
  univ.filter fun i => i.val < k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Kernel reduction checks the finite menu or survivor conditions.
private theorem checkWeight2 : ∀ c, checkPair (initialSegment 2) c := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Kernel reduction checks the finite menu or survivor conditions.
private theorem checkWeight3 : ∀ c, checkPair (initialSegment 3) c := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Kernel reduction checks the finite menu or survivor conditions.
private theorem checkWeight4 : ∀ c, checkPair (initialSegment 4) c := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Kernel reduction checks the finite menu or survivor conditions.
private theorem checkWeight5 : ∀ c, checkPair (initialSegment 5) c := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- Kernel reduction checks the finite menu or survivor conditions.
private theorem checkWeight6 : ∀ c, checkPair (initialSegment 6) c := by decide

private theorem checkInitialSegments (k : ℕ) (hk : 2 ≤ k) (h6 : k ≤ 6) :
    ∀ c, checkPair (initialSegment k) c := by
  have h : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  exacts [checkWeight2, checkWeight3, checkWeight4, checkWeight5, checkWeight6]

private theorem card_initialSegment (k : ℕ) (hk : 2 ≤ k) (h6 : k ≤ 6) :
    (initialSegment k).card = k := by
  have h : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The normalized round-five survivor bound and the exact obstruction count in round four. -/
private theorem q6_survivors (b c : Vertex 6) (hb : 2 ≤ b.card) (hc : 3 ≤ c.card)
    (hbc : 2 ≤ distance b c) :
    (survivors 5 b c).card ≤ 2 ∧
      ((survivors 5 b c).card = 2 → (ineffective b c).card = 2) := by
  have h6 : b.card ≤ 6 := by simpa using card_le_univ b
  obtain ⟨e, he⟩ := Equiv.Perm.exists_map_finset_eq b (initialSegment b.card)
    (card_initialSegment _ hb h6).symm
  change rename e b = initialSegment b.card at he
  have h : checkPair (rename e b) (rename e c) := he ▸ checkInitialSegments _ hb h6 _
  exact (checkPair_rename e b c).mp h hb hc hbc


end D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning.SmallCubeGeometry

/-! Bounds for the persistent-reveal game with a parameter for the menu size. -/

open Finset
open scoped symmDiff

namespace D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning

private theorem legal_of_card {n k : ℕ} {s : State n} {m : Finset (Vertex n)}
    (hm : m ⊆ fresh s) (hc : m.card = k) : LegalMenu k s m :=
  ⟨hm, hc.trans (min_eq_left (hc ▸ card_le_card hm)).symm⟩

private theorem deny {n k t : ℕ} {s : State n} (m : Finset (Vertex n))
    (hm : LegalMenu k s m) (hne : m.Nonempty)
    (h : ∀ a ∈ eligible s m, ¬ Wins k t (ignite s m a)) : ¬ Wins k (t+1) s := by
  obtain ⟨a, ha⟩ := hne
  have hu : a ∉ spread s.burned := fun hb =>
    (mem_sdiff.mp (hm.1 ha)).2 (mem_union_left _ hb)
  rintro (hall | hw)
  · exact hu (hall ▸ mem_univ a)
  · obtain ⟨b, hb, hw⟩ := hw m hm
    exact h b hb hw

@[simp] private theorem distance_empty {n : ℕ} (x : Vertex n) : distance x ∅ = x.card := by
  change (x ∆ (⊥ : Vertex n)).card = x.card
  rw [symmDiff_bot]

@[simp] private theorem distance_self {n : ℕ} (x : Vertex n) : distance x x = 0 := by
  simp [distance]

private theorem distance_translate {n : ℕ} (a x y : Vertex n) :
    distance (x ∆ a) (y ∆ a) = distance x y := by
  change ((x ∆ a) ∆ (y ∆ a)).card = (x ∆ y).card
  rw [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot]

private theorem distance_flip_of_mem {n : ℕ} {a x : Vertex n} {i : Fin n}
    (hi : i ∈ x ∆ a) : distance (x ∆ {i}) a + 1 = distance x a := by
  have he : (x ∆ a) ∆ {i} = (x ∆ a).erase i := by
    ext j
    by_cases h : j = i
    · subst j
      simp [mem_symmDiff, hi]
    · simp [mem_symmDiff, h]
  unfold distance
  rw [symmDiff_right_comm, he, card_erase_add_one hi]

private theorem distance_flip_le {n : ℕ} (a x : Vertex n) (i : Fin n) :
    distance (x ∆ {i}) a ≤ distance x a + 1 := by
  by_cases h : i ∈ x ∆ a
  · have := distance_flip_of_mem h
    omega
  · have he : (x ∆ a) ∆ {i} = insert i (x ∆ a) := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [mem_symmDiff, h]
      · simp [mem_symmDiff, hj]
    unfold distance
    rw [symmDiff_right_comm, he, card_insert_of_notMem h]

private def ball {n : ℕ} (r : ℕ) (a : Vertex n) : Finset (Vertex n) :=
  univ.filter fun x => distance x a ≤ r

@[simp] private theorem mem_ball {n r : ℕ} {a x : Vertex n} :
    x ∈ ball r a ↔ distance x a ≤ r := by simp [ball]

@[simp] private theorem ball_zero {n : ℕ} (a : Vertex n) : ball 0 a = {a} := by
  ext x
  simp [distance, Finset.card_eq_zero]

private theorem mem_spread_flip {n : ℕ} {s : Finset (Vertex n)} {x : Vertex n} :
    x ∈ spread s ↔ x ∈ s ∨ ∃ a ∈ s, ∃ i : Fin n, a ∆ {i} = x := by
  simp [spread]

private theorem spread_ball {n : ℕ} (r : ℕ) (a : Vertex n) :
    spread (ball r a) = ball (r+1) a := by
  ext x
  rw [mem_spread_flip]
  simp only [mem_ball]
  constructor
  · rintro (hx | ⟨y, hy, i, rfl⟩)
    · exact Nat.le_succ_of_le hx
    · exact (distance_flip_le a y i).trans (Nat.succ_le_succ hy)
  · intro hx
    by_cases h : distance x a ≤ r
    · exact Or.inl h
    · have hn : (x ∆ a).Nonempty := card_pos.mp (by change 0 < distance x a; omega)
      obtain ⟨i, hi⟩ := hn
      refine Or.inr ⟨x ∆ {i}, ?_, i, by simp⟩
      have := distance_flip_of_mem hi
      omega

private theorem spread_union {n : ℕ} (s t : Finset (Vertex n)) :
    spread (s ∪ t) = spread s ∪ spread t := by
  ext x
  simp only [mem_spread_flip, mem_union]
  aesop

private theorem spread_insert {n : ℕ} (a : Vertex n) (s : Finset (Vertex n)) :
    spread (insert a s) = ball 1 a ∪ spread s := by
  rw [insert_eq, spread_union, ← ball_zero a, spread_ball]

private theorem spread_empty {n : ℕ} : spread (∅ : Finset (Vertex n)) = ∅ := by
  simp [spread]

private theorem spread_after_one {n : ℕ} (m : Finset (Vertex n)) (a : Vertex n) :
    spread (ignite (initial n) m a).burned = ball 1 a := by
  change spread (insert a (spread ∅)) = _
  rw [spread_empty, spread_insert, spread_empty, union_empty]

private theorem spread_after_two {n : ℕ} (s₁ s₂ : Finset (Vertex n)) (a b : Vertex n) :
    spread (ignite (ignite (initial n) s₁ a) s₂ b).burned = ball 2 a ∪ ball 1 b := by
  simp only [ignite, spread_insert, initial, spread_empty, union_empty, spread_ball]
  exact union_comm ..

private theorem spread_after_three {n : ℕ} (s₁ s₂ s₃ : Finset (Vertex n)) (a b c : Vertex n) :
    spread (ignite (ignite (ignite (initial n) s₁ a) s₂ b) s₃ c).burned =
      ball 3 a ∪ ball 2 b ∪ ball 1 c := by
  change spread (insert c (spread (ignite (ignite (initial n) s₁ a) s₂ b).burned)) = _
  rw [spread_insert, spread_after_two, spread_union, spread_ball, spread_ball, union_comm]

private theorem spread_after_four {n : ℕ} (s₁ s₂ s₃ s₄ : Finset (Vertex n))
    (a b c x : Vertex n) :
    spread (ignite (ignite (ignite (ignite (initial n) s₁ a) s₂ b) s₃ c) s₄ x).burned =
      ball 4 a ∪ ball 3 b ∪ ball 2 c ∪ ball 1 x := by
  change spread (insert x (spread (ignite (ignite (ignite (initial n) s₁ a) s₂ b) s₃ c).burned)) = _
  rw [spread_insert, spread_after_three, spread_union, spread_union,
    spread_ball, spread_ball, spread_ball, union_comm]

private def translate {n : ℕ} (a : Vertex n) : Equiv.Perm (Vertex n) where
  toFun x := x ∆ a
  invFun x := x ∆ a
  left_inv x := symmDiff_symmDiff_cancel_right a x
  right_inv x := symmDiff_symmDiff_cancel_right a x

@[simp] private theorem translate_symm {n : ℕ} (a : Vertex n) :
    (translate a).symm = translate a := rfl

private theorem distance_translate_left {n : ℕ} (x a : Vertex n) :
    distance x a = (translate a x).card := rfl

private theorem distance_translate_pair {n : ℕ} (a x y : Vertex n) :
    distance (translate a x) (translate a y) = distance x y := distance_translate a x y

private def face (n : ℕ) : Vertex n := univ.filter fun i => i.val < 5

def star (n k : ℕ) : Finset (Vertex n) :=
  insert ∅ ((univ.filter fun i : Fin n => i.val + 1 < k).image fun i => {i})

private def secondPool {n : ℕ} (k : ℕ) (a : Vertex n) : Finset (Vertex n) :=
  ((face n).powerset.filter fun b => distance b a = 2) \ star n k

private def thirdPool {n : ℕ} (b : Vertex n) : Finset (Vertex n) :=
  (face n).powerset.filter fun c => c.card = 3 ∧ (b ∩ c).card = 1 ∧ 1 < distance c b

private def outside {n : ℕ} (s : Finset (Vertex n)) : Finset (Vertex n) := univ \ s

private def CheckStar (n k : ℕ) : Prop :=
  (star n k).card = k ∧ ∀ a ∈ star n k,
    a ⊆ face n ∧ k ≤ (secondPool k a).card ∧
      ∀ x ∈ star n k, x ⊆ face n ∧ distance x a ≤ 2

private instance (n k : ℕ) : Decidable (CheckStar n k) := by
  unfold CheckStar
  infer_instance

private theorem checkStar (n k : ℕ) (hn : n = 4 ∨ n = 5 ∨ n = 6) (hk : k = 3 ∨ k = 4) :
    CheckStar n k := by
  rcases hn with rfl | rfl | rfl <;> rcases hk with rfl | rfl <;> decide

private theorem translate_subset {n : ℕ} {a x f : Vertex n}
    (ha : a ⊆ f) (hx : x ⊆ f) : translate a x ⊆ f :=
  symmDiff_subset_union.trans (union_subset hx ha)

private theorem outside_two_map {n : ℕ} (a b : Vertex n) :
    (outside (ball 2 a ∪ ball 1 b)).map (translate a).toEmbedding =
      outside (ball 2 ∅ ∪ ball 1 (translate a b)) := by
  ext x
  obtain ⟨y, rfl⟩ := (translate a).surjective x
  simp [outside, distance_translate_pair, ← distance_translate_left]

private theorem outside_three_map {n : ℕ} (a b c : Vertex n) :
    (outside (ball 3 a ∪ ball 2 b ∪ ball 1 c)).map (translate a).toEmbedding =
      outside (ball 3 ∅ ∪ ball 2 (translate a b) ∪ ball 1 (translate a c)) := by
  ext x
  obtain ⟨y, rfl⟩ := (translate a).surjective x
  simp [outside, distance_translate_pair, ← distance_translate_left]

private theorem four_survive (b : Vertex 4) (hb : b.card = 2) :
    1 < (outside (ball 2 ∅ ∪ ball 1 b)).card := by
  revert b
  decide

private def CheckThird {n : ℕ} (b : Vertex n) : Prop :=
  4 ≤ (thirdPool b).card ∧
    ∀ c ∈ thirdPool b,
      let v := face n \ (b ∩ c)
      let survives := fun x => 3 < x.card ∧ 2 < distance x b ∧ 1 < distance x c
      survives (face n) ∧ survives v ∧ face n ≠ v

private instance {n : ℕ} (b : Vertex n) : Decidable (CheckThird b) := by
  unfold CheckThird
  infer_instance


set_option maxHeartbeats 8000000 in
-- Kernel reduction checks the finite menu or survivor conditions.
set_option maxRecDepth 4096 in
private theorem checkThird5 (b : Vertex 5) (hb : b ∈ (face 5).powersetCard 2) :
    CheckThird b := by
  have h : (face 5).powersetCard 2 = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} := by decide
  rw [h] at hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxHeartbeats 8000000 in
-- Kernel reduction checks the finite menu or survivor conditions.
set_option maxRecDepth 4096 in
private theorem checkThird6 (b : Vertex 6) (hb : b ∈ (face 6).powersetCard 2) :
    CheckThird b := by
  have h : (face 6).powersetCard 2 = {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}} := by decide
  rw [h] at hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem last_loses {n k : ℕ} {s : State n}
    (h : 1 < (outside (spread s.burned)).card) : ¬ Wins k 1 s := by
  obtain ⟨v, hv, w, hw, hne⟩ := one_lt_card.mp h
  have hv' := (mem_sdiff.mp hv).2
  have hw' := (mem_sdiff.mp hw).2
  rintro (hall | hwin)
  · exact hv' (hall ▸ mem_univ v)
  · obtain ⟨m, hm, hc⟩ := exists_subset_card_eq
      (Nat.min_le_right k (fresh s).card)
    obtain ⟨x, _, hx⟩ := hwin m ⟨hm, hc⟩
    change insert x (spread s.burned) = univ at hx
    have hvx : v = x := (mem_insert.mp (hx ▸ mem_univ v)).resolve_right hv'
    have hwx : w = x := (mem_insert.mp (hx ▸ mem_univ w)).resolve_right hw'
    exact hne (hvx.trans hwx.symm)

private theorem first_two {n k t : ℕ}
    (hstarCheck : CheckStar n k) (hk0 : 0 < k)
    (h : ∀ a ∈ star n k, ∀ (m : Finset (Vertex n)) b,
      (translate a b) ∈ (face n).powersetCard 2 →
      (star n k ∪ m) ⊆ ball 2 a →
      ¬ Wins k t (ignite (ignite (initial n) (star n k) a) m b)) :
    ¬ Wins k (t+2) (initial n) := by
  obtain ⟨hcard, hstar⟩ := hstarCheck
  apply deny (star n k)
  · exact legal_of_card (by simp [fresh, initial, spread_empty]) hcard
  · exact card_pos.mp (by rw [hcard]; exact hk0)
  intro a ha
  have ha' : a ∈ star n k := by simpa [eligible, initial, spread_empty] using ha
  obtain ⟨hface, hpool, hold⟩ := hstar a ha'
  obtain ⟨m, hm, hmc⟩ := exists_subset_card_eq hpool
  have hnew (x : Vertex n) (hx : x ∈ m) :
      x ⊆ face n ∧ distance x a = 2 ∧ x ∉ star n k := by
    simpa [secondPool, and_assoc] using hm hx
  apply deny m
  · apply legal_of_card _ hmc
    intro x hx
    obtain ⟨_, hd, hr⟩ := hnew x hx
    rw [fresh, mem_sdiff, mem_union, not_or, spread_after_one]
    exact ⟨mem_univ _, by simpa [hd, ignite, initial] using hr⟩
  · exact card_pos.mp (hmc ▸ hk0)
  intro b hb
  have hb' : (b ∈ star n k ∨ b ∈ m) ∧ 1 < distance b a := by
    have hh := mem_sdiff.mp hb
    rw [spread_after_one, mem_ball, not_le] at hh
    simpa [ignite, initial] using hh
  have hweight : b ⊆ face n ∧ distance b a = 2 := by
    rcases hb'.1 with hbOld | hbNew
    · obtain ⟨hf, hd⟩ := hold b hbOld
      exact ⟨hf, by omega⟩
    · exact ⟨(hnew b hbNew).1, (hnew b hbNew).2.1⟩
  apply h a ha' m b (mem_powersetCard.mpr
    ⟨translate_subset hface hweight.1, hweight.2⟩)
  intro x hx
  rw [mem_ball]
  rcases mem_union.mp hx with hx | hx
  · exact (hold x hx).2
  · exact (hnew x hx).2.1.le

/-- A three- or four-reveal Saboteur forces a fourth round on the four-cube. -/
private theorem q4_lower (k : ℕ) (hk : k = 3 ∨ k = 4) : ¬ Wins k 3 (initial 4) := by
  apply first_two (checkStar 4 k (Or.inl rfl) hk) (by omega)
  intro a _ m b hb _
  apply last_loses
  rw [spread_after_two, ← card_map (translate a).toEmbedding, outside_two_map]
  exact four_survive _ (mem_powersetCard.mp hb).2

private theorem five_round_lower {n k : ℕ} (hn : n = 5 ∨ n = 6) (hk : k = 3 ∨ k = 4) :
    ¬ Wins k 4 (initial n) := by
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> decide
  have hk4 : k ≤ 4 := by rcases hk with rfl | rfl <;> decide
  apply first_two (checkStar n k (Or.inr hn) hk) hk0
  intro a _ m b hb hold
  have hcheck : CheckThird (translate a b) := by
    rcases hn with rfl | rfl
    · exact checkThird5 _ hb
    · exact checkThird6 _ hb
  obtain ⟨hpool, hsurvive⟩ := hcheck
  obtain ⟨p, hp, hpc⟩ := exists_subset_card_eq (hk4.trans hpool)
  let menu := p.map (translate a).symm.toEmbedding
  have hmenu {x : Vertex n} (hx : x ∈ menu) : translate a x ∈ thirdPool (translate a b) := by
    apply hp
    simpa only [menu, mem_map_equiv, Equiv.symm_symm] using hx
  have hfresh : menu ⊆ fresh (ignite (ignite (initial n) (star n k) a) m b) := by
    intro x hx
    have ⟨_, hcard, _, hdist⟩ := mem_filter.mp (hmenu hx)
    rw [distance_translate_pair] at hdist
    change distance x a = 3 at hcard
    have hxold : x ∉ star n k ∪ m := fun hh => by
      have := mem_ball.mp (hold hh)
      omega
    rw [fresh, mem_sdiff, mem_union, not_or, spread_after_two]
    refine ⟨mem_univ _, ?_, ?_⟩
    · simpa only [mem_union, not_or, mem_ball, not_le] using
        (show 2 < distance x a ∧ 1 < distance x b from ⟨by omega, hdist⟩)
    · simpa [ignite, initial] using hxold
  have hmc : menu.card = k := (card_map _).trans hpc
  apply deny menu (legal_of_card hfresh hmc) (card_pos.mp (hmc ▸ hk0))
  intro c hc
  have hcu := mem_sdiff.mp hc
  have hcm : c ∈ menu := (mem_union.mp hcu.1).resolve_left fun hcOld =>
    hcu.2 (by
      rw [spread_after_two]
      exact mem_union_left _ (hold (by simpa [ignite, initial] using hcOld)))
  obtain ⟨hfull, hmissing, hne⟩ := hsurvive _ (hmenu hcm)
  apply last_loses
  rw [spread_after_three, ← card_map (translate a).toEmbedding, outside_three_map]
  apply one_lt_card.mpr
  refine ⟨face n, ?_, face n \ (translate a b ∩ translate a c), ?_, hne⟩
  · simpa [outside] using hfull
  · simpa [outside] using hmissing

/-- A three- or four-reveal Saboteur forces a fifth round on the five-cube. -/
private theorem q5_lower (k : ℕ) (hk : k = 3 ∨ k = 4) : ¬ Wins k 4 (initial 5) :=
  five_round_lower (Or.inl rfl) hk

/-- The same three menus lie in a five-dimensional face of the six-cube. -/
private theorem q6_lower (k : ℕ) (hk : k = 3 ∨ k = 4) : ¬ Wins k 4 (initial 6) :=
  five_round_lower (Or.inr rfl) hk

@[simp] private theorem mem_outside {n : ℕ} {s : Finset (Vertex n)} {x : Vertex n} :
    x ∈ outside s ↔ x ∉ s := by simp [outside]

private theorem outside_mono {n : ℕ} {s t : Finset (Vertex n)} (h : s ⊆ t) :
    outside t ⊆ outside s := fun _ hx => mem_outside.mpr fun hs => mem_outside.mp hx (h hs)

private theorem menu_eq_fresh {n k : ℕ} {s : State n} {m : Finset (Vertex n)}
    (hm : LegalMenu k s m) (hk : (fresh s).card ≤ k) : m = fresh s :=
  eq_of_subset_of_card_le hm.1 (by rw [hm.2, min_eq_right hk])

private theorem eligible_of_menu {n k : ℕ} {s : State n} {m : Finset (Vertex n)}
    (hm : LegalMenu k s m) : m ⊆ eligible s m := by
  intro x hx
  exact mem_sdiff.mpr ⟨mem_union_right _ hx, fun hb =>
    (mem_sdiff.mp (hm.1 hx)).2 (mem_union_left _ hb)⟩

private theorem eligible_all {n : ℕ} {s : State n} {x : Vertex n}
    (hx : x ∈ outside (spread s.burned)) : x ∈ eligible s (fresh s) := by
  apply mem_sdiff.mpr
  refine ⟨?_, mem_outside.mp hx⟩
  by_cases hr : x ∈ s.revealed
  · exact mem_union_left _ hr
  · exact mem_union_right _ (by simpa [fresh, hr] using hx)

private theorem choose_eligible {n k : ℕ} {s : State n} {m bad : Finset (Vertex n)}
    {good : Vertex n → Prop} (hm : LegalMenu k s m) (hbad : bad.card < k)
    (hgood : ∃ x ∈ outside (spread s.burned), good x)
    (hcover : ∀ x ∈ outside (spread s.burned), ¬ good x → x ∈ bad) :
    ∃ x ∈ eligible s m, good x := by
  classical
  by_cases hk : (fresh s).card ≤ k
  · obtain ⟨x, hx, hg⟩ := hgood
    exact ⟨x, menu_eq_fresh hm hk ▸ eligible_all hx, hg⟩
  · by_contra hn
    have hsub : m ⊆ bad := fun x hx =>
      hcover x (mem_outside.mpr (mem_sdiff.mp (eligible_of_menu hm hx)).2)
        (fun hg => hn ⟨x, eligible_of_menu hm hx, hg⟩)
    have hmc : m.card = k := hm.2.trans (min_eq_left (by omega))
    exact (not_lt_of_ge (hmc ▸ card_le_card hsub)) hbad

private theorem advance {n k t : ℕ} {s : State n} (hk : 0 < k)
    (h : ∀ m x, LegalMenu k s m → x ∈ eligible s m → Wins k t (ignite s m x)) :
    Wins k (t+1) s := by
  by_cases hall : spread s.burned = univ
  · exact Or.inl hall
  refine Or.inr fun m hm => ?_
  obtain ⟨y, hy⟩ := nonempty_of_ne_empty (s := outside (spread s.burned)) (by
      simpa [outside, sdiff_eq_empty_iff_subset, univ_subset_iff] using hall)
  obtain ⟨x, hx, _⟩ := choose_eligible (good := fun _ => True) (bad := ∅) hm
    (by simpa using hk) ⟨y, hy, trivial⟩ (fun _ _ hn => (hn trivial).elim)
  exact ⟨x, hx, h m x hm hx⟩

private theorem finish {n k : ℕ} {s : State n} (hk : 0 < k)
    (hcard : (outside (spread s.burned)).card ≤ 1) : Wins k 1 s := by
  apply advance hk
  intro m x _ hx
  have hxu : x ∈ outside (spread s.burned) := mem_outside.mpr (mem_sdiff.mp hx).2
  change insert x (spread s.burned) = univ
  apply eq_univ_of_forall
  intro y
  by_cases hy : y ∈ spread s.burned
  · exact mem_insert_of_mem hy
  · exact mem_insert.mpr (Or.inl (card_le_one.mp hcard y (mem_outside.mpr hy) x hxu))

private theorem spread_mono {n : ℕ} {s t : Finset (Vertex n)} (h : s ⊆ t) :
    spread s ⊆ spread t := by
  intro x hx
  rw [mem_spread_flip] at hx ⊢
  rcases hx with hx | ⟨a, ha, i, hi⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨a, h ha, i, hi⟩

private theorem q4_upper (k : ℕ) (hk : 0 < k) : Wins k 4 (initial 4) :=
  wins_dimension hk (by decide)

private theorem q5_upper (k : ℕ) (hk : 0 < k) : Wins k 5 (initial 5) :=
  wins_dimension hk (by decide)

open SmallCubeGeometry in
private theorem mem_survivors_translate {n r : ℕ} (a b c x : Vertex n) :
    translate a x ∈ survivors r (translate a b) (translate a c) ↔
      x ∈ outside (ball (r-1) a ∪ ball (r-2) b ∪ ball (r-3) c) := by
  change _ ∈ univ.filter _ ↔ _
  simp only [mem_filter, mem_univ, true_and, mem_outside, mem_union, mem_ball, not_or, not_le]
  change (r - 1 < distance x a ∧ r - 2 < distance (translate a x) (translate a b) ∧
    r - 3 < distance (translate a x) (translate a c)) ↔ _
  rw [distance_translate_pair, distance_translate_pair]
  exact and_assoc.symm

private theorem finish_two_normalized {n k : ℕ} (hk : 3 ≤ k) (s : State n)
    (a : Vertex n) (H U badNormalized : Finset (Vertex n))
    (hH : H.card ≤ 2) (hbad : H.card = 2 → badNormalized.card = 2)
    (hU : ∀ x : Vertex n, translate a x ∈ U ↔ x ∈ outside (spread s.burned))
    (hHU : H ⊆ U)
    (hbadMem : ∀ z ∈ U, (∀ y ∈ H, 1 < distance z y) → z ∈ badNormalized)
    (hnext : ∀ m x, (outside (spread (ignite s m x).burned)).map (translate a).toEmbedding =
        H \ ball 1 (translate a x)) : Wins k 2 s := by
  have hk0 : 0 < k := by omega
  by_cases hs : H.card ≤ 1
  · apply advance hk0
    intro m x _ _
    apply finish hk0
    rw [← card_map (translate a).toEmbedding, hnext]
    exact (card_le_card sdiff_subset).trans hs
  have htwo : H.card = 2 := by omega
  by_cases hfull : spread s.burned = univ
  · exact Or.inl hfull
  refine Or.inr fun m hm => ?_
  have hgood : ∃ x ∈ outside (spread s.burned), ∃ y ∈ H, distance (translate a x) y ≤ 1 := by
    have hne : H.Nonempty := card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hne
    obtain ⟨x, rfl⟩ := (translate a).surjective y
    refine ⟨x, ?_, translate a x, hy, ?_⟩
    · exact (hU x).mp (hHU hy)
    · rw [distance_self]
      exact Nat.zero_le _
  let bad := badNormalized.map (translate a).symm.toEmbedding
  have hbadk : bad.card < k := by
    change #(Finset.map _ _) < k
    rw [card_map, hbad htwo]
    omega
  have hcover (x : Vertex n) (hx : x ∈ outside (spread s.burned))
      (hn : ¬ ∃ y ∈ H, distance (translate a x) y ≤ 1) : x ∈ bad := by
    simp only [bad, mem_map_equiv, Equiv.symm_symm]
    exact hbadMem _ ((hU x).mpr hx) (fun y hy => Nat.lt_of_not_ge fun hd => hn ⟨y, hy, hd⟩)
  obtain ⟨x, hx, y, hy, hd⟩ := choose_eligible hm hbadk hgood hcover
  refine ⟨x, hx, finish hk0 ?_⟩
  rw [← card_map (translate a).toEmbedding, hnext]
  have hyball : y ∈ ball 1 (translate a x) := mem_ball.mpr
    (by simpa only [distance, symmDiff_comm y (translate a x)] using hd)
  have hsub : H \ ball 1 (translate a x) ⊂ H := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
    intro he
    exact (mem_sdiff.mp (he.symm ▸ hy)).2 hyball
  have hlt := card_lt_card hsub
  omega

set_option maxHeartbeats 300000 in
-- Kernel reduction checks the finite menu or survivor conditions.
private theorem q6_last_two (k : ℕ) (hk : 3 ≤ k) (s₁ s₂ s₃ : Finset (Vertex 6))
    (a b c : Vertex 6) (hb : 2 ≤ distance b a) (hc : 3 ≤ distance c a)
    (hbc : 2 ≤ distance c b) :
    Wins k 2 (ignite (ignite (ignite (initial 6) s₁ a) s₂ b) s₃ c) := by
  let s := ignite (ignite (ignite (initial 6) s₁ a) s₂ b) s₃ c
  let B := translate a b
  let C := translate a c
  let H := SmallCubeGeometry.survivors 5 B C
  let U := SmallCubeGeometry.survivors 4 B C
  change Wins k 2 s
  have hb' : 2 ≤ B.card := hb
  have hc' : 3 ≤ C.card := hc
  have hbc' : 2 ≤ distance B C := by
    change 2 ≤ distance (translate a b) (translate a c)
    rwa [distance_translate_pair, show distance b c = distance c b from congrArg card (symmDiff_comm b c)]
  obtain ⟨hH, hbad⟩ := SmallCubeGeometry.q6_survivors B C hb' hc' hbc'
  change H.card ≤ 2 at hH
  change H.card = 2 → _ at hbad
  have hU (x : Vertex 6) : translate a x ∈ U ↔ x ∈ outside (spread s.burned) := by
    rw [show spread s.burned = _ from spread_after_three s₁ s₂ s₃ a b c]
    exact mem_survivors_translate a b c x (r := 4)
  have hHU : H ⊆ U := by
    intro x hx
    obtain ⟨y, rfl⟩ := (translate a).surjective x
    have hy := (mem_survivors_translate a b c y (r := 5)).mp hx
    apply (mem_survivors_translate a b c y (r := 4)).mpr
    simp only [mem_outside, mem_union, not_or, mem_ball, not_le] at hy ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hnext (m : Finset (Vertex 6)) (x : Vertex 6) :
      (outside (spread (ignite s m x).burned)).map (translate a).toEmbedding =
        H \ ball 1 (translate a x) := by
    ext y
    obtain ⟨z, rfl⟩ := (translate a).surjective y
    rw [mem_map_equiv, Equiv.symm_apply_apply, mem_sdiff,
      mem_survivors_translate a b c z (r := 5)]
    change _ ∈ outside (spread (ignite (ignite (ignite (ignite (initial 6) s₁ a) s₂ b) s₃ c) m x).burned) ↔ _
    rw [spread_after_four]
    simp [distance_translate_pair, and_assoc]
  apply finish_two_normalized hk s a H U (SmallCubeGeometry.ineffective B C)
    hH hbad hU hHU _ hnext
  intro z hz hd
  exact mem_filter.mpr ⟨hz, hd⟩

/-- Three fresh reveals suffice to force an effective fourth source in the six-cube. -/
private theorem q6_upper (k : ℕ) (hk : 3 ≤ k) : Wins k 5 (initial 6) := by
  have hk0 : 0 < k := by omega
  apply advance hk0
  intro s₁ a _ _
  apply advance hk0
  intro s₂ b _ hb
  have hb' := (mem_sdiff.mp hb).2
  rw [spread_after_one, mem_ball, not_le] at hb'
  apply advance hk0
  intro s₃ c _ hc
  have hc' := (mem_sdiff.mp hc).2
  rw [spread_after_two, mem_union, not_or, mem_ball, mem_ball, not_le, not_le] at hc'
  exact q6_last_two k hk s₁ s₂ s₃ a b c (by omega) (by omega) (by omega)

/-- The exact persistent burning times at capacities three and four. -/
theorem burning_numbers (n k : ℕ) (hn : 4 ≤ n) (h₆ : n ≤ 6) (hk : k = 3 ∨ k = 4) :
    burningTime k n = min n 5 := by
  have hk3 : 3 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hd : n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases hd with rfl | rfl | rfl
  · exact burning_time_eq_of_bounds (q4_upper k hk0) (q4_lower k hk)
  · exact burning_time_eq_of_bounds (q5_upper k hk0) (q5_lower k hk)
  · exact burning_time_eq_of_bounds (q6_upper k hk3) (q6_lower k hk)

end D5.S3.Combinatorics.Graph.Hypercube.LiminalBurning
