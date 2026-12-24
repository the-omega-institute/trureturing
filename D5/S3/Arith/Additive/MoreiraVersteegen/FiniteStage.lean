/- GID: D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage
   generality: G
   mirror-B: D5/B/S3/Arith/Additive/MoreiraVersteegen/FiniteStage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Order.Interval.Finset.Nat]
   utility: none
   digest: Exact cell quotas and simultaneous hitting of every contained translate of a finite pattern. -/

import D5.S3.Combinatorics.Probability.FiniteLovaszLocalLemma
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-!
Finite-stage hitting for Moreira–Versteegen Question 9.3.
Each outcome chooses one point in each cell. The local lemma supplies a tuple
hitting all the translates, after which each point is extended to its cell quota.
-/

namespace MoreiraVersteegen

open scoped BigOperators
open MathlibExt.Probability.Combinatorics.LovaszLocalLemma
open Finset

attribute [local instance] Classical.propDecidable

private noncomputable def uniformWeight (Ω : Type*) [Fintype Ω] (_ : Ω) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹

private theorem uniform_weight_sum (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    ∑ ω : Ω, uniformWeight Ω ω = 1 := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := Ω)))
  simp only [uniformWeight, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

private def rectangle {J : Type*} {X : J → Type*}
    (U : ∀ j, Finset (X j)) : Set (∀ j, X j) :=
  {ω | ∀ j, ω j ∈ U j}

private theorem uniform_rectangle_prob
    {J : Type*} [Fintype J] [DecidableEq J]
    {X : J → Type*} [∀ j, Fintype (X j)]
    (U : ∀ j, Finset (X j)) :
    prob (uniformWeight (∀ j, X j)) (rectangle U) =
      ∏ j, ((U j).card : ℝ) / (Fintype.card (X j) : ℝ) := by
  classical
  have hfilter :
      (univ : Finset (∀ j, X j)).filter (· ∈ rectangle U) = Fintype.piFinset U := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    rfl
  unfold prob
  rw [← Finset.sum_filter, hfilter]
  simp only [uniformWeight, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  simp only [Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

/-- A full conjunction of nonneighbors is a rectangle. At each coordinate
one of the two rectangles in the joint event permits every value. -/
private theorem rectangle_dependency
    {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (U : I → ∀ j, Finset (X j)) (i : I) (S : Finset I)
    (hsep : ∀ l ∈ S, ∀ j, U i j = univ ∨ U l j = univ) :
    prob (uniformWeight (∀ j, X j))
        {ω | ω ∈ rectangle (U i) ∧ ∀ l ∈ S, ω ∈ rectangle (U l)} =
      prob (uniformWeight (∀ j, X j)) (rectangle (U i)) *
        prob (uniformWeight (∀ j, X j)) {ω | ∀ l ∈ S, ω ∈ rectangle (U l)} := by
  classical
  let V (j : J) : Finset (X j) :=
    univ.filter (fun x => ∀ l ∈ S, x ∈ U l j)
  have hall : ({ω | ∀ l ∈ S, ω ∈ rectangle (U l)} : Set (∀ j, X j)) = rectangle V := by
    ext ω
    constructor
    · intro h j
      exact mem_filter.mpr ⟨mem_univ _, fun l hl => h l hl j⟩
    · intro h l hl j
      exact (mem_filter.mp (h j)).2 l hl
  have hjoint :
      ({ω | ω ∈ rectangle (U i) ∧ ∀ l ∈ S, ω ∈ rectangle (U l)} :
        Set (∀ j, X j)) = rectangle (fun j => U i j ∩ V j) := by
    ext ω
    have hV : (∀ l ∈ S, ω ∈ rectangle (U l)) ↔ ω ∈ rectangle V :=
      Set.ext_iff.mp hall ω
    change (ω ∈ rectangle (U i) ∧ ∀ l ∈ S, ω ∈ rectangle (U l)) ↔ _
    rw [hV]
    change ((∀ j, ω j ∈ U i j) ∧ (∀ j, ω j ∈ V j)) ↔
      ∀ j, ω j ∈ U i j ∩ V j
    constructor
    · intro h j
      exact mem_inter.mpr ⟨h.1 j, h.2 j⟩
    · intro h
      exact ⟨fun j => (mem_inter.mp (h j)).1, fun j => (mem_inter.mp (h j)).2⟩
  simp only [hjoint, hall, uniform_rectangle_prob, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hcard : (Fintype.card (X j) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos (α := X j)))
  by_cases hi : U i j = univ
  · simp [hi, hcard]
  · have hV : V j = univ := by
      apply filter_eq_self.mpr
      intro x _ l hl
      have hluniv := (hsep l hl j).resolve_left hi
      rw [hluniv]
      exact mem_univ _
    simp [hV, hcard]

private theorem exists_avoiding_rectangles
    {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    {X : J → Type*} [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]
    (U : I → ∀ j, Finset (X j)) (G : SimpleGraph I) [DecidableRel G.Adj]
    (p : ℝ) (d : ℕ) (hp : 0 ≤ p) (hdegree : G.maxDegree ≤ d)
    (hmass : ∀ i, prob (uniformWeight (∀ j, X j)) (rectangle (U i)) ≤ p)
    (hsep : ∀ i l, i ≠ l → ¬G.Adj i l → ∀ j, U i j = univ ∨ U l j = univ)
    (hsmall : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    ∃ ω : ∀ j, X j, ∀ i, ω ∉ rectangle (U i) := by
  classical
  have hdep (i : I) (S : Finset I) (hS : ∀ l ∈ S, l ∉ insert i (G.neighborSet i)) :
      prob (uniformWeight (∀ j, X j))
          {ω | ω ∈ rectangle (U i) ∧ ∀ l ∈ S, ω ∈ rectangle (U l)} =
        prob (uniformWeight (∀ j, X j)) (rectangle (U i)) *
          prob (uniformWeight (∀ j, X j)) {ω | ∀ l ∈ S, ω ∈ rectangle (U l)} := by
    apply rectangle_dependency U i S
    intro l hl
    have hli : l ≠ i := fun heq => hS l hl (Set.mem_insert_iff.mpr (Or.inl heq))
    have hnot : ¬G.Adj i l :=
      fun hadj => hS l hl (Set.mem_insert_iff.mpr (Or.inr ((G.mem_neighborSet i l).mpr hadj)))
    exact hsep i l hli.symm hnot
  have hpos := lovasz_local_lemma_symmetric_finite
    (uniformWeight (∀ j, X j)) (fun _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (uniform_weight_sum (∀ j, X j)) (fun i => rectangle (U i)) G p d hp hdegree
    (fun i => by simpa only [prob] using hmass i)
    (fun i S hS => by simpa only [prob, Set.mem_setOf_eq] using hdep i S hS)
    hsmall
  by_contra h
  have hnone (ω : ∀ j, X j) : ¬ (∀ i, ω ∉ rectangle (U i)) :=
    fun hω => h ⟨ω, hω⟩
  have hzero :
      (∑ ω : (∀ j, X j), (if ∀ i, ω ∉ rectangle (U i)
        then uniformWeight (∀ j, X j) ω else 0)) = 0 := by
    simp [hnone]
  exact (not_lt_of_ge hzero.le) hpos

/-- The cell with number `j` has `L` consecutive natural numbers. -/
def cell (L j : ℕ) : Finset ℕ :=
  Ico (j * L) ((j + 1) * L)

private theorem cell_card (L j : ℕ) : (cell L j).card = L := by
  rw [cell, Nat.card_Ico, Nat.add_mul]
  simp

private theorem cell_mem_unique {L j l x : ℕ}
    (hj : x ∈ cell L j) (hl : x ∈ cell L l) : j = l := by
  have hj' := mem_Ico.mp hj
  have hl' := mem_Ico.mp hl
  rcases lt_trichotomy j l with h | h | h
  · have hle : (j + 1) * L ≤ l * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
    exact (Nat.not_lt_of_ge (hle.trans hl'.1) hj'.2).elim
  · exact h
  · have hle : (l + 1) * L ≤ j * L := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
    exact (Nat.not_lt_of_ge (hle.trans hj'.1) hl'.2).elim

private def translate (B : Finset ℕ) (c : ℕ) : Finset ℕ :=
  B.image (fun b => b + c)

private theorem translate_card (B : Finset ℕ) (c : ℕ) :
    (translate B c).card = B.card := by
  apply card_image_of_injective
  intro x y hxy
  exact Nat.add_right_cancel hxy

private noncomputable def missChoices (C T : Finset ℕ) : Finset C :=
  univ.filter (fun x : C => (x : ℕ) ∉ T)

private theorem miss_choices_card (C T : Finset ℕ) :
    (missChoices C T).card = C.card - (T ∩ C).card := by
  have hcard : (missChoices C T).card = (C \ T).card := by
    simp only [missChoices, Finset.univ_eq_attach, Finset.sdiff_eq_filter]
    rw [Finset.filter_attach (fun x : ℕ => x ∉ T) C, card_map, card_attach]
  have hpart := card_inter_add_card_sdiff C T
  rw [inter_comm C T] at hpart
  omega

private theorem miss_choices_eq_univ {C T : Finset ℕ} (h : ¬ (T ∩ C).Nonempty) :
    missChoices C T = univ := by
  unfold missChoices
  apply filter_eq_self.mpr
  intro x _ hx
  exact h ⟨x, mem_inter.mpr ⟨hx, x.property⟩⟩

/-- Bernoulli bounds the fraction of choices missing `T` in one cell. -/
private theorem miss_fraction_le {L : ℕ} (hL : 2 ≤ L) (j : ℕ) (T : Finset ℕ) :
    ((missChoices (cell L j) T).card : ℝ) / (Fintype.card (cell L j) : ℝ) ≤
      (1 - 1 / (L : ℝ)) ^ (T ∩ cell L j).card := by
  let s := (T ∩ cell L j).card
  have hs : s ≤ L := by
    rw [← cell_card L j]
    exact card_le_card (fun _ hx => (mem_inter.mp hx).2)
  have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLn : (L : ℝ) ≠ 0 := by linarith
  have hLpos : (0 : ℝ) < L := by linarith
  have hq : 0 ≤ (1 - 1 / (L : ℝ)) :=
    sub_nonneg.mpr ((div_le_one hLpos).mpr hL')
  rw [miss_choices_card, Fintype.card_coe, cell_card]
  change ((L - s : ℕ) : ℝ) / (L : ℝ) ≤ (1 - 1 / (L : ℝ)) ^ s
  rw [Nat.cast_sub hs]
  calc
    ((L : ℝ) - (s : ℝ)) / (L : ℝ) =
        1 + (s : ℝ) * ((1 - 1 / (L : ℝ)) - 1) := by
      rw [sub_div, div_self hLn]
      simp only [div_eq_mul_inv, one_mul]
      ring
    _ ≤ (1 - 1 / (L : ℝ)) ^ s := one_add_mul_sub_le_pow (by linarith) s

/-- Prescribe a positive quota in every cell and hit every translate contained
in the stage. The cell numbers in `J` may be arbitrary. -/
theorem finite_cell_translates_hit
    (L k : ℕ) (hL : 2 ≤ L) (hk : 0 < k)
    (hsmall : Real.exp 1 * (1 - 1 / (L : ℝ)) ^ k *
      ((L : ℝ) * (k : ℝ) ^ 2 + 1) ≤ 1)
    (J B : Finset ℕ) (hB : B.card = k)
    (r : ℕ → ℕ) (hr : ∀ j ∈ J, 1 ≤ r j ∧ r j ≤ L) :
    ∃ D : Finset ℕ,
      D ⊆ J.biUnion (cell L) ∧
      (∀ j ∈ J, (D ∩ cell L j).card = r j) ∧
      (∀ c : ℕ, B.image (fun b => b + c) ⊆ J.biUnion (cell L) →
        (D ∩ B.image (fun b => b + c)).Nonempty) := by
  classical
  let stage := J.biUnion (cell L)
  have hBpos : 0 < B.card := hB.symm ▸ hk
  obtain ⟨b₀, hb₀⟩ := card_pos.mp hBpos
  -- Translating the fixed point b₀ bounds the shift index by a finite image.
  let shifts := (stage.image (fun y => y - b₀)).filter (fun c => translate B c ⊆ stage)
  have mem_shifts (c : ℕ) : c ∈ shifts ↔ translate B c ⊆ stage := by
    constructor
    · intro hc
      exact (mem_filter.mp hc).2
    · intro hc
      have hpoint : b₀ + c ∈ stage := hc (mem_image.mpr ⟨b₀, hb₀, rfl⟩)
      exact mem_filter.mpr ⟨mem_image.mpr ⟨b₀ + c, hpoint, by omega⟩, hc⟩
  let I := ↥shifts
  let X (j : J) := ↥(cell L j.val)
  letI (j : J) : Fintype (X j) := Finset.fintypeCoeSort _
  letI (j : J) : Nonempty (X j) := by
    have hcard : 0 < (cell L j.val).card := by
      rw [cell_card]
      omega
    obtain ⟨x, hx⟩ := card_pos.mp hcard
    exact ⟨⟨x, hx⟩⟩

  let piece (i : I) (j : J) := translate B i.val ∩ cell L j.val
  let touched (i : I) : Finset J := univ.filter (fun j => (piece i j).Nonempty)
  have piece_disjoint (i : I) :
      ((univ : Finset J) : Set J).PairwiseDisjoint (piece i) := by
    intro j _ l _ hjl
    apply Finset.disjoint_left.mpr
    intro x hxj hxl
    apply hjl
    exact Subtype.ext (cell_mem_unique (mem_inter.mp hxj).2 (mem_inter.mp hxl).2)
  have sum_piece_cards (i : I) : ∑ j : J, (piece i j).card = k := by
    have hUnion : (univ : Finset J).biUnion (piece i) = translate B i.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp hj).1
      · intro hx
        have hstage := (mem_shifts i.val).mp i.property hx
        obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hstage
        exact mem_biUnion.mpr ⟨⟨j, hj⟩, mem_univ _, mem_inter.mpr ⟨hx, hxj⟩⟩
    rw [← card_biUnion (s := (univ : Finset J)) (piece_disjoint i),
      hUnion, translate_card, hB]
  have touched_card_le (i : I) : (touched i).card ≤ k := by
    calc
      (touched i).card = ∑ j : J, (if (piece i j).Nonempty then 1 else 0) := by
        change (univ.filter (fun j : J => (piece i j).Nonempty)).card = _
        rw [card_eq_sum_ones, Finset.sum_filter]
      _ ≤ ∑ j : J, (piece i j).card := by
        apply sum_le_sum
        intro j _
        by_cases hj : (piece i j).Nonempty
        · simpa only [ite_eq_left hj] using (one_le_card.mpr hj)
        · simp [hj]
      _ = k := sum_piece_cards i

  let incident (j : J) : Finset I := univ.filter (fun i => j ∈ touched i)
  have incident_card_le (j : J) : (incident j).card ≤ L * k := by
    have hsubset :
        (incident j).image (fun i : I => i.val) ⊆
          Finset.image₂ (fun y b => y - b) (cell L j.val) B := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      have hj := (mem_filter.mp hi).2
      obtain ⟨y, hy⟩ := (mem_filter.mp hj).2
      obtain ⟨b, hb, hby⟩ := mem_image.mp (mem_inter.mp hy).1
      exact Finset.mem_image₂.mpr ⟨y, (mem_inter.mp hy).2, b, hb, by omega⟩
    calc
      (incident j).card = ((incident j).image (fun i : I => i.val)).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (Finset.image₂ (fun y b => y - b) (cell L j.val) B).card :=
        card_le_card hsubset
      _ ≤ L * k := by
        simpa only [cell_card, hB] using
          Finset.card_image₂_le (fun y b => y - b) (cell L j.val) B

  let G : SimpleGraph I :=
    { Adj := fun i l => i ≠ l ∧ ∃ j, j ∈ touched i ∧ j ∈ touched l
      symm := ⟨fun _ _ ⟨hne, j, hj, hl⟩ => ⟨hne.symm, j, hl, hj⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  letI : DecidableRel G.Adj := fun i l => Classical.propDecidable (G.Adj i l)
  have max_degree : G.maxDegree ≤ L * k ^ 2 := by
    apply G.maxDegree_le_of_forall_degree_le
    intro i
    rw [← G.card_neighborFinset_eq_degree]
    have hsubset : G.neighborFinset i ⊆ (touched i).biUnion incident := by
      intro l hl
      obtain ⟨_, j, hj, hjl⟩ := (G.mem_neighborFinset i l).mp hl
      exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, hjl⟩⟩
    calc
      (G.neighborFinset i).card ≤ ((touched i).biUnion incident).card :=
        card_le_card hsubset
      _ ≤ (touched i).card * (L * k) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun j _ => incident_card_le j)
      _ ≤ k * (L * k) := Nat.mul_le_mul_right _ (touched_card_le i)
      _ = L * k ^ 2 := by ring

  let U (i : I) (j : J) : Finset (X j) := missChoices (cell L j.val) (translate B i.val)
  let q : ℝ := 1 - 1 / (L : ℝ)
  have hL' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hLpos : (0 : ℝ) < L := by linarith
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hLpos).mpr hL')
  have miss_mass (i : I) :
      prob (uniformWeight (∀ j : J, X j)) (rectangle (U i)) ≤ q ^ k := by
    rw [uniform_rectangle_prob]
    calc
      (∏ j : J, ((U i j).card : ℝ) / (Fintype.card (X j) : ℝ)) ≤
          ∏ j : J, q ^ (piece i j).card := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · intro j _
          exact miss_fraction_le hL j.val (translate B i.val)
      _ = q ^ k := by
        rw [Finset.prod_pow_eq_pow_sum, sum_piece_cards i]
  have separated (i l : I) (hne : i ≠ l) (hnadj : ¬G.Adj i l) (j : J) :
      U i j = univ ∨ U l j = univ := by
    by_cases hj : (piece i j).Nonempty
    · right
      apply miss_choices_eq_univ
      intro hl
      exact hnadj ⟨hne, j, mem_filter.mpr ⟨mem_univ _, hj⟩,
        mem_filter.mpr ⟨mem_univ _, hl⟩⟩
    · exact Or.inl (miss_choices_eq_univ hj)
  have hcriterion : Real.exp 1 * q ^ k * (((L * k ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
    simpa only [q, Nat.cast_mul, Nat.cast_pow] using hsmall
  obtain ⟨ω, hω⟩ := exists_avoiding_rectangles U G (q ^ k) (L * k ^ 2)
    (pow_nonneg hq _) max_degree miss_mass separated hcriterion

  -- Extend each successful singleton inside its own cell.
  have extend (j : J) :
      ∃ Dⱼ : Finset ℕ, (ω j : ℕ) ∈ Dⱼ ∧ Dⱼ ⊆ cell L j.val ∧ Dⱼ.card = r j.val := by
    have hj := hr j.val j.property
    have hsub : ({(ω j : ℕ)} : Finset ℕ) ⊆ cell L j.val :=
      singleton_subset_iff.mpr (ω j).property
    obtain ⟨Dⱼ, hpoint, hcell, hcard⟩ := exists_subsuperset_card_eq hsub
      (by simpa using hj.1) (by simpa only [cell_card] using hj.2)
    exact ⟨Dⱼ, hpoint (mem_singleton_self _), hcell, hcard⟩
  choose localDeletion hpoint hcell hcard using extend
  let D := (univ : Finset J).biUnion localDeletion
  refine ⟨D, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j.val, j.property, hcell j hj⟩
  · intro j hj
    let j' : J := ⟨j, hj⟩
    have hEq : D ∩ cell L j = localDeletion j' := by
      ext x
      constructor
      · intro hx
        obtain ⟨l, _, hxl⟩ := mem_biUnion.mp (mem_inter.mp hx).1
        have hl : l = j' :=
          Subtype.ext (cell_mem_unique (hcell l hxl) (mem_inter.mp hx).2)
        exact hl ▸ hxl
      · intro hx
        exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j', mem_univ _, hx⟩, hcell j' hx⟩
    rw [hEq]
    exact hcard j'
  · intro c hc
    let i : I := ⟨c, (mem_shifts c).mpr hc⟩
    have hmiss : ¬ ∀ j : J, ω j ∈ U i j := hω i
    obtain ⟨j, hj⟩ := not_forall.mp hmiss
    have hhit : (ω j : ℕ) ∈ translate B c := by
      by_contra hnot
      apply hj
      change ω j ∈ missChoices (cell L j.val) (translate B c)
      exact mem_filter.mpr ⟨mem_univ _, hnot⟩
    exact ⟨ω j, mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨j, mem_univ _, hpoint j⟩, hhit⟩⟩

end MoreiraVersteegen
