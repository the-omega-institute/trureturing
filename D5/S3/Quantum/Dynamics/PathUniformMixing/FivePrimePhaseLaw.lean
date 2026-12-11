/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseLaw
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/FivePrimePhaseLaw
   mirror-E: none(waiver:symbolic-arithmetic-no-numerical-evidence)
   anchors: [mathlib/module/Mathlib.Analysis.Fourier.ZMod]
   utility: none
   digest: A finite stretched phase law for intersecting product-one rows and columns. -/

module

public import D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseMoments
import Mathlib.Tactic

/-! Polynomial reweighting of the finite intersection phase space. -/

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseLaw

open FivePrimePhaseRelations FivePrimePhaseMoments

private theorem root_sum {I : Type*} (s : Finset I) (x : I → ZMod 11) :
    root (∑ i ∈ s, x i) = ∏ i ∈ s, root (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [root]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    exact AddChar.map_add_eq_mul _ _ _

private theorem row_product {b : ℕ} (x : Cell b → ZMod 11) (a : Fin b) :
    (∏ j, phase x (rowSlots a j)) = 1 := by
  have h : (∑ j, fill x (rowSlots a j)) = 0 := by
    rw [Fintype.sum_sum_type]
    change (∑ _ : Unit, -∑ p : Fin 2 × Fin 2, x (a, p.1, p.2)) + (∑ p : Fin 2 × Fin 2,
      x (a, p.1, p.2)) = 0
    simp
  change (∏ j, root (fill x (rowSlots a j))) = 1
  rw [← root_sum, h]
  simp [root]

private theorem col_product {b : ℕ} (x : Cell b → ZMod 11) (j : Fin 2) :
    (∏ a, phase x (colSlots j a)) = 1 := by
  have h : (∑ a, fill x (colSlots j a)) = 0 := by
    rw [Fintype.sum_sum_type]
    change (∑ _ : Unit, -∑ p : Fin b × Fin 2, x (p.1, j, p.2)) + (∑ p : Fin b × Fin 2,
      x (p.1, j, p.2)) = 0
    simp
  change (∏ a, root (fill x (colSlots j a))) = 1
  rw [← root_sum, h]
  simp [root]

private theorem norm_phase {b : ℕ} (x : Cell b → ZMod 11) (i : Slot b) :
    ‖phase x i‖ = 1 := by
  rw [phase, ZMod.stdAddChar_apply, Circle.norm_coe]

private def rowSet {b : ℕ} (a : Fin b) : Finset (Slot b) := Finset.univ.map (rowSlots a)

private theorem row_card {b : ℕ} (a : Fin b) : (rowSet a).card = 5 := by
  norm_num [rowSet, Fintype.card_sum, Fintype.card_prod]

private def rowOf {b : ℕ} : Slot b → Option (Fin b) :=
  Sum.elim some (Sum.elim (fun _ => none) (fun p => some p.1))

private theorem mem_rowSet {b : ℕ} (a : Fin b) (i : Slot b) :
    i ∈ rowSet a ↔ rowOf i = some a := by
  simp only [rowSet, Finset.mem_map, Finset.mem_univ, true_and, Sum.exists]
  change ((∃ _ : Unit, rowPivot a = i) ∨
    ∃ p : Fin 2 × Fin 2, cell a p.1 p.2 = i) ↔ rowOf i = some a
  rcases i with s | j | ⟨s, j, k⟩
  · simp [rowOf, eq_comm]
  · simp [rowOf]
  · constructor
    · rintro (h | ⟨p, h⟩)
      · obtain ⟨_, h⟩ := h
        cases h
      · cases h
        rfl
    · intro h
      have hs : s = a := Option.some.inj h
      subst s
      exact Or.inr ⟨(j, k), rfl⟩

private theorem row_apply {b : ℕ} (a : Fin b) (i : Slot b) :
    row a i = if i ∈ rowSet a then 1 else 0 := by
  rcases i with s | j | ⟨s, j, k⟩ <;> simp [mem_rowSet, rowOf, row, relation]

private theorem row_disjoint {b : ℕ} {a s : Fin b} (has : a ≠ s) :
    Disjoint (rowSet a) (rowSet s) := by
  rw [Finset.disjoint_left]
  intro i ha hs
  exact has (Option.some.inj ((mem_rowSet a i).mp ha |>.symm.trans ((mem_rowSet s i).mp hs)))

private theorem card_slots (b : ℕ) : Fintype.card (Slot b) = 5*b + 2 := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
  omega

private def delta {I : Type*} [DecidableEq I] (i : I) : I → ℤ :=
  fun j => if j = i then 1 else 0

private def occurrences {I : Type*} [DecidableEq I] {k : ℕ} (u : Fin k → I) (i : I) : ℤ :=
  ∑ j, delta (u j) i

private theorem occurrences_card {I : Type*} [DecidableEq I] {k : ℕ} (u : Fin k → I) (i : I) :
    occurrences u i = ((Finset.univ.filter (fun j => u j = i)).card : ℤ) := by
  simp [occurrences, delta, eq_comm, Finset.sum_boole]

private theorem delta_nonneg {I : Type*} [DecidableEq I] (i j : I) : 0 ≤ delta i j := by
  unfold delta
  split <;> decide

private theorem occurrences_nonneg {I : Type*} [DecidableEq I] {k : ℕ} (u : Fin k → I) (i : I) :
    0 ≤ occurrences u i := Finset.sum_nonneg fun _ _ => delta_nonneg _ _

private theorem delta_total {I : Type*} [DecidableEq I] [Fintype I] (i : I) :
    ∑ j, delta i j = 1 := by
  simp [delta]

private theorem occurrences_total {I : Type*} [DecidableEq I] [Fintype I] {k : ℕ} (u : Fin k → I) :
    (∑ i, occurrences u i) = k := by
  simp only [occurrences]
  rw [Finset.sum_comm]
  simp [delta_total]

private theorem character_add {I : Type*} [Fintype I] (v w : I → ℤ) (x : I → ZMod 11) :
    character (v + w) x = character v x * character w x := by
  simp only [character, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    AddChar.map_add_eq_mul]

private theorem character_neg {I : Type*} [Fintype I] (v : I → ℤ) (x : I → ZMod 11) :
    character (-v) x = conj (character v x) := by
  have hu (a : ZMod 11) : ZMod.stdAddChar (-a) = conj (ZMod.stdAddChar a) := by
    rw [AddChar.map_neg_eq_inv, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj]
    rfl
  simp only [character, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, hu]

private theorem character_delta {I : Type*} [DecidableEq I] [Fintype I] (i : I) (x : I → ZMod 11) :
    character (delta i) x = root (x i) := by
  simp [character, delta, root, apply_ite (fun n : ℤ => (n : ZMod 11)), ite_mul]

private theorem character_occurrences {I : Type*} [DecidableEq I] [Fintype I] {k : ℕ}
    (u : Fin k → I) (x : I → ZMod 11) :
    character (occurrences u) x = ∏ j, root (x (u j)) := by
  change root (∑ i, (occurrences u i : ZMod 11) * x i) = _
  simp only [occurrences, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [delta, apply_ite (fun n : ℤ => (n : ZMod 11)), ite_mul, root_sum]

private theorem energy_expand {I : Type*} [DecidableEq I] [Fintype I] {k : ℕ} (x : I → ZMod 11) :
    (energy (root ∘ x))^k =
      ∑ u : Fin k → I, ∑ v : Fin k → I, character (occurrences u - occurrences v) x := by
  simp only [sub_eq_add_neg, character_add, character_neg, character_occurrences]
  simp only [energy, Function.comp_apply, map_sum, mul_pow]
  rw [Fintype.sum_pow, Fintype.sum_pow, Fintype.sum_mul_sum]
  simp only [map_prod]

private theorem sum_average {A B : Type*} [Fintype A] (s : Finset B) (f : B → A → ℂ) :
    average (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, average (f j) := by
  simp only [average, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem weighted_energy_expand {I : Type*} [DecidableEq I] [Fintype I] {k : ℕ}
    (x : I → ZMod 11) (w : I → ℤ) :
    (energy (root ∘ x))^k * character w x =
      ∑ u : Fin k → I, ∑ v : Fin k → I, character (occurrences u - occurrences v + w) x := by
  simp only [energy_expand, Finset.sum_mul, character_add]

private theorem weight_bound {b k : ℕ} (u v : Fin k → Slot b) (w : Slot b → ℤ) :
    weight (occurrences u - occurrences v + w) ≤ 2 * k + weight w := by
  have h (i : Slot b) :
      |occurrences u i - occurrences v i + w i| ≤ occurrences u i + occurrences v i + |w i| :=
    (abs_add_le _ _).trans (add_le_add_left (by
      simpa only [abs_of_nonneg (occurrences_nonneg u i), abs_of_nonneg (occurrences_nonneg v i)]
        using abs_sub (occurrences u i) (occurrences v i)) _)
  calc
    _ ≤ ∑ i, (occurrences u i + occurrences v i + |w i|) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp only [weight, Finset.sum_add_distrib, occurrences_total]; ring

private theorem augmentation_words {b k : ℕ} (u v : Fin k → Slot b) (w : Slot b → ℤ) :
    augmentation (occurrences u - occurrences v + w) = augmentation w := by
  simp [augmentation, Finset.sum_add_distrib, Finset.sum_sub_distrib, occurrences_total]

private theorem weight_delta_pair {b : ℕ} (i j : Slot b) (sgn : ℤ) (hs : |sgn| = 1) :
    weight (delta i + sgn • delta j) ≤ 2 := by
  calc
    _ ≤ ∑ l, (delta i l + delta j l) := Finset.sum_le_sum fun l _ => by
      change |delta i l + sgn * delta j l| ≤ _
      simpa only [abs_mul, hs, one_mul,
        abs_of_nonneg (delta_nonneg i l), abs_of_nonneg (delta_nonneg j l)]
        using abs_add_le (delta i l) (sgn * delta j l)
    _ = _ := by simp [Finset.sum_add_distrib, delta_total]

private theorem zero_relation {b : ℕ} : relation (0 : Fin b → ℤ) 0 = 0 := by
  funext i
  rcases i with a | j | ⟨a,j,k⟩ <;> simp [relation]

open Classical in
private theorem compare_weighted_energy {b k : ℕ} (w : Slot b → ℤ) (hk : 2 * k + weight w ≤ 10) :
    average (fun x : Cell b → ZMod 11 =>
      (energy (phase x))^k * character w (fill x)) -
    average (fun x : Slot b → ZMod 11 =>
      (energy (root ∘ x))^k * character w x) =
    ∑ u : Fin k → Slot b, ∑ v : Fin k → Slot b,
      if (occurrences u - occurrences v + w) ≠ 0 ∧
        (∃ r c, occurrences u - occurrences v + w = relation r c) then (1 : ℂ) else 0 := by
  have h (u v : Fin k → Slot b) : weight (occurrences u - occurrences v + w) ≤ 10 :=
    (weight_bound u v w).trans hk
  change average (fun x : Cell b → ZMod 11 =>
      (energy (root ∘ fill x))^k * character w (fill x)) - _ = _
  simp only [weighted_energy_expand, sum_average, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [average_filled_character _ (h u v), average_independent_character _ (h u v)]
  by_cases h0 : occurrences u - occurrences v + w = 0
  · simp [h0, ← zero_relation (b := b)]
  · simp [h0]

private theorem sum_character_zero {b k : ℕ} (hb : 6 ≤ b) (hk : k ≤ 4) (i j : Slot b) :
    average (fun x : Cell b → ZMod 11 => (energy (phase x))^k *
      (phase x i * phase x j)) = 0 := by
  let w := delta i + delta j
  have hau : augmentation w = 2 := by simp [w, augmentation, Finset.sum_add_distrib, delta_total]
  have hw : weight w ≤ 2 := by simpa [w] using weight_delta_pair i j 1 (by simp)
  have hphase (x : Cell b → ZMod 11) : phase x i * phase x j = character w (fill x) := by
    simp [w, character_add, character_delta, phase, root]
  change average (fun x : Cell b → ZMod 11 =>
      (energy (root ∘ fill x))^k * (phase x i * phase x j)) = _
  simp only [hphase, weighted_energy_expand, sum_average]
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  have h := (weight_bound u v w).trans (show 2 * (k : ℤ) + weight w ≤ 10 by omega)
  rw [average_filled_character _ h]
  refine ite_eq_right ?_
  rintro ⟨r, c, hrc⟩
  exact (short_relations hb r c (hrc ▸ h)).2.1 (hrc ▸ (augmentation_words u v w).trans hau)

private theorem sum_delta_set {I : Type*} [DecidableEq I] (i : I) (s : Finset I) :
    ∑ l ∈ s, delta i l = if i ∈ s then 1 else 0 := by simp [delta]

private theorem row_occurrence_bound {b k : ℕ} (u : Fin k → Slot b) (s : Finset (Slot b)) :
    (∑ i ∈ s, occurrences u i) ≤ k := by
  rw [← occurrences_total u]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
    occurrences_nonneg u i

private theorem row_occurrence_outside {b k : ℕ} (u : Fin k → Slot b) (s : Finset (Slot b))
    (hs : (∑ i ∈ s, occurrences u i) = k) {i : Slot b} (hi : i ∉ s) :
    occurrences u i = 0 := by
  have h := row_occurrence_bound u (insert i s)
  rw [Finset.sum_insert hi, hs] at h
  exact le_antisymm (by omega) (occurrences_nonneg u i)

private theorem row_difference_saturation {b k : ℕ}
    (u v : Fin k → Slot b) (hk : k ≤ 4) (i j : Slot b) {a s : Fin b} (has : a ≠ s)
    (heq : occurrences u - occurrences v + (delta i - delta j) = row a - row s) :
    k = 4 ∧ i ∈ rowSet a ∧ j ∈ rowSet s ∧
      occurrences u = row a - delta i ∧ occurrences v = row s - delta j := by
  have hdis := Finset.disjoint_left.mp (row_disjoint has)
  have hrow (l : Slot b) : occurrences u l - occurrences v l + (delta i l - delta j l) =
      row a l - row s l := congrFun heq l
  have hA : (∑ l ∈ rowSet a, occurrences u l) - (∑ l ∈ rowSet a, occurrences v l) +
      ((if i ∈ rowSet a then 1 else 0) - (if j ∈ rowSet a then 1 else 0)) = 5 := by
    have hh (l : Slot b) (hl : l ∈ rowSet a) : row a l - row s l = 1 := by
      simp [row_apply, hl, hdis hl]
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_delta_set,
        Finset.sum_congr rfl hh, Finset.sum_const, nsmul_eq_mul, row_card, Nat.cast_ofNat, mul_one]
      using Finset.sum_congr (s₁ := rowSet a) rfl (fun l _ => hrow l)
  have hS : (∑ l ∈ rowSet s, occurrences u l) - (∑ l ∈ rowSet s, occurrences v l) +
      ((if i ∈ rowSet s then 1 else 0) - (if j ∈ rowSet s then 1 else 0)) = -5 := by
    have hh (l : Slot b) (hl : l ∈ rowSet s) : row a l - row s l = -1 := by
      have hn : l ∉ rowSet a := fun ha => hdis ha hl
      simp [row_apply, hl, hn]
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_delta_set,
      Finset.sum_congr rfl hh, Finset.sum_const, nsmul_eq_mul, row_card, Nat.cast_ofNat,
      mul_neg, mul_one] using Finset.sum_congr (s₁ := rowSet s) rfl (fun l _ => hrow l)
  have hUa := row_occurrence_bound u (rowSet a)
  have hVs := row_occurrence_bound v (rowSet s)
  have hVa : 0 ≤ ∑ l ∈ rowSet a, occurrences v l := Finset.sum_nonneg fun _ _ =>
    occurrences_nonneg _ _
  have hUs : 0 ≤ ∑ l ∈ rowSet s, occurrences u l := Finset.sum_nonneg fun _ _ =>
    occurrences_nonneg _ _
  have hA' : i ∈ rowSet a ∧ (∑ l ∈ rowSet a, occurrences u l) = k ∧ k = 4 := by
    by_cases hi : i ∈ rowSet a <;> by_cases hj : j ∈ rowSet a
    all_goals simp [hi, hj] at hA
    all_goals first | exact ⟨hi, by omega, by omega⟩ | omega
  have hS' : j ∈ rowSet s ∧ (∑ l ∈ rowSet s, occurrences v l) = k := by
    by_cases hi : i ∈ rowSet s <;> by_cases hj : j ∈ rowSet s
    all_goals simp [hi, hj] at hS
    all_goals first | exact ⟨hj, by omega⟩ | omega
  refine ⟨hA'.2.2, hA'.1, hS'.1, funext fun l => ?_, funext fun l => ?_⟩
  · by_cases hl : l ∈ rowSet a
    · have hs := hdis hl
      have hj : l ≠ j := fun he => hs (he ▸ hS'.1)
      have hv := row_occurrence_outside v _ hS'.2 hs
      have h := hrow l
      simp [hv, delta, hj, row_apply, hl, hs] at h
      change occurrences u l = row a l - delta i l
      rw [row_apply, ite_eq_left hl]
      unfold delta
      omega
    · rw [row_occurrence_outside u _ hA'.2.1 hl]
      have hi : l ≠ i := fun he => hl (he ▸ hA'.1)
      change 0 = row a l - delta i l
      simp [row_apply, hl, delta, hi]
  · by_cases hl : l ∈ rowSet s
    · have ha : l ∉ rowSet a := fun hm => hdis hm hl
      have hi : l ≠ i := fun he => ha (he ▸ hA'.1)
      have hu := row_occurrence_outside u _ hA'.2.1 ha
      have h := hrow l
      simp [hu, delta, hi, row_apply, hl, ha] at h
      change occurrences v l = row s l - delta j l
      rw [row_apply, ite_eq_left hl]
      unfold delta
      omega
    · rw [row_occurrence_outside v _ hS'.2 hl]
      have hj : l ≠ j := fun he => hl (he ▸ hS'.1)
      change 0 = row s l - delta j l
      simp [row_apply, hl, delta, hj]

private theorem row_diff_nonzero {b : ℕ} {a s : Fin b} (has : a ≠ s) :
    row a - row s ≠ 0 := by
  intro h
  have hh := congrFun h (rowPivot a)
  change ((if a = a then 1 else 0) : ℤ) - (if a = s then 1 else 0) = 0 at hh
  simp [has] at hh

private theorem weight_diff {b : ℕ} (i j : Slot b) : weight (delta i - delta j) ≤ 2 := by
  have h := weight_delta_pair i j (-1) (by decide)
  simpa only [neg_one_zsmul, sub_eq_add_neg] using h

private theorem balanced_augmentation {b : ℕ} (i j : Slot b) :
    augmentation (delta i - delta j) = 0 := by
  simp [augmentation, Finset.sum_sub_distrib, delta_total]

private theorem balanced_extra {b k : ℕ} (hb : 6 ≤ b) (hk : k ≤ 4)
    (u v : Fin k → Slot b) (i j : Slot b) :
    let w := occurrences u - occurrences v + (delta i - delta j)
    (w ≠ 0 ∧ ∃ r c, w = relation r c) ↔
      ∃ a s, a ≠ s ∧ i ∈ rowSet a ∧ j ∈ rowSet s ∧ k = 4 ∧
        occurrences u = row a - delta i ∧ occurrences v = row s - delta j := by
  intro w
  constructor
  · rintro ⟨hn, r, c, he⟩
    have hw : weight w ≤ 10 := (weight_bound u v _).trans (by
      have := weight_diff i j
      omega)
    have hau : augmentation w = 0 :=
      (augmentation_words u v _).trans (balanced_augmentation i j)
    rcases (short_relations hb r c (he ▸ hw)).1 (he ▸ hau) with h | ⟨a, s, has, hh⟩
    · exact (hn (he.trans h)).elim
    · obtain ⟨hk', hi, hj, hu, hv⟩ := row_difference_saturation u v hk i j has (he.trans hh)
      exact ⟨a, s, has, hi, hj, hk', hu, hv⟩
  · rintro ⟨a, s, has, _, _, _, hu, hv⟩
    have he : w = row a - row s := by
      dsimp only [w]
      rw [hu, hv]
      abel
    refine ⟨he.trans_ne (row_diff_nonzero has), ?_⟩
    refine ⟨fun t => (if t = a then 1 else 0) - (if t = s then 1 else 0),
      (0 : Fin 2 → ℤ), he.trans ?_⟩
    funext l
    rcases l with t | j | ⟨t, j, k⟩ <;> simp [row, relation]

private noncomputable def occurrenceEquiv {I : Type*} [DecidableEq I] {k : ℕ} (s : Finset I) :
    {u : Fin k → I // occurrences u = fun i => if i ∈ s then 1 else 0} ≃ (Fin k ≃ s) := by
  classical
  have hfiber (u : Fin k → I) (h : occurrences u = fun i => if i ∈ s then 1 else 0) (i : I) :
      (Finset.univ.filter (fun j => u j = i)).card = if i ∈ s then 1 else 0 := by
    have hi := congrFun h i
    rw [occurrences_card] at hi
    split_ifs at hi ⊢ <;> exact_mod_cast hi
  have hmem (u : Fin k → I) (h : occurrences u = fun i => if i ∈ s then 1 else 0) (j : Fin k) :
      u j ∈ s := by
    by_contra hn
    have hz := hfiber u h (u j)
    rw [ite_eq_right hn, Finset.card_eq_zero] at hz
    exact (Finset.notMem_empty j) (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  refine {
    toFun := fun ⟨u, h⟩ => Equiv.ofBijective (fun j => ⟨u j, hmem u h j⟩) ⟨?_, ?_⟩
    invFun := fun e => ⟨fun j => (e j).val, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro j l hEq
    have hc := hfiber u h (u j)
    rw [ite_eq_left (hmem u h j)] at hc
    exact Finset.card_le_one.mp hc.le j (by simp) l
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hEq.symm⟩)
  · intro ⟨i, hi⟩
    have hc := hfiber u h i
    rw [ite_eq_left hi] at hc
    have hpos : 0 < (Finset.univ.filter (fun j => u j = i)).card := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, Subtype.ext (Finset.mem_filter.mp hj).2⟩
  · funext i
    rw [occurrences_card]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, show Finset.univ.filter (fun j => (e j).val = i) = {e.symm ⟨i, hi⟩} by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => e.injective (by simpa using (Subtype.ext h : e j = ⟨i, hi⟩)),
          fun h => by rw [h, e.apply_symm_apply]⟩]
      simp
    · rw [ite_eq_right hi, show Finset.univ.filter (fun j => (e j).val = i) = ∅ by
        apply Finset.filter_eq_empty_iff.mpr
        intro j _ he
        exact hi (he ▸ (e j).property)]
      simp
  · intro u
    rfl
  · intro e
    ext j
    rfl

private theorem row_word_count {b : ℕ} {a : Fin b} {i : Slot b} (hi : i ∈ rowSet a) :
    (∑ u : Fin 4 → Slot b, if occurrences u = row a - delta i then (1 : ℂ) else 0) = 24 := by
  classical
  let s := (rowSet a).erase i
  have hs : s.card = 4 := by rw [Finset.card_erase_of_mem hi, row_card]
  have hv : row a - delta i = fun l => if l ∈ s then 1 else 0 := by
    funext l
    change row a l - delta i l = _
    rw [row_apply]
    by_cases hl : l = i
    · subst l
      simp [s, hi, delta]
    · simp [s, delta, hl]
  rw [hv]
  let E : Fin 4 ≃ s :=
    (finCongr (by simpa using hs.symm)).trans (Fintype.equivFin s).symm
  have hc : Fintype.card {u : Fin 4 → Slot b //
      occurrences u = fun l => if l ∈ s then 1 else 0} = 24 := by
    rw [Fintype.card_congr (occurrenceEquiv s), Fintype.card_equiv E, Fintype.card_fin]
    decide
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter (f := fun _ : Fin 4 → Slot b => (1 : ℂ))]
  rw [Finset.subtype_univ]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, Nat.cast_ofNat, mul_one]

private def distinctRows {b : ℕ} (i j : Slot b) : Prop :=
  ∃ a s, a ≠ s ∧ i ∈ rowSet a ∧ j ∈ rowSet s

open Classical in
private theorem difference_gap {b k : ℕ} (hb : 6 ≤ b) (hk : k ≤ 4) (i j : Slot b) :
    average (fun x : Cell b → ZMod 11 => (energy (phase x))^k * (phase x i * conj (phase x j))) -
    average (fun x : Slot b → ZMod 11 =>
      (energy (root ∘ x))^k * (root (x i) * conj (root (x j)))) =
      if k = 4 ∧ distinctRows i j then 576 else 0 := by
  have hchar (x : Slot b → ZMod 11) :
      character (delta i - delta j) x = root (x i) * conj (root (x j)) := by
    simp [sub_eq_add_neg, character_add, character_neg, character_delta]
  have h := compare_weighted_energy (k := k) (delta i - delta j) (by
    have := weight_diff i j
    omega)
  have hf (x : Cell b → ZMod 11) (l : Slot b) : root (fill x l) = phase x l := rfl
  simp only [hchar, hf] at h
  rw [h]
  simp_rw [balanced_extra hb hk]
  by_cases hpair : k = 4 ∧ distinctRows i j
  · obtain ⟨rfl, a, s, has, hi, hj⟩ := hpair
    have eq_row {t : Fin b} {l : Slot b} (ht : l ∈ rowSet t) {a : Fin b} (ha : l ∈ rowSet a) :
        t = a := Option.some.inj ((mem_rowSet t l).mp ht |>.symm.trans ((mem_rowSet a l).mp ha))
    have hP (u v : Fin 4 → Slot b) :
        (∃ a s, a ≠ s ∧ i ∈ rowSet a ∧ j ∈ rowSet s ∧ True ∧
          occurrences u = row a - delta i ∧ occurrences v = row s - delta j) ↔
        occurrences u = row a - delta i ∧ occurrences v = row s - delta j := by
      constructor
      · rintro ⟨a', s', _, hi', hj', _, hu, hv⟩
        simpa only [eq_row hi' hi, eq_row hj' hj] using And.intro hu hv
      · rintro ⟨hu, hv⟩
        exact ⟨a, s, has, hi, hj, trivial, hu, hv⟩
    have hm (u v : Fin 4 → Slot b) :
        (if occurrences u = row a - delta i ∧ occurrences v = row s - delta j then (1 : ℂ)
          else 0) =
        (if occurrences u = row a - delta i then 1 else 0) *
          (if occurrences v = row s - delta j then 1 else 0) := by
      by_cases hu : occurrences u = row a - delta i <;>
        by_cases hv : occurrences v = row s - delta j <;> simp [hu, hv]
    simp only [hP, hm]
    rw [← Finset.sum_mul_sum, row_word_count hi, row_word_count hj]
    rw [ite_eq_left ⟨trivial, a, s, has, hi, hj⟩]
    norm_num
  · rw [ite_eq_right hpair]
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    refine ite_eq_right ?_
    rintro ⟨a, s, has, hi, hj, h4, _, _⟩
    exact hpair ⟨h4, a, s, has, hi, hj⟩

private theorem phase_unit_mul {b : ℕ} (x : Cell b → ZMod 11) (i : Slot b) :
    phase x i * conj (phase x i) = 1 := by
  simp [Complex.mul_conj', norm_phase]

private theorem avg_energy_filled {b k : ℕ} (hb : 6 ≤ b) (hk : k ≤ 4) :
    average (fun x : Cell b → ZMod 11 => (energy (phase x)) ^ k) =
      average (fun x : Slot b → ZMod 11 => (energy (root ∘ x)) ^ k) := by
  have h := difference_gap hb hk (colPivot (b := b) 0) (colPivot 0)
  have hn : ¬ distinctRows (colPivot (b := b) 0) (colPivot 0) := by
    rintro ⟨a, s, has, ha, hs⟩
    exact Finset.disjoint_left.mp (row_disjoint has) ha hs
  have hu (x : Slot b → ZMod 11) : root (x (colPivot 0)) * conj (root (x (colPivot 0))) = 1 := by
    simp [Complex.mul_conj', root, ZMod.stdAddChar_apply]
  simpa only [phase_unit_mul, hu, mul_one, hn, and_false, ite_false, sub_eq_zero] using h

private noncomputable def meanLinear (A : Type*) [Fintype A] : (A → ℂ) →ₗ[ℂ] ℂ :=
  (Fintype.card A : ℂ)⁻¹ • ∑ a, LinearMap.proj a

private theorem meanLinear_apply {A : Type*} [Fintype A] (f : A → ℂ) :
    meanLinear A f = average f := by
  simp [meanLinear, average, div_eq_inv_mul]

private theorem polynomial_linear {A : Type*} [Fintype A] (m : ℂ) (X P : A → ℂ) :
    average (fun a => densityPolynomial m (X a) * P a) =
      average (fun a => X a ^ 4 * P a) - (18 * m) * average (fun a => X a ^ 3 * P a) +
      (111 * m ^ 2) * average (fun a => X a ^ 2 * P a) -
      (270 * m ^ 3) * average (fun a => X a ^ 1 * P a) + (225 * m ^ 4) * average P := by
  simp only [← meanLinear_apply]
  have h : (fun a => densityPolynomial m (X a) * P a) =
      (fun a => X a ^ 4 * P a) - (18 * m) • (fun a => X a ^ 3 * P a) +
      (111 * m ^ 2) • (fun a => X a ^ 2 * P a) -
      (270 * m ^ 3) • (fun a => X a ^ 1 * P a) + (225 * m ^ 4) • P := by
    funext a
    change densityPolynomial m (X a) * P a =
      X a ^ 4 * P a - (18 * m) * (X a ^ 3 * P a) +
      (111 * m ^ 2) * (X a ^ 2 * P a) - (270 * m ^ 3) * (X a ^ 1 * P a) +
      (225 * m ^ 4) * P a
    unfold densityPolynomial
    ring
  rw [h]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]

private theorem filled_density {b : ℕ} (hb : 6 ≤ b) (m : ℂ) :
    average (fun x : Cell b → ZMod 11 => densityPolynomial m (energy (phase x))) =
      average (fun x : Slot b → ZMod 11 => densityPolynomial m (energy (root ∘ x))) := by
  have h {A : Type} [Fintype A] (X : A → ℂ) :
      average (fun a => densityPolynomial m (X a)) =
        average (fun a => X a ^ 4) - 18 * m * average (fun a => X a ^ 3) +
        111 * m ^ 2 * average (fun a => X a ^ 2) -
        270 * m ^ 3 * average (fun a => X a ^ 1) + 225 * m ^ 4 * average (fun _ : A => 1) := by
    simpa only [mul_one] using polynomial_linear m X (fun _ => 1)
  rw [h (fun x : Cell b → ZMod 11 => energy (phase x)),
    h (fun x : Slot b → ZMod 11 => energy (root ∘ x))]
  simp only [avg_energy_filled hb (by decide : 4 ≤ 4), avg_energy_filled hb (by decide : 3 ≤ 4),
    avg_energy_filled hb (by decide : 2 ≤ 4), avg_energy_filled hb (by decide : 1 ≤ 4)]
  have h1 {A : Type} [Fintype A] [Nonempty A] : average (fun _ : A => (1 : ℂ)) = 1 := by
    simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [h1, h1]

private theorem density_sum_zero {b : ℕ} (hb : 6 ≤ b) (m : ℂ) (i j : Slot b) :
    average (fun x : Cell b → ZMod 11 => densityPolynomial m (energy (phase x)) *
      (phase x i * phase x j)) = 0 := by
  rw [polynomial_linear]
  have hz := sum_character_zero hb (k := 0) (by decide) i j
  simp only [pow_zero, one_mul] at hz
  rw [sum_character_zero hb (by decide : 4 ≤ 4), sum_character_zero hb (by decide : 3 ≤ 4),
    sum_character_zero hb (by decide : 2 ≤ 4), sum_character_zero hb (by decide : 1 ≤ 4), hz]
  ring

open Classical in
private theorem density_difference_gap {b : ℕ} (hb : 6 ≤ b) (m : ℂ) (i j : Slot b) :
    average (fun x : Cell b → ZMod 11 => densityPolynomial m (energy (phase x)) *
      (phase x i * conj (phase x j))) -
    average (fun x : Slot b → ZMod 11 => densityPolynomial m (energy (root ∘ x)) *
      (root (x i) * conj (root (x j)))) =
      if distinctRows i j then 576 else 0 := by
  rw [polynomial_linear, polynomial_linear]
  have h0 := difference_gap hb (k := 0) (by decide) i j
  have h1 := difference_gap hb (k := 1) (by decide) i j
  have h2 := difference_gap hb (k := 2) (by decide) i j
  have h3 := difference_gap hb (k := 3) (by decide) i j
  have h4 := difference_gap hb (k := 4) (by decide) i j
  norm_num only [pow_zero, one_mul, Nat.succ_ne_zero, Nat.reduceAdd, and_false, false_and,
    ite_false, Nat.reducePow] at h0 h1 h2 h3
  simp only [true_and] at h4
  linear_combination h4 - (18 * m) * h3 + (111 * m^2) * h2 -
    (270 * m^3) * h1 + (225 * m^4) * h0

private theorem mean_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (f : B → ℂ) : average (fun a => f (e a)) = average f := by
  simp only [average, e.sum_comp, Fintype.card_congr e]

private theorem ambient_on_slots {b : ℕ} (f : ℂ → ℂ) :
    average (fun x : Slot b → ZMod 11 => f (energy (root ∘ x))) =
      average (fun x : Fin (5 * b + 2) → ZMod 11 => f (energy (root ∘ x))) := by
  let e : Slot b ≃ Fin (5 * b + 2) :=
    (Fintype.equivFin _).trans (finCongr (card_slots b))
  let E := Equiv.arrowCongr e.symm (Equiv.refl (ZMod 11))
  rw [← mean_equiv E]
  congr 1
  funext x
  unfold energy
  have h : (∑ i : Slot b, root (x (e i))) = ∑ i, root (x i) :=
    e.sum_comp (fun i => root (x i))
  exact congrArg (fun s => f (s * conj s)) h

set_option maxHeartbeats 500000 in
-- The permutation proof elaborates several nested finite sums of complex values.
private theorem ambient_difference {b : ℕ} (hb : 6 ≤ b) (i j : Slot b) (hij : i ≠ j) :
    let m := (5 * b + 2 : ℕ)
    average (fun x : Slot b → ZMod 11 => densityPolynomial m (energy (root ∘ x)) *
      (root (x i) * conj (root (x j)))) =
      ((F1 m - m * F0 m) / (m * (m - 1)) : ℝ) := by
  intro m
  classical
  let M (i j : Slot b) := average (fun x : Slot b → ZMod 11 =>
    densityPolynomial m (energy (root ∘ x)) * (root (x i) * conj (root (x j))))
  have hF0 : average (fun x : Slot b → ZMod 11 => densityPolynomial m (energy (root ∘ x))) =
      (F0 m : ℝ) := by
    rw [ambient_on_slots]
    exact (ambient_density_moments m).1
  have hF1 : average (fun x : Slot b → ZMod 11 => energy (root ∘ x) *
      densityPolynomial m (energy (root ∘ x))) = (F1 m : ℝ) := by
    exact (ambient_on_slots (b := b) (fun t => t * densityPolynomial m t)).trans
      (ambient_density_moments m).2
  have hdiag (a : Slot b) : M a a = (F0 m : ℝ) := by
    have h (x : Slot b → ZMod 11) : root (x a) * conj (root (x a)) = 1 := by
      simp only [Complex.mul_conj', root, ZMod.stdAddChar_apply, Circle.norm_coe,
        one_pow, Complex.ofReal_one]
    simpa only [M, h, mul_one] using hF0
  have hperm (σ : Equiv.Perm (Slot b)) :
      M (σ i) (σ j) = M i j := by
    let E := Equiv.arrowCongr σ.symm (Equiv.refl (ZMod 11))
    have he (x : Slot b → ZMod 11) : energy (root ∘ E x) = energy (root ∘ x) := by
      exact congrArg (fun s : ℂ => s * conj s)
        (Equiv.sum_comp σ (fun l => root (x l)))
    let read (x : Slot b → ZMod 11) :=
      densityPolynomial m (energy (root ∘ x)) * (root (x i) * conj (root (x j)))
    calc
      M (σ i) (σ j) = average (fun x => read (E x)) := by
        unfold M
        apply congrArg average
        funext x
        change _ = densityPolynomial m (energy (root ∘ E x)) *
          (root (x (σ i)) * conj (root (x (σ j))))
        rw [he]
      _ = M i j := mean_equiv E read
  have hoff {s t : Slot b} (hst : s ≠ t) : M s t = M i j := by
    let τ := Equiv.swap i s
    have hi : τ i = s := Equiv.swap_apply_left _ _
    have hj : s ≠ τ j := hi ▸ fun h => hij (τ.injective h)
    let σ := τ.trans (Equiv.swap (τ j) t)
    have hσi : σ i = s := by
      simp only [σ, Equiv.trans_apply, hi, Equiv.swap_apply_of_ne_of_ne hj hst]
    have hσj : σ j = t := Equiv.swap_apply_left _ _
    simpa only [hσi, hσj] using hperm σ
  have hrow (a : Slot b) : (∑ l, M a l) = (F0 m : ℝ) + ((m : ℂ) - 1) * M i j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag]
    rw [Finset.sum_congr rfl (g := fun _ => M i j) (fun l hl =>
      hoff (Finset.mem_erase.mp hl).1.symm)]
    have hm : 1 ≤ m := by dsimp [m]; omega
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, card_slots, show 5 * b + 2 = m from rfl, Nat.cast_sub hm, Nat.cast_one]
  have htotal : (∑ a, ∑ l, M a l) = (F1 m : ℝ) := by
    simp only [M, ← sum_average]
    convert hF1 using 1
    apply congrArg average
    funext x
    simp only [energy, Function.comp_apply, map_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [show (∑ a, ∑ l, M a l) = (m : ℂ) * ((F0 m : ℝ) + ((m : ℂ) - 1) * M i j) by
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_slots, m]] at htotal
  have h1 : 1 < (m : ℝ) := by
    exact_mod_cast (show 1 < m by dsimp [m]; omega)
  have h0 : (m : ℝ) ≠ 0 := by linarith
  have hsub : (m : ℝ) - 1 ≠ 0 := by linarith
  change M i j = _
  push_cast
  apply (eq_div_iff (mul_ne_zero (by exact_mod_cast h0)
    (by exact_mod_cast hsub))).2
  linear_combination htotal

private abbrev RowLocal := Unit ⊕ (Fin 2 × Fin 2)

private def rowPairEmbedding (b : ℕ) :
    ((Fin b × Fin b) × (RowLocal × RowLocal)) ↪ (Slot b × Slot b) where
  toFun p := (rowSlots p.1.1 p.2.1, rowSlots p.1.2 p.2.2)
  inj' := by
    rintro ⟨⟨a, s⟩, ⟨u, v⟩⟩ ⟨⟨a', s'⟩, ⟨u', v'⟩⟩ h
    have ha : ∀ (a : Fin b) (u : RowLocal), rowOf (rowSlots a u) = some a := by
      intro a u
      cases u <;> rfl
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change rowSlots a u = rowSlots a' u' at h1
    change rowSlots s v = rowSlots s' v' at h2
    have hA : a = a' := Option.some.inj ((ha a u).symm.trans ((congrArg rowOf h1).trans (ha a' u')))
    have hS : s = s' := Option.some.inj ((ha s v).symm.trans ((congrArg rowOf h2).trans (ha s' v')))
    subst a' s'
    rw [(rowSlots a).injective h1, (rowSlots s).injective h2]

private def orderedPairs (b : ℕ) : Finset (Slot b × Slot b) :=
  ((Finset.univ : Finset (Fin b)).offDiag ×ˢ (Finset.univ : Finset (RowLocal × RowLocal))).map
    (rowPairEmbedding b)

private theorem mem_orderedPairs {b : ℕ} (i j : Slot b) :
    (i, j) ∈ orderedPairs b ↔ distinctRows i j := by
  simp only [orderedPairs, Finset.mem_map, Finset.mem_product, Finset.mem_offDiag,
    Finset.mem_univ, true_and, and_true]
  constructor
  · rintro ⟨⟨⟨a, s⟩, ⟨u, v⟩⟩, has, h⟩
    change (rowSlots a u, rowSlots s v) = (i, j) at h
    cases h
    exact ⟨a, s, has, Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩,
      Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  · rintro ⟨a, s, has, hi, hj⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨((a, s), (u, v)), has, rfl⟩

private theorem ordered_ne {b : ℕ} {p : Slot b × Slot b} (hp : p ∈ orderedPairs b) :
    p.1 ≠ p.2 := by
  rcases p with ⟨i, j⟩
  obtain ⟨a, s, has, hi, hj⟩ := (mem_orderedPairs i j).mp hp
  intro he
  cases he
  exact Finset.disjoint_left.mp (row_disjoint has) hi hj

private theorem distinctRows_symm {b : ℕ} (i j : Slot b) :
    distinctRows j i ↔ distinctRows i j :=
  ⟨fun ⟨a, s, h, hj, hi⟩ => ⟨s, a, h.symm, hi, hj⟩,
    fun ⟨a, s, h, hi, hj⟩ => ⟨s, a, h.symm, hj, hi⟩⟩

private theorem swap_ordered_sum {b : ℕ} (f : Slot b × Slot b → ℂ) :
    (∑ p ∈ orderedPairs b, f p.swap) = ∑ p ∈ orderedPairs b, f p := by
  apply Finset.sum_equiv (Equiv.prodComm _ _) (s := orderedPairs b) (t := orderedPairs b)
  · intro ⟨i, j⟩
    rw [mem_orderedPairs]
    exact (distinctRows_symm i j).symm.trans (mem_orderedPairs j i).symm
  · intros
    rfl

private theorem correction_count {b : ℕ} (hb : 6 ≤ b) :
    576 * ((orderedPairs b).card : ℂ) = (correction (5 * b + 2) : ℝ) := by
  have hc : Fintype.card (RowLocal × RowLocal) = 25 := by
    norm_num [Fintype.card_sum, Fintype.card_prod]
  simp only [orderedPairs, Finset.card_map, Finset.card_product, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin, hc, correction]
  have hle : b ≤ b * b :=
    (Nat.mul_one b).symm.trans_le (Nat.mul_le_mul_left _ (by omega))
  push_cast [Nat.cast_sub hle]
  ring

private theorem average_add_readout {A : Type*} [Fintype A] (f g : A → ℂ) :
    average (fun a => f a + g a) = average f + average g := by
  simp only [average, Finset.sum_add_distrib, add_div]

private theorem average_sub_readout {A : Type*} [Fintype A] (f g : A → ℂ) :
    average (fun a => f a - g a) = average f - average g := by
  simp only [average, Finset.sum_sub_distrib, sub_div]

private theorem average_scale {A : Type*} [Fintype A] (c : ℂ) (f : A → ℂ) :
    average (fun a => c * f a) = c * average f := by
  rw [average, ← Finset.mul_sum, average, mul_div_assoc]

private theorem average_constant {A : Type*} [Fintype A] [Nonempty A] (c : ℂ) :
    average (fun _ : A => c) = c := by
  simp only [average, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

open Classical in
private theorem short_character {b : ℕ} (hb : 6 ≤ b) (v : Slot b → ℤ) (h : weight v ≤ 4) :
    average (fun x => character v (fill x)) = if v = 0 then 1 else 0 := by
  rw [average_filled_character _ (h.trans (by decide))]
  have hz : (∃ r c, v = relation r c) ↔ v = 0 := by
    constructor
    · rintro ⟨r, c, rfl⟩
      exact (short_relations hb r c (h.trans (by decide))).2.2 h
    · rintro rfl
      exact ⟨0, 0, zero_relation.symm⟩
  simp only [hz]

private theorem character_pair_difference {b : ℕ} (x : Cell b → ZMod 11) (i j : Slot b) :
    character (delta i - delta j) (fill x) = phase x i * conj (phase x j) := by
  simp only [sub_eq_add_neg, character_add, character_neg, character_delta, root, phase]

private theorem mean_difference {b : ℕ} (hb : 6 ≤ b) {i j : Slot b} (hij : i ≠ j) :
    average (fun x : Cell b → ZMod 11 => phase x i * conj (phase x j)) = 0 := by
  rw [show (fun x => phase x i * conj (phase x j)) =
      (fun x => character (delta i - delta j) (fill x)) from
    funext fun x => (character_pair_difference x i j).symm, short_character hb _]
  · refine ite_eq_right fun he => ?_
    have h := congrFun he i
    change delta i i - delta j i = 0 at h
    simp [delta, hij] at h
  · exact (weight_diff i j).trans (by decide)

private theorem weight_add_le {b : ℕ} (u v : Slot b → ℤ) :
    weight (u + v) ≤ weight u + weight v := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

open Classical in
private theorem mean_two_differences {b : ℕ} (hb : 6 ≤ b) {i j s t : Slot b}
    (hij : i ≠ j) (hst : s ≠ t) :
    average (fun x : Cell b → ZMod 11 =>
      (phase x s * conj (phase x t)) * (phase x i * conj (phase x j))) =
      if (s, t) = (j, i) then 1 else 0 := by
  simp only [← character_pair_difference, ← character_add]
  rw [short_character hb _ ((weight_add_le _ _).trans (add_le_add (weight_diff s t)
    (weight_diff i j)))]
  have he : delta s - delta t + (delta i - delta j) = 0 ↔ (s, t) = (j, i) := by
    constructor
    · intro h
      have hi := congrFun h i
      change delta s i - delta t i + (delta i i - delta j i) = 0 at hi
      have ht : i = t := by
        by_contra hn
        simp [delta, hij, hn] at hi
        split_ifs at hi <;> omega
      subst t
      rw [Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      have hj := congrFun h j
      change delta s j - delta i j + (delta i j - delta j j) = 0 at hj
      by_contra hn
      simp [delta, hij.symm, Ne.symm hn] at hj
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      abel
  simp only [he]

private theorem mean_difference_sum {b : ℕ} (hb : 6 ≤ b) (i j s t : Slot b) :
    average (fun x : Cell b → ZMod 11 =>
      (phase x s * conj (phase x t)) * (phase x i * phase x j)) = 0 := by
  let w := delta s - delta t + (delta i + delta j)
  have hu : augmentation w = 2 := by
    simp [w, augmentation, Finset.sum_add_distrib, Finset.sum_sub_distrib, delta_total]
  have hw : weight w ≤ 4 :=
    (weight_add_le _ _).trans (add_le_add (weight_diff s t) (by
      simpa only [one_zsmul] using weight_delta_pair i j 1 (by decide)))
  have hread (x : Cell b → ZMod 11) :
      (phase x s * conj (phase x t)) * (phase x i * phase x j) = character w (fill x) := by
    simp only [w, character_add, character_pair_difference, character_delta, root, phase]
  simp_rw [hread, short_character hb w hw]
  exact ite_eq_right (fun h => by simp [h, augmentation] at hu)

private noncomputable def correctedDensity {b : ℕ} (x : Cell b → ZMod 11) : ℂ :=
  densityPolynomial (5 * b + 2 : ℕ) (energy (phase x)) +
    576 * ∑ p ∈ orderedPairs b, (1 - phase x p.1 * conj (phase x p.2))

private theorem corrected_nonnegative {b : ℕ} (x : Cell b → ZMod 11) :
    0 ≤ (correctedDensity x).re := by
  unfold correctedDensity
  rw [Complex.add_re]
  apply add_nonneg
  · simp only [densityPolynomial, energy, Complex.mul_conj']
    norm_cast
    exact sq_nonneg _
  · have hre (z : ℂ) : ((576 : ℂ) * z).re = 576 * z.re := by
      norm_num [Complex.mul_re]
    rw [hre]
    change 0 ≤ 576 * Complex.reCLM (∑ p ∈ orderedPairs b, _)
    rw [map_sum]
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro p _
    change 0 ≤ (1 - phase x p.1 * conj (phase x p.2)).re
    have h := Complex.re_le_norm (phase x p.1 * conj (phase x p.2))
    rw [norm_mul, Complex.norm_conj, norm_phase, norm_phase, mul_one] at h
    simpa only [Complex.sub_re, Complex.one_re, sub_nonneg] using h

private theorem corrected_cast {b : ℕ} (x : Cell b → ZMod 11) :
    ((correctedDensity x).re : ℂ) = correctedDensity x := by
  have h : conj (correctedDensity x) = correctedDensity x := by
    have hE : conj (energy (phase x)) = energy (phase x) := by
      simp only [energy, map_mul, starRingEnd_self_apply]
      exact mul_comm _ _
    have hpoly : conj (densityPolynomial (5 * b + 2 : ℕ) (energy (phase x))) =
        densityPolynomial (5 * b + 2 : ℕ) (energy (phase x)) := by
      simp only [densityPolynomial, map_add, map_mul, map_sub, map_pow, map_ofNat, map_natCast, hE]
    unfold correctedDensity
    simp only [map_add, hpoly, map_mul, map_sub, map_ofNat, map_one,
      starRingEnd_self_apply, map_sum]
    congr 2
    calc
      _ = ∑ p ∈ orderedPairs b, (1 - phase x p.swap.1 * conj (phase x p.swap.2)) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [mul_comm (conj (phase x p.1))]
        rfl
      _ = _ := swap_ordered_sum (fun p => 1 - phase x p.1 * conj (phase x p.2))
  apply Complex.ext
  · exact Complex.ofReal_re _
  · have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    rw [Complex.ofReal_im]
    linarith

private theorem corrected_mean {b : ℕ} (hb : 6 ≤ b) :
    average (correctedDensity (b := b)) = (normalizer (5 * b + 2 : ℕ) : ℝ) := by
  unfold correctedDensity
  simp only [average_add_readout, average_scale, sum_average, average_sub_readout,
    average_constant]
  have hz (p : Slot b × Slot b) (hp : p ∈ orderedPairs b) :
      average (fun x : Cell b → ZMod 11 => phase x p.1 * conj (phase x p.2)) = 0 :=
    mean_difference hb (ordered_ne hp)
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) (fun p hp => by rw [hz p hp, sub_zero])]
  rw [filled_density hb, ambient_on_slots, (ambient_density_moments _).1]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, normalizer, Complex.ofReal_add]
  rw [correction_count hb]
  push_cast
  rfl

private theorem correction_readout {b : ℕ} (hb : 6 ≤ b) (P : (Cell b → ZMod 11) → ℂ) :
    average (fun x => correctedDensity x * P x) =
      average (fun x => densityPolynomial (5 * b + 2 : ℕ) (energy (phase x)) * P x) +
      (correction (5 * b + 2 : ℕ) : ℝ) * average P -
      576 * ∑ p ∈ orderedPairs b, average (fun x => (phase x p.1 * conj (phase x p.2)) * P x) := by
  unfold correctedDensity
  simp only [add_mul, mul_assoc, average_add_readout, average_scale, Finset.sum_mul, sub_mul,
    one_mul, sum_average, average_sub_readout, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  have hc := correction_count hb
  push_cast at ⊢
  rw [← hc]
  ring

private theorem corrected_sum {b : ℕ} (hb : 6 ≤ b) (i j : Slot b) :
    average (fun x : Cell b → ZMod 11 => correctedDensity x * (phase x i * phase x j)) = 0 := by
  rw [correction_readout hb, density_sum_zero hb]
  have hz := sum_character_zero hb (k := 0) (by decide) i j
  simp only [pow_zero, one_mul] at hz
  rw [hz]
  simp only [mean_difference_sum hb, Finset.sum_const_zero, mul_zero, add_zero, sub_zero]

open Classical in
private theorem corrected_difference {b : ℕ} (hb : 6 ≤ b) (i j : Slot b) (hij : i ≠ j) :
    let m := (5 * b + 2 : ℕ)
    average (fun x : Cell b → ZMod 11 => correctedDensity x * (phase x i * conj (phase x j))) =
      ((F1 m - m * F0 m) / (m * (m - 1)) : ℝ) := by
  intro m
  rw [correction_readout hb, mean_difference hb hij, mul_zero, add_zero]
  have hsum : (∑ p ∈ orderedPairs b, average (fun x : Cell b → ZMod 11 =>
      (phase x p.1 * conj (phase x p.2)) * (phase x i * conj (phase x j)))) =
      if distinctRows i j then (1 : ℂ) else 0 := by
    rw [Finset.sum_congr rfl (g := fun p => if p = (j, i) then (1 : ℂ) else 0) (fun p hp =>
      mean_two_differences hb hij (ordered_ne hp))]
    simp only [Finset.sum_ite_eq', mem_orderedPairs, distinctRows_symm]
  rw [hsum]
  have h := density_difference_gap hb (5 * b + 2 : ℕ) i j
  rw [ambient_difference hb i j hij] at h
  dsimp only [m]
  push_cast
  by_cases hd : distinctRows i j <;> simp [hd] at h ⊢ <;> linear_combination h

/-- The finite density on independent eleventh roots has exact stretched moments and
row and column products one. The difference denominator is twice the number of slots. -/
public theorem finite_five_prime_stretched_phase_law {b : ℕ} (hb : 6 ≤ b) :
    let m := (5 * b + 2 : ℕ)
    (36 / 31 : ℝ) < stretch m ∧
      ∃ (k : ℕ) (w : Fin k → ℝ) (z : Fin k → Slot b → ℂ),
        (∀ a, 0 ≤ w a) ∧ (∑ a, w a = 1) ∧ (∀ a i, ‖z a i‖ = 1) ∧
        (∀ a r, (∏ u, z a (rowSlots r u)) = 1) ∧
        (∀ a j, (∏ u, z a (colSlots j u)) = 1) ∧
        (∀ i j, i ≠ j → (∑ a, (w a : ℂ) * (z a i * conj (z a j))) =
          (-stretch m / (2 * m) : ℝ)) ∧
        (∀ i j, (∑ a, (w a : ℂ) * (z a i * z a j)) = 0) := by
  intro m
  let A := Cell b → ZMod 11
  let e := Fintype.equivFin A
  let w (x : A) := (correctedDensity x).re / (Fintype.card A * normalizer m)
  have hm : (32 : ℝ) ≤ m := by exact_mod_cast (show 32 ≤ m by dsimp [m]; omega)
  obtain ⟨hZ, _, hstretch⟩ := normalizer_and_stretch hm
  have hZC : (normalizer m : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hread (P : A → ℂ) : (∑ a, (w (e.symm a) : ℂ) * P (e.symm a)) =
      average (fun x => correctedDensity x * P x) / (normalizer m : ℝ) := by
    rw [e.symm.sum_comp (fun x => (w x : ℂ) * P x)]
    simp only [w, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, corrected_cast,
      div_mul_eq_mul_div, ← Finset.sum_div, average, div_div, A]
  refine ⟨hstretch, Fintype.card A, w ∘ e.symm, phase ∘ e.symm, fun a =>
    div_nonneg (corrected_nonnegative _) (mul_nonneg (by positivity) hZ.le), ?_,
    fun a i => norm_phase _ i, fun a r => row_product _ r, fun a j => col_product _ j, ?_, ?_⟩
  · have h := hread (fun _ => 1)
    have hZ' : average (correctedDensity (b := b)) = (normalizer m : ℝ) := corrected_mean hb
    simp only [mul_one, hZ', div_self hZC, ← Complex.ofReal_sum] at h
    exact_mod_cast h
  · intro i j hij
    change (∑ a, (w (e.symm a) : ℂ) *
      (phase (e.symm a) i * conj (phase (e.symm a) j))) = _
    rw [hread (fun x => phase x i * conj (phase x j)), corrected_difference hb i j hij]
    have hR : ((F1 m - m * F0 m) / ((m : ℝ) * ((m : ℝ) - 1))) / normalizer m =
        -stretch m / (2 * (m : ℝ)) := by
      have hm0 : (m : ℝ) ≠ 0 := by linarith
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      unfold stretch
      field_simp [hm0, hm1, hZ.ne']
      ring
    exact_mod_cast hR
  · intro i j
    change (∑ a, (w (e.symm a) : ℂ) * (phase (e.symm a) i * phase (e.symm a) j)) = _
    rw [hread (fun x => phase x i * phase x j), corrected_sum hb, zero_div]
end D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimePhaseLaw
