/- GID: D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full composition multiset reconstructs the Dailly family, and the single summed composition has nonisomorphic binary collisions. -/

import D5.S3.Combinatorics.Graph.DaillyReconstruction.SumComposition

namespace D5.S3.Combinatorics.Graph.DaillyReconstruction

open Polynomial SimpleGraph
open scoped Classical

section Aggregation

variable {V : Type*} [Fintype V]

/-- Definition 1's printed sum over sizes 1 through the number of vertices. -/
noncomputable def printedSumComposition {Symbol : Type*}
    (G : SimpleGraph V) (label : V → Symbol) (symbol : Symbol) : ℕ :=
  ∑ i : Fin (Fintype.card V), sumComposition G label (i.val + 1) symbol

private theorem sum_connectedSetsAt (G : SimpleGraph V) (weight : Finset V → ℕ) :
    (∑ i : Fin (Fintype.card V), ∑ U ∈ connectedSetsAt G (i.val + 1), weight U) =
      ∑ U ∈ Finset.univ.filter (fun U : Finset V => (G.induce (U : Set V)).Connected),
        weight U := by
  classical
  simp only [connectedSetsAt, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U _
  by_cases hConn : (G.induce (U : Set V)).Connected
  · obtain ⟨⟨v, hv⟩⟩ := hConn.nonempty
    have hPos : 0 < U.card := Finset.card_pos.mpr ⟨v, hv⟩
    have hLe := Finset.card_le_univ U
    let i : Fin (Fintype.card V) := ⟨U.card - 1, by omega⟩
    have hi : i.val + 1 = U.card := by dsimp [i]; omega
    simp only [hConn, and_true, ite_true]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hj : U.card ≠ j.val + 1 := by
        intro h
        exact hji (Fin.ext (by omega))
      simp [hj]
    · simp
  · simp [hConn]

/-- The unique occurrence of `true` is at the chosen vertex. -/
noncomputable def singleA (r : V) (v : V) : Bool := by
  classical
  exact if v = r then true else false

omit [Fintype V] in
private theorem singleA_count (r : V) (U : Finset V) :
    (∑ v ∈ U, @ite ℕ (singleA r v = true) (Classical.propDecidable _) 1 0) =
      if r ∈ U then 1 else 0 := by
  classical
  simp [singleA]

/-- Connected induced vertex sets through a specified vertex. -/
noncomputable def connectedThrough (G : SimpleGraph V) (r : V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun U : Finset V => r ∈ U ∧ (G.induce (U : Set V)).Connected

/-- For one occurrence of the first symbol, its printed total is the number of
actual connected induced vertex sets containing its vertex. -/
theorem printedSumComposition_singleA_eq_card (G : SimpleGraph V) (r : V) :
    printedSumComposition G (singleA r) true = (connectedThrough G r).card := by
  classical
  unfold printedSumComposition sumComposition connectedThrough
  rw [sum_connectedSetsAt]
  simp_rw [singleA_count]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  change ({U ∈ Finset.univ.filter (fun W : Finset V => (G.induce (W : Set V)).Connected)
    | r ∈ U} : Finset (Finset V)).card = _
  apply congrArg Finset.card
  ext U
  simp [and_comm]

private theorem printedSumComposition_bool_add (G : SimpleGraph V) (label : V → Bool) :
    printedSumComposition G label true + printedSumComposition G label false =
      ∑ i : Fin (Fintype.card V), ∑ U ∈ connectedSetsAt G (i.val + 1), U.card := by
  classical
  unfold printedSumComposition sumComposition
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro U _
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro v _
  cases label v <;> simp

/-- Transporting a labeling along a graph isomorphism preserves each size query. -/
theorem sumComposition_iso {W Symbol : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (label : V → Symbol) (n : ℕ) (symbol : Symbol) :
    sumComposition G label n symbol = sumComposition H (label ∘ e.symm) n symbol := by
  classical
  unfold sumComposition
  apply Finset.sum_equiv e.toEquiv.finsetCongr
  · intro U
    have hSet : Set.BijOn e (U : Set V) (U.map e.toEquiv.toEmbedding : Set W) := by
      rw [Finset.coe_map]
      exact e.injective.bijOn_image
    simp only [Equiv.finsetCongr_apply, connectedSetsAt, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.card_map]
    exact and_congr_right (fun _ => (e.induce hSet).connected_iff)
  · intro U _
    rw [Equiv.finsetCongr_apply, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro v _
    simp

end Aggregation

section Compositions

variable {V Symbol : Type*} [Fintype V]

private noncomputable def labelCounts (label : V → Symbol) (U : Finset V) (symbol : Symbol) : ℕ := by
  classical
  exact ∑ v ∈ U, if label v = symbol then 1 else 0

/-- Definition 1's multiset of compositions, with repeated compositions counted
once for every connected induced vertex set that realizes them. -/
noncomputable def compositionMultiset (G : SimpleGraph V) (label : V → Symbol) :
    Multiset (Symbol → ℕ) := by
  classical
  exact (Finset.univ.filter (fun U : Finset V => (G.induce (U : Set V)).Connected)).val.map
    (labelCounts label)

variable [Fintype Symbol]

omit [Fintype V] in
private theorem sum_labelCounts (label : V → Symbol) (U : Finset V) :
    (∑ symbol, labelCounts label U symbol) = U.card := by
  classical
  unfold labelCounts
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro v _
  simp

/-- Filter the full multiset by total composition size, then sum a coordinate. -/
theorem sumComposition_eq_of_compositionMultiset_eq (G : SimpleGraph V)
    {label other : V → Symbol} (h : compositionMultiset G label = compositionMultiset G other)
    (n : ℕ) (symbol : Symbol) : sumComposition G label n symbol = sumComposition G other n symbol := by
  classical
  have recover (f : V → Symbol) :
      (((compositionMultiset G f).filter (fun c => (∑ a, c a) = n)).map
        (fun c => c symbol)).sum = sumComposition G f n symbol := by
    unfold compositionMultiset sumComposition
    rw [Multiset.filter_map, Multiset.map_map, ← Finset.filter_val, ← Finset.sum_eq_multiset_sum]
    apply Finset.sum_congr
    · ext U
      simp [connectedSetsAt, sum_labelCounts, and_comm]
    · exact fun _ _ => rfl
  rw [← recover label, h, recover other]

/-- The full composition multiset determines the labeling of the Dailly family. -/
theorem dailly_compositionMultiset_injective (m : ℕ) :
    Function.Injective (compositionMultiset (Symbol := Symbol) (spider (daillyLengths m))) := by
  intro label other h
  apply dailly_sumComposition_injective m Symbol
  funext i symbol
  exact sumComposition_eq_of_compositionMultiset_eq _ h (i.val + 1) symbol

end Compositions

section Spider

variable {ι : Type*} [Fintype ι] {L : ι → ℕ}

/-- Evaluating the existing incidence polynomial at one gives its total number
of connected induced vertex sets. -/
theorem eval_one_incidencePolynomial_eq_card (r : Vertex L) :
    (incidencePolynomial r).eval 1 =
      ((connectedThrough (spider L) r).card : ℤ) := by
  classical
  let _ : DecidableEq (Vertex L) := Classical.decEq _
  let _ : Fintype (Rooted r) := Fintype.ofFinite _
  unfold incidencePolynomial connectedThrough
  simp only [eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const, nsmul_one]
  congr 1
  exact Finset.card_bij (fun U _ => U.val)
    (fun U _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, U.property⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun U h => ⟨⟨U, (Finset.mem_filter.mp h).2⟩, Finset.mem_univ _, rfl⟩)

private theorem eval_one_geometricSum (n : ℕ) :
    (geometricSum (X : ℤ[X]) n).eval 1 = (n : ℤ) := by
  simp [geometricSum, eval_finsetSum]

/-- Total rooted incidence on any arm, in zero-based coordinates. -/
theorem printedSumComposition_singleA_arm [DecidableEq ι] {a : ι} (i : Fin (L a)) :
    printedSumComposition (spider L) (singleA (arm a i)) true =
      (i.val + 1 + ∏ b ∈ Finset.univ.erase a, (L b + 1)) * (L a - i.val) := by
  have h := eval_one_incidencePolynomial_eq_card (arm a i)
  rw [← printedSumComposition_singleA_eq_card, incidencePolynomial_arm] at h
  simp only [eval_add, eval_mul, eval_X, eval_pow, one_pow, one_mul, eval_prod,
    eval_one_geometricSum] at h
  have hCast : ((printedSumComposition (spider L) (singleA (arm a i)) true : ℕ) : ℤ) =
      ((i.val + 1 + ∏ b ∈ Finset.univ.erase a, (L b + 1)) * (L a - i.val) : ℕ) := by
    calc
      _ = _ := h.symm
      _ = _ := by
        push_cast [Nat.cast_sub i.isLt.le]
        ring
  exact_mod_cast hCast

end Spider

private def longArmVertex (m p : ℕ) (hp : p < 20 * m + 7) : Vertex (daillyLengths m) :=
  arm (2 : Fin 3) ⟨p, hp⟩

/-- For distance `p` on the long arm, the first-symbol count in the printed sum. -/
theorem dailly_printedSumComposition_singleA (m p : ℕ) (hp : 1 ≤ p)
    (hbound : p ≤ 20 * m + 7) :
    printedSumComposition (spider (daillyLengths m))
        (singleA (longArmVertex m (p - 1) (by omega))) true =
      (p + 10) * (20 * m + 7 - p + 1) := by
  rw [longArmVertex, printedSumComposition_singleA_arm]
  have hErase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  change (p - 1 + 1 + ∏ b ∈ Finset.univ.erase (2 : Fin 3), (daillyLengths m b + 1)) *
    (20 * m + 7 - (p - 1)) = _
  have hProduct : (∏ b ∈ Finset.univ.erase (2 : Fin 3), (daillyLengths m b + 1)) = 10 := by
    rw [hErase, Finset.prod_insert (by decide), Finset.prod_singleton]
    rfl
  have hLeft : p - 1 + 1 = p := by omega
  have hRight : 20 * m + 7 - (p - 1) = 20 * m + 7 - p + 1 := by omega
  rw [hLeft, hRight, hProduct]

/-- The printed aggregate agrees at distances 1 and `ℓ - 10`. -/
theorem dailly_literal_collision (m : ℕ) (hm : 1 ≤ m) :
    printedSumComposition (spider (daillyLengths m))
        (singleA (longArmVertex m 0 (by omega))) =
      printedSumComposition (spider (daillyLengths m))
        (singleA (longArmVertex m (20 * m + 7 - 10 - 1) (by omega))) := by
  let G := spider (daillyLengths m)
  let first := singleA (longArmVertex m 0 (by omega))
  let second := singleA (longArmVertex m (20 * m + 7 - 10 - 1) (by omega))
  change printedSumComposition G first = printedSumComposition G second
  have hFirst := dailly_printedSumComposition_singleA m 1 (by omega) (by omega)
  have hSecond := dailly_printedSumComposition_singleA m (20 * m + 7 - 10)
    (by omega) (by omega)
  have hA : printedSumComposition G first true = printedSumComposition G second true := by
    rw [show printedSumComposition G first true = _ from hFirst,
      show printedSumComposition G second true = _ from hSecond]
    have hInner : (20 * m + 7 - 10) + 10 = 20 * m + 7 := by omega
    have hOuter : 20 * m + 7 - (20 * m + 7 - 10) + 1 = 11 := by omega
    have hFirstTail : 20 * m + 7 - 1 + 1 = 20 * m + 7 := by omega
    rw [hInner, hOuter, hFirstTail, Nat.mul_comm]
  have hTotal := (printedSumComposition_bool_add G first).trans
    (printedSumComposition_bool_add G second).symm
  rw [hA] at hTotal
  have hB := Nat.add_left_cancel hTotal
  funext sym
  cases sym
  · exact hB
  · exact hA

/-- No automorphism matches the two labelings in the printed collision. -/
theorem dailly_literal_no_label_iso (m : ℕ) (hm : 1 ≤ m) :
    ¬ ∃ e : spider (daillyLengths m) ≃g spider (daillyLengths m), ∀ v,
      singleA (longArmVertex m 0 (by omega)) v =
        singleA (longArmVertex m (20 * m + 7 - 10 - 1) (by omega)) (e v) := by
  let first := longArmVertex m 0 (by omega)
  let second := longArmVertex m (20 * m + 7 - 10 - 1) (by omega)
  rintro ⟨e, he⟩
  change ∀ v, singleA first v = singleA second (e v) at he
  have hTransport : singleA first ∘ e.symm = singleA second := by
    funext v
    simpa using he (e.symm v)
  have hLabels : singleA first = singleA second := by
    apply dailly_sumComposition_injective m Bool
    funext i sym
    change sumComposition _ (singleA first) (i.val + 1) sym =
      sumComposition _ (singleA second) (i.val + 1) sym
    rw [sumComposition_iso e (singleA first), hTransport]
  have hRoots : first = second := by
    have hAtFirst := congrFun hLabels first
    by_contra hNe
    simp [singleA, hNe] at hAtFirst
  have hIndex := congrArg (fun v : Vertex (daillyLengths m) =>
    v.elim 0 (fun i => i.2.val)) hRoots
  change 0 = 20 * m + 7 - 10 - 1 at hIndex
  omega

end D5.S3.Combinatorics.Graph.DaillyReconstruction
