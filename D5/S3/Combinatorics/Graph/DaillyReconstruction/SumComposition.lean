/- GID: D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite, mathlib/module/Mathlib.Algebra.Polynomial.Coeff, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph]
   utility: none
   digest: All size-indexed sum-compositions determine any labeling of the spider with arm lengths 1, 4, and 20m+7. -/

import D5.S3.Combinatorics.Graph.DaillyReconstruction.SpiderIncidence
import D5.S3.Combinatorics.Graph.DaillyReconstruction.PolynomialKernel
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Size-indexed sum-compositions of connected induced subgraphs, as in Definition 1
of Dailly and Lehtilä, arXiv:2504.00169v1. The full, size-two, and one-vertex-deletion
queries recover the center weight. The rooted incidence polynomial and the polynomial
kernel recover the arm weights. -/

namespace D5.S3.Combinatorics.Graph.DaillyReconstruction

open Polynomial SimpleGraph
open scoped BigOperators Classical

section
variable {L : Fin 3 → ℕ}

private theorem degree_center (positive : ∀ a, 0 < L a) :
    (spider L).degree none = 3 := by
  classical
  let first : Fin 3 ↪ Vertex L :=
    ⟨fun a => arm a ⟨0, positive a⟩, fun _ _ h => congrArg Sigma.fst (Option.some.inj h)⟩
  have hN : (spider L).neighborFinset none = Finset.univ.map first := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_map, Finset.mem_univ, true_and]
    obtain _ | ⟨a, j⟩ := v
    · change False ↔ ∃ b, some _ = none
      simp
    · change j.val = 0 ↔ ∃ b, first b = some ⟨a, j⟩
      constructor
      · intro hj
        refine ⟨a, ?_⟩
        have e : j = ⟨0, positive a⟩ := Fin.ext hj
        subst j
        rfl
      · rintro ⟨b, he⟩
        exact (congrArg (fun p : Σ a, Fin (L a) => p.2.val) (Option.some.inj he)).symm
  rw [← card_neighborFinset_eq_degree, hN, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem degree_arm (a : Fin 3) (j : Fin (L a)) :
    (spider L).degree (arm a j) = if j.val + 1 = L a then 1 else 2 := by
  classical
  let parent : Vertex L := if h : 0 < j.val then arm a ⟨j.val - 1, by omega⟩ else none
  have neighbor (v : Vertex L) :
      (spider L).Adj (arm a j) v ↔
        v = parent ∨ ∃ h : j.val + 1 < L a, v = arm a ⟨j.val + 1, h⟩ := by
    obtain _ | ⟨b, k⟩ := v
    · change j.val = 0 ↔ none = parent ∨ ∃ h : j.val + 1 < L a, none = arm a _
      by_cases hj : 0 < j.val <;> simp [parent, hj, arm] <;> omega
    · change (a = b ∧ (j.val + 1 = k.val ∨ k.val + 1 = j.val)) ↔
        some ⟨b, k⟩ = parent ∨ ∃ h : j.val + 1 < L a, some ⟨b, k⟩ = arm a _
      by_cases eq : a = b
      · subst b
        by_cases hj : 0 < j.val
        · simp only [parent, hj, ↓reduceDIte, arm, true_and, Option.some.injEq,
            Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff]
          constructor
          · rintro (h | h)
            · exact Or.inr ⟨by omega, h.symm⟩
            · exact Or.inl (by omega)
          · rintro (h | ⟨_, h⟩)
            · exact Or.inr (by omega)
            · exact Or.inl h.symm
        · simp only [parent, hj, ↓reduceDIte, arm, true_and, Option.some_ne_none,
            false_or, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff]
          constructor
          · rintro (h | h)
            · exact ⟨by omega, h.symm⟩
            · omega
          · rintro ⟨_, h⟩
            exact Or.inl h.symm
      · by_cases hj : 0 < j.val <;> simp [parent, hj, arm, eq, Ne.symm eq]
  rw [← card_neighborFinset_eq_degree]
  by_cases h : j.val + 1 < L a
  · let child := arm a ⟨j.val + 1, h⟩
    have hN : (spider L).neighborFinset (arm a j) = {parent, child} := by
      ext v
      rw [mem_neighborFinset, neighbor]
      simp [child, h]
    have hd : parent ≠ child := by
      by_cases hj : 0 < j.val
      · simp [parent, hj, child, arm, Fin.ext_iff]
      · simp [parent, hj, child, arm]
    simp [hN, hd, Nat.ne_of_lt h]
  · have he : j.val + 1 = L a := by have := j.isLt; omega
    have hN : (spider L).neighborFinset (arm a j) = {parent} := by
      ext v
      rw [mem_neighborFinset, neighbor]
      simp [h]
    simp [hN, he]

/-- Removed vertices whose deletion leaves a connected induced subgraph. -/
private noncomputable def connectedDeletions (L : Fin 3 → ℕ) : Finset (Vertex L) :=
  Finset.univ.filter fun v => ((spider L).induce ↑(Finset.univ.erase v)).Connected

/-- For a three-arm spider with positive arm lengths, the full-graph sum, the
degree-weighted sum, and the sum over connected one-vertex deletions determine
the center coordinate when all three sums vanish. -/
private theorem center_eq_zero_of_subgraph_sums {R : Type*} [Ring R]
    (positive : ∀ a, 0 < L a) (w : Vertex L → R)
    (hFull : ∑ v, w v = 0)
    (hDegree : ∑ v, ((spider L).degree v : R) * w v = 0)
    (hAllButOne : ∑ v ∈ connectedDeletions L, ∑ u ∈ Finset.univ.erase v, w u = 0) :
    w none = 0 := by
  classical
  have eraseSum (v : Vertex L) : (∑ u ∈ Finset.univ.erase v, w u) = -w v := by
    apply eq_neg_of_add_eq_zero_left
    exact (Finset.sum_erase_add Finset.univ w (Finset.mem_univ v)).trans hFull
  have hTips : ∑ v ∈ connectedDeletions L, w v = 0 := by
    simp_rw [eraseSum, Finset.sum_neg_distrib, neg_eq_zero] at hAllButOne
    exact hAllButOne
  have hBalance (v : Vertex L) :
      ((spider L).degree v : R) * w v =
        2 * w v + (if v = none then w v else 0) -
          (if v ∈ connectedDeletions L then w v else 0) := by
    have ht (v : Vertex L) : v ∈ connectedDeletions L ↔ IsTip v := by
      simpa [connectedDeletions] using connected_erase_iff_tip positive v
    obtain _ | ⟨a, j⟩ := v
    · have hnot : none ∉ connectedDeletions L := (ht none).not.mpr id
      simp only [degree_center positive, hnot, ↓reduceIte, sub_zero, Nat.cast_ofNat]
      rw [show (3 : R) = 2 + 1 by norm_num, add_mul, one_mul]
    · change ((spider L).degree (arm a j) : R) * w (arm a j) =
        2 * w (arm a j) + (if arm a j = none then w (arm a j) else 0) -
          (if arm a j ∈ connectedDeletions L then w (arm a j) else 0)
      have hCenter : arm a j ≠ none := by simp [arm]
      by_cases h : j.val + 1 = L a
      · have hm : arm a j ∈ connectedDeletions L := (ht _).mpr h
        simp [degree_arm, h, hm, hCenter, two_mul]
      · have hm : arm a j ∉ connectedDeletions L := (ht _).not.mpr h
        simp [degree_arm, h, hm, hCenter]
  simp_rw [hBalance] at hDegree
  have hf : Finset.univ.filter (fun v => v ∈ connectedDeletions L) = connectedDeletions L := by
    ext v
    simp
  have sumTips : (∑ v, if v ∈ connectedDeletions L then w v else 0) =
      ∑ v ∈ connectedDeletions L, w v := by rw [← Finset.sum_filter, hf]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hFull, mul_zero,
    zero_add, sumTips, hTips, sub_zero] at hDegree
  simpa using hDegree
end

section
variable {V : Type*} [Fintype V]

/-- The vertex sets of all connected induced subgraphs of order `n`. -/
noncomputable def connectedSetsAt (G : SimpleGraph V) (n : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun U => U.card = n ∧ (G.induce (U : Set V)).Connected

private theorem mem_connectedSetsAt {G : SimpleGraph V} {n : ℕ} {U : Finset V} :
    U ∈ connectedSetsAt G n ↔ U.card = n ∧ (G.induce (U : Set V)).Connected := by
  classical
  simp [connectedSetsAt]

/-- The `n`-sum-composition, with one natural-number count per alphabet symbol. -/
noncomputable def sumComposition {Symbol : Type*} (G : SimpleGraph V) (label : V → Symbol)
    (n : ℕ) (symbol : Symbol) : ℕ := by
  classical
  exact ∑ U ∈ connectedSetsAt G n, ∑ v ∈ U, if label v = symbol then 1 else 0

/-- The same sum of vertex incidences with integer weights. -/
private noncomputable def weightedSumComposition (G : SimpleGraph V) (w : V → ℤ) (n : ℕ) : ℤ :=
  ∑ U ∈ connectedSetsAt G n, ∑ v ∈ U, w v

private theorem weightedSumComposition_eq_zero_of_outside (G : SimpleGraph V)
    (w : V → ℤ) (n : ℕ) (h : ¬ (1 ≤ n ∧ n ≤ Fintype.card V)) :
    weightedSumComposition G w n = 0 := by
  unfold weightedSumComposition
  apply Finset.sum_eq_zero
  intro U hU
  obtain ⟨hCard, hConn⟩ := mem_connectedSetsAt.mp hU
  obtain ⟨⟨v, hv⟩⟩ := hConn.nonempty
  have hPos := Finset.card_pos.mpr ⟨v, Finset.mem_coe.mp hv⟩
  have hLe := Finset.card_le_univ U
  exact (h ⟨hCard ▸ hPos, hCard ▸ hLe⟩).elim

/-- The coordinatewise difference of two label indicators. -/
private noncomputable def labelDifference {Symbol : Type*} (label other : V → Symbol) (symbol : Symbol)
    (v : V) : ℤ := by
  classical
  exact (if label v = symbol then 1 else 0) - (if other v = symbol then 1 else 0)

private theorem weightedSumComposition_labelDifference {Symbol : Type*} (G : SimpleGraph V)
    (label other : V → Symbol) (n : ℕ) (symbol : Symbol) :
    weightedSumComposition G (labelDifference label other symbol) n =
      (sumComposition G label n symbol : ℤ) - (sumComposition G other n symbol : ℤ) := by
  classical
  unfold weightedSumComposition labelDifference sumComposition
  simp only [Finset.sum_sub_distrib, Nat.cast_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro U _ <;>
    apply Finset.sum_congr rfl <;> intro v _ <;> split <;> rfl

private noncomputable def rootedSetsAt (G : SimpleGraph V) (n : ℕ) (v : V) :
    Finset (Finset V) := by
  classical
  exact (connectedSetsAt G n).filter fun U => v ∈ U

private theorem mem_rootedSetsAt {G : SimpleGraph V} {n : ℕ} {v : V} {U : Finset V} :
    U ∈ rootedSetsAt G n v ↔ (U.card = n ∧ (G.induce (U : Set V)).Connected) ∧ v ∈ U := by
  classical
  simp [rootedSetsAt, mem_connectedSetsAt]

private theorem weightedSumComposition_count (G : SimpleGraph V) (w : V → ℤ) (n : ℕ) :
    weightedSumComposition G w n = ∑ v, ((rootedSetsAt G n v).card : ℤ) * w v := by
  classical
  unfold weightedSumComposition rootedSetsAt
  calc
    (∑ U ∈ connectedSetsAt G n, ∑ v ∈ U, w v) =
        ∑ U ∈ connectedSetsAt G n, ∑ v, if v ∈ U then w v else 0 := by
      apply Finset.sum_congr rfl
      intro U _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ v, ∑ U ∈ connectedSetsAt G n, if v ∈ U then w v else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem weightedSumComposition_full (G : SimpleGraph V)
    (hConnected : (G.induce (↑(Finset.univ : Finset V) : Set V)).Connected) (w : V → ℤ) :
    weightedSumComposition G w (Fintype.card V) = ∑ v, w v := by
  classical
  have hSets : connectedSetsAt G (Fintype.card V) = {Finset.univ} := by
    ext U
    simp only [mem_connectedSetsAt, Finset.mem_singleton]
    constructor
    · exact fun h => Finset.eq_of_subset_of_card_le (Finset.subset_univ U) (by simp [h.1])
    · rintro rfl
      exact ⟨Finset.card_univ, hConnected⟩
  simp [weightedSumComposition, hSets]

private theorem card_rootedSetsAt_two (G : SimpleGraph V) (v : V) :
    (rootedSetsAt G 2 v).card = G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree]
  symm
  apply Finset.card_bij (fun u _ => ({v, u} : Finset V))
  · intro u hu
    have hAdj := (mem_neighborFinset G _ _).mp hu
    have hPair : (↑({v, u} : Finset V) : Set V) = {v, u} := by
      ext z
      simp
    exact mem_rootedSetsAt.mpr ⟨⟨by simp [hAdj.ne], by
      rw [hPair]
      exact G.induce_pair_connected_of_adj hAdj⟩, by simp⟩
  · intro u hu u' hu' he
    have hAdj := (mem_neighborFinset G _ _).mp hu
    have hm : u ∈ ({v, u'} : Finset V) := he ▸ (by simp : u ∈ ({v, u} : Finset V))
    simpa [hAdj.ne.symm] using hm
  · intro U hU
    obtain ⟨⟨hCard, hConn⟩, hv⟩ := mem_rootedSetsAt.mp hU
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp
      (show (U.erase v).card = 1 by rw [Finset.card_erase_of_mem hv, hCard])
    have hUeq : U = {v, u} := by rw [← Finset.insert_erase hv, hu]
    have hUne : u ≠ v := by
      have hm : u ∈ U.erase v := by simp [hu]
      exact (Finset.mem_erase.mp hm).1
    subst U
    let x : (↑({v, u} : Finset V) : Set V) := ⟨v, by simp⟩
    let y : (↑({v, u} : Finset V) : Set V) := ⟨u, by simp⟩
    let _ : Nontrivial (↑({v, u} : Finset V) : Set V) :=
      ⟨⟨x, y, fun h => hUne (congrArg Subtype.val h).symm⟩⟩
    obtain ⟨z, hz⟩ := hConn.preconnected.exists_adj_of_nontrivial x
    have hzu : z.val = u := by
      have hzMem : z.val = v ∨ z.val = u := by simpa using z.property
      refine hzMem.resolve_left (fun h => ?_)
      exact hz.ne (Subtype.ext h.symm)
    refine ⟨u, (mem_neighborFinset G _ _).mpr ?_, rfl⟩
    have hAdj : G.Adj v z.val := hz
    simpa only [hzu] using hAdj

private theorem weightedSumComposition_two (G : SimpleGraph V) (w : V → ℤ) :
    weightedSumComposition G w 2 = ∑ v, (G.degree v : ℤ) * w v := by
  rw [weightedSumComposition_count]
  simp only [card_rootedSetsAt_two]

private theorem weightedSumComposition_allButOne {L : Fin 3 → ℕ} (w : Vertex L → ℤ) :
    weightedSumComposition (spider L) w (Fintype.card (Vertex L) - 1) =
      ∑ v ∈ connectedDeletions L, ∑ u ∈ Finset.univ.erase v, w u := by
  classical
  symm
  unfold weightedSumComposition
  apply Finset.sum_bij (fun v _ => Finset.univ.erase v)
  · intro v hv
    exact mem_connectedSetsAt.mpr ⟨by simp, (Finset.mem_filter.mp hv).2⟩
  · intro v _ v' _ h
    by_contra hne
    have hm : v ∈ (Finset.univ : Finset (Vertex L)).erase v' := by simp [hne]
    simp [← h] at hm
  · intro U hU
    obtain ⟨hCard, hConn⟩ := mem_connectedSetsAt.mp hU
    have hPos : 0 < Fintype.card (Vertex L) := Fintype.card_pos_iff.mpr ⟨none⟩
    have hCompl : Uᶜ.card = 1 := by
      rw [Finset.card_compl, hCard]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hCompl
    have he : Finset.univ.erase v = U := by
      simpa [Finset.compl_singleton] using congrArg Compl.compl hv.symm
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hConn⟩, he⟩
  · intros
    rfl

variable {ι : Type*} [Fintype ι] {L : ι → ℕ}

private theorem coeff_incidencePolynomial (v : Vertex L) (n : ℕ) :
    (incidencePolynomial v).coeff n = ((rootedSetsAt (spider L) n v).card : ℤ) := by
  classical
  let _ : Fintype (Rooted v) := Fintype.ofFinite _
  unfold incidencePolynomial
  simp only [finsetSum_coeff, coeff_X_pow]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  congr 1
  apply Finset.card_bij (fun U _ => U.val)
  · intro U hU
    exact mem_rootedSetsAt.mpr ⟨⟨(Finset.mem_filter.mp hU).2.symm, U.property.2⟩, U.property.1⟩
  · intro U _ U' _ h
    exact Subtype.ext h
  · intro U hU
    obtain ⟨⟨hCard, hConn⟩, hMem⟩ := mem_rootedSetsAt.mp hU
    exact ⟨⟨U, hMem, hConn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCard.symm⟩, rfl⟩

/-- The coefficient at each size is the actual weighted sum-composition. -/
private theorem coeff_weightedIncidence (w : Vertex L → ℤ) (n : ℕ) :
    (∑ v, C (w v) * incidencePolynomial v).coeff n = weightedSumComposition (spider L) w n := by
  rw [weightedSumComposition_count]
  simp only [finsetSum_coeff, coeff_C_mul, coeff_incidencePolynomial]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

/-- Vanishing of the actual size queries forces the center weight to vanish. -/
private theorem center_eq_zero_of_weightedSumComposition {L : Fin 3 → ℕ}
    (positive : ∀ a, 0 < L a) (w : Vertex L → ℤ)
    (h : ∀ n, weightedSumComposition (spider L) w n = 0) : w none = 0 := by
  classical
  let p (a : Fin 3) : Fin (L a + 1) := ⟨L a, Nat.lt_succ_self _⟩
  have hAll : centered p = Finset.univ := by
    ext v
    obtain _ | ⟨a, i⟩ := v
    · simp
    · exact iff_of_true (arm_mem_centered.mpr i.isLt) (Finset.mem_univ _)
  have hConn : ((spider L).induce (↑(Finset.univ : Finset (Vertex L)) : Set (Vertex L))).Connected := by
    rw [← hAll]
    exact connected_centered p
  apply center_eq_zero_of_subgraph_sums positive w
  · rw [← weightedSumComposition_full _ hConn]
    exact h _
  · rw [← weightedSumComposition_two]
    exact h _
  · rw [← weightedSumComposition_allButOne]
    exact h _
end

private theorem geometricSum_X_eq_geom (n : ℕ) :
    geometricSum (X : ℤ[X]) n = geom n := by
  unfold geometricSum geom
  exact Fin.sum_univ_eq_sum_range (fun k => (X : ℤ[X]) ^ k) n

private theorem prod_erase_fin_three (f : Fin 3 → ℤ[X]) (a : Fin 3) :
    (∏ b ∈ Finset.univ.erase a, f b) =
      if a = 0 then f 1 * f 2 else if a = 1 then f 0 * f 2 else f 0 * f 1 := by
  have hFilter : Finset.univ.erase a = Finset.univ.filter (· ≠ a) := by
    ext b
    simp
  rw [hFilter, Finset.prod_filter, Fin.prod_univ_three]
  fin_cases a <;> norm_num

private theorem branch_weightedIncidence (m : ℕ) (w : Vertex (daillyLengths m) → ℤ)
    (a : Fin 3) :
    (∑ i : Fin (daillyLengths m a), C (w (arm a i)) * incidencePolynomial (arm a i)) =
      X * branchIncidence (fun i => w (arm a i))
        (∏ b ∈ Finset.univ.erase a, geom (daillyLengths m b + 1)) := by
  unfold branchIncidence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [incidencePolynomial_arm]
  simp only [geometricSum_X_eq_geom, show i.val + 2 = (i.val + 1) + 1 by rfl,
    pow_succ _ (i.val + 1)]
  ring

private def shortWeights {m : ℕ} (w : Vertex (daillyLengths m) → ℤ) : ShortArms where
  a := w (arm 0 (0 : Fin 1))
  b := w (arm 1 (0 : Fin 4))
  c := w (arm 1 (1 : Fin 4))
  d := w (arm 1 (2 : Fin 4))
  e := w (arm 1 (3 : Fin 4))

private theorem weightedIncidence_eq_X_mul_incidenceSum (m : ℕ)
    (w : Vertex (daillyLengths m) → ℤ) (hCenter : w none = 0) :
    (∑ v, C (w v) * incidencePolynomial v) =
      X * incidenceSum (shortWeights w) (fun i : Fin (20 * m + 7) => w (arm 2 i)) := by
  rw [Fintype.sum_option, hCenter, map_zero, zero_mul, zero_add, Fintype.sum_sigma]
  change (∑ a : Fin 3, ∑ i : Fin (daillyLengths m a),
    C (w (arm a i)) * incidencePolynomial (arm a i)) = _
  simp_rw [branch_weightedIncidence]
  rw [Fin.sum_univ_three, ← mul_add, ← mul_add]
  simp only [prod_erase_fin_three, ite_true, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
  unfold incidenceSum
  congr 4 <;> funext i <;> fin_cases i <;> rfl

/-- A vanishing weighted sum-composition profile has zero weight at every vertex
when each weight is in `{-1, 0, 1}`. -/
private theorem dailly_weightedSumComposition_coordinates_zero (m : ℕ)
    (w : Vertex (daillyLengths m) → ℤ)
    (h : ∀ n, weightedSumComposition (spider (daillyLengths m)) w n = 0)
    (hBound : ∀ v, -1 ≤ w v ∧ w v ≤ 1) :
    ∀ v, w v = 0 := by
  have hCenter : w none = 0 := center_eq_zero_of_weightedSumComposition (by
    intro a
    fin_cases a <;> simp [daillyLengths]) w h
  have hIncidence : (∑ v, C (w v) * incidencePolynomial v) = 0 := by
    ext n
    rw [coeff_weightedIncidence, coeff_zero]
    exact h n
  rw [weightedIncidence_eq_X_mul_incidenceSum m w hCenter] at hIncidence
  have hKernel := (mul_eq_zero.mp hIncidence).resolve_left (X_ne_zero (R := ℤ))
  obtain ⟨ha, hb, hc, hd, he, hLong⟩ :=
    incidence_coordinates_zero (shortWeights w) m _ hKernel (hBound (arm 1 (2 : Fin 4)))
  rintro (_ | ⟨a, i⟩)
  · exact hCenter
  · change w (arm a i) = 0
    fin_cases a
    · fin_cases i
      exact ha
    · fin_cases i
      · exact hb
      · exact hc
      · exact hd
      · exact he
    · exact hLong i

/-- Dailly–Lehtilä's size-indexed sum-compositions determine every label on
`S_{1,4,20m+7}`. The index `i` records the query of order `i.val + 1`. -/
theorem dailly_sumComposition_injective (m : ℕ) (Symbol : Type*) :
    Function.Injective (fun label : Vertex (daillyLengths m) → Symbol =>
      fun i : Fin (Fintype.card (Vertex (daillyLengths m))) =>
        sumComposition (spider (daillyLengths m)) label (i.val + 1)) := by
  classical
  intro label other h
  have hZero (symbol : Symbol) (v : Vertex (daillyLengths m)) :
      labelDifference label other symbol v = 0 := by
    apply dailly_weightedSumComposition_coordinates_zero m (labelDifference label other symbol)
    · intro n
      by_cases hSize : 1 ≤ n ∧ n ≤ Fintype.card (Vertex (daillyLengths m))
      · let i : Fin (Fintype.card (Vertex (daillyLengths m))) := ⟨n - 1, by omega⟩
        have hi : i.val + 1 = n := by
          change n - 1 + 1 = n
          omega
        have hQuery := congrFun (congrFun h i) symbol
        change sumComposition _ label (i.val + 1) symbol =
          sumComposition _ other (i.val + 1) symbol at hQuery
        rw [hi] at hQuery
        rw [weightedSumComposition_labelDifference, hQuery, sub_self]
      · exact weightedSumComposition_eq_zero_of_outside _ _ n hSize
    · intro v
      unfold labelDifference
      split <;> split <;> decide
  funext v
  have hv := hZero (label v) v
  by_contra hne
  simp [labelDifference, Ne.symm hne] at hv

end D5.S3.Combinatorics.Graph.DaillyReconstruction
