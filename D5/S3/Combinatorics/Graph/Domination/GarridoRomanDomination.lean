/- GID: D5/S3/Combinatorics/Graph/Domination/GarridoRomanDomination
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/GarridoRomanDomination
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Roman domination bounds up-color domination on trees. For natural numbers a and b with 2 ≤ a and 2 ≤ b, a finite simple graph has up-color and Roman minima (a, b) exactly when b ≤ 2a. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Sum

namespace GarridoRomanDomination

open SimpleGraph Finset
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V}

/-- The exact Roman condition and label range from the paper. -/
private def Roman (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 2) ∧ (∀ v, f v = 0 → ∃ w, G.Adj v w ∧ f w = 2)

/-- The exact two conditions on an up-color dominating set from the paper. -/
private def UpDominates (c : G.Coloring ℕ) (D : Finset V) : Prop :=
  (∀ v ∈ D, 0 < c v) ∧
  (∀ v ∉ D, ∃ d ∈ D, G.Adj v d ∧ c v < c d)

/-- Minimum over all proper colorings and their feasible dominating sets. -/
noncomputable def upColorWeight [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w | ∃ (c : G.Coloring ℕ) (D : Finset V), UpDominates c D ∧ w = ∑ v ∈ D, c v}

/-- Minimum over all Roman dominating functions. -/
noncomputable def romanNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {w | ∃ f : V → ℕ, Roman G f ∧ w = ∑ v, f v}

/-- GPT Pro supplied the fixed-side construction. Its exact cost counts the distinct selected vertices
on side `A`, and its cost bound saves one unit for each Roman-two vertex on that side. -/
private theorem romanToUpColor_bipartition [Fintype V] [DecidableEq V]
    (A : Finset V) (cross : ∀ {v w}, G.Adj v w → (v ∈ A ↔ w ∉ A))
    (f : V → ℕ) (hf : Roman G f) (pick : V → V)
    (hpick : ∀ v ∉ A, f v = 1 → G.Adj v (pick v)) :
    let ones := univ.filter (fun v => f v = 1)
    let twos := univ.filter (fun v => f v = 2)
    let oneA := ones.filter (· ∈ A)
    let oneB := ones.filter (· ∉ A)
    let twoA := twos.filter (· ∈ A)
    let twoB := twos.filter (· ∉ A)
    let selectedA := twoA ∪ oneA ∪ oneB.image pick
    let D := selectedA ∪ twoB
    ∃ c : G.Coloring ℕ,
      (∀ v, c v = if v ∈ A then 1 else if f v = 2 then 2 else 0) ∧ UpDominates c D ∧
      (∑ v ∈ D, c v) = selectedA.card + 2 * twoB.card ∧
      (∑ v ∈ D, c v) + twoA.card ≤ ∑ v, f v := by
  intro ones twos oneA oneB twoA twoB selectedA D
  let color (v : V) : ℕ := if v ∈ A then 1 else if f v = 2 then 2 else 0
  have memOneA (v : V) : v ∈ oneA ↔ f v = 1 ∧ v ∈ A := by simp [oneA, ones]
  have memOneB (v : V) : v ∈ oneB ↔ f v = 1 ∧ v ∉ A := by simp [oneB, ones]
  have memTwoA (v : V) : v ∈ twoA ↔ f v = 2 ∧ v ∈ A := by simp [twoA, twos]
  have memTwoB (v : V) : v ∈ twoB ↔ f v = 2 ∧ v ∉ A := by simp [twoB, twos]
  have proper {v w : V} (hvw : G.Adj v w) : color v ≠ color w := by
    by_cases hv : v ∈ A
    · have hw := (cross hvw).mp hv
      by_cases h : f w = 2 <;> simp [color, hv, hw, h]
    · have hw := (cross hvw.symm).mpr hv
      by_cases h : f v = 2 <;> simp [color, hv, hw, h]
  let c := SimpleGraph.Coloring.mk color proper
  have selectedOnA : selectedA ⊆ A := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · exact ((memTwoA v).mp hv).2
      · exact ((memOneA v).mp hv).2
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
      obtain ⟨hb1, hbA⟩ := (memOneB b).mp hb
      exact (cross (hpick b hbA hb1).symm).mpr hbA
  have selectTwo (v : V) (hv : f v = 2) : v ∈ D := by
    by_cases hvA : v ∈ A
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ ((memTwoA v).mpr ⟨hv, hvA⟩)))
    · exact mem_union_right _ ((memTwoB v).mpr ⟨hv, hvA⟩)
  have colorSelectedA (v : V) (hv : v ∈ selectedA) : color v = 1 := by
    simp [color, selectedOnA hv]
  have colorTwoB (v : V) (hv : v ∈ twoB) : color v = 2 := by
    obtain ⟨hv2, hvA⟩ := (memTwoB v).mp hv
    simp [color, hvA, hv2]
  have dominates : UpDominates c D := by
    constructor
    · intro v hv
      change 0 < color v
      rcases mem_union.mp hv with hv | hv
      · rw [colorSelectedA v hv]
        decide
      · rw [colorTwoB v hv]
        decide
    · intro v hv
      have hv2 : f v ≠ 2 := fun h => hv (selectTwo v h)
      have hvle := hf.1 v
      by_cases hvA : v ∈ A
      · have hv1 : f v ≠ 1 := fun h =>
          hv (mem_union_left _ (mem_union_left _ (mem_union_right _
            ((memOneA v).mpr ⟨h, hvA⟩))))
        obtain ⟨w, hvw, hw2⟩ := hf.2 v (by omega)
        have hwA := (cross hvw).mp hvA
        refine ⟨w, selectTwo w hw2, hvw, ?_⟩
        change color v < color w
        simp [color, hvA, hwA, hw2]
      · by_cases hv0 : f v = 0
        · obtain ⟨w, hvw, hw2⟩ := hf.2 v hv0
          have hwA := (cross hvw.symm).mpr hvA
          refine ⟨w, selectTwo w hw2, hvw, ?_⟩
          change color v < color w
          simp [color, hvA, hwA, hv2]
        · have hv1 : f v = 1 := by omega
          have hvw := hpick v hvA hv1
          have hwA := (cross hvw.symm).mpr hvA
          have hmem : pick v ∈ selectedA :=
            mem_union_right _ (mem_image_of_mem pick ((memOneB v).mpr ⟨hv1, hvA⟩))
          refine ⟨pick v, mem_union_left _ hmem, hvw, ?_⟩
          change color v < color (pick v)
          simp [color, hvA, hwA, hv2]
  have hdisj : Disjoint selectedA twoB :=
    Finset.disjoint_left.mpr (fun {v} hA hB => ((memTwoB v).mp hB).2 (selectedOnA hA))
  have exactCost : (∑ v ∈ D, c v) = selectedA.card + 2 * twoB.card := by
    change (∑ v ∈ selectedA ∪ twoB, color v) = _
    rw [sum_union hdisj, sum_const_nat colorSelectedA, sum_const_nat colorTwoB,
      Nat.mul_one, Nat.mul_comm twoB.card 2]
  have cardSelected :
      selectedA.card ≤ twoA.card + oneA.card + oneB.card :=
    (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  have cardOnes : oneA.card + oneB.card = ones.card := card_filter_add_card_filter_not _
  have cardTwos : twoA.card + twoB.card = twos.card := card_filter_add_card_filter_not _
  have romanCost : (∑ v, f v) = ones.card + 2 * twos.card := by
    calc
      (∑ v, f v) = ∑ v : V, ((if f v = 1 then 1 else 0) + (if f v = 2 then 2 else 0)) := by
        apply sum_congr rfl
        intro v _
        have hv := hf.1 v
        split <;> split <;> omega
      _ = ones.card + 2 * twos.card := by
        rw [sum_add_distrib, ← sum_filter, ← sum_filter]
        simp [ones, twos, Nat.mul_comm]
  refine ⟨c, fun _ => rfl, dominates, exactCost, ?_⟩
  rw [exactCost]
  omega

/-- Orient the two sides using any Roman-two vertex, so the witness saves at least one. -/
private theorem romanToUpColor_bipartite [Fintype V] (hG : G.IsBipartite)
    (neighbors : ∀ v, ∃ w, G.Adj v w) (f : V → ℕ) (hf : Roman G f)
    (hasTwo : ∃ a, f a = 2) :
    ∃ (c : G.Coloring ℕ) (D : Finset V), (∀ v, c v ≤ 2) ∧ UpDominates c D ∧
      (∑ v ∈ D, c v) + 1 ≤ ∑ v, f v := by
  classical
  obtain ⟨p⟩ := hG
  obtain ⟨a, ha⟩ := hasTwo
  let A := univ.filter (fun v => p v = p a)
  have memA (v : V) : v ∈ A ↔ p v = p a := by simp [A]
  have cross {v w : V} (hvw : G.Adj v w) : v ∈ A ↔ w ∉ A := by
    simp only [memA]
    have hne := p.valid hvw
    constructor
    · exact fun hv hw => hne (hv.trans hw.symm)
    · intro hw
      apply Fin.ext
      have hne' : (p v).val ≠ (p w).val := fun h => hne (Fin.ext h)
      have hw' : (p w).val ≠ (p a).val := fun h => hw (Fin.ext h)
      have hvlt := (p v).isLt
      have hwlt := (p w).isLt
      have halt := (p a).isLt
      omega
  choose pick hpick using neighbors
  obtain ⟨c, hc, hD, _, hcost⟩ := romanToUpColor_bipartition A cross f hf pick
    (fun v _ _ => hpick v)
  have hasTwoA : 1 ≤ ((univ.filter (fun v => f v = 2)).filter (· ∈ A)).card :=
    card_pos.mpr ⟨a, by simp [ha, memA]⟩
  refine ⟨c, _, ?_, hD, (Nat.add_le_add_left hasTwoA _).trans hcost⟩
  intro v
  rw [hc]
  by_cases h : v ∈ A <;> by_cases h₂ : f v = 2 <;> simp [h, h₂]

private theorem roman_all_one : Roman G (fun _ => 1) := by
  constructor
  · intro v
    change (1 : ℕ) ≤ 2
    decide
  · intro v h
    contradiction

/-- Some Roman function attains the original minimum. -/
private theorem exists_optimal_roman [Fintype V] :
    ∃ f : V → ℕ, Roman G f ∧ romanNumber G = ∑ v, f v := by
  have existsRoman : ({w : ℕ | ∃ f : V → ℕ, Roman G f ∧ w = ∑ v, f v} : Set ℕ).Nonempty := by
    exact ⟨Fintype.card V, fun _ => 1, roman_all_one, Finset.card_eq_sum_ones univ⟩
  exact Nat.sInf_mem existsRoman

private theorem upColorWeight_le [Fintype V] {c : G.Coloring ℕ} {D : Finset V}
    (hD : UpDominates c D) : upColorWeight G ≤ ∑ v ∈ D, c v :=
  Nat.sInf_le (show (∑ v ∈ D, c v) ∈
    {w | ∃ (c : G.Coloring ℕ) (D : Finset V), UpDominates c D ∧ w = ∑ v ∈ D, c v} from
    ⟨c, D, hD, rfl⟩)

/-- On a graph with an edge, an optimum can be chosen with a Roman-two vertex. -/
private theorem exists_optimal_roman_with_two [Fintype V] (edge : ∃ a b, G.Adj a b) :
    ∃ f : V → ℕ, Roman G f ∧ romanNumber G = ∑ v, f v ∧ ∃ a, f a = 2 := by
  classical
  obtain ⟨f, hf, hmin⟩ := exists_optimal_roman (G := G)
  by_cases ht : ∃ a, f a = 2
  · exact ⟨f, hf, hmin, ht⟩
  obtain ⟨a, b, hab⟩ := edge
  have hne := hab.ne
  have allOne (v : V) : f v = 1 := by
    have hv2 : f v ≠ 2 := fun h => ht ⟨v, h⟩
    have hv0 : f v ≠ 0 := by
      intro h
      obtain ⟨w, _, hw⟩ := hf.2 v h
      exact ht ⟨w, hw⟩
    have hvle := hf.1 v
    omega
  let g (v : V) : ℕ := if v = a then 2 else if v = b then 0 else f v
  have ga : g a = 2 := by simp [g]
  have gb : g b = 0 := by simp [g, hne.symm]
  have offEdge (v : V) (hva : v ≠ a) (hvb : v ≠ b) : g v = f v := by
    simp [g, hva, hvb]
  have hg : Roman G g := by
    constructor
    · intro v
      dsimp [g]
      split
      · decide
      · split
        · decide
        · exact hf.1 v
    · intro v hv
      have hvb : v = b := by
        by_contra h
        by_cases hva : v = a
        · subst v
          omega
        · rw [offEdge v hva h, allOne v] at hv
          contradiction
      exact ⟨a, hvb ▸ hab.symm, ga⟩
  have haMem : a ∈ (univ : Finset V) := mem_univ a
  have hbMem : b ∈ (univ : Finset V).erase a := mem_erase.mpr ⟨hne.symm, mem_univ b⟩
  have offCost :
      (∑ v ∈ ((univ : Finset V).erase a).erase b, g v) =
        ∑ v ∈ ((univ : Finset V).erase a).erase b, f v := by
    apply sum_congr rfl
    intro v hv
    exact offEdge v (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
  have sameCost : (∑ v, g v) = ∑ v, f v := by
    have hgA := sum_erase_add univ g haMem
    have hgB := sum_erase_add (univ.erase a) g hbMem
    have hfA := sum_erase_add univ f haMem
    have hfB := sum_erase_add (univ.erase a) f hbMem
    rw [ga] at hgA
    rw [gb] at hgB
    rw [allOne a] at hfA
    rw [allOne b] at hfB
    omega
  exact ⟨g, hg, hmin.trans sameCost.symm, a, ga⟩

/-- A finite, connected bipartite graph with at least two vertices saves one unit. -/
private theorem bipartite_roman_inequality [Fintype V] [Nontrivial V]
    (hG : G.IsBipartite) (hconn : G.Connected) :
    upColorWeight G + 1 ≤ romanNumber G := by
  have neighbors (v : V) : ∃ w, G.Adj v w := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact (hconn v w).nonempty_neighborSet_left hw.symm
  let a := hconn.nonempty.some
  obtain ⟨f, hf, hmin, ht⟩ := exists_optimal_roman_with_two ⟨a, neighbors a⟩
  obtain ⟨c, D, _, hD, hcost⟩ := romanToUpColor_bipartite hG neighbors f hf ht
  have hup := upColorWeight_le hD
  omega

/-- Both original parameters equal one on a graph with a single vertex. -/
private theorem singleton_parameters [Fintype V] [Subsingleton V] [Nonempty V] :
    upColorWeight G = 1 ∧ romanNumber G = 1 := by
  classical
  let a : V := Classical.choice ‹Nonempty V›
  have hUniv : (univ : Finset V) = {a} := by
    ext v
    simp [Subsingleton.elim v a]
  obtain ⟨f, hf, hmin⟩ := exists_optimal_roman (G := G)
  have hfpos : f a ≠ 0 := by
    intro hf0
    obtain ⟨w, haw, _⟩ := hf.2 a hf0
    exact haw.ne (Subsingleton.elim a w)
  have hRomanUpper : romanNumber G ≤ 1 :=
    Nat.sInf_le (show (1 : ℕ) ∈
      {w | ∃ f : V → ℕ, Roman G f ∧ w = ∑ v, f v} from
      ⟨fun _ => 1, roman_all_one, by simp [hUniv]⟩)
  have hRoman : romanNumber G = 1 := by
    rw [hUniv, sum_singleton] at hmin
    omega
  let c : G.Coloring ℕ := SimpleGraph.Coloring.mk (fun _ => 1)
    (fun {v w} hvw => (hvw.ne (Subsingleton.elim v w)).elim)
  have hD : UpDominates c {a} := by
    constructor
    · intro v _
      change 0 < (1 : ℕ)
      decide
    · intro v hv
      exact (hv (mem_singleton.mpr (Subsingleton.elim v a))).elim
  have hUpUpper := upColorWeight_le hD
  change upColorWeight G ≤ ∑ v ∈ ({a} : Finset V), 1 at hUpUpper
  rw [sum_singleton] at hUpUpper
  have existsUp : ({w : ℕ | ∃ (c : G.Coloring ℕ) (D : Finset V),
      UpDominates c D ∧ w = ∑ v ∈ D, c v} : Set ℕ).Nonempty :=
    ⟨_, c, {a}, hD, rfl⟩
  obtain ⟨c', D, hD', hUpMin⟩ := Nat.sInf_mem existsUp
  have ha : a ∈ D := by
    by_contra ha
    obtain ⟨d, _, had, _⟩ := hD'.2 a ha
    exact had.ne (Subsingleton.elim a d)
  have hDsingle : D = {a} := by
    ext v
    rw [Subsingleton.elim v a]
    simp [ha]
  rw [hDsingle, sum_singleton] at hUpMin
  have hUpLower : 1 ≤ upColorWeight G := by
    rw [show upColorWeight G = c' a from hUpMin]
    exact hD'.1 a ha
  exact ⟨Nat.le_antisymm hUpUpper hUpLower, hRoman⟩

theorem problem_5_6 [Fintype V] (hG : G.IsTree) : upColorWeight G ≤ romanNumber G := by
  rcases subsingleton_or_nontrivial V with hsingle | hnontrivial
  · let _ := hG.connected.nonempty
    obtain ⟨hu, hr⟩ := singleton_parameters (G := G)
    rw [hu, hr]
  · have h := bipartite_roman_inequality hG.isBipartite hG.connected
    omega


variable {W : Type*} {H : SimpleGraph W}

private theorem romanNumber_le_of_feasible [Fintype V] (f : V → ℕ) (hf : Roman G f) :
    romanNumber G ≤ ∑ v, f v :=
  Nat.sInf_le (show (∑ v, f v) ∈ {w | ∃ f : V → ℕ, Roman G f ∧ w = ∑ v, f v} from
    ⟨f, hf, rfl⟩)

private theorem exists_upColorWeight [Fintype V] (G : SimpleGraph V) :
    ∃ (c : G.Coloring ℕ) (D : Finset V), UpDominates c D ∧
      upColorWeight G = ∑ v ∈ D, c v := by
  classical
  let color (v : V) := ((Fintype.equivFin V v : Fin (Fintype.card V)) : ℕ) + 1
  let c : G.Coloring ℕ := Coloring.mk color (fun h he =>
    G.ne_of_adj h ((Fintype.equivFin V).injective (Fin.ext (Nat.add_right_cancel he))))
  have feasible :
      ({w : ℕ | ∃ (c : G.Coloring ℕ) (D : Finset V), UpDominates c D ∧
        w = ∑ v ∈ D, c v} : Set ℕ).Nonempty := by
    refine ⟨∑ v ∈ (univ : Finset V), c v, c, univ, ⟨?_, ?_⟩, rfl⟩
    · intro v _
      change 0 < color v
      exact Nat.zero_lt_succ _
    · intro v hv
      exact (hv (mem_univ v)).elim
  exact Nat.sInf_mem feasible

private theorem romanNumber_le_two_mul_upColorWeight [Fintype V] (G : SimpleGraph V) :
    romanNumber G ≤ 2 * upColorWeight G := by
  classical
  obtain ⟨c, D, hD, hmin⟩ := exists_upColorWeight G
  let f (v : V) : ℕ := if v ∈ D then 2 else 0
  have hf : Roman G f := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩
    · by_cases h : v ∈ D <;> simp [f, h]
    · have hn : v ∉ D := by simpa [f] using hv
      obtain ⟨w, hw, ha, _⟩ := hD.2 v hn
      exact ⟨w, ha, by simp [f, hw]⟩
  calc
    romanNumber G ≤ ∑ v, f v := romanNumber_le_of_feasible f hf
    _ = ∑ v ∈ D, (2 : ℕ) := by
      rw [← sum_filter]
      simp
    _ ≤ 2 * upColorWeight G := by
      rw [hmin, mul_sum]
      exact sum_le_sum fun v hv => Nat.mul_le_mul_left 2 (hD.1 v hv)

private theorem romanNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    romanNumber (G ⊕g H) = romanNumber G + romanNumber H := by
  classical
  apply le_antisymm
  · obtain ⟨f, hf, hminG⟩ := exists_optimal_roman (G := G)
    obtain ⟨g, hg, hminH⟩ := exists_optimal_roman (G := H)
    have hfg : Roman (G ⊕g H) (Sum.elim f g) := by
      refine ⟨?_, ?_⟩
      · rintro (v | w)
        · exact hf.1 v
        · exact hg.1 w
      · rintro (v | w) hz
        · obtain ⟨d, ha, hd⟩ := hf.2 v hz
          exact ⟨Sum.inl d, sum_adj_inl.mpr ha, hd⟩
        · obtain ⟨d, ha, hd⟩ := hg.2 w hz
          exact ⟨Sum.inr d, sum_adj_inr.mpr ha, hd⟩
    simpa [hminG, hminH, Fintype.sum_sum_type] using romanNumber_le_of_feasible _ hfg
  · obtain ⟨f, hf, hmin⟩ := exists_optimal_roman (G := G ⊕g H)
    have hleft : Roman G (f ∘ Sum.inl) := by
      refine ⟨fun v => hf.1 _, fun v hz => ?_⟩
      obtain ⟨d | d, ha, hd⟩ := hf.2 (Sum.inl v) hz
      · exact ⟨d, sum_adj_inl.mp ha, hd⟩
      · exact (not_adj_sum_inl_inr v d ha).elim
    have hright : Roman H (f ∘ Sum.inr) := by
      refine ⟨fun w => hf.1 _, fun w hz => ?_⟩
      obtain ⟨d | d, ha, hd⟩ := hf.2 (Sum.inr w) hz
      · exact (not_adj_sum_inl_inr d w ha.symm).elim
      · exact ⟨d, sum_adj_inr.mp ha, hd⟩
    simpa [hmin, Fintype.sum_sum_type, Function.comp_def] using
      Nat.add_le_add (romanNumber_le_of_feasible _ hleft) (romanNumber_le_of_feasible _ hright)

private theorem upColorWeight_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    upColorWeight (G ⊕g H) = upColorWeight G + upColorWeight H := by
  classical
  apply le_antisymm
  · obtain ⟨c, C, hc, hminG⟩ := exists_upColorWeight G
    obtain ⟨d, D, hd, hminH⟩ := exists_upColorWeight H
    let coloring : (G ⊕g H).Coloring ℕ := Coloring.mk (Sum.elim c d) (by
      rintro (v | w) (v' | w') ha
      · exact c.valid (sum_adj_inl.mp ha)
      · exact (not_adj_sum_inl_inr v w' ha).elim
      · exact (not_adj_sum_inl_inr v' w ha.symm).elim
      · exact d.valid (sum_adj_inr.mp ha))
    have hCD : UpDominates coloring (C.disjSum D) := by
      constructor
      · rintro (v | w) hv
        · exact hc.1 v (by simpa using hv)
        · exact hd.1 w (by simpa using hv)
      · rintro (v | w) hv
        · obtain ⟨u, hu, ha, hlt⟩ := hc.2 v (by simpa using hv)
          exact ⟨Sum.inl u, by simpa using hu, sum_adj_inl.mpr ha, hlt⟩
        · obtain ⟨u, hu, ha, hlt⟩ := hd.2 w (by simpa using hv)
          exact ⟨Sum.inr u, by simpa using hu, sum_adj_inr.mpr ha, hlt⟩
    have h := upColorWeight_le hCD
    rw [sum_disjSum] at h
    rw [hminG, hminH]
    exact h
  · obtain ⟨c, D, hD, hmin⟩ := exists_upColorWeight (G ⊕g H)
    let left : G.Coloring ℕ :=
      Coloring.mk (c ∘ Sum.inl) (fun ha => c.valid (sum_adj_inl.mpr ha))
    let right : H.Coloring ℕ :=
      Coloring.mk (c ∘ Sum.inr) (fun ha => c.valid (sum_adj_inr.mpr ha))
    have hleft : UpDominates left D.toLeft := by
      refine ⟨fun v hv => hD.1 _ (mem_toLeft.mp hv), fun v hv => ?_⟩
      obtain ⟨w | w, hw, ha, hlt⟩ := hD.2 (Sum.inl v) (fun hm => hv (mem_toLeft.mpr hm))
      · exact ⟨w, mem_toLeft.mpr hw, sum_adj_inl.mp ha, hlt⟩
      · exact (not_adj_sum_inl_inr v w ha).elim
    have hright : UpDominates right D.toRight := by
      refine ⟨fun v hv => hD.1 _ (mem_toRight.mp hv), fun v hv => ?_⟩
      obtain ⟨w | w, hw, ha, hlt⟩ := hD.2 (Sum.inr v) (fun hm => hv (mem_toRight.mpr hm))
      · exact (not_adj_sum_inl_inr w v ha.symm).elim
      · exact ⟨w, mem_toRight.mpr hw, sum_adj_inr.mp ha, hlt⟩
    rw [hmin, sum_sum_eq_sum_toLeft_add_sum_toRight]
    exact Nat.add_le_add (upColorWeight_le hleft) (upColorWeight_le hright)

/-- The clique on `q + 1` vertices has weight `q` for `q ≥ 1`, and weight one for a singleton. -/
private theorem upColorWeight_top_fin (q : ℕ) :
    upColorWeight (⊤ : SimpleGraph (Fin (q + 1))) = max 1 q := by
  classical
  let G : SimpleGraph (Fin (q + 1)) := ⊤
  change upColorWeight G = max 1 q
  apply le_antisymm
  · let offset : ℕ := if q = 0 then 1 else 0
    let c : G.Coloring ℕ := Coloring.mk (fun v => v.val + offset) (fun h he =>
      G.ne_of_adj h (Fin.ext (Nat.add_right_cancel he)))
    let last := Fin.last q
    have hlast : c last = max 1 q := by
      change q + offset = max 1 q
      by_cases h : q = 0
      · simp [offset, h]
      · simp [offset, h, Nat.max_eq_right (by omega : 1 ≤ q)]
    have hD : UpDominates c {last} := by
      constructor
      · intro v hv
        rw [mem_singleton.mp hv, hlast]
        exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      · intro v hv
        have hne : v ≠ last := by simpa using hv
        refine ⟨last, mem_singleton_self _, (top_adj _ _).mpr hne, ?_⟩
        change v.val + offset < q + offset
        have hval : v.val ≠ q := fun h => hne (Fin.ext h)
        have := v.isLt
        omega
    simpa only [sum_singleton, hlast] using upColorWeight_le hD
  · obtain ⟨c, D, hD, hmin⟩ := exists_upColorWeight G
    obtain ⟨v, _, hmax⟩ := exists_max_image univ c ⟨Fin.last q, mem_univ _⟩
    have hv : v ∈ D := by
      by_contra hv
      obtain ⟨w, _, _, hlt⟩ := hD.2 v hv
      exact (not_lt_of_ge (hmax w (mem_univ w))) hlt
    have hpos : 1 ≤ c v := hD.1 v hv
    have hinjective : Function.Injective c := by
      intro x y h
      by_contra hne
      exact c.valid ((top_adj x y).mpr hne) h
    have hsmall : univ.image c ⊆ range (c v + 1) := by
      intro color hc
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
      exact mem_range.mpr (Nat.lt_succ_of_le (hmax w hw))
    have hcard := card_le_card hsmall
    rw [card_image_of_injective _ hinjective, card_univ, Fintype.card_fin, card_range] at hcard
    rw [hmin]
    exact (max_le hpos (by omega)).trans (single_le_sum (fun _ _ => Nat.zero_le _) hv)

/-- Every Roman labeling either has weight at least two from a label two,
or gives every vertex a positive label. -/
private theorem min_two_card_le_romanNumber [Fintype V] (G : SimpleGraph V) :
    min 2 (Fintype.card V) ≤ romanNumber G := by
  classical
  obtain ⟨f, hf, hmin⟩ := exists_optimal_roman (G := G)
  rw [hmin]
  by_cases h : ∃ v, f v = 2
  · obtain ⟨v, hv⟩ := h
    have hsum : f v ≤ ∑ w, f w := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)
    exact (min_le_left _ _).trans (hv ▸ hsum)
  · have hpos (v : V) : 1 ≤ f v := by
      by_contra hv
      obtain ⟨w, _, hw⟩ := hf.2 v (by omega)
      exact h ⟨w, hw⟩
    calc
      min 2 (Fintype.card V) ≤ Fintype.card V := min_le_right _ _
      _ = ∑ _ : V, (1 : ℕ) := card_eq_sum_ones univ
      _ ≤ ∑ v, f v := sum_le_sum fun v _ => hpos v

/-- The Roman number of a nontrivial clique is two. The singleton has Roman number one. -/
private theorem romanNumber_top_fin (q : ℕ) :
    romanNumber (⊤ : SimpleGraph (Fin (q + 1))) = min 2 (q + 1) := by
  classical
  let G : SimpleGraph (Fin (q + 1)) := ⊤
  change romanNumber G = min 2 (q + 1)
  apply le_antisymm
  · apply le_min
    · let last := Fin.last q
      let f (v : Fin (q + 1)) : ℕ := if v = last then 2 else 0
      have hf : Roman G f := by
        refine ⟨fun v => ?_, fun v hv => ?_⟩
        · by_cases h : v = last <;> simp [f, h]
        · have hne : v ≠ last := by simpa [f] using hv
          exact ⟨last, (top_adj _ _).mpr hne, by simp [f]⟩
      simpa [f] using romanNumber_le_of_feasible f hf
    · have h := romanNumber_le_of_feasible (G := G) (fun _ => 1)
          ⟨fun _ => (by decide : (1 : ℕ) ≤ 2), fun _ hv => by cases hv⟩
      simpa using h
  · simpa using min_two_card_le_romanNumber G

/-- One clique and `t` extra copies of `K₂` realize the even Roman number `2 * (t + 1)`. -/
private theorem graph_pair_even (a t : ℕ) (ht : t + 1 ≤ a) :
    ∃ (V : Type) (inst : Fintype V) (G : SimpleGraph V),
      @upColorWeight V inst G = a ∧ @romanNumber V inst G = 2 * (t + 1) := by
  induction t generalizing a with
  | zero =>
    refine ⟨Fin (a + 1), inferInstance, ⊤, ?_, ?_⟩
    · rw [upColorWeight_top_fin, Nat.max_eq_right (by omega : 1 ≤ a)]
    · rw [romanNumber_top_fin, Nat.min_eq_left (by omega : 2 ≤ a + 1)]
  | succ t ih =>
    obtain ⟨V, inst, G, hup, hr⟩ := ih (a - 1) (by omega)
    let : Fintype V := inst
    refine ⟨V ⊕ Fin 2, inferInstance, G ⊕g ⊤, ?_, ?_⟩
    · rw [upColorWeight_sum, hup, upColorWeight_top_fin]
      omega
    · rw [romanNumber_sum, hr, romanNumber_top_fin]
      omega

/-- Adding one isolated vertex to an even witness increases each minimum by one. -/
private theorem graph_pair_odd (a t : ℕ) (ht : t + 2 ≤ a) :
    ∃ (V : Type) (inst : Fintype V) (G : SimpleGraph V),
      @upColorWeight V inst G = a ∧ @romanNumber V inst G = 2 * (t + 1) + 1 := by
  obtain ⟨V, inst, G, hup, hr⟩ := graph_pair_even (a - 1) t (by omega)
  let : Fintype V := inst
  refine ⟨V ⊕ Fin 1, inferInstance, G ⊕g ⊤, ?_, ?_⟩
  · rw [upColorWeight_sum, hup, upColorWeight_top_fin]
    omega
  · rw [romanNumber_sum, hr, romanNumber_top_fin]
    omega

/-- The finite simple graph pairs asked for after Problem 5.6 of arXiv:2502.07248v1. -/
theorem graph_pairs_iff (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∃ (V : Type) (inst : Fintype V) (G : SimpleGraph V),
      @upColorWeight V inst G = a ∧ @romanNumber V inst G = b) ↔ b ≤ 2 * a := by
  constructor
  · rintro ⟨V, inst, G, hup, hr⟩
    let : Fintype V := inst
    simpa only [hup, hr] using romanNumber_le_two_mul_upColorWeight G
  · intro h
    let t := b / 2 - 1
    by_cases heven : b % 2 = 0
    · have ht : t + 1 ≤ a := by omega
      have hcost : 2 * (t + 1) = b := by omega
      simpa only [hcost] using graph_pair_even a t ht
    · have ht : t + 2 ≤ a := by omega
      have hcost : 2 * (t + 1) + 1 = b := by omega
      simpa only [hcost] using graph_pair_odd a t ht

end GarridoRomanDomination
