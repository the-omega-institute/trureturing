/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFive
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The degree-five Desargues candidate at abelian Cayley order 30. -/

import D5.S3.Combinatorics.Graph.Kneser.Distance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Data.Finset.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Ring

/-!
# The degree-five Desargues candidate in Problem 2

Fokam Souop and Bitjoka, arXiv:2611.38617v1, Problem 2 and Proposition 4.11.
The order-fifteen quotient of the host has four steps. The configurations from
full involution fibers are ruled out by the resulting common-neighbor counts.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive

open Finset

private abbrev R := ZMod 15

private def steps (a b : R) : Finset R := {a, -a, b, -b}

private def neighbors (T : Finset R) (x : R) : Finset R :=
  T.map (Equiv.addLeft x).toEmbedding

private theorem mem_neighbors {T : Finset R} {x y : R} :
    y ∈ neighbors T x ↔ y - x ∈ T := by
  simp only [neighbors, mem_map, Equiv.toEmbedding_apply]
  change (∃ s ∈ T, x + s = y) ↔ _
  exact ⟨by rintro ⟨s, hs, rfl⟩; rwa [add_comm x, add_sub_cancel_right],
    fun h => ⟨y - x, h, add_sub_cancel _ _⟩⟩

private def common (T : Finset R) (x y : R) : ℕ :=
  ((neighbors T x) ∩ (neighbors T y)).card

private theorem common_translate (T : Finset R) (x y : R) :
    common T x y = common T 0 (y - x) := by
  unfold common
  apply card_bij (fun z _ => z - x)
  · intro z hz
    simp only [mem_inter, mem_neighbors] at hz ⊢
    simpa [sub_sub_sub_cancel_right] using hz
  · intro z _ w _ e
    exact sub_left_injective e
  · intro z hz
    refine ⟨z + x, ?_, add_sub_cancel_right _ _⟩
    simp only [mem_inter, mem_neighbors, sub_zero] at hz ⊢
    rw [add_sub_cancel_right, show z + x - y = z - (y - x) by ring]
    exact hz

private def hit (d s : R) : ℕ := if d = s then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the differences of the four steps in the fifteen residues.
private theorem common_formula : ∀ a b : R, (steps a b).card = 4 →
    ∀ d : R, d ≠ 0 →
    common (steps a b) 0 d =
      ((hit d (2 * a) + hit d (-(2 * a))) +
      (hit d (2 * b) + hit d (-(2 * b)))) +
      2 * (hit d (a + b) + hit d (-(a + b)) +
        hit d (a - b) + hit d (-(a - b))) := by
  decide +kernel

private def doubled (a b : R) : Finset R := steps (2 * a) (2 * b)

set_option maxRecDepth 100000 in
private theorem doubled_facts : ∀ a b : R, (steps a b).card = 4 →
    (doubled a b).card = 4 ∧ 0 ∉ doubled a b ∧
    (∀ t ∈ steps a b, 2 * t ∈ doubled a b) ∧
    (∀ d : R, hit d (2 * a) + hit d (-(2 * a)) +
      (hit d (2 * b) + hit d (-(2 * b))) = if d ∈ doubled a b then 1 else 0) := by
  decide +kernel

private theorem common_odd {a b x y : R} (hT : (steps a b).card = 4) (hxy : x ≠ y) :
    common (steps a b) x y % 2 = 1 ↔ y - x ∈ doubled a b := by
  rw [common_translate, common_formula a b hT _ (sub_ne_zero.mpr hxy.symm),
    (doubled_facts a b hT).2.2.2]
  rw [Nat.add_mul_mod_self_left]
  by_cases h : y - x ∈ doubled a b <;> simp [h]

private theorem common_two {a b x y : R} (hT : (steps a b).card = 4)
    (hxy : x ≠ y) (h : common (steps a b) x y = 2) :
    y - x ∈ steps (a + b) (a - b) := by
  by_contra hn
  simp only [steps, mem_insert, mem_singleton, not_or] at hn
  rw [common_translate, common_formula a b hT _ (sub_ne_zero.mpr hxy.symm),
    (doubled_facts a b hT).2.2.2] at h
  simp only [hit, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, ite_false] at h
  split at h <;> omega

private theorem no_odd_clique {a b : R} (hT : (steps a b).card = 4)
    (hgen : AddSubgroup.closure (↑(steps a b) : Set R) = ⊤)
    {A : Finset R} (hA : A.card = 5)
    (hodd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → common (steps a b) x y % 2 = 1) :
    False := by
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (show 0 < A.card by omega)
  have hclosed (x : R) (hx : x ∈ A) (t : R) (ht : t ∈ steps a b) : x + 2 * t ∈ A := by
    have he : A = insert x (neighbors (doubled a b) x) := by
      apply eq_of_subset_of_card_le
      · intro y hy
        by_cases he : x = y
        · simp [← he]
        · exact mem_insert_of_mem (mem_neighbors.mpr ((common_odd hT he).mp (hodd x hx y hy he)))
      · rw [card_insert_of_notMem, neighbors, card_map, (doubled_facts a b hT).1, hA]
        rw [mem_neighbors, sub_self]
        exact (doubled_facts a b hT).2.1
    rw [he]
    exact mem_insert_of_mem (mem_neighbors.mpr (by
      rw [add_comm x, add_sub_cancel_right]
      exact (doubled_facts a b hT).2.2.1 t ht))
  let stab : AddSubgroup R :=
    { carrier := {t | ∀ x ∈ A, x + 2 * t ∈ A ∧ x - 2 * t ∈ A}
      zero_mem' := by simp
      add_mem' := by
        intro t u ht hu x hx
        change (∀ z ∈ A, z + 2 * t ∈ A ∧ z - 2 * t ∈ A) at ht
        change (∀ z ∈ A, z + 2 * u ∈ A ∧ z - 2 * u ∈ A) at hu
        constructor
        · rw [mul_add, ← add_assoc]
          exact (hu _ (ht x hx).1).1
        · rw [mul_add, ← sub_sub]
          exact (hu _ (ht x hx).2).2
      neg_mem' := by
        intro t ht x hx
        change (∀ z ∈ A, z + 2 * t ∈ A ∧ z - 2 * t ∈ A) at ht
        simpa [mul_neg, sub_eq_add_neg, and_comm] using ht x hx }
  have hstab : AddSubgroup.closure (↑(steps a b) : Set R) ≤ stab := by
    apply (AddSubgroup.closure_le stab).mpr
    intro t ht x hx
    refine ⟨hclosed x hx t ht, ?_⟩
    rw [sub_eq_add_neg, ← mul_neg]
    apply hclosed x hx (-t)
    change t ∈ steps a b at ht
    simp only [steps, mem_insert, mem_singleton] at ht ⊢
    rcases ht with h | h | h | h <;> simp [h]
  have hall : A = univ := by
    apply eq_univ_of_forall
    intro y
    let t : R := 8 * (y - x₀)
    have ht : t ∈ stab := hstab (by simp [hgen])
    have hy : x₀ + 2 * t = y := by
      dsimp [t]
      rw [← mul_assoc, show (2 : R) * 8 = 1 by decide, one_mul, add_sub_cancel]
    exact hy ▸ (ht x₀ hx₀).1
  have hcard : (univ : Finset R).card = 15 := by decide
  rw [hall, hcard] at hA
  omega

private theorem no_even_hub {a b : R} (hT : (steps a b).card = 4)
    {A : Finset R} (hA : A.card = 5)
    (heven : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → common (steps a b) x y % 2 = 0)
    (hhub : ∃ x ∈ A, ∀ y ∈ A, x ≠ y → common (steps a b) x y = 2) :
    False := by
  obtain ⟨x, hx, h⟩ := hhub
  let C := neighbors (steps (a + b) (a - b)) x
  have he : A.erase x = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hyx, hyA⟩ := mem_erase.mp hy
      exact mem_neighbors.mpr (common_two hT hyx.symm (h y hyA hyx.symm))
    · rw [card_erase_of_mem hx, hA]
      change (neighbors (steps (a + b) (a - b)) x).card ≤ 5 - 1
      rw [neighbors, card_map, steps]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (by simp)))))
  let y := x + (a - b)
  let z := x + (a + b)
  have hy : y ∈ A := mem_of_mem_erase (he.symm ▸ (show y ∈ C from mem_neighbors.mpr
    (show y - x ∈ steps (a + b) (a - b) by simp [y, add_comm x, steps])))
  have hz : z ∈ A := mem_of_mem_erase (he.symm ▸ (show z ∈ C from mem_neighbors.mpr
    (show z - x ∈ steps (a + b) (a - b) by simp [z, add_comm x, steps])))
  have hd : z - y = 2 * b := by dsimp [y, z]; ring
  have hm : z - y ∈ doubled a b := by simp [hd, doubled, steps]
  have hyz : y ≠ z := by
    intro h
    rw [h, sub_self] at hm
    exact (doubled_facts a b hT).2.1 hm
  have := (common_odd hT hyz).mpr hm
  have := heven y hy z hz hyz
  omega

/-! ## Induced matchings on the two Kneser sheets -/

open scoped BigOperators

private abbrev Pair := D5.S3.Combinatorics.Graph.Kneser.Vertex 5 2
private abbrev Edge := Pair × Pair

private instance : Fintype Pair :=
  Fintype.subtype ((univ : Finset (Fin 5)).powersetCard 2) (by simp)

private abbrev petersen : SimpleGraph Pair :=
  D5.S3.Combinatorics.Graph.Kneser.graph (by decide : 0 < 2)

private instance : DecidableRel petersen.Adj := fun _ _ =>
  inferInstanceAs (Decidable (Disjoint _ _))

private def compatible (e f : Edge) : Prop :=
  ¬ petersen.Adj e.1 f.2 ∧ ¬ petersen.Adj f.1 e.2

private instance (e f : Edge) : Decidable (compatible e f) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def pairRank (p : Pair) : ℕ := ∑ i ∈ p.val, 2 ^ i.val
private def edgeRank (e : Edge) : ℕ := 32 * pairRank e.1 + pairRank e.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
-- Kernel reduction checks that ranks distinguish the ten pairs on each sheet.
private theorem edgeRank_injective : Function.Injective edgeRank := by
  change ∀ e f : Edge, edgeRank e = edgeRank f → e = f
  decide +kernel

private def edges : Finset Edge := univ.filter (fun e => petersen.Adj e.1 e.2)

/-- Select the least-ranked edge, then restrict to compatible edges of larger rank. -/
private def matchingSets : ℕ → Finset Edge → Finset (Finset Edge)
  | 0, _ => {∅}
  | n + 1, E => E.biUnion fun e =>
      (matchingSets n (E.filter fun f => edgeRank e < edgeRank f ∧ compatible e f)).image
        (insert e)

private theorem mem_matchingSets {M E : Finset Edge} {n : ℕ}
    (h : M.card = n) (hsub : M ⊆ E)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f) :
    M ∈ matchingSets n E := by
  induction n generalizing M E with
  | zero => simp [card_eq_zero.mp h, matchingSets]
  | succ n ih =>
    obtain ⟨e, he, hmin⟩ := exists_min_image M edgeRank
      (card_pos.mp (by omega))
    have hrest : M.erase e ⊆ E.filter (fun f => edgeRank e < edgeRank f ∧ compatible e f) := by
      intro f hf
      obtain ⟨hne, hfM⟩ := mem_erase.mp hf
      refine mem_filter.mpr ⟨hsub hfM, ?_, hcross e he f hfM hne.symm⟩
      exact lt_of_le_of_ne (hmin f hfM) (fun heq => hne (edgeRank_injective heq).symm)
    have hm : (M.erase e).card = n := by rw [card_erase_of_mem he, h]; omega
    have hi := ih hm hrest
      (fun u hu v hv => hcross u (mem_of_mem_erase hu) v (mem_of_mem_erase hv))
    exact mem_biUnion.mpr ⟨e, hsub he, mem_image.mpr ⟨M.erase e, hi, insert_erase he⟩⟩

private def sheetCommon (p q : Pair) : ℕ :=
  (univ.filter fun z => petersen.Adj p z ∧ petersen.Adj q z).card

private def edgeCommon (e f : Edge) : ℕ := sheetCommon e.1 f.1 + sheetCommon e.2 f.2

private def allFrom (M : Finset Edge) (r : Edge → Edge → Prop) (e : Edge) : Prop :=
  ∀ f ∈ M, e ≠ f → r e f

private instance (M : Finset Edge) (r : Edge → Edge → Prop) [DecidableRel r] (e : Edge) :
    Decidable (allFrom M r e) :=
  @Finset.decidableDforallFinset _ M _ (fun _ _ => inferInstance)

private def matchingType (M : Finset Edge) : Prop :=
  (∀ e ∈ M, allFrom M (fun e f => edgeCommon e f = 1) e) ∨
    ((∀ e ∈ M, allFrom M (fun e f => edgeCommon e f % 2 = 0) e) ∧
      ∃ e ∈ M, allFrom M (fun e f => edgeCommon e f = 2) e)

private instance (M : Finset Edge) : Decidable (matchingType M) := by
  unfold matchingType
  refine @instDecidableOr _ _ (@Finset.decidableDforallFinset _ M _ (fun _ _ => ?_)) ?_
  · infer_instance
  · refine @instDecidableAnd _ _ (@Finset.decidableDforallFinset _ M _ (fun _ _ => ?_))
      (@Finset.decidableExistsAndFinset _ M _ (fun _ => ?_))
    · infer_instance
    · infer_instance

private def fiveTable : Prop := ∀ M ∈ matchingSets 5 edges, matchingType M

private instance : Decidable fiveTable := Finset.decidableDforallFinset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
-- The finite checks range over compatible sets of the thirty Kneser edges.
private theorem matching_table :
    matchingSets 7 edges = ∅ ∧ fiveTable := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem matching_card_le_six {M : Finset Edge} (hsub : M ⊆ edges)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f) :
    M.card ≤ 6 := by
  by_contra! h
  obtain ⟨N, hN, hcard⟩ := exists_subset_card_eq (show 7 ≤ M.card by omega)
  have hm := mem_matchingSets hcard (hN.trans hsub)
    (fun u hu v hv => hcross u (hN hu) v (hN hv))
  rw [matching_table.1] at hm
  exact notMem_empty N hm

set_option maxRecDepth 10000 in
/-- The contraction readout identifies each common quotient-neighbor count with the two
common-neighbor counts on the Kneser sheets. This suffices to exclude five full fibers. -/
private theorem no_five_matching_readout {a b : R} (hT : (steps a b).card = 4)
    (hgen : AddSubgroup.closure (↑(steps a b) : Set R) = ⊤)
    {A : Finset R} (hA : A.card = 5) (edge : (↑A : Type) ↪ Edge)
    (hedge : ∀ x, edge x ∈ edges)
    (hcross : ∀ x y, x ≠ y → compatible (edge x) (edge y))
    (hread : ∀ x y, x ≠ y → common (steps a b) x.val y.val = edgeCommon (edge x) (edge y)) :
    False := by
  have hM := mem_matchingSets (by simpa using hA : (A.attach.map edge).card = 5)
    (by
      intro e he
      obtain ⟨x, _, rfl⟩ := mem_map.mp he
      exact hedge x)
    (by
      intro e he f hf hne
      obtain ⟨x, _, rfl⟩ := mem_map.mp he
      obtain ⟨y, _, rfl⟩ := mem_map.mp hf
      exact hcross x y (fun eq => hne (congrArg edge eq)))
  have memA (x : (↑A : Type)) : edge x ∈ A.attach.map edge :=
    mem_map.mpr ⟨x, mem_attach _ _, rfl⟩
  have htype : matchingType (A.attach.map edge) := matching_table.2 _ hM
  simp only [matchingType, allFrom] at htype
  rcases htype with ho | ⟨he, e, hmem, hh⟩
  · apply no_odd_clique hT hgen hA
    intro x hx y hy hne
    have hd : (⟨x, hx⟩ : (↑A : Type)) ≠ ⟨y, hy⟩ := fun h => hne (congrArg Subtype.val h)
    rw [hread _ _ hd, ho _ (memA _) _ (memA _) (edge.injective.ne hd)]
  · refine no_even_hub hT hA (fun x hx y hy hne => ?_) ?_
    · have hd : (⟨x, hx⟩ : (↑A : Type)) ≠ ⟨y, hy⟩ := fun h => hne (congrArg Subtype.val h)
      rw [hread _ _ hd]
      exact he _ (memA _) _ (memA _) (edge.injective.ne hd)
    · obtain ⟨x, _, rfl⟩ := mem_map.mp hmem
      refine ⟨x.val, x.property, fun y hy hne => ?_⟩
      have hd : x ≠ ⟨y, hy⟩ := fun h => hne (congrArg Subtype.val h)
      rw [hread _ _ hd]
      exact hh _ (memA _) (edge.injective.ne hd)

/-! ## Six full fibers -/

private def residue : R →+ ZMod 3 := (ZMod.castHom (by decide) (ZMod 3)).toAddMonoidHom

private def residueFiber (i : ZMod 3) : Finset R := univ.filter (fun x => residue x = i)

private theorem mem_residueFiber {x : R} {i : ZMod 3} :
    x ∈ residueFiber i ↔ residue x = i := by simp [residueFiber]

private theorem residue_size : ∀ i, (residueFiber i).card = 5 := by decide +kernel

private def indicator (A : Finset R) (x : R) : ℕ := if x ∈ A then 1 else 0

private def weight (A : Finset R) (i : ZMod 3) : ℕ :=
  ∑ x ∈ residueFiber i, indicator A x

private theorem weight_eq_card (A : Finset R) (i : ZMod 3) :
    weight A i = ((residueFiber i).filter (· ∈ A)).card := by
  rw [card_filter]
  rfl

private theorem weight_sum (A : Finset R) :
    weight A 0 + weight A 1 + weight A 2 = A.card := by
  have huniv : (univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h : ∑ i : ZMod 3, weight A i = A.card := by
    simp only [weight, residueFiber, sum_filter]
    rw [sum_comm]
    simp [indicator]
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  omega

private theorem sum_over_steps : ∀ a b : R, (steps a b).card = 4 →
    a ∉ ({-a, b, -b} : Finset R) ∧ -a ∉ ({b, -b} : Finset R) ∧ b ≠ -b := by
  decide +kernel

private theorem steps_neg {a b t : R} (h : t ∈ steps a b) : -t ∈ steps a b := by
  simp only [steps, mem_insert, mem_singleton] at h ⊢
  rcases h with h | h | h | h <;> simp [h]

private theorem translate_weight (A : Finset R) (i : ZMod 3) (s : R) :
    (∑ x ∈ residueFiber i, indicator A (x + s)) = weight A (i + residue s) := by
  symm
  apply sum_equiv (Equiv.addRight (-s))
  · intro x
    change x ∈ residueFiber (i + residue s) ↔ x + -s ∈ residueFiber i
    rw [mem_residueFiber, mem_residueFiber, map_add, map_neg, ← sub_eq_add_neg,
      sub_eq_iff_eq_add]
  · intro x _
    change indicator A x = indicator A (x + -s + s)
    simp

private theorem translate_neighbor_inter (T A : Finset R) (x : R) :
    (neighbors T x ∩ A).card = ∑ s ∈ T, indicator A (x + s) := by
  unfold indicator
  rw [← card_filter]
  unfold neighbors
  rw [← filter_mem_eq_inter, filter_map, card_map]
  rfl

private theorem residue_balance (T A : Finset R)
    (hcounts : ∀ x, (neighbors T x ∩ A).card + 3 * indicator A x +
      3 * indicator {0} x = 3) (i : ZMod 3) :
    (∑ s ∈ T, weight A (i + residue s)) +
      3 * weight A i + 3 * (if i = 0 then 1 else 0) = 15 := by
  have h := sum_congr (rfl : residueFiber i = residueFiber i) (fun x _ => hcounts x)
  simp only [translate_neighbor_inter, sum_add_distrib, ← mul_sum,
    sum_const, smul_eq_mul, residue_size] at h
  rw [sum_comm] at h
  have he : ∑ x ∈ residueFiber i, indicator {0} x = if i = 0 then 1 else 0 := by
    simp [indicator, mem_residueFiber, eq_comm]
  rw [he, show (∑ x ∈ residueFiber i, indicator A x) = weight A i from rfl,
    show 5 * 3 = 15 by decide] at h
  simpa only [translate_weight] using h

/-- The three residue equations force both generators to survive mod 3 and
force the full-fiber counts to be 0, 3 and 3. -/
private theorem forced_weights {a b : R} (hT : (steps a b).card = 4)
    (A : Finset R) (hA : A.card = 6)
    (hcounts : ∀ x, (neighbors (steps a b) x ∩ A).card + 3 * indicator A x +
      3 * indicator {0} x = 3) :
    residue a ≠ 0 ∧ residue b ≠ 0 ∧ weight A 0 = 0 ∧ weight A 1 = 3 ∧ weight A 2 = 3 := by
  have h₀ := residue_balance _ A hcounts 0
  have h₁ := residue_balance _ A hcounts 1
  have h₂ := residue_balance _ A hcounts 2
  have hs := weight_sum A
  rw [hA] at hs
  obtain ⟨ha, hab, hb⟩ := sum_over_steps a b hT
  have hb' : b ∉ ({-b} : Finset R) := by simpa using hb
  simp only [steps, sum_insert ha, sum_insert hab, sum_insert hb', sum_singleton,
    map_neg, zero_add] at h₀ h₁ h₂
  have htri : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases htri (residue a) with ha | ha | ha <;>
    rcases htri (residue b) with hb | hb | hb <;>
    simp only [ha, hb, neg_zero, add_zero,
      show -(1 : ZMod 3) = 2 by decide, show -(2 : ZMod 3) = 1 by decide,
      show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) + 2 = 0 by decide,
      show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) + 2 = 1 by decide,
      ite_true, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide,
      ite_false] at h₀ h₁ h₂ <;>
    simp [ha, hb, show (1 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 0 by decide] <;>
    omega

private theorem steps_residue : ∀ a b : R, (steps a b).card = 4 →
    residue a ≠ 0 → residue b ≠ 0 →
    (∀ s ∈ steps a b, residue s ≠ 0) ∧
      ∀ i, i ≠ 0 → ((steps a b).filter (fun s => residue s = i)).card = 2 := by
  decide +kernel

private theorem no_six_at_zero {a b : R} (hT : (steps a b).card = 4)
    {A : Finset R} (hA : A.card = 6)
    (hcounts : ∀ x, (neighbors (steps a b) x ∩ A).card + 3 * indicator A x +
      3 * indicator {0} x = 3) : False := by
  obtain ⟨ha, hb, hw₀, hw₁, hw₂⟩ := forced_weights hT A hA hcounts
  let T := steps a b
  have hres := steps_residue a b hT ha hb
  have hzero : neighbors T 0 = T := by
    ext x
    rw [mem_neighbors, sub_zero]
  have hdis (s : R) (hs : s ∈ T) : s ∉ A := by
    intro his
    have h := hcounts 0
    rw [hzero] at h
    simp only [indicator, mem_singleton, ite_true] at h
    have hp := card_pos.mpr ⟨s, mem_inter.mpr ⟨hs, his⟩⟩
    omega
  have hm (s : R) (hs : residue s ≠ 0) : s ∈ T ↔ s ∉ A := by
    constructor
    · exact hdis s
    · intro hnot
      let i := residue s
      have hi : weight A i = 3 := by
        have ht : ∀ j : ZMod 3, j ≠ 0 → j = 1 ∨ j = 2 := by decide
        rcases ht i hs with h | h <;> simp [h, hw₁, hw₂]
      have he : T.filter (fun z => residue z = i) = (residueFiber i).filter (· ∉ A) := by
        apply eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨hzT, hzres⟩ := mem_filter.mp hz
          exact mem_filter.mpr ⟨mem_residueFiber.mpr hzres, hdis z hzT⟩
        · rw [hres.2 i hs]
          have hc := card_filter_add_card_filter_not (s := residueFiber i) (· ∈ A)
          rw [← weight_eq_card, hi, residue_size] at hc
          omega
      exact (mem_filter.mp (he.symm ▸ mem_filter.mpr
        ⟨mem_residueFiber.mpr rfl, hnot⟩)).1
  let x : R := 3
  have hx : residue x = 0 := by decide
  have hxne : x ≠ 0 := by decide
  have hnot : x ∉ A := by
    intro h
    rw [weight_eq_card] at hw₀
    have hp : 0 < ((residueFiber 0).filter (· ∈ A)).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_residueFiber.mpr hx, h⟩⟩
    exact (Nat.ne_of_gt hp) hw₀
  have hN : (neighbors T x ∩ A).card = 3 := by
    simpa [indicator, hnot, hxne] using hcounts x
  have hNres (s : R) (hs : s ∈ neighbors T x) : residue s ≠ 0 := by
    have h := hres.1 _ (mem_neighbors.mp hs)
    rwa [map_sub, hx, sub_zero] at h
  have hintersection : neighbors T 0 ∩ neighbors T x =
      (neighbors T x).filter (· ∉ A) := by
    ext s
    rw [mem_inter, mem_filter, hzero]
    constructor
    · exact fun ⟨hs, hn⟩ => ⟨hn, hdis s hs⟩
    · exact fun ⟨hn, hs⟩ => ⟨(hm s (hNres s hn)).mpr hs, hn⟩
  have hone : (neighbors T 0 ∩ neighbors T x).card = 1 := by
    rw [hintersection]
    have hc := card_filter_add_card_filter_not (s := neighbors T x) (· ∈ A)
    rw [filter_mem_eq_inter, hN, neighbors, card_map, hT] at hc
    exact Nat.add_left_cancel (show 3 + _ = 3 + 1 from hc)
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (neighbors T 0 ∩ neighbors T x).card by omega)
  have hs' : x - s ∈ neighbors T 0 ∩ neighbors T x := by
    rw [mem_inter, hzero, mem_neighbors] at hs ⊢
    constructor
    · simpa [neg_sub] using steps_neg hs.2
    · rw [sub_sub_cancel_left]
      exact steps_neg hs.1
  have hfixed := card_le_one.mp (show (neighbors T 0 ∩ neighbors T x).card ≤ 1 by omega) s hs _ hs'
  have hneq := hNres s (mem_inter.mp hs).2
  have hr := congrArg residue hfixed
  rw [map_sub, hx, zero_sub] at hr
  exact (show ∀ r : ZMod 3, r = -r → r = 0 by decide) _ hr |> hneq

private theorem no_six_quotient {a b c : R} (hT : (steps a b).card = 4)
    {A : Finset R} (hA : A.card = 6)
    (hcounts : ∀ x, (neighbors (steps a b) x ∩ A).card + 3 * indicator A x +
      3 * indicator {c} x = 3) : False := by
  let A' := A.map (Equiv.addRight (-c)).toEmbedding
  have hmem (x : R) : x ∈ A' ↔ x + c ∈ A := by
    simp only [A', mem_map, Equiv.toEmbedding_apply]
    change (∃ y ∈ A, y + -c = x) ↔ _
    simp [← sub_eq_add_neg, sub_eq_iff_eq_add]
  apply no_six_at_zero hT (A := A') (by simpa [A'] using hA)
  intro x
  have he : (neighbors (steps a b) x ∩ A').card =
      (neighbors (steps a b) (x + c) ∩ A).card := by
    apply card_bij' (fun s _ => s + c) (fun s _ => s - c)
    · intro s hs
      simp only [mem_inter, mem_neighbors, hmem, add_sub_add_right_eq_sub] at hs ⊢
      exact hs
    · intro s hs
      simp only [mem_inter, mem_neighbors, hmem, sub_add_cancel] at hs ⊢
      rwa [sub_sub, add_comm c]
    · intro s _
      simp
    · intro s _
      simp
  rw [he]
  simpa [indicator, hmem, add_eq_right] using hcounts (x + c)

/-! ## Contraction of the full fibers -/

private def incident (e : Edge) : Finset (Pair ⊕ Pair) :=
  (univ.filter (petersen.Adj e.2)).disjSum (univ.filter (petersen.Adj e.1))

private theorem incident_common_card (e f : Edge) :
    (incident e ∩ incident f).card = edgeCommon e f := by
  have h : incident e ∩ incident f =
      (univ.filter fun z => petersen.Adj e.2 z ∧ petersen.Adj f.2 z).disjSum
        (univ.filter fun z => petersen.Adj e.1 z ∧ petersen.Adj f.1 z) := by
    ext v
    cases v <;> simp [incident, inl_mem_disjSum]
  rw [h, card_disjSum]
  exact Nat.add_comm _ _

/-- A common quotient neighbor has a unique occupant. Its sheet determines the
endpoint from which it is adjacent in each full fiber. -/
private theorem contraction_readout (T : Finset R) (locate : Pair ⊕ Pair → R)
    {x y : R} {e f : Edge}
    (hsingle : ∀ z ∈ neighbors T x, ∃! v, locate v = z)
    (hx : ∀ v, locate v ∈ neighbors T x ↔ v ∈ incident e ∧ locate v ≠ x)
    (hy : ∀ v, locate v ∈ neighbors T y ↔ v ∈ incident f ∧ locate v ≠ y)
    (hdis : ∀ v ∈ incident e ∩ incident f, locate v ≠ x ∧ locate v ≠ y) :
    common T x y = edgeCommon e f := by
  rw [← incident_common_card, common]
  symm
  apply card_bij (fun v _ => locate v)
  · intro v hv
    obtain ⟨he, hf⟩ := mem_inter.mp hv
    exact mem_inter.mpr ⟨(hx v).mpr ⟨he, (hdis v hv).1⟩, (hy v).mpr ⟨hf, (hdis v hv).2⟩⟩
  · intro v hv w hw he
    have hv' := (hx v).mpr ⟨(mem_inter.mp hv).1, (hdis v hv).1⟩
    obtain ⟨u, _, hu⟩ := hsingle _ hv'
    exact (hu v rfl).trans (hu w he.symm).symm
  · intro z hz
    obtain ⟨v, hv, _⟩ := hsingle z (mem_inter.mp hz).1
    refine ⟨v, mem_inter.mpr ⟨(hx v).mp ?_ |>.1, (hy v).mp ?_ |>.1⟩, hv⟩
    · simpa only [hv] using (mem_inter.mp hz).1
    · simpa only [hv] using (mem_inter.mp hz).2

private theorem no_five_contraction {a b : R} (hT : (steps a b).card = 4)
    (hgen : AddSubgroup.closure (↑(steps a b) : Set R) = ⊤)
    {A : Finset R} (hA : A.card = 5) (edge : (↑A : Type) ↪ Edge)
    (locate : Pair ⊕ Pair → R)
    (hedge : ∀ x, edge x ∈ edges)
    (hcross : ∀ x y, x ≠ y → compatible (edge x) (edge y))
    (hsingle : ∀ x : (↑A : Type), ∀ z ∈ neighbors (steps a b) x.val, ∃! v, locate v = z)
    (hreach : ∀ (x : (↑A : Type)) v,
      locate v ∈ neighbors (steps a b) x.val ↔ v ∈ incident (edge x) ∧ locate v ≠ x.val)
    (hfull : ∀ (x : (↑A : Type)) v, locate v = x.val →
      v = Sum.inl (edge x).1 ∨ v = Sum.inr (edge x).2) :
    False := by
  refine no_five_matching_readout hT hgen hA edge hedge hcross (fun x y hne => ?_)
  apply contraction_readout _ locate (hsingle x) (hreach x) (hreach y)
  intro v hv
  have hx := (mem_inter.mp hv).1
  have hy := (mem_inter.mp hv).2
  obtain ⟨hl, hr⟩ := hcross x y hne
  constructor
  · intro h
    rcases hfull x v h with h | h
    · apply hl
      exact (show petersen.Adj (edge y).2 (edge x).1 by simpa [h, incident] using hy).symm
    · exact hr (by simpa [h, incident] using hy)
  · intro h
    rcases hfull y v h with h | h
    · apply hr
      exact (show petersen.Adj (edge x).2 (edge y).1 by simpa [h, incident] using hx).symm
    · exact hl (by simpa [h, incident] using hx)

/-! ## Occupancy and saturation -/

private theorem neighbor_symm {a b x y : R} :
    y ∈ neighbors (steps a b) x ↔ x ∈ neighbors (steps a b) y := by
  simp only [mem_neighbors]
  constructor <;> intro h <;> simpa only [neg_sub] using steps_neg h

private theorem no_six_saturated {a b c : R} (hT : (steps a b).card = 4)
    {A : Finset R} (hA : A.card = 6) (hc : c ∉ A)
    (hreach : ∀ x ∈ A, neighbors (steps a b) x ⊆ univ \ insert c A)
    (hdeg : ∀ y ∈ univ \ insert c A, (neighbors (steps a b) y ∩ A).card ≤ 3) :
    False := by
  let T := steps a b
  let B := univ \ insert c A
  have hB : B.card = 8 := by
    rw [show B = univ \ insert c A from rfl,
      card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hc, hA]
    decide
  have hAbove {x : R} (hx : x ∈ A) :
      B.bipartiteAbove (fun u v => v ∈ neighbors T u) x = neighbors T x := by
    ext y
    rw [mem_bipartiteAbove]
    exact ⟨And.right, fun h => ⟨hreach x hx h, h⟩⟩
  have hBelow (y : R) :
      A.bipartiteBelow (fun u v => v ∈ neighbors T u) y = neighbors T y ∩ A := by
    ext x
    rw [mem_bipartiteBelow, mem_inter, neighbor_symm]
    exact and_comm
  have hsum : (∑ y ∈ B, (neighbors T y ∩ A).card) = 24 := by
    rw [← sum_congr rfl (fun y (_ : y ∈ B) => congrArg Finset.card (hBelow y))]
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun u v => v ∈ neighbors T u) (s := A) (t := B)]
    calc
      _ = ∑ _x ∈ A, (4 : ℕ) := sum_congr rfl (fun x hx => by
        rw [hAbove hx, neighbors, card_map, hT])
      _ = 24 := by simp [hA]
  have hsat (y : R) (hy : y ∈ B) : (neighbors T y ∩ A).card = 3 := by
    apply le_antisymm (hdeg y hy)
    by_contra! hn
    have hlt : (∑ y ∈ B, (neighbors T y ∩ A).card) < ∑ _y ∈ B, 3 :=
      sum_lt_sum (fun z hz => hdeg z hz) ⟨y, hy, hn⟩
    rw [hsum, sum_const, smul_eq_mul, hB] at hlt
    omega
  have hnon (y : R) (hy : y ∈ insert c A) : (neighbors T y ∩ A).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hn, hxA⟩ := mem_inter.mp hx
    exact (mem_sdiff.mp (hreach x hxA (neighbor_symm.mp hn))).2 hy
  refine no_six_quotient hT hA (c := c) (fun y => ?_)
  change (neighbors T y ∩ A).card + 3 * indicator A y + 3 * indicator {c} y = 3
  by_cases hy : y ∈ A
  · have hyc : y ≠ c := fun h => hc (h ▸ hy)
    simp [indicator, hy, hyc, hnon y (mem_insert_of_mem hy)]
  · by_cases hyc : y = c
    · subst y
      simp [indicator, hc, hnon c (mem_insert_self c A)]
    · have hmem : y ∈ B := by simp [B, hy, hyc]
      simp [indicator, hy, hyc, hsat y hmem]

private def fiber (locate : Pair ⊕ Pair → R) (x : R) : Finset (Pair ⊕ Pair) :=
  univ.filter (fun v => locate v = x)

private theorem mem_fiber {locate : Pair ⊕ Pair → R} {x : R} {v : Pair ⊕ Pair} :
    v ∈ fiber locate x ↔ locate v = x := by simp [fiber]

private def fullFibers (locate : Pair ⊕ Pair → R) : Finset R :=
  univ.filter (fun x => (fiber locate x).card = 2)

private def singleFibers (locate : Pair ⊕ Pair → R) : Finset R :=
  univ.filter (fun x => (fiber locate x).card = 1)

private theorem fiber_single {locate : Pair ⊕ Pair → R} {x : R}
    (hx : x ∈ singleFibers locate) : ∃! v, locate v = x := by
  have hc : (fiber locate x).card = 1 := (mem_filter.mp hx).2
  obtain ⟨v, hv⟩ := card_eq_one.mp hc
  refine ⟨v, mem_fiber.mp (by simp [hv]), fun w hw => ?_⟩
  have h := mem_fiber.mpr hw
  simpa only [hv, mem_singleton] using h

private theorem fiber_total (locate : Pair ⊕ Pair → R) : (∑ x : R, (fiber locate x).card) = 20 := by
  unfold fiber
  rw [← card_eq_sum_card_fiberwise (f := locate) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)]
  decide +kernel

/-- The four projected steps and the incidence data of full involution fibers already
contradict the entire occupancy pattern of the twenty Kneser-sheet vertices. -/
private theorem no_contracted_copy {a b : R} (hT : (steps a b).card = 4)
    (hgen : AddSubgroup.closure (↑(steps a b) : Set R) = ⊤)
    (locate : Pair ⊕ Pair → R) (hcap : ∀ x, (fiber locate x).card ≤ 2)
    (edge : (↑(fullFibers locate) : Type) ↪ Edge)
    (hedge : ∀ x, edge x ∈ edges)
    (hcross : ∀ x y, x ≠ y → compatible (edge x) (edge y))
    (hsingle : ∀ x ∈ fullFibers locate, neighbors (steps a b) x ⊆ singleFibers locate)
    (hreach : ∀ (x : (↑(fullFibers locate) : Type)) v,
      locate v ∈ neighbors (steps a b) x.val ↔ v ∈ incident (edge x) ∧ locate v ≠ x.val)
    (hfull : ∀ (x : (↑(fullFibers locate) : Type)) v, locate v = x.val →
      v = Sum.inl (edge x).1 ∨ v = Sum.inr (edge x).2)
    (hdeg : ∀ y ∈ singleFibers locate,
      (neighbors (steps a b) y ∩ fullFibers locate).card ≤ 3) :
    False := by
  let A := fullFibers locate
  let B := singleFibers locate
  have hCA (x : R) : x ∈ A ↔ (fiber locate x).card = 2 := by simp [A, fullFibers]
  have hCB (x : R) : x ∈ B ↔ (fiber locate x).card = 1 := by simp [B, singleFibers]
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    have h := (hCA x).mp hx
    have h' := (hCB x).mp hy
    omega
  have hsum := fiber_total locate
  have hcount : 2 * A.card + B.card = 20 := by
    have hf (x : R) : (fiber locate x).card = 2 * indicator A x + indicator B x := by
      by_cases ha : x ∈ A
      · have hb : x ∉ B := fun h => disjoint_left.mp hAB ha h
        simp [indicator, ha, hb, (hCA x).mp ha]
      · by_cases hb : x ∈ B
        · simp [indicator, ha, hb, (hCB x).mp hb]
        · have hn₁ := mt (hCB x).mpr hb
          have hn₂ := mt (hCA x).mpr ha
          have hn₀ : (fiber locate x).card = 0 := by have := hcap x; omega
          simp [indicator, ha, hb, hn₀]
    simp only [hf, sum_add_distrib, ← mul_sum, indicator,
      ← card_filter, filter_mem_eq_inter, univ_inter] at hsum
    exact hsum
  have huniv : (univ : Finset R).card = 15 := by decide
  have hsize : A.card + B.card ≤ 15 := by
    rw [← card_union_of_disjoint hAB]
    exact (card_le_card (subset_univ _)).trans_eq huniv
  have hlow : 5 ≤ A.card := by omega
  have hhigh : A.card ≤ 6 := by
    rw [← card_attach (s := A), ← card_map (f := edge)]
    apply matching_card_le_six
    · intro e he
      obtain ⟨x, _, rfl⟩ := mem_map.mp he
      exact hedge x
    · intro e he f hf hne
      obtain ⟨x, _, rfl⟩ := mem_map.mp he
      obtain ⟨y, _, rfl⟩ := mem_map.mp hf
      exact hcross x y (fun h => hne (congrArg edge h))
  by_cases hA : A.card = 5
  · exact no_five_contraction hT hgen hA edge locate hedge hcross
      (fun x z hz => fiber_single (hsingle x.val x.property hz)) hreach hfull
  · have hA' : A.card = 6 := by omega
    have hB : B.card = 8 := by omega
    have hC : ((univ : Finset R) \ (A ∪ B)).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_union_of_disjoint hAB, huniv, hA', hB]
    obtain ⟨c, hc⟩ := card_eq_one.mp hC
    have hmemc : c ∈ (univ : Finset R) \ (A ∪ B) := by rw [hc]; exact mem_singleton_self c
    have hn : c ∉ A ∪ B := (mem_sdiff.mp hmemc).2
    have hb : B = univ \ insert c A := by
      ext x
      have he : x ∉ A ∧ x ∉ B ↔ x = c := by
        simpa only [mem_sdiff, mem_univ, true_and, mem_union, not_or, mem_singleton]
          using (show x ∈ (univ : Finset R) \ (A ∪ B) ↔ x ∈ ({c} : Finset R) by rw [hc])
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
      constructor
      · intro hx
        exact ⟨fun h => hn (h ▸ mem_union_right _ hx), fun h => disjoint_left.mp hAB h hx⟩
      · intro ⟨hx, hA⟩
        by_contra h
        exact hx (he.mp ⟨hA, h⟩)
    refine no_six_saturated hT hA' (fun h => hn (mem_union_left _ h)) ?_ ?_
    · simpa only [← hb] using hsingle
    · simpa only [← hb] using hdeg

/-! ## Lifting through the involution -/

private abbrev H := ZMod 2 × R
private abbrev V := Pair ⊕ Pair

private def vertical : H := (1, 0)
private def project (label : V ↪ H) (v : V) : R := (label v).2

private theorem same_fiber_difference {s t : H} (h : t.2 = s.2) (hne : s ≠ t) :
    t - s = vertical := by
  apply Prod.ext
  · have h₁ : s.1 ≠ t.1 := fun e => hne (Prod.ext e h.symm)
    exact (show ∀ u v : ZMod 2, u ≠ v → v - u = 1 by decide) _ _ h₁
  · exact sub_eq_zero.mpr h

private theorem project_cap (label : V ↪ H) (x : R) :
    (fiber (project label) x).card ≤ 2 := by
  let f : V → ZMod 2 := fun v => (label v).1
  have h : Set.InjOn f ↑(fiber (project label) x) := by
    intro u hu v hv he
    apply label.injective
    exact Prod.ext he ((mem_fiber.mp hu).trans (mem_fiber.mp hv).symm)
  rw [← card_image_of_injOn h]
  exact (card_le_card (subset_univ _)).trans (by decide)

private theorem pair_degree : ∀ p, (univ.filter (petersen.Adj p)).card = 3 := by
  decide +kernel

private theorem sheet_common_le_one : ∀ p q, p ≠ q → sheetCommon p q ≤ 1 := by
  decide +kernel

private theorem opposite_neighbors (p q : Pair) (l r : V) :
    l = Sum.inl p → r = Sum.inr q →
    (∀ w : V, w ∈ incident (p, q) ↔
      petersen.bipartiteDoubleCover.Adj l w ∨ petersen.bipartiteDoubleCover.Adj r w) := by
  rintro rfl rfl (w | w) <;>
    simp [incident, SimpleGraph.bipartiteDoubleCover]

private theorem full_fiber_ends {S : Finset H} (hvert : vertical ∈ S)
    (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S)
    (x : (↑(fullFibers (project label)) : Type)) :
    ∃ e : Edge, petersen.Adj e.1 e.2 ∧
      fiber (project label) x.val = {Sum.inl e.1, Sum.inr e.2} := by
  have hx : (fiber (project label) x.val).card = 2 := (mem_filter.mp x.property).2
  obtain ⟨u, v, huv, heq⟩ := card_eq_two.mp hx
  have hu : project label u = x.val := mem_fiber.mp (by rw [heq]; simp)
  have hv : project label v = x.val := mem_fiber.mp (by rw [heq]; simp)
  have h := (hAdj u v).mpr
    (same_fiber_difference (hv.trans hu.symm) (label.injective.ne huv) ▸ hvert)
  cases u with
  | inl p =>
    cases v with
    | inl q => exact False.elim h
    | inr q => exact ⟨(p, q), h, heq⟩
  | inr q =>
    cases v with
    | inl p => exact ⟨(p, q), h.symm, by simpa [pair_comm] using heq⟩
    | inr p => exact False.elim h

private theorem full_fibers_compatible {S : Finset H} (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S)
    {x y : R} {e f : Edge} (hne : x ≠ y)
    (hxe : petersen.Adj e.1 e.2) (hyf : petersen.Adj f.1 f.2)
    (hx : fiber (project label) x = {Sum.inl e.1, Sum.inr e.2})
    (hy : fiber (project label) y = {Sum.inl f.1, Sum.inr f.2}) :
    compatible e f := by
  have hlx : project label (.inl e.1) = x := mem_fiber.mp (by rw [hx]; simp)
  have hrx : project label (.inr e.2) = x := mem_fiber.mp (by rw [hx]; simp)
  have hly : project label (.inl f.1) = y := mem_fiber.mp (by rw [hy]; simp)
  have hry : project label (.inr f.2) = y := mem_fiber.mp (by rw [hy]; simp)
  have hl : e.1 ≠ f.1 := fun h => hne (hlx.symm.trans (by rw [h, hly]))
  have hr : e.2 ≠ f.2 := fun h => hne (hrx.symm.trans (by rw [h, hry]))
  have ht {u v : V} (he : project label u = project label v) (hn : u ≠ v) :
      label v = label u + vertical := by
    have h := same_fiber_difference he.symm (label.injective.ne hn)
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  have hL := ht (hlx.trans hrx.symm) (by simp : (Sum.inl e.1 : V) ≠ Sum.inr e.2)
  have hR := ht (hry.trans hly.symm) (by simp : (Sum.inr f.2 : V) ≠ Sum.inl f.1)
  have heq : label (.inl f.1) - label (.inr e.2) =
      label (.inr f.2) - label (.inl e.1) := by
    rw [hL, hR, add_sub_add_right_eq_sub]
  have hc : petersen.Adj e.1 f.2 ↔ petersen.Adj f.1 e.2 := by
    rw [petersen.adj_comm f.1 e.2]
    change petersen.bipartiteDoubleCover.Adj (.inl e.1) (.inr f.2) ↔
      petersen.bipartiteDoubleCover.Adj (.inr e.2) (.inl f.1)
    rw [hAdj, hAdj, heq]
  have hn : ¬ petersen.Adj e.1 f.2 := by
    intro ha
    have hb := hc.mp ha
    have hc' := sheet_common_le_one _ _ hl
    unfold sheetCommon at hc'
    exact hr (card_le_one.mp hc' _ (mem_filter.mpr ⟨mem_univ _, hxe, hb⟩)
      _ (mem_filter.mpr ⟨mem_univ _, ha, hyf⟩))
  exact ⟨hn, mt hc.mpr hn⟩

private def projectedSteps (S : Finset H) : Finset R := (S.erase vertical).image Prod.snd

private theorem zero_not_projected {S : Finset H} (hzero : 0 ∉ S) :
    0 ∉ projectedSteps S := by
  intro h
  obtain ⟨s, hs, hz⟩ := mem_image.mp h
  obtain ⟨hn, hmem⟩ := mem_erase.mp hs
  by_cases h : s = 0
  · exact hzero (h ▸ hmem)
  · have e := same_fiber_difference (s := (0 : H)) (t := s) hz (Ne.symm h)
    exact hn (by simpa only [sub_zero] using e)

private theorem mem_projected {S : Finset H} {s : H} (hs : s ∈ S) (hn : s.2 ≠ 0) :
    s.2 ∈ projectedSteps S := by
  exact mem_image_of_mem Prod.snd (mem_erase.mpr ⟨fun h => hn (congrArg Prod.snd h), hs⟩)

private theorem external_neighbors {S : Finset H} (hvert : vertical ∈ S)
    (hS : S.card = 5) (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S)
    {x : R} {e : Edge} (hxe : petersen.Adj e.1 e.2)
    (hx : fiber (project label) x = {Sum.inl e.1, Sum.inr e.2}) :
    (projectedSteps S).card = 4 ∧
    neighbors (projectedSteps S) x ⊆ singleFibers (project label) ∧
    ∀ v, project label v ∈ neighbors (projectedSteps S) x ↔
      v ∈ incident e ∧ project label v ≠ x := by
  let T := projectedSteps S
  let F := (incident e).filter (fun v => project label v ≠ x)
  have hs {v : V} (hv : v ∈ F) : project label v ∈ singleFibers (project label) := by
    obtain ⟨hi, hn⟩ := mem_filter.mp hv
    suffices h : (fiber (project label) (project label v)).card = 1 by
      exact mem_filter.mpr ⟨mem_univ _, h⟩
    have hpos : 0 < (fiber (project label) (project label v)).card :=
      card_pos.mpr ⟨v, mem_fiber.mpr rfl⟩
    have hcap := project_cap label (project label v)
    by_contra hne
    have htwo : (fiber (project label) (project label v)).card = 2 := by omega
    obtain ⟨f, hf, hfy⟩ := full_fiber_ends hvert label hAdj
      ⟨project label v, mem_filter.mpr ⟨mem_univ _, htwo⟩⟩
    have hc := full_fibers_compatible label hAdj hn.symm hxe hf hx hfy
    have hm : v = Sum.inl f.1 ∨ v = Sum.inr f.2 := by
      have hm : v ∈ fiber (project label) (project label v) := mem_fiber.mpr rfl
      rw [hfy] at hm
      simpa using hm
    rcases hm with h | h
    · exact hc.2 (SimpleGraph.Adj.symm (by simpa [h, incident] using hi : petersen.Adj e.2 f.1))
    · exact hc.1 (by simpa [h, incident] using hi)
  have hsub : F.image (project label) ⊆ neighbors T x := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨hi, hn⟩ := mem_filter.mp hv
    have hl : project label (.inl e.1) = x := mem_fiber.mp (by rw [hx]; simp)
    have hr : project label (.inr e.2) = x := mem_fiber.mp (by rw [hx]; simp)
    have step (u : V) (hu : project label u = x) (hadj : petersen.bipartiteDoubleCover.Adj u v) :
        project label v ∈ neighbors T x := by
      apply mem_neighbors.mpr
      rw [← hu]
      refine mem_projected ((hAdj u v).mp hadj) (sub_ne_zero.mpr ?_)
      change project label v ≠ project label u
      rw [hu]
      exact hn
    exact ((opposite_neighbors _ _ _ _ rfl rfl v).mp hi).elim (step _ hl) (step _ hr)
  have hcardI : (incident e).card = 6 := by rw [incident, card_disjSum, pair_degree, pair_degree]
  have hfiberI : (incident e).filter (fun v => project label v = x) = fiber (project label) x := by
    ext v
    rw [mem_filter, mem_fiber]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    have hv : v ∈ fiber (project label) x := mem_fiber.mpr h
    rw [hx] at hv
    rcases (show v = Sum.inl e.1 ∨ v = Sum.inr e.2 by simpa using hv) with he | he
    · simpa [he, incident] using hxe.symm
    · simpa [he, incident] using hxe
  have hfcard : F.card = 4 := by
    have h := card_filter_add_card_filter_not (s := incident e) (fun v => project label v = x)
    rw [hfiberI, hx, card_insert_of_notMem (by simp), card_singleton, hcardI] at h
    exact Nat.add_left_cancel (show 2 + F.card = 2 + 4 from h)
  have hinj : Set.InjOn (project label) ↑F := by
    intro u hu v _ he
    obtain ⟨w, _, hw⟩ := fiber_single (hs hu)
    exact (hw u rfl).trans (hw v he.symm).symm
  have hcard : (F.image (project label)).card = 4 := (card_image_of_injOn hinj).trans hfcard
  have hTle : T.card ≤ 4 :=
    card_image_le.trans (by rw [card_erase_of_mem hvert, hS])
  have hT : T.card = 4 := by
    have hc := card_le_card hsub
    rw [hcard, neighbors, card_map] at hc
    exact le_antisymm hTle hc
  have heq : F.image (project label) = neighbors T x :=
    eq_of_subset_of_card_le hsub (by rw [neighbors, card_map, hT, hcard])
  refine ⟨hT, ?_, ?_⟩
  · intro y hy
    rw [← heq] at hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact hs hv
  · intro v
    refine ⟨fun hv => ?_, fun hv => hsub (mem_image_of_mem _ (mem_filter.mpr hv))⟩
    rw [← heq] at hv
    obtain ⟨w, hw, hwv⟩ := mem_image.mp hv
    obtain ⟨z, _, hz⟩ := fiber_single (hs hw)
    have h : v = w := (hz v hwv.symm).trans (hz w rfl).symm
    exact mem_filter.mp (h.symm ▸ hw)

private theorem vertical_mem {S : Finset H} (hzero : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 5) : vertical ∈ S := by
  by_contra hm
  let neg : (↑S : Type) → (↑S : Type) := fun x => ⟨-x.val, hneg x.val x.property⟩
  have hinv : Function.Involutive neg := fun x => Subtype.ext (neg_neg x.val)
  let σ : Equiv.Perm (↑S : Type) := ⟨neg, neg, hinv, hinv⟩
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpow : σ ^ 2 ^ 1 = 1 := by
    rw [pow_one, pow_two]
    apply Equiv.ext
    intro x
    exact hinv x
  have hfix : ∀ t : H, t = -t → t = 0 ∨ t = vertical := by decide +kernel
  have hsupp : σ.support = univ := by
    apply eq_univ_of_forall
    intro x
    apply Equiv.Perm.mem_support.mpr
    intro he
    have hx : x.val = -x.val := (congrArg Subtype.val he).symm
    rcases hfix _ hx with hz | hv
    · exact hzero (hz ▸ x.property)
    · exact hm (hv ▸ x.property)
  have hcard : Fintype.card (↑S : Type) = 5 := by simpa using hS
  have h := Equiv.Perm.card_compl_support_modEq hpow
  rw [hsupp, compl_univ, card_empty, hcard] at h
  exact (show ¬(0 ≡ 5 [MOD 2]) by decide) h

private theorem projected_neg {S : Finset H} (hneg : ∀ s ∈ S, -s ∈ S)
    {z : R} (hz : z ∈ projectedSteps S) : -z ∈ projectedSteps S := by
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
  obtain ⟨hn, hS⟩ := mem_erase.mp hs
  refine mem_image.mpr ⟨-s, mem_erase.mpr ⟨?_, hneg _ hS⟩, rfl⟩
  intro he
  have h := congrArg Neg.neg he
  rw [neg_neg, show -vertical = vertical by decide] at h
  exact hn h

private theorem paired_steps {T : Finset R} (hT : T.card = 4) (hzero : 0 ∉ T)
    (hneg : ∀ t ∈ T, -t ∈ T) : ∃ a b, T = steps a b := by
  have hfixed : ∀ t : R, t = -t → t = 0 := by decide +kernel
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < T.card by omega)
  have hna := hneg a ha
  have hna' : -a ≠ a := fun h => hzero ((hfixed a h.symm) ▸ ha)
  let U := (T.erase a).erase (-a)
  have hU : U.card = 2 := by
    rw [show U = (T.erase a).erase (-a) from rfl,
      card_erase_of_mem (mem_erase.mpr ⟨hna', hna⟩), card_erase_of_mem ha, hT]
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < U.card by omega)
  have hbT := (mem_erase.mp (mem_erase.mp hb).2).2
  have hnb : -b ∈ U := by
    obtain ⟨hbna, h⟩ := mem_erase.mp hb
    obtain ⟨hba, _⟩ := mem_erase.mp h
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hneg b hbT⟩⟩
    · exact fun h => hba (neg_injective h)
    · intro h
      have hh := congrArg Neg.neg h
      rw [neg_neg] at hh
      exact hbna hh
  have hbne : b ≠ -b := fun h => hzero ((hfixed b h) ▸ hbT)
  have hUeq : U = {b, -b} := by
    apply (eq_of_subset_of_card_le (s := ({b, -b} : Finset R)) (t := U) ?_ ?_).symm
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact hb
      · exact hnb
    · rw [hU, card_insert_of_notMem (by simpa using hbne), card_singleton]
  refine ⟨a, b, ?_⟩
  rw [← insert_erase ha, ← insert_erase (mem_erase.mpr ⟨hna', hna⟩)]
  change insert a (insert (-a) U) = _
  rw [hUeq]
  rfl

private def shareNeighbor (p q : Pair) : Prop :=
  ∃ w, petersen.Adj p w ∧ petersen.Adj q w

private instance (p q : Pair) : Decidable (shareNeighbor p q) :=
  inferInstanceAs (Decidable (∃ w, petersen.Adj p w ∧ petersen.Adj q w))

private theorem sheet_two_hops : ∀ p q : Pair,
    ∃ m, shareNeighbor p m ∧ shareNeighbor m q := by decide +kernel

private theorem quotient_generates {S : Finset H} (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S) :
    AddSubgroup.closure (↑(projectedSteps S) : Set R) = ⊤ := by
  let K := AddSubgroup.closure (↑(projectedSteps S) : Set R)
  have hadj (u v : V) (h : petersen.bipartiteDoubleCover.Adj u v) :
      project label v - project label u ∈ K := by
    by_cases hz : project label v - project label u = 0
    · rw [hz]
      exact K.zero_mem
    · exact AddSubgroup.subset_closure (mem_projected ((hAdj u v).mp h) hz)
  have hcomp (u v w : V) (h₁ : project label v - project label u ∈ K)
      (h₂ : project label w - project label v ∈ K) : project label w - project label u ∈ K := by
    have h := K.add_mem h₂ h₁
    rwa [sub_add_sub_cancel] at h
  have hhop (p q : Pair) (h : shareNeighbor p q) :
      project label (.inl q) - project label (.inl p) ∈ K := by
    obtain ⟨w, hp, hq⟩ := h
    exact hcomp (.inl p) (.inr w) (.inl q) (hadj _ _ hp) (hadj _ _ hq.symm)
  let p₀ : Pair := ⟨{0, 1}, by decide⟩
  have hleft (q : Pair) : project label (.inl q) - project label (.inl p₀) ∈ K := by
    obtain ⟨m, hp, hq⟩ := sheet_two_hops p₀ q
    exact hcomp _ _ _ (hhop p₀ m hp) (hhop m q hq)
  have hall (v : V) : project label v - project label (.inl p₀) ∈ K := by
    cases v with
    | inl q => exact hleft q
    | inr q =>
      obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (univ.filter (petersen.Adj q)).card by
        rw [pair_degree]; decide)
      exact hcomp (.inl p₀) (.inl p) (.inr q) (hleft p)
        (hadj _ _ ((mem_filter.mp hp).2.symm))
  let f : V → ZMod 2 × K := fun v =>
    ((label v).1, ⟨project label v - project label (.inl p₀), hall v⟩)
  have hf : Function.Injective f := by
    intro u v h
    apply label.injective
    have h₁ := congrArg (fun z : ZMod 2 × K => z.1) h
    have h₂ := congrArg (fun z : ZMod 2 × K => z.2.val) h
    exact Prod.ext h₁ (sub_left_injective h₂)
  have hcard := Nat.card_le_card_of_injective f hf
  have hV : Nat.card V = 20 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have h₂ : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have h₁₅ : Nat.card R = 15 := by rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_prod, hV, h₂] at hcard
  have hd : Nat.card K ∣ 15 := by
    simpa only [h₁₅] using AddSubgroup.card_addSubgroup_dvd_card K
  have hu : Nat.card K ≤ 15 := Nat.le_of_dvd (by decide) hd
  have hl : 10 ≤ Nat.card K := by omega
  have he : Nat.card K = 15 :=
    (show ∀ d : Fin 16, 10 ≤ d.val → d.val ∣ 15 → d.val = 15 by decide)
      ⟨Nat.card K, by omega⟩ hl hd
  exact K.card_eq_iff_eq_top.mp (he.trans h₁₅.symm)

private theorem no_product_copy {S : Finset H} (hzero : 0 ∉ S)
    (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 5) (label : V ↪ H)
    (hAdj : ∀ u v, petersen.bipartiteDoubleCover.Adj u v ↔ label v - label u ∈ S) :
    False := by
  classical
  let A := fullFibers (project label)
  have hvert := vertical_mem hzero hneg hS
  have hnon : A.Nonempty := by
    by_contra hn
    have hc (x : R) : (fiber (project label) x).card ≤ 1 := by
      have hcap := project_cap label x
      by_contra! h
      have htwo : (fiber (project label) x).card = 2 := by omega
      exact hn ⟨x, mem_filter.mpr ⟨mem_univ _, htwo⟩⟩
    have hs := fiber_total (project label)
    have hsum : ∑ x : R, (fiber (project label) x).card ≤ ∑ _x : R, 1 :=
      sum_le_sum (fun x _ => hc x)
    rw [hs, sum_const, smul_eq_mul, show (univ : Finset R).card = 15 by decide] at hsum
    omega
  let e : (↑A : Type) → Edge := fun x => (full_fiber_ends hvert label hAdj x).choose
  have hAdjE (x : (↑A : Type)) : petersen.Adj (e x).1 (e x).2 :=
    (full_fiber_ends hvert label hAdj x).choose_spec.1
  have hFib (x : (↑A : Type)) : fiber (project label) x.val = {Sum.inl (e x).1, Sum.inr (e x).2} :=
    (full_fiber_ends hvert label hAdj x).choose_spec.2
  have hleft (x : (↑A : Type)) : project label (Sum.inl (e x).1) = x.val := by
    apply mem_fiber.mp
    rw [hFib x]
    simp
  have hright (x : (↑A : Type)) : project label (Sum.inr (e x).2) = x.val := by
    apply mem_fiber.mp
    rw [hFib x]
    simp
  have hinj : Function.Injective e := by
    intro x y h
    exact Subtype.ext ((hleft x).symm.trans (by rw [h, hleft y]))
  let E : (↑A : Type) ↪ Edge := ⟨e, hinj⟩
  have hExt (x : (↑A : Type)) :=
    external_neighbors hvert hS label hAdj (hAdjE x) (hFib x)
  obtain ⟨x, hx⟩ := hnon
  have hT := (hExt ⟨x, hx⟩).1
  obtain ⟨a, b, hsteps⟩ := paired_steps hT (zero_not_projected hzero)
    (fun _ => projected_neg hneg)
  have hdeg (y : R) (hy : y ∈ singleFibers (project label)) :
      (neighbors (projectedSteps S) y ∩ A).card ≤ 3 := by
    obtain ⟨v, hv, _⟩ := fiber_single hy
    let N := univ.filter (petersen.bipartiteDoubleCover.Adj v)
    have hfinite : ∀ w : V, (univ.filter (petersen.bipartiteDoubleCover.Adj w)).card = 3 := by
      decide +kernel
    have hn : N.card = 3 := hfinite v
    have hsub : neighbors (projectedSteps S) y ∩ A ⊆ N.image (project label) := by
      intro z hz
      obtain ⟨hzy, hzA⟩ := mem_inter.mp hz
      let z' : (↑A : Type) := ⟨z, hzA⟩
      have hrev : y ∈ neighbors (projectedSteps S) z := by
        rwa [hsteps, ← neighbor_symm, ← hsteps]
      have hi := ((hExt z').2.2 v).mp (hv.symm ▸ hrev)
      rcases (opposite_neighbors _ _ _ _ rfl rfl v).mp hi.1 with h | h
      · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, h.symm⟩, hleft z'⟩
      · exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, h.symm⟩, hright z'⟩
    exact (card_le_card hsub).trans (card_image_le.trans_eq hn)
  refine no_contracted_copy (hsteps ▸ hT) (hsteps ▸ quotient_generates label hAdj)
    (project label) (project_cap label) E ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    exact mem_filter.mpr ⟨mem_univ _, hAdjE x⟩
  · intro x y hne
    exact full_fibers_compatible label hAdj (fun h => hne (Subtype.ext h))
      (hAdjE x) (hAdjE y) (hFib x) (hFib y)
  · intro x hx
    rw [← hsteps]
    exact (hExt ⟨x, hx⟩).2.1
  · intro x v
    rw [← hsteps]
    exact (hExt x).2.2 v
  · intro x v h
    have hm := mem_fiber.mpr h
    rw [hFib x] at hm
    simpa [E] using hm
  · intro y hy
    rw [← hsteps]
    exact hdeg y hy

/-- The structural obstruction applies to an induced embedding in the usual
additive Cayley graph once the host is identified with the cyclic group of order thirty. -/
private theorem no_cayley_copy {G : Type*} [AddCommGroup G] (cyclic : G ≃+ ZMod 30)
    (S : Finset G) (hzero : 0 ∉ S) (hneg : ∀ s ∈ S, -s ∈ S) (hS : S.card = 5) :
    IsEmpty (petersen.bipartiteDoubleCover ↪g SimpleGraph.addCayley (S : Set G)) := by
  let crt : ZMod 30 ≃+ H := (ZMod.chineseRemainder (m := 2) (n := 15) (by decide)).toAddEquiv
  let φ := cyclic.trans crt
  let T := S.map φ.toEquiv.toEmbedding
  have hmem (s : G) : φ s ∈ T ↔ s ∈ S := by simp [T]
  have hTzero : 0 ∉ T := by simpa only [map_zero] using mt (hmem 0).mp hzero
  have hTneg (s : H) (hs : s ∈ T) : -s ∈ T := by
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hs
    change -(φ u) ∈ T
    rw [← map_neg]
    exact (hmem (-u)).mpr (hneg u hu)
  refine ⟨fun e => no_product_copy hTzero hTneg (by simpa [T] using hS)
    (e.toEmbedding.trans φ.toEquiv.toEmbedding) ?_⟩
  intro u v
  change petersen.bipartiteDoubleCover.Adj u v ↔ φ (e v) - φ (e u) ∈ T
  rw [← map_sub, hmem, ← e.map_adj_iff, SimpleGraph.addCayley_adj]
  simp only [← sub_eq_add_neg, add_comm (-(e u)), add_comm (-(e v))]
  change (e u ≠ e v ∧ (e v - e u ∈ S ∨ e u - e v ∈ S)) ↔ e v - e u ∈ S
  refine ⟨fun h => h.2.elim id (fun hs => ?_), fun h => ⟨?_, Or.inl h⟩⟩
  · simpa only [neg_sub] using hneg _ hs
  · intro he
    exact hzero (by simpa only [he, sub_self] using h)

run_cmd do
  let axioms ← Lean.collectAxioms ``no_cayley_copy
  unless axioms.size = 3 ∧ axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected axiom closure for no_cayley_copy: {axioms}"

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive
