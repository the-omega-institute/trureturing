/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveQuotient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFiveQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The order-fifteen quotient obstruction for the degree-five Desargues candidate. -/

import D5.S3.Combinatorics.Graph.Kneser.Distance
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The order-fifteen quotient obstruction

Fokam Souop and Bitjoka, arXiv:2611.38617v1, Problem 2 and Proposition 4.11.
Four projected steps and the incidences of the full fibers rule out both possible
occupancy patterns of the double cover of the Kneser graph.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive

open Finset

abbrev R := ZMod 15

def steps (a b : R) : Finset R := {a, -a, b, -b}

def neighbors (T : Finset R) (x : R) : Finset R :=
  T.map (Equiv.addLeft x).toEmbedding

theorem mem_neighbors {T : Finset R} {x y : R} :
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

abbrev Pair := D5.S3.Combinatorics.Graph.Kneser.Vertex 5 2
abbrev Edge := Pair × Pair

private instance : Fintype Pair :=
  Fintype.subtype ((univ : Finset (Fin 5)).powersetCard 2) (by simp)

abbrev petersen : SimpleGraph Pair :=
  D5.S3.Combinatorics.Graph.Kneser.graph (by decide : 0 < 2)

private instance : DecidableRel petersen.Adj := fun _ _ =>
  inferInstanceAs (Decidable (Disjoint _ _))

def compatible (e f : Edge) : Prop :=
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

def sheetCommon (p q : Pair) : ℕ :=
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

private def pair (u v : Fin 5) (h : u ≠ v) : Pair :=
  ⟨{u, v}, by simp [h]⟩

private def before (e : Edge) (σ : Equiv.Perm (Fin 5)) : Prop :=
  ∀ x ∈ e.1.val, ∀ y ∈ e.2.val, σ x < σ y

private instance (e : Edge) (σ : Equiv.Perm (Fin 5)) : Decidable (before e σ) :=
  Finset.decidableDforallFinset

private def orders (e : Edge) : Finset (Equiv.Perm (Fin 5)) :=
  (permsOfFinset (univ : Finset (Fin 5))).filter (before e)

private theorem mem_orders {e : Edge} {σ : Equiv.Perm (Fin 5)} :
    σ ∈ orders e ↔ before e σ := by
  simp [orders, mem_perms_of_finset_iff]

set_option maxRecDepth 10000 in
private theorem canonical_orders_card :
    (orders (pair 0 1 (by decide), pair 2 3 (by decide))).card = 20 := by
  decide +kernel

private theorem orders_card {e : Edge} (he : e ∈ edges) : (orders e).card = 20 := by
  have hd : Disjoint e.1.val e.2.val := (mem_filter.mp he).2
  obtain ⟨a, b, hab, hleft⟩ := card_eq_two.mp e.1.property
  obtain ⟨c, d, hcd, hright⟩ := card_eq_two.mp e.2.property
  have hac : a ≠ c := fun h => ((Finset.disjoint_left.mp hd) (a := a) (by simp [hleft])) (by simp [hright, h])
  have had : a ≠ d := fun h => ((Finset.disjoint_left.mp hd) (a := a) (by simp [hleft])) (by simp [hright, h])
  have hbc : b ≠ c := fun h => ((Finset.disjoint_left.mp hd) (a := b) (by simp [hleft])) (by simp [hright, h])
  have hbd : b ≠ d := fun h => ((Finset.disjoint_left.mp hd) (a := b) (by simp [hleft])) (by simp [hright, h])
  let label : Fin 4 → Fin 5 := ![a, b, c, d]
  have hinj : Function.Injective label := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [label, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair label Fin.castSucc hinj (Fin.castSucc_injective _)
  have ha : π a = 0 := hπ 0
  have hb : π b = 1 := hπ 1
  have hc : π c = 2 := hπ 2
  have hd' : π d = 3 := hπ 3
  rw [← canonical_orders_card]
  apply card_equiv (Equiv.equivCongr π (Equiv.refl (Fin 5)))
  intro σ
  simp [mem_orders, before, hleft, hright, pair, Equiv.equivCongr,
    ← ha, ← hb, ← hc, ← hd']

private theorem matching_card_le_six {M : Finset Edge} (hsub : M ⊆ edges)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f) :
    M.card ≤ 6 := by
  have hdisjoint : (M : Set Edge).PairwiseDisjoint orders := by
    intro e he f hf hne
    have h := hcross e he f hf hne
    obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h.1
    obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.mp h.2
    exact disjoint_left.mpr fun σ hσ hσ' =>
      (lt_asymm ((mem_orders.mp hσ) x hx y hy')) ((mem_orders.mp hσ') y hy x hx')
  have hcount : (M.biUnion orders).card = M.card * 20 := by
    rw [card_biUnion hdisjoint, sum_const_nat (fun e he => orders_card (hsub he))]
  have htotal := card_le_card (show M.biUnion orders ⊆ permsOfFinset (univ : Finset (Fin 5))
    from fun σ hσ => by
      obtain ⟨e, _, he⟩ := mem_biUnion.mp hσ
      exact (mem_filter.mp he).1)
  rw [hcount, card_perms_of_finset] at htotal
  change M.card * 20 ≤ 120 at htotal
  omega

private theorem pair_swap (u v : Fin 5) (h : u ≠ v) :
    pair u v h = pair v u h.symm :=
  Subtype.ext (pair_comm _ _)

private def missingLeft (M : Finset Edge) : Finset Pair :=
  univ \ M.image Prod.fst

/-- An oriented reading of membership in the set of missing left pairs. -/
private def missingAdj (J : Finset Pair) (u v : Fin 5) : Prop :=
  ∃ h : u ≠ v, pair u v h ∈ J

private instance (J : Finset Pair) (u v : Fin 5) : Decidable (missingAdj J u v) :=
  if h : u ≠ v then
    decidable_of_iff (pair u v h ∈ J) ⟨fun hm => ⟨h, hm⟩, fun ⟨_, hm⟩ => hm⟩
  else
    isFalse (fun ⟨hne, _⟩ => h hne)

private theorem missingAdj_symm {J : Finset Pair} {u v : Fin 5}
    (h : missingAdj J u v) : missingAdj J v u := by
  obtain ⟨hne, hm⟩ := h
  exact ⟨hne.symm, pair_swap u v hne ▸ hm⟩

private theorem missingLeft_card {M : Finset Edge} (hM : M.card = 5)
    (hedge : M ⊆ edges) (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f) :
    (missingLeft M).card = 5 := by
  have hinj : Set.InjOn Prod.fst (↑M : Set Edge) := by
    intro e he f hf hef
    by_contra hne
    have hd : petersen.Adj f.1 f.2 := (mem_filter.mp (hedge hf)).2
    exact (hcross e he f hf hne).1 (hef.symm ▸ hd)
  rw [missingLeft, card_sdiff_of_subset (subset_univ _), card_image_of_injOn hinj, hM]
  decide

/-- The omitted point on a matching edge gives two missing left pairs. -/
private theorem omitted_point {M : Finset Edge} (hedge : M ⊆ edges)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f)
    {e : Edge} (he : e ∈ M) {u v : Fin 5} (hleft : e.1.val = {u, v}) :
    ∃ w ∉ e.2.val, missingAdj (missingLeft M) u w ∧ missingAdj (missingLeft M) v w := by
  have hd : Disjoint e.1.val e.2.val := (mem_filter.mp (hedge he)).2
  have hc : (e.1.val ∪ e.2.val).card = 4 := by
    rw [card_union_of_disjoint hd, e.1.property, e.2.property]
  have hc' : ((univ : Finset (Fin 5)) \ (e.1.val ∪ e.2.val)).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), hc]
    decide
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((univ : Finset (Fin 5)) \
    (e.1.val ∪ e.2.val)).card by omega)
  have hw' : w ∉ e.1.val ∧ w ∉ e.2.val :=
    not_or.mp (fun h => (mem_sdiff.mp hw).2 (mem_union.mpr h))
  have missing (x : Fin 5) (hx : x ∈ e.1.val) : missingAdj (missingLeft M) x w := by
    have hxw : x ≠ w := fun h => hw'.1 (h ▸ hx)
    refine ⟨hxw, mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
    intro hf
    obtain ⟨f, hf, hpair⟩ := mem_image.mp hf
    have hne : e ≠ f := by
      rintro rfl
      apply hw'.1
      rw [hpair]
      exact mem_insert_of_mem (mem_singleton_self w)
    apply (hcross e he f hf hne).2
    change Disjoint f.1.val e.2.val
    rw [hpair]
    exact disjoint_left.mpr (by
      intro z hz hz'
      simp only [pair, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact disjoint_left.mp hd hx hz'
      · exact hw'.2 hz')
  exact ⟨w, hw'.2, missing u (by simp [hleft]), missing v (by simp [hleft])⟩

private theorem missingLeft_common {M : Finset Edge} (hedge : M ⊆ edges)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f)
    {u v : Fin 5} (hne : u ≠ v) (h : ¬ missingAdj (missingLeft M) u v) :
    ∃ w, missingAdj (missingLeft M) u w ∧ missingAdj (missingLeft M) v w := by
  have hp : pair u v hne ∈ M.image Prod.fst := by
    by_contra hh
    exact h ⟨hne, mem_sdiff.mpr ⟨mem_univ _, hh⟩⟩
  obtain ⟨e, he, hleft⟩ := mem_image.mp hp
  obtain ⟨w, _, hu, hv⟩ := omitted_point hedge hcross he (congrArg Subtype.val hleft)
  exact ⟨w, hu, hv⟩

private def missingNeighbors (J : Finset Pair) (u : Fin 5) : Finset (Fin 5) :=
  univ.filter (missingAdj J u)

private theorem mem_missingNeighbors {J : Finset Pair} {u v : Fin 5} :
    v ∈ missingNeighbors J u ↔ missingAdj J u v := by
  simp [missingNeighbors]

private theorem missing_degree_sum (J : Finset Pair) :
    (∑ u : Fin 5, (missingNeighbors J u).card) = 2 * J.card := by
  let inc (u : Fin 5) (p : Pair) := u ∈ p.val
  have degree (u : Fin 5) :
      (missingNeighbors J u).card = (J.bipartiteAbove inc u).card := by
    apply card_bij (fun v hv => pair u v (mem_missingNeighbors.mp hv).choose)
    · intro v hv
      exact (mem_bipartiteAbove inc).mpr ⟨(mem_missingNeighbors.mp hv).choose_spec,
        by simp [inc, pair]⟩
    · intro v hv w hw he
      have hvu := (mem_missingNeighbors.mp hv).choose
      have he' : ({u, v} : Finset (Fin 5)) = {u, w} := congrArg Subtype.val he
      have hm : v ∈ ({u, w} : Finset (Fin 5)) := he' ▸ (by simp)
      simpa [hvu.symm] using hm
    · intro p hp
      obtain ⟨hpJ, hu⟩ := (mem_bipartiteAbove inc).mp hp
      obtain ⟨v, w, hne, hpair⟩ := card_eq_two.mp p.property
      have hu' : u = v ∨ u = w := by simpa [inc, hpair] using hu
      rcases hu' with h | h
      · subst u
        have he : pair v w hne = p := Subtype.ext hpair.symm
        exact ⟨w, mem_missingNeighbors.mpr ⟨hne, he ▸ hpJ⟩, he⟩
      · subst u
        have he : pair w v hne.symm = p := Subtype.ext (by rw [hpair]; exact pair_comm _ _)
        exact ⟨v, mem_missingNeighbors.mpr ⟨hne.symm, he ▸ hpJ⟩, he⟩
  have ends (p : Pair) : (univ.bipartiteBelow inc p).card = 2 := by
    have he : univ.bipartiteBelow inc p = p.val := by ext u; simp [inc]
    rw [he, p.property]
  simp_rw [degree]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow inc, sum_congr rfl (fun p _ => ends p)]
  simp [Nat.mul_comm]

private theorem missing_positive {J : Finset Pair}
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w) (u : Fin 5) :
    0 < (missingNeighbors J u).card := by
  have other : ∀ u : Fin 5, ∃ v, u ≠ v := by decide
  obtain ⟨v, hne⟩ := other u
  apply card_pos.mpr
  by_cases huv : missingAdj J u v
  · exact ⟨v, mem_missingNeighbors.mpr huv⟩
  · obtain ⟨w, huw, _⟩ := hcommon hne huv
    exact ⟨w, mem_missingNeighbors.mpr huw⟩

private theorem missing_degree_two {J : Finset Pair} (hJ : J.card = 5)
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w)
    (hnoleaf : ∀ u, (missingNeighbors J u).card ≠ 1) (u : Fin 5) :
    (missingNeighbors J u).card = 2 := by
  have hmin (v : Fin 5) : 2 ≤ (missingNeighbors J v).card := by
    have := missing_positive hcommon v
    have := hnoleaf v
    omega
  apply le_antisymm _ (hmin u)
  by_contra! hlt
  have hsum := sum_lt_sum (s := (univ : Finset (Fin 5))) (fun v _ => hmin v)
    ⟨u, mem_univ _, hlt⟩
  rw [missing_degree_sum J, hJ] at hsum
  simp at hsum

private theorem missing_leaf_hub {J : Finset Pair}
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w)
    {u : Fin 5} (hleaf : (missingNeighbors J u).card = 1) :
    ∃ a, ∀ v, a ≠ v → missingAdj J a v := by
  obtain ⟨a, ha⟩ := card_eq_one.mp hleaf
  have hua : missingAdj J u a := mem_missingNeighbors.mp (by simp [ha])
  refine ⟨a, fun v hav => ?_⟩
  by_cases huv : u = v
  · exact huv ▸ missingAdj_symm hua
  have hn : ¬ missingAdj J u v := by
    intro h
    have hv := mem_missingNeighbors.mpr h
    rw [ha, mem_singleton] at hv
    exact hav hv.symm
  obtain ⟨w, huw, hvw⟩ := hcommon huv hn
  have hw := mem_missingNeighbors.mpr huw
  rw [ha, mem_singleton] at hw
  exact missingAdj_symm (hw ▸ hvw)

private def relabelPair (σ : Equiv.Perm (Fin 5)) : Pair ≃ Pair :=
  (Equiv.finsetCongr σ).subtypeEquiv (fun _ => by simp [Equiv.finsetCongr_apply])

private theorem relabel_pair (σ : Equiv.Perm (Fin 5)) (u v : Fin 5) (h : u ≠ v) :
    relabelPair σ (pair u v h) = pair (σ u) (σ v) (σ.injective.ne h) := by
  apply Subtype.ext
  simp [relabelPair, Equiv.finsetCongr_apply, pair]

private theorem relabel_missingAdj (σ : Equiv.Perm (Fin 5)) {J : Finset Pair} {u v : Fin 5}
    (h : missingAdj J u v) : missingAdj (J.map (relabelPair σ).toEmbedding) (σ u) (σ v) := by
  obtain ⟨hne, hm⟩ := h
  exact ⟨σ.injective.ne hne, mem_map.mpr ⟨_, hm, relabel_pair σ u v hne⟩⟩

private def cyclePairs : Finset Pair :=
  {pair 0 1 (by decide), pair 1 2 (by decide), pair 2 3 (by decide),
    pair 3 4 (by decide), pair 0 4 (by decide)}

private def trianglePairs : Finset Pair :=
  {pair 0 1 (by decide), pair 0 2 (by decide), pair 0 3 (by decide),
    pair 0 4 (by decide), pair 1 2 (by decide)}

private theorem missing_triangle {J : Finset Pair} (hJ : J.card = 5) {a : Fin 5}
    (hhub : ∀ v, a ≠ v → missingAdj J a v) :
    ∃ σ : Equiv.Perm (Fin 5), J.map (relabelPair σ).toEmbedding = trianglePairs := by
  have hinc : (J.filter fun p => a ∈ p.val).card ≤ 4 := by
    have all : ∀ u : Fin 5, ((univ : Finset Pair).filter fun p => u ∈ p.val).card = 4 := by
      decide +kernel
    rw [← all a]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have hn : (J.filter fun p => a ∉ p.val).Nonempty := by
    apply card_pos.mp
    have := card_filter_add_card_filter_not (s := J) (fun p : Pair => a ∈ p.val)
    omega
  obtain ⟨p, hp⟩ := hn
  obtain ⟨hpJ, hpa⟩ := mem_filter.mp hp
  obtain ⟨b, c, hbc, hpair⟩ := card_eq_two.mp p.property
  have hab : a ≠ b := fun h => hpa (by simp [hpair, h])
  have hac : a ≠ c := fun h => hpa (by simp [hpair, h])
  let label : Fin 3 → Fin 5 := ![a, b, c]
  have hinj : Function.Injective label := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [label, hab.symm, hac.symm, hbc.symm]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair label
    (Fin.castLE (by decide : 3 ≤ 5)) hinj (Fin.castLE_injective _)
  have ha : σ a = 0 := hσ 0
  have hb : σ b = 1 := hσ 1
  have hc : σ c = 2 := hσ 2
  have hstar (v : Fin 5) (hv : 0 ≠ v) :
      missingAdj (J.map (relabelPair σ).toEmbedding) 0 v := by
    obtain ⟨w, rfl⟩ := σ.surjective v
    have haw : a ≠ w := fun h => hv (ha.symm.trans (congrArg σ h))
    simpa only [ha] using relabel_missingAdj σ (hhub w haw)
  have hbc' : missingAdj (J.map (relabelPair σ).toEmbedding) 1 2 := by
    have hp' : pair b c hbc = p := Subtype.ext hpair.symm
    simpa only [hb, hc] using relabel_missingAdj σ (show missingAdj J b c from ⟨hbc, hp' ▸ hpJ⟩)
  refine ⟨σ, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro p hp
    simp only [trianglePairs, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hstar 1 (by decide)).choose_spec
    · exact (hstar 2 (by decide)).choose_spec
    · exact (hstar 3 (by decide)).choose_spec
    · exact (hstar 4 (by decide)).choose_spec
    · exact hbc'.choose_spec
  · rw [card_map, hJ]
    decide

private theorem missing_two_neighbors {J : Finset Pair} {a b c : Fin 5}
    (hdeg : (missingNeighbors J a).card = 2) (hbc : b ≠ c)
    (hab : missingAdj J a b) (hac : missingAdj J a c) :
    missingNeighbors J a = {b, c} := by
  apply (eq_of_subset_of_card_le ?_ ?_).symm
  · simp [insert_subset_iff, mem_missingNeighbors, hab, hac]
  · simp [hdeg, hbc]

private theorem missing_next {J : Finset Pair} {a b : Fin 5}
    (hdeg : (missingNeighbors J a).card = 2) (hab : missingAdj J a b) :
    ∃ c, c ≠ b ∧ missingAdj J a c := by
  have hc : ((missingNeighbors J a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_missingNeighbors.mpr hab), hdeg]
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < ((missingNeighbors J a).erase b).card by omega)
  exact ⟨c, (mem_erase.mp hc).1, mem_missingNeighbors.mp (mem_of_mem_erase hc)⟩

/-- By the common-neighbor property, a vertex reaches all points in at most two steps. -/
private theorem missing_cover {J : Finset Pair}
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w)
    {S : Finset (Fin 5)} {a : Fin 5} (ha : a ∈ S)
    (hnear : missingNeighbors J a ⊆ S)
    (hfar : ∀ z ∈ missingNeighbors J a, missingNeighbors J z ⊆ S) :
    S = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hax : a = x
  · exact hax ▸ ha
  by_cases hx : missingAdj J a x
  · exact hnear (mem_missingNeighbors.mpr hx)
  obtain ⟨z, haz, hxz⟩ := hcommon hax hx
  exact hfar z (mem_missingNeighbors.mpr haz) (mem_missingNeighbors.mpr (missingAdj_symm hxz))

private theorem missing_cycle {J : Finset Pair} (hJ : J.card = 5)
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w)
    (hdeg : ∀ u, (missingNeighbors J u).card = 2) :
    ∃ σ : Equiv.Perm (Fin 5), J.map (relabelPair σ).toEmbedding = cyclePairs := by
  let a : Fin 5 := 0
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (missingNeighbors J a).card by rw [hdeg]; decide)
  have hab := mem_missingNeighbors.mp hb
  obtain ⟨c, hca, hbc⟩ := missing_next (hdeg b) (missingAdj_symm hab)
  obtain ⟨d, hdb, hcd⟩ := missing_next (hdeg c) (missingAdj_symm hbc)
  have hbN := missing_two_neighbors (hdeg b) hca.symm (missingAdj_symm hab) hbc
  have hda : d ≠ a := by
    rintro rfl
    have haN := missing_two_neighbors (hdeg a) hbc.choose hab (missingAdj_symm hcd)
    have hcN := missing_two_neighbors (hdeg c) hab.choose.symm (missingAdj_symm hbc) hcd
    have h := missing_cover hcommon (S := {a, b, c}) (a := a) (by simp)
      (by simp [haN]) (by
        intro z hz
        simp only [haN, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp [hbN, insert_subset_iff]
        · simp [hcN, insert_subset_iff])
    have hcard := congrArg Finset.card h
    simp [hab.choose, hca.symm, hbc.choose] at hcard
  obtain ⟨e, hec, hde⟩ := missing_next (hdeg d) (missingAdj_symm hcd)
  have heb : e ≠ b := by
    rintro rfl
    have hm := mem_missingNeighbors.mpr (missingAdj_symm hde)
    simp only [hbN, mem_insert, mem_singleton] at hm
    exact hm.elim hda hcd.choose.symm
  have hea : e ≠ a := by
    rintro rfl
    have haN := missing_two_neighbors (hdeg a) hdb.symm hab (missingAdj_symm hde)
    have hdN := missing_two_neighbors (hdeg d) hca (missingAdj_symm hcd) hde
    have h := missing_cover hcommon (S := {a, b, c, d}) (a := a) (by simp)
      (by simp [haN, insert_subset_iff]) (by
        intro z hz
        simp only [haN, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · simp [hbN, insert_subset_iff]
        · simp [hdN, insert_subset_iff])
    have hcard := congrArg Finset.card h
    simp [hab.choose, hca.symm, hda.symm, hbc.choose, hdb.symm, hcd.choose] at hcard
  have hall : ({a, b, c, d, e} : Finset (Fin 5)) = univ := by
    apply eq_univ_of_card
    simp [hab.choose, hca.symm, hda.symm, hea.symm, hbc.choose, hdb.symm, heb.symm,
      hcd.choose, hec.symm, hde.choose]
  have hae : missingAdj J a e := by
    obtain ⟨f, hfb, haf⟩ := missing_next (hdeg a) hab
    have hf : f ∈ ({a, b, c, d, e} : Finset (Fin 5)) := hall ▸ mem_univ _
    simp only [mem_insert, mem_singleton] at hf
    have hcN := missing_two_neighbors (hdeg c) hdb.symm (missingAdj_symm hbc) hcd
    have hdN := missing_two_neighbors (hdeg d) hec.symm (missingAdj_symm hcd) hde
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact (haf.choose rfl).elim
    · exact (hfb rfl).elim
    · have hm := mem_missingNeighbors.mpr (missingAdj_symm haf)
      rw [hcN] at hm
      exact (show a = b ∨ a = d by simpa using hm).elim
        (fun h => (hab.choose h).elim) (fun h => (hda h.symm).elim)
    · have hm := mem_missingNeighbors.mpr (missingAdj_symm haf)
      rw [hdN] at hm
      exact (show a = c ∨ a = e by simpa using hm).elim
        (fun h => (hca h.symm).elim) (fun h => (hea h.symm).elim)
    · exact haf
  let label : Fin 4 → Fin 5 := ![a, b, c, d]
  have hinj : Function.Injective label := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [label, hab.choose, hab.choose.symm, hca.symm, hda.symm,
        hbc.choose, hbc.choose.symm, hdb.symm, hcd.choose, hcd.choose.symm]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair label Fin.castSucc hinj (Fin.castSucc_injective _)
  have ha : σ a = 0 := hσ 0
  have hb : σ b = 1 := hσ 1
  have hc : σ c = 2 := hσ 2
  have hd : σ d = 3 := hσ 3
  have he : σ e = 4 := by
    have labels : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    rcases labels (σ e) with h | h | h | h | h
    · exact (hea (σ.injective (h.trans ha.symm))).elim
    · exact (heb (σ.injective (h.trans hb.symm))).elim
    · exact (hec (σ.injective (h.trans hc.symm))).elim
    · exact (hde.choose (σ.injective (hd.trans h.symm))).elim
    · exact h
  have hmap {u v i j : Fin 5} (hu : σ u = i) (hv : σ v = j) (h : missingAdj J u v) :
      missingAdj (J.map (relabelPair σ).toEmbedding) i j := by
    simpa only [hu, hv] using relabel_missingAdj σ h
  refine ⟨σ, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro p hp
    simp only [cyclePairs, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hmap ha hb hab).choose_spec
    · exact (hmap hb hc hbc).choose_spec
    · exact (hmap hc hd hcd).choose_spec
    · exact (hmap hd he hde).choose_spec
    · exact (hmap ha he hae).choose_spec
  · rw [card_map, hJ]
    decide

private theorem missing_forms {J : Finset Pair} (hJ : J.card = 5)
    (hcommon : ∀ {u v}, u ≠ v → ¬ missingAdj J u v →
      ∃ w, missingAdj J u w ∧ missingAdj J v w) :
    (∃ σ : Equiv.Perm (Fin 5), J.map (relabelPair σ).toEmbedding = cyclePairs) ∨
      (∃ σ : Equiv.Perm (Fin 5), J.map (relabelPair σ).toEmbedding = trianglePairs) := by
  by_cases hleaf : ∃ u, (missingNeighbors J u).card = 1
  · obtain ⟨u, hu⟩ := hleaf
    obtain ⟨a, ha⟩ := missing_leaf_hub hcommon hu
    exact Or.inr (missing_triangle hJ ha)
  · exact Or.inl (missing_cycle hJ hcommon
      (missing_degree_two hJ hcommon (fun u hu => hleaf ⟨u, hu⟩)))

/-- An edge in the normal form has a present left pair and an omitted point
adjacent in the missing-pair graph to both its left endpoints. -/
private def formEdges (J : Finset Pair) : Finset Edge :=
  edges.filter fun e => e.1 ∉ J ∧
    ∃ w : Fin 5, w ∉ e.2.val ∧ ∀ u ∈ e.1.val, missingAdj J u w

set_option maxRecDepth 10000 in
private theorem cycle_pair_check :
    ∀ e ∈ formEdges cyclePairs, allFrom (formEdges cyclePairs)
      (fun e f => edgeCommon e f = 1) e := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem triangle_pair_check :
    ∀ e ∈ formEdges trianglePairs, allFrom (formEdges trianglePairs)
      (fun e f => edgeCommon e f % 2 = 0 ∧
        (e.1 = pair 3 4 (by decide) → edgeCommon e f = 2)) e := by
  decide +kernel

private def relabelEdge (σ : Equiv.Perm (Fin 5)) : Edge ≃ Edge :=
  (relabelPair σ).prodCongr (relabelPair σ)

private theorem relabel_adj (σ : Equiv.Perm (Fin 5)) (p q : Pair) :
    petersen.Adj (relabelPair σ p) (relabelPair σ q) ↔ petersen.Adj p q := by
  change Disjoint (p.val.map σ.toEmbedding) (q.val.map σ.toEmbedding) ↔ Disjoint p.val q.val
  exact disjoint_map σ.toEmbedding

private theorem relabel_sheetCommon (σ : Equiv.Perm (Fin 5)) (p q : Pair) :
    sheetCommon (relabelPair σ p) (relabelPair σ q) = sheetCommon p q := by
  symm
  unfold sheetCommon
  apply card_equiv (relabelPair σ)
  intro z
  simp [relabel_adj]

private theorem relabel_edgeCommon (σ : Equiv.Perm (Fin 5)) (e f : Edge) :
    edgeCommon (relabelEdge σ e) (relabelEdge σ f) = edgeCommon e f := by
  simp [edgeCommon, relabelEdge, relabel_sheetCommon]

private theorem relabel_mem_formEdges {M : Finset Edge} (hedge : M ⊆ edges)
    (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f)
    {σ : Equiv.Perm (Fin 5)} {J : Finset Pair}
    (hσ : (missingLeft M).map (relabelPair σ).toEmbedding = J) {e : Edge} (he : e ∈ M) :
    relabelEdge σ e ∈ formEdges J := by
  rw [← hσ]
  refine mem_filter.mpr ⟨?_, ?_, ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _, (relabel_adj σ _ _).mpr (mem_filter.mp (hedge he)).2⟩
  · intro hm
    have hm' : e.1 ∈ missingLeft M := (mem_map' (relabelPair σ).toEmbedding).mp hm
    exact (mem_sdiff.mp hm').2 (mem_image_of_mem Prod.fst he)
  · obtain ⟨u, v, _, hleft⟩ := card_eq_two.mp e.1.property
    obtain ⟨w, hw, huw, hvw⟩ := omitted_point hedge hcross he hleft
    refine ⟨σ w, ?_, ?_⟩
    · change σ w ∉ e.2.val.map σ.toEmbedding
      exact fun h => hw ((mem_map' σ.toEmbedding).mp h)
    · intro x hx
      change x ∈ e.1.val.map σ.toEmbedding at hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      simp only [hleft, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact relabel_missingAdj σ huw
      · exact relabel_missingAdj σ hvw

private theorem matching_type_of_five {M : Finset Edge} (hM : M.card = 5)
    (hedge : M ⊆ edges) (hcross : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → compatible e f) :
    matchingType M := by
  rcases missing_forms (missingLeft_card hM hedge hcross) (missingLeft_common hedge hcross) with
    ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · left
    intro e he f hf hne
    have h := cycle_pair_check _ (relabel_mem_formEdges hedge hcross hσ he)
      _ (relabel_mem_formEdges hedge hcross hσ hf) ((relabelEdge σ).injective.ne hne)
    simpa only [relabel_edgeCommon] using h
  · have hcounts {e f : Edge} (he : e ∈ M) (hf : f ∈ M) (hne : e ≠ f) :=
      triangle_pair_check _ (relabel_mem_formEdges hedge hcross hσ he)
        _ (relabel_mem_formEdges hedge hcross hσ hf) ((relabelEdge σ).injective.ne hne)
    right
    refine ⟨fun e he f hf hne => ?_, ?_⟩
    · simpa only [relabel_edgeCommon] using (hcounts he hf hne).1
    · let p := pair 3 4 (by decide)
      have hp : p ∉ trianglePairs := by decide
      have hpre : (relabelPair σ).symm p ∈ M.image Prod.fst := by
        by_contra hn
        apply hp
        rw [← hσ, mem_map_equiv]
        exact mem_sdiff.mpr ⟨mem_univ _, hn⟩
      obtain ⟨e, he, hleft⟩ := mem_image.mp hpre
      have hep : (relabelEdge σ e).1 = p := (relabelPair σ).eq_symm_apply.mp hleft
      refine ⟨e, he, fun f hf hne => ?_⟩
      simpa only [relabel_edgeCommon] using (hcounts he hf hne).2 hep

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

def incident (e : Edge) : Finset (Pair ⊕ Pair) :=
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

theorem neighbor_symm {a b x y : R} :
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

def fiber (locate : Pair ⊕ Pair → R) (x : R) : Finset (Pair ⊕ Pair) :=
  univ.filter (fun v => locate v = x)

theorem mem_fiber {locate : Pair ⊕ Pair → R} {x : R} {v : Pair ⊕ Pair} :
    v ∈ fiber locate x ↔ locate v = x := by simp [fiber]

def fullFibers (locate : Pair ⊕ Pair → R) : Finset R :=
  univ.filter (fun x => (fiber locate x).card = 2)

def singleFibers (locate : Pair ⊕ Pair → R) : Finset R :=
  univ.filter (fun x => (fiber locate x).card = 1)

theorem fiber_single {locate : Pair ⊕ Pair → R} {x : R}
    (hx : x ∈ singleFibers locate) : ∃! v, locate v = x := by
  have hc : (fiber locate x).card = 1 := (mem_filter.mp hx).2
  obtain ⟨v, hv⟩ := card_eq_one.mp hc
  refine ⟨v, mem_fiber.mp (by simp [hv]), fun w hw => ?_⟩
  have h := mem_fiber.mpr hw
  simpa only [hv, mem_singleton] using h

theorem fiber_total (locate : Pair ⊕ Pair → R) : (∑ x : R, (fiber locate x).card) = 20 := by
  unfold fiber
  rw [← card_eq_sum_card_fiberwise (f := locate) (s := univ) (t := univ)
    (fun _ _ => mem_univ _)]
  decide +kernel

/-- The four projected steps and the incidence data of full involution fibers already
contradict the entire occupancy pattern of the twenty Kneser-sheet vertices. -/
theorem no_contracted_copy {a b : R} (hT : (steps a b).card = 4)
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

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive
