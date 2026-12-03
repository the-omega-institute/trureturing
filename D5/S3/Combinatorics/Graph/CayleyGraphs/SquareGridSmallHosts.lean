/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaSquareGrid.result; instance=D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts.representatives
   digest: Sound partial-label search excludes the remaining small abelian hosts. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.SquareGridDegree
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Data.List.Sublists

/-!
The search extends injective induced labelings one vertex at a time. Translation and
inverse-orbit coverage reduce the small host decisions to kernel-checked search inputs.
-/

namespace CayleyGridSearch

variable {V A : Type*} [AddCommGroup A] [DecidableEq A]

/-- Search for extensions of a partial labeling. A vertex without a previously
assigned neighbor ends the search conservatively with a possible extension. -/
private def search (connections : List A) (adj : V → V → Bool)
    (history : List (V × A)) : List V → Bool
  | [] => true
  | vertex :: todo =>
    match history.find? (fun earlier => adj earlier.1 vertex) with
    | none => true
    | some parent =>
      connections.any fun step =>
        let label := parent.2 + step
        (history.all fun earlier =>
          decide (label ≠ earlier.2) &&
            (decide (label - earlier.2 ∈ connections) == adj earlier.1 vertex)) &&
          search connections adj ((vertex, label) :: history) todo

/-- Every extension of the current labeling survives the search. -/
private theorem search_eq_true_of_extension {connections : List A} {adj : V → V → Bool}
    {history : List (V × A)} {todo : List V}
    (hDistinct : (history.map Prod.fst ++ todo).Nodup) {label : V → A}
    (hInjective : Function.Injective label)
    (hHistory : ∀ p ∈ history, label p.1 = p.2)
    (hAdj : ∀ u v, adj u v = true ↔ label v - label u ∈ connections) :
    search connections adj history todo = true := by
  induction todo generalizing history with
  | nil => rfl
  | cons vertex todo ih =>
    rw [search]
    split
    · rfl
    next parent hParent =>
      have hpMem := List.mem_of_find?_eq_some hParent
      have hpAdj := List.find?_some hParent
      have hpLabel := hHistory parent hpMem
      have hStep : label vertex - parent.2 ∈ connections := by
        rw [← hpLabel]
        exact (hAdj parent.1 vertex).mp hpAdj
      have hLabel : parent.2 + (label vertex - parent.2) = label vertex := by
        simp [sub_eq_add_neg]
      have hTail : (vertex :: history.map Prod.fst ++ todo).Nodup := by
        have hRotate : (vertex :: (todo ++ history.map Prod.fst)).Nodup :=
          List.nodup_append_comm.mp hDistinct
        rcases List.nodup_cons.mp hRotate with ⟨hNotMem, hNodup⟩
        exact List.nodup_cons.mpr ⟨fun h => hNotMem (List.mem_append.mpr (List.mem_append.mp h).symm),
          List.nodup_append_comm.mp hNodup⟩
      have hFresh : vertex ∉ history.map Prod.fst := by
        intro hMem
        exact (List.nodup_cons.mp hTail).1 (List.mem_append_left _ hMem)
      apply List.any_eq_true.mpr
      refine ⟨label vertex - parent.2, hStep, ?_⟩
      rw [hLabel, Bool.and_eq_true]
      constructor
      · apply List.all_eq_true.mpr
        intro earlier hEarlier
        rw [Bool.and_eq_true]
        have hNe : vertex ≠ earlier.1 := by
          intro he
          exact hFresh (he ▸ List.mem_map_of_mem hEarlier)
        refine ⟨decide_eq_true (fun he => hNe (hInjective (he.trans (hHistory earlier hEarlier).symm))), ?_⟩
        rw [← hHistory earlier hEarlier]
        apply beq_iff_eq.mpr
        cases h : adj earlier.1 vertex with
        | false =>
          apply decide_eq_false
          exact fun hm => Bool.noConfusion (h.symm.trans ((hAdj earlier.1 vertex).mpr hm))
        | true => exact decide_eq_true ((hAdj earlier.1 vertex).mp h)
      · apply ih (history := (vertex, label vertex) :: history) hTail
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rfl
        · exact hHistory p hp

/-- A negative search result rules out any injective extension that realizes
the prescribed adjacency, including the prescribed nonedges. -/
private theorem no_extension_of_search_eq_false {connections : List A} {adj : V → V → Bool}
    {history : List (V × A)} {todo : List V}
    (hDistinct : (history.map Prod.fst ++ todo).Nodup)
    (hFalse : search connections adj history todo = false) :
    ¬ ∃ label : V → A, Function.Injective label ∧
      (∀ p ∈ history, label p.1 = p.2) ∧
      (∀ u v, adj u v = true ↔ label v - label u ∈ connections) := by
  rintro ⟨label, hInjective, hHistory, hAdj⟩
  rw [search_eq_true_of_extension hDistinct hInjective hHistory hAdj] at hFalse
  contradiction

end CayleyGridSearch

namespace CayleyGridSearch

private abbrev Vertex := Fin 5 × Fin 5

private def grid : SimpleGraph Vertex := (SimpleGraph.pathGraph 5).boxProd (SimpleGraph.pathGraph 5)

private def gridAdj (u v : Vertex) : Bool :=
  decide (((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
    ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1))

private theorem gridAdj_iff (u v : Vertex) : gridAdj u v = true ↔ grid.Adj u v := by
  simp only [gridAdj, decide_eq_true_eq, grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

private def center : Vertex := (2, 2)

/-- The breadth-first schedule, up to the first 17 vertices including the center.
If no labeling realizes this prefix then no labeling realizes the full grid. -/
private def schedule : List Vertex :=
  [(1, 2), (2, 1), (2, 3), (3, 2), (0, 2), (1, 1), (1, 3), (2, 0),
   (3, 1), (2, 4), (3, 3), (4, 2), (0, 1), (0, 3), (1, 0), (1, 4)]

private theorem schedule_nodup : (center :: schedule).Nodup := by decide

private def connections (a b : ZMod 34) : List (ZMod 34) := [17, a, -a, b, -b]

private def rejects (a b : ZMod 34) : Bool :=
  search (connections a b) gridAdj [(center, 0)] schedule

/-- The chosen representatives under multiplication by units modulo 34. -/
def representatives : List (ZMod 34 × ZMod 34) :=
  [(1, 3), (1, 9), (1, 7), (1, 13), (2, 6), (2, 16), (2, 14), (2, 8),
   (1, 2), (1, 6), (1, 16), (1, 14), (1, 8), (1, 10), (1, 4), (1, 12)]

private theorem rejects_1_3 : rejects 1 3 = false := by rfl
private theorem rejects_1_9 : rejects 1 9 = false := by rfl
private theorem rejects_1_7 : rejects 1 7 = false := by rfl
private theorem rejects_1_13 : rejects 1 13 = false := by rfl
private theorem rejects_2_6 : rejects 2 6 = false := by rfl
private theorem rejects_2_16 : rejects 2 16 = false := by rfl
private theorem rejects_2_14 : rejects 2 14 = false := by rfl
private theorem rejects_2_8 : rejects 2 8 = false := by rfl
private theorem rejects_1_2 : rejects 1 2 = false := by rfl
private theorem rejects_1_6 : rejects 1 6 = false := by rfl
private theorem rejects_1_16 : rejects 1 16 = false := by rfl
private theorem rejects_1_14 : rejects 1 14 = false := by rfl
private theorem rejects_1_8 : rejects 1 8 = false := by rfl
private theorem rejects_1_10 : rejects 1 10 = false := by rfl
set_option maxHeartbeats 0 in
private theorem rejects_1_4 : rejects 1 4 = false := by rfl
private theorem rejects_1_12 : rejects 1 12 = false := by rfl

private theorem rejects_representative {p : ZMod 34 × ZMod 34}
    (hp : p ∈ representatives) : rejects p.1 p.2 = false := by
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals subst p
  · exact rejects_1_3
  · exact rejects_1_9
  · exact rejects_1_7
  · exact rejects_1_13
  · exact rejects_2_6
  · exact rejects_2_16
  · exact rejects_2_14
  · exact rejects_2_8
  · exact rejects_1_2
  · exact rejects_1_6
  · exact rejects_1_16
  · exact rejects_1_14
  · exact rejects_1_8
  · exact rejects_1_10
  · exact rejects_1_4
  · exact rejects_1_12

/-- None of the representative connections admits an induced grid labeling. -/
private theorem no_labeling_representative {p : ZMod 34 × ZMod 34}
    (hp : p ∈ representatives) :
    ¬ ∃ label : Vertex → ZMod 34, Function.Injective label ∧
      ∀ u v, grid.Adj u v ↔ label v - label u ∈ connections p.1 p.2 := by
  rintro ⟨label, hInjective, hAdj⟩
  let normalized := fun v => label v - label center
  apply no_extension_of_search_eq_false
    (history := [(center, (0 : ZMod 34))]) schedule_nodup (rejects_representative hp)
  refine ⟨normalized, fun u v h => hInjective (sub_left_inj.mp h), ?_, ?_⟩
  · intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact sub_self _
  · intro u v
    rw [gridAdj_iff, hAdj]
    change _ ↔ (label v - label center) - (label u - label center) ∈ _
    rw [sub_sub_sub_cancel_right]


end CayleyGridSearch

namespace CayleyGridSearch

private abbrev Magnitude := Fin 16

private def residue (a : Magnitude) : ZMod 34 := (a.val + 1 : ℕ)

private theorem fixed_of_neg (x : ZMod 34) (h : -x = x) :
    x = 0 ∨ x = 17 := by
  have checked : ∀ x : ZMod 34, -x = x → x = 0 ∨ x = 17 := by decide
  exact checked x h

private theorem choose_pair (S : Finset (ZMod 34)) (hCard : 1 < S.card)
    (hZero : (0 : ZMod 34) ∉ S) : ∃ x ∈ S, -x ≠ x := by
  by_contra! noPair
  have hSub : S ⊆ {17} := by
    intro x hx
    rcases fixed_of_neg x (noPair x hx) with h | h
    · exact (hZero (h ▸ hx)).elim
    · exact Finset.mem_singleton.mpr h
  simpa using not_le_of_gt hCard (Finset.card_le_card hSub)

private theorem erase_pair_card (S : Finset (ZMod 34)) (hNeg : ∀ x ∈ S, -x ∈ S)
    {x : ZMod 34} (hx : x ∈ S) (hDistinct : -x ≠ x) :
    ((S.erase x).erase (-x)).card = S.card - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hDistinct, hNeg x hx⟩),
    Finset.card_erase_of_mem hx, Nat.sub_sub]

private theorem erase_pair_symmetric (S : Finset (ZMod 34)) (hNeg : ∀ x ∈ S, -x ∈ S)
    (x : ZMod 34) : ∀ y ∈ (S.erase x).erase (-x), -y ∈ (S.erase x).erase (-x) := by
  intro y hy
  obtain ⟨hyNeg, hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hyPos, hyMem⟩ := Finset.mem_erase.mp hy'
  exact Finset.mem_erase.mpr ⟨fun h => hyPos (neg_injective h),
    Finset.mem_erase.mpr ⟨fun h => hyNeg (by rw [← h, neg_neg]), hNeg y hyMem⟩⟩

private theorem erase_pair_restore (S : Finset (ZMod 34)) (hNeg : ∀ x ∈ S, -x ∈ S)
    {x : ZMod 34} (hx : x ∈ S) (hDistinct : -x ≠ x) :
    insert x (insert (-x) ((S.erase x).erase (-x))) = S := by
  rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hDistinct, hNeg x hx⟩), Finset.insert_erase hx]

private theorem foldable (x : ZMod 34) (h0 : x ≠ 0) (h17 : x ≠ 17) :
    ∃ a : Magnitude, x = residue a ∨ x = -residue a := by
  have checked : ∀ x : ZMod 34, x ≠ 0 → x ≠ 17 →
      ∃ a : Magnitude, x = residue a ∨ x = -residue a := by decide
  exact checked x h0 h17

private theorem pair_fold {x y : ZMod 34} (h : x = y ∨ x = -y) (S : Finset (ZMod 34)) :
    insert x (insert (-x) S) = insert y (insert (-y) S) := by
  rcases h with rfl | rfl
  · rfl
  · rw [neg_neg, Finset.insert_comm]

private theorem classification (S : Finset (ZMod 34)) (hCard : S.card = 5)
    (hZero : (0 : ZMod 34) ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ∃ a b : Magnitude, a ≠ b ∧ S = (connections (residue a) (residue b)).toFinset := by
  obtain ⟨x, hx, hxDistinct⟩ := choose_pair S (by omega) hZero
  let remainder := (S.erase x).erase (-x)
  have hRCard : remainder.card = 3 := by
    change ((S.erase x).erase (-x)).card = 3
    rw [erase_pair_card S hNeg hx hxDistinct, hCard]
  have hRZero : (0 : ZMod 34) ∉ remainder :=
    fun h => hZero (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hRNeg := erase_pair_symmetric S hNeg x
  obtain ⟨y, hy, hyDistinct⟩ := choose_pair remainder (by omega) hRZero
  let single := (remainder.erase y).erase (-y)
  have hSingleCard : single.card = 1 := by
    change ((remainder.erase y).erase (-y)).card = 1
    rw [erase_pair_card remainder hRNeg hy hyDistinct, hRCard]
  have hSingleNeg := erase_pair_symmetric remainder hRNeg y
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hSingleCard
  have hzMem : z ∈ single := hz ▸ Finset.mem_singleton_self z
  have hzFix : -z = z := Finset.mem_singleton.mp (hz ▸ hSingleNeg z hzMem)
  have hz17 : z = 17 := by
    rcases fixed_of_neg z hzFix with h | h
    · exact (hRZero (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzMem))).elim
    · exact h
  have h17Fix : -(17 : ZMod 34) = 17 := by decide
  obtain ⟨a, ha⟩ := foldable x (fun h => hZero (h ▸ hx)) (fun h => hxDistinct (h ▸ h17Fix))
  obtain ⟨b, hb⟩ := foldable y (fun h => hRZero (h ▸ hy)) (fun h => hyDistinct (h ▸ h17Fix))
  have hyFresh : y ≠ x ∧ y ≠ -x :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1⟩
  refine ⟨a, b, ?_, ?_⟩
  · intro h
    subst b
    rcases ha with h | h <;> rcases hb with h' | h'
    · exact hyFresh.1 (h'.trans h.symm)
    · exact hyFresh.2 (h'.trans (congrArg Neg.neg h).symm)
    · exact hyFresh.2 (by rw [h', h, neg_neg])
    · exact hyFresh.1 (h'.trans h.symm)
  · have hRestore : insert x (insert (-x) (insert y (insert (-y) {(17 : ZMod 34)}))) = S := by
      have hX := erase_pair_restore S hNeg hx hxDistinct
      have hY := erase_pair_restore remainder hRNeg hy hyDistinct
      change insert y (insert (-y) single) = remainder at hY
      rw [hz, hz17] at hY
      rw [hY]
      exact hX
    rw [pair_fold hb, pair_fold ha] at hRestore
    rw [← hRestore]
    ext w
    simp only [connections, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    tauto


private def scale (k : ℕ) : (ZMod 34)ˣ :=
  ZMod.unitOfCoprime 3 (by decide) ^ k

private def scaleSet (k : ℕ) (S : Finset (ZMod 34)) : Finset (ZMod 34) :=
  S.image ((scale k : ZMod 34) * ·)

private def fold (x : ZMod 34) : ℕ := min x.val (-x).val

private def scaledPair (a b : Magnitude) (k : ℕ) : ZMod 34 × ZMod 34 :=
  let x := fold ((scale k : ZMod 34) * residue a)
  let y := fold ((scale k : ZMod 34) * residue b)
  ((min x y : ℕ), (max x y : ℕ))

/-- Check both membership in the representative list and the actual image set.
The folded magnitudes only select the representative to check. -/
private def covered (a b : Magnitude) : Bool :=
  (List.range 8).any fun k =>
    let p := scaledPair a b k
    decide (p ∈ representatives) &&
      decide (scaleSet k (connections (residue a) (residue b)).toFinset =
        (connections p.1 p.2).toFinset)

set_option maxHeartbeats 0 in
private theorem rowsCovered : ∀ a b : Magnitude, a < b → covered a b = true := by
  decide

private theorem connections_swap (a b : ZMod 34) :
    (connections a b).toFinset = (connections b a).toFinset := by
  ext w
  simp only [connections, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private theorem orbit_cover (S : Finset (ZMod 34)) (hCard : S.card = 5)
    (hZero : (0 : ZMod 34) ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ∃ k p, p ∈ representatives ∧ scaleSet k S = (connections p.1 p.2).toFinset := by
  have ordered : ∃ a b : Magnitude, a < b ∧
      S = (connections (residue a) (residue b)).toFinset := by
    obtain ⟨a, b, hab, he⟩ := classification S hCard hZero hNeg
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.trans (connections_swap _ _)⟩
  obtain ⟨a, b, hab, rfl⟩ := ordered
  have h := rowsCovered a b hab
  unfold covered at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at hk
  exact ⟨k, scaledPair a b k, of_decide_eq_true hk.1, of_decide_eq_true hk.2⟩

/-- Every symmetric five-element connection set in the cyclic group of order 34
excludes an induced copy of the five-by-five grid. -/
private theorem no_labeling_zmod34 (S : Finset (ZMod 34)) (hCard : S.card = 5)
    (hZero : (0 : ZMod 34) ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ¬ ∃ label : Vertex → ZMod 34, Function.Injective label ∧
      ∀ u v, grid.Adj u v ↔ label v - label u ∈ S := by
  rintro ⟨label, hInjective, hAdj⟩
  obtain ⟨k, p, hp, hImage⟩ := orbit_cover S hCard hZero hNeg
  have hScale : Function.Injective ((scale k : ZMod 34) * ·) :=
    (scale k).isUnit.mul_right_injective
  apply no_labeling_representative hp
  refine ⟨fun v => (scale k : ZMod 34) * label v, hScale.comp hInjective, ?_⟩
  intro u v
  rw [hAdj, ← mul_sub, ← List.mem_toFinset, ← hImage]
  change _ ↔ _ ∈ S.image ((scale k : ZMod 34) * ·)
  rw [Finset.mem_image]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨x, hx, he⟩ => hScale he ▸ hx⟩


end CayleyGridSearch

namespace CayleyGridSearch

private theorem equiv_zmod34 (A : Type*) [AddCommGroup A] [Finite A]
    (hOrder : Nat.card A = 34) : Nonempty (A ≃+ ZMod 34) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 2 (by rw [hOrder]; decide)
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 17 (by rw [hOrder]; decide)
  have hCoprime : (addOrderOf x).Coprime (addOrderOf y) := by
    rw [hx, hy]
    decide
  have hGenerator : addOrderOf (x + y) = Nat.card A := by
    rw [AddCommute.addOrderOf_add_eq_mul_addOrderOf_of_coprime (AddCommute.all x y) hCoprime,
      hx, hy, hOrder]
  have hCyclic := isAddCyclic_of_addOrderOf_eq_card (x + y) hGenerator
  have e := (zmodAddCyclicAddEquiv hCyclic).symm
  rw [hOrder] at e
  exact ⟨e⟩

/-- The five-by-five grid has no induced embedding in an abelian Cayley graph
with order 34 and a symmetric five-element connection set excluding zero. -/
theorem no_grid_embedding_order34 (A : Type*) [AddCommGroup A] [Finite A]
    (hOrder : Nat.card A = 34) (S : Finset A) (hCard : S.card = 5)
    (hZero : (0 : A) ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ¬ Nonempty (grid ↪g SimpleGraph.addCayley (S : Set A)) := by
  rintro ⟨embedding⟩
  obtain ⟨e⟩ := equiv_zmod34 A hOrder
  let image := S.map e.toEquiv.toEmbedding
  have hImage (x : A) : e x ∈ image ↔ x ∈ S := Finset.mem_map' e.toEquiv.toEmbedding
  have hImageZero : (0 : ZMod 34) ∉ image := by
    rw [← e.map_zero, hImage]
    exact hZero
  have hImageNeg : ∀ x ∈ image, -x ∈ image := by
    intro x hx
    obtain ⟨a, ha⟩ := e.surjective x
    subst x
    rw [← e.map_neg, hImage]
    exact hNeg a ((hImage a).mp hx)
  apply no_labeling_zmod34 image ((Finset.card_map _).trans hCard) hImageZero hImageNeg
  refine ⟨e ∘ embedding, e.injective.comp embedding.injective, ?_⟩
  intro u v
  change _ ↔ e (embedding v) - e (embedding u) ∈ image
  rw [← e.map_sub, hImage]
  exact embedding.map_adj_iff.symm.trans
    (CayleySquare.cayley_adj_iff (S : Set A) hZero hNeg _ _)


end CayleyGridSearch

namespace CayleyGridThree

open AddSubgroup

variable {A : Type*} [AddCommGroup A]

private theorem equiv_zmod_of_cyclic {n : ℕ} (hOrder : Nat.card A = n) (hCyclic : IsAddCyclic A) :
    Nonempty (A ≃+ ZMod n) := by
  have e := (zmodAddCyclicAddEquiv hCyclic).symm
  rw [hOrder] at e
  exact ⟨e⟩

private theorem equiv_zmod13 (hOrder : Nat.card A = 13) : Nonempty (A ≃+ ZMod 13) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact equiv_zmod_of_cyclic hOrder (isAddCyclic_of_prime_card hOrder)

private theorem order_add {x y : A} {m n : ℕ} (hx : addOrderOf x = m) (hy : addOrderOf y = n)
    (hCoprime : m.Coprime n) : addOrderOf (x + y) = m * n := by
  rw [AddCommute.addOrderOf_add_eq_mul_addOrderOf_of_coprime (AddCommute.all x y)
    (by simpa only [hx, hy] using hCoprime), hx, hy]

private theorem equiv_zmod14 [Finite A] (hOrder : Nat.card A = 14) : Nonempty (A ≃+ ZMod 14) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 2 (by rw [hOrder]; decide)
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 7 (by rw [hOrder]; decide)
  exact equiv_zmod_of_cyclic hOrder
    (isAddCyclic_of_addOrderOf_eq_card (x + y) ((order_add hx hy (by decide)).trans hOrder.symm))

/-- The cyclic subgroup of an element of order two consists of zero and that element. -/
private theorem eq_zero_or_generator {t x : A} (ht : addOrderOf t = 2)
    (hx : x ∈ zmultiples t) : x = 0 ∨ x = t := by
  obtain ⟨k, rfl⟩ := mem_zmultiples_iff.mp hx
  have hmod := mod_addOrderOf_zsmul t k
  rw [ht] at hmod
  change (k % (2 : ℤ)) • t = k • t at hmod
  have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hcases with h | h
  · left
    simpa only [h, zero_zsmul] using hmod.symm
  · right
    simpa only [h, one_zsmul] using hmod.symm

private theorem complementary_zmultiples [Finite A] {t y : A} (ht : addOrderOf t = 2)
    (hy : addOrderOf y = 6) (hOutside : t ∉ zmultiples y) (hOrder : Nat.card A = 12) :
    Nonempty (A ≃+ ZMod 2 × ZMod 6) := by
  let K := zmultiples t
  let H := zmultiples y
  have hK : Nat.card K = 2 := (Nat.card_zmultiples t).trans ht
  have hH : Nat.card H = 6 := (Nat.card_zmultiples y).trans hy
  let sum : K × H →+ A := K.subtype.coprod H.subtype
  have hInj : Function.Injective sum := by
    apply (AddMonoidHom.ker_eq_bot_iff sum).mp
    ext p
    constructor
    · intro hp
      have he : (p.1 : A) + (p.2 : A) = 0 := (AddMonoidHom.mem_ker.mp hp)
      have hLeft : (p.1 : A) = -(p.2 : A) := eq_neg_of_add_eq_zero_left he
      have hMem : (p.1 : A) ∈ H := hLeft ▸ H.neg_mem p.2.property
      have hZero : (p.1 : A) = 0 := (eq_zero_or_generator ht p.1.property).resolve_right
        fun h => hOutside (h ▸ hMem)
      have hRight : (p.2 : A) = 0 := by simpa [hZero] using he
      exact AddSubgroup.mem_bot.mpr (Prod.ext (Subtype.ext hZero) (Subtype.ext hRight))
    · intro hp
      rw [AddSubgroup.mem_bot.mp hp]
      exact AddMonoidHom.mem_ker.mpr (map_zero sum)
  have hCard : Nat.card (K × H) = Nat.card A := by rw [Nat.card_prod, hK, hH, hOrder]
  let e := AddEquiv.ofBijective sum ((Nat.bijective_iff_injective_and_card sum).mpr ⟨hInj, hCard⟩)
  have hGen (a : A) (z : zmultiples a) : z ∈ zmultiples (⟨a, mem_zmultiples a⟩ : zmultiples a) := by
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp z.property
    exact mem_zmultiples_iff.mpr ⟨k, Subtype.ext hk⟩
  exact ⟨e.symm.trans ((zmodAddEquivOfGenerator (hGen t) hK).symm.prodCongr
    (zmodAddEquivOfGenerator (hGen y) hH).symm)⟩

/-- Order twelve allows either a cyclic group or a cyclic factor of order six
with an independent element of order two. -/
private theorem equiv_order12 [Finite A] (hOrder : Nat.card A = 12) :
    Nonempty (A ≃+ ZMod 12) ∨ Nonempty (A ≃+ ZMod 2 × ZMod 6) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨b, hb⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 3 (by rw [hOrder]; decide)
  by_cases hFour : ∃ a : A, addOrderOf a = 4
  · obtain ⟨a, ha⟩ := hFour
    exact Or.inl (equiv_zmod_of_cyclic hOrder
      (isAddCyclic_of_addOrderOf_eq_card (a + b) ((order_add ha hb (by decide)).trans hOrder.symm)))
  · obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 2 (by rw [hOrder]; decide)
    let y := a + b
    have hy : addOrderOf y = 6 := order_add ha hb (by decide)
    let H := zmultiples y
    have hH : Nat.card H = 6 := (Nat.card_zmultiples y).trans hy
    have hProper : H ≠ ⊤ := by
      intro he
      rw [he, AddSubgroup.card_top, hOrder] at hH
      contradiction
    obtain ⟨z, hz⟩ : ∃ z, z ∉ H := by
      by_contra! h
      exact hProper ((AddSubgroup.eq_top_iff' H).mpr h)
    have hzDvd : addOrderOf z ∣ 12 := hOrder ▸ addOrderOf_dvd_natCard z
    have hzNe12 : addOrderOf z ≠ 12 := by
      intro he
      apply hFour
      exact ⟨3 • z, by rw [addOrderOf_nsmul, he]; decide⟩
    have hzDvd6 : addOrderOf z ∣ 6 := by
      have hDivisors : ∀ n : Fin 13, n.val ∣ 12 → n.val ≠ 4 → n.val ≠ 12 → n.val ∣ 6 := by
        decide
      exact hDivisors ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hzDvd)⟩
        hzDvd (fun h => hFour ⟨z, h⟩) hzNe12
    have hQ : Nat.card (A ⧸ H) = 2 := by
      have h := H.card_mul_index
      rw [hH, H.index_eq_card, hOrder] at h
      omega
    let t := 3 • z
    have htOutside : t ∉ H := by
      have hTwo : 2 • z ∈ H := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change QuotientAddGroup.mk' H (2 • z) = 0
        rw [map_nsmul, ← hQ, card_nsmul_eq_zero']
      intro ht
      apply hz
      have hDiff := H.sub_mem ht hTwo
      change 3 • z - 2 • z ∈ H at hDiff
      simpa only [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul,
        add_sub_cancel_left] using hDiff
    have htDvd : addOrderOf t ∣ 2 := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      change 2 • (3 • z) = 0
      rw [smul_smul]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hzDvd6
    have ht : addOrderOf t = 2 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp htDvd).resolve_left
        (fun h => htOutside (show t ∈ H by
          have he := addOrderOf_nsmul_eq_zero t
          rw [h, one_nsmul] at he
          rw [he]
          exact H.zero_mem))
    exact Or.inr (complementary_zmultiples ht hy htOutside hOrder)


end CayleyGridThree

namespace CayleyGridThree

open CayleyGridDegree (grid)
open CayleyGridSearch (search no_extension_of_search_eq_false)

private abbrev Vertex := Fin 3 × Fin 3

private def gridAdj (u v : Vertex) : Bool :=
  decide (((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
    ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1 = v.1))

private theorem gridAdj_iff (u v : Vertex) : gridAdj u v = true ↔ (grid 3).Adj u v := by
  simp only [gridAdj, decide_eq_true_eq, grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj]

private def center : Vertex := (1, 1)

private def schedule : List Vertex :=
  [(0, 1), (1, 0), (1, 2), (2, 1), (0, 0), (0, 2), (2, 0), (2, 2)]

private theorem schedule_nodup : (center :: schedule).Nodup := by decide

section Search

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

private def orbit (a : A) : List A :=
  if -a = a then [a] else [a, -a]

private theorem mem_orbit (x a : A) : x ∈ orbit a ↔ x = a ∨ x = -a := by
  by_cases h : -a = a <;> simp [orbit, h]

private def connectionLists (reps : List A) (d : ℕ) : List (List A) :=
  (reps.sublists.map fun selected => selected.flatMap orbit).filter
    fun steps => decide (steps.toFinset.card = d)

/-- Given one representative in each nonzero inverse orbit, the enumeration
contains a list with exactly the elements of any admissible connection set. -/
private theorem connectionLists_cover {reps : List A}
    (cover : ∀ x : A, x ≠ 0 → ∃ a ∈ reps, x = a ∨ x = -a)
    (S : Finset A) (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ∃ steps ∈ connectionLists reps S.card, steps.toFinset = S := by
  let selected := reps.filter fun a => decide (a ∈ S)
  have hSet : (selected.flatMap orbit).toFinset = S := by
    ext x
    simp only [List.mem_toFinset, List.mem_flatMap, selected, List.mem_filter,
      decide_eq_true_eq, mem_orbit]
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl | rfl⟩
      · exact ha
      · exact hNeg a ha
    · intro hx
      obtain ⟨a, ha, h | h⟩ := cover x (fun he => hZero (he ▸ hx))
      · exact ⟨a, ⟨ha, h ▸ hx⟩, Or.inl h⟩
      · exact ⟨a, ⟨ha, by simpa [h] using hNeg x hx⟩, Or.inr h⟩
  refine ⟨selected.flatMap orbit, List.mem_filter.mpr ⟨?_, decide_eq_true (congrArg Finset.card hSet)⟩,
    hSet⟩
  exact List.mem_map.mpr ⟨selected, List.mem_sublists.mpr List.filter_sublist, rfl⟩

/-- The enumerated lists represent exactly the admissible connection sets of degree `d`. -/
private theorem connectionLists_exact {reps : List A} {d : ℕ} {S : Finset A}
    (nonzero : ∀ a ∈ reps, a ≠ 0)
    (cover : ∀ x : A, x ≠ 0 → ∃ a ∈ reps, x = a ∨ x = -a) :
    (∃ steps ∈ connectionLists reps d, steps.toFinset = S) ↔
      S.card = d ∧ 0 ∉ S ∧ (∀ x ∈ S, -x ∈ S) := by
  constructor
  · rintro ⟨steps, hSteps, hSet⟩
    obtain ⟨hMap, hSize⟩ := List.mem_filter.mp hSteps
    obtain ⟨selected, hSelected, rfl⟩ := List.mem_map.mp hMap
    rw [← hSet]
    refine ⟨of_decide_eq_true hSize, ?_, ?_⟩
    · simp only [List.mem_toFinset, List.mem_flatMap, mem_orbit]
      rintro ⟨a, ha, h⟩
      have hNonzero := nonzero a ((List.mem_sublists.mp hSelected).subset ha)
      rcases h with h | h
      · exact hNonzero h.symm
      · exact hNonzero (neg_eq_zero.mp h.symm)
    · simp only [List.mem_toFinset, List.mem_flatMap, mem_orbit]
      rintro x ⟨a, ha, h⟩
      refine ⟨a, ha, ?_⟩
      rcases h with h | h
      · exact Or.inr (congrArg Neg.neg h)
      · exact Or.inl ((congrArg Neg.neg h).trans (neg_neg a))
  · rintro ⟨rfl, hZero, hNeg⟩
    exact connectionLists_cover cover S hZero hNeg

private def check (reps : List A) (d : ℕ) : Bool :=
  (connectionLists reps d).all fun steps => !(search steps gridAdj [(center, 0)] schedule)

private theorem no_labeling_of_check {reps : List A}
    (nonzero : ∀ a ∈ reps, a ≠ 0)
    (cover : ∀ x : A, x ≠ 0 → ∃ a ∈ reps, x = a ∨ x = -a)
    (S : Finset A) (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S)
    (checked : check reps S.card = true) :
    ¬ ∃ label : Vertex → A, Function.Injective label ∧
      ∀ u v, (grid 3).Adj u v ↔ label v - label u ∈ S := by
  rintro ⟨label, hInjective, hAdj⟩
  obtain ⟨steps, hSteps, hSet⟩ :=
    (connectionLists_exact nonzero cover).mpr ⟨rfl, hZero, hNeg⟩
  have hRejected : (!search steps gridAdj [(center, 0)] schedule) = true :=
    List.all_eq_true.mp checked steps hSteps
  have hFalse : search steps gridAdj [(center, 0)] schedule = false := by
    cases h : search steps gridAdj [(center, 0)] schedule with
    | false => rfl
    | true => rw [h] at hRejected; contradiction
  let normalized := fun v => label v - label center
  apply no_extension_of_search_eq_false schedule_nodup hFalse
  refine ⟨normalized, fun _ _ h => hInjective (sub_left_inj.mp h), ?_, ?_⟩
  · intro p hp
    rcases List.mem_singleton.mp hp with rfl
    exact sub_self _
  · intro u v
    rw [gridAdj_iff, hAdj]
    change _ ↔ (label v - label center) - (label u - label center) ∈ _
    rw [sub_sub_sub_cancel_right, ← List.mem_toFinset, hSet]

end Search

private def reps12 : List (ZMod 12) := [1, 2, 3, 4, 5, 6]
private def reps26 : List (ZMod 2 × ZMod 6) :=
  [(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)]
private def reps13 : List (ZMod 13) := [1, 2, 3, 4, 5, 6]
private def reps14 : List (ZMod 14) := [1, 2, 3, 4, 5, 6, 7]

private theorem covers12 : ∀ x, x ≠ 0 → ∃ a ∈ reps12, x = a ∨ x = -a := by decide
private theorem covers26 : ∀ x, x ≠ 0 → ∃ a ∈ reps26, x = a ∨ x = -a := by decide
private theorem covers13 : ∀ x, x ≠ 0 → ∃ a ∈ reps13, x = a ∨ x = -a := by decide
private theorem covers14 : ∀ x, x ≠ 0 → ∃ a ∈ reps14, x = a ∨ x = -a := by decide

set_option maxHeartbeats 0 in
private theorem check12 : check reps12 4 = true := by rfl
set_option maxHeartbeats 0 in
private theorem check26 : check reps26 4 = true := by rfl
set_option maxHeartbeats 0 in
private theorem check13 : check reps13 4 = true := by rfl
set_option maxHeartbeats 0 in
private theorem check14_4 : check reps14 4 = true := by rfl
set_option maxHeartbeats 0 in
private theorem check14_5 : check reps14 5 = true := by rfl
set_option maxHeartbeats 0 in
private theorem check14_6 : check reps14 6 = true := by rfl

private theorem no_labeling_zmod12 (S : Finset (ZMod 12)) (hCard : S.card = 4)
    (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ¬ ∃ label : Vertex → ZMod 12, Function.Injective label ∧
      ∀ u v, (grid 3).Adj u v ↔ label v - label u ∈ S :=
  no_labeling_of_check (by decide) covers12 S hZero hNeg (hCard ▸ check12)

private theorem no_labeling_zmod2_prod_zmod6 (S : Finset (ZMod 2 × ZMod 6)) (hCard : S.card = 4)
    (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ¬ ∃ label : Vertex → ZMod 2 × ZMod 6, Function.Injective label ∧
      ∀ u v, (grid 3).Adj u v ↔ label v - label u ∈ S :=
  no_labeling_of_check (by decide) covers26 S hZero hNeg (hCard ▸ check26)

private theorem no_labeling_zmod13 (S : Finset (ZMod 13)) (hCard : S.card = 4)
    (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ¬ ∃ label : Vertex → ZMod 13, Function.Injective label ∧
      ∀ u v, (grid 3).Adj u v ↔ label v - label u ∈ S :=
  no_labeling_of_check (by decide) covers13 S hZero hNeg (hCard ▸ check13)

private theorem no_labeling_zmod14 (S : Finset (ZMod 14)) (hLow : 4 ≤ S.card) (hHigh : S.card ≤ 6)
    (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S) :
    ¬ ∃ label : Vertex → ZMod 14, Function.Injective label ∧
      ∀ u v, (grid 3).Adj u v ↔ label v - label u ∈ S := by
  apply no_labeling_of_check (by decide) covers14 S hZero hNeg
  interval_cases S.card
  · exact check14_4
  · exact check14_5
  · exact check14_6


end CayleyGridThree

namespace CayleyGridThree

open CayleyGridDegree SimpleGraph

private theorem no_embedding_of_model {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (S : Finset A) (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S)
    (reject : ∀ T : Finset B, T.card = S.card → 0 ∉ T → (∀ x ∈ T, -x ∈ T) →
      ¬ ∃ label : Fin 3 × Fin 3 → B, Function.Injective label ∧
        ∀ u v, (grid 3).Adj u v ↔ label v - label u ∈ T) :
    ¬ Nonempty (grid 3 ↪g addCayley (S : Set A)) := by
  rintro ⟨f⟩
  let T := S.map e.toEquiv.toEmbedding
  have hMem (x : A) : e x ∈ T ↔ x ∈ S := Finset.mem_map' e.toEquiv.toEmbedding
  have hZeroT : 0 ∉ T := by
    rw [← e.map_zero, hMem]
    exact hZero
  have hNegT : ∀ x ∈ T, -x ∈ T := by
    intro x hx
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [← e.map_neg, hMem]
    exact hNeg a ((hMem a).mp hx)
  apply reject T (Finset.card_map _) hZeroT hNegT
  refine ⟨e ∘ f, e.injective.comp f.injective, ?_⟩
  intro u v
  change _ ↔ e (f v) - e (f u) ∈ T
  rw [← e.map_sub, hMem]
  exact f.map_adj_iff.symm.trans (CayleySquare.cayley_adj_iff (S : Set A) hZero hNeg _ _)

/-- Every finite abelian simple Cayley host of the induced three-by-three grid
has order at least fifteen. -/
private theorem side_three_lower_bound {A : Type*} [AddCommGroup A] [Finite A]
    (S : Finset A) (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S)
    (f : grid 3 ↪g addCayley (S : Set A)) : 15 ≤ Nat.card A := by
  classical
  let : Fintype A := Fintype.ofFinite A
  by_contra! hSmall
  have hSmall' : Fintype.card A < 15 := by
    simpa only [Nat.card_eq_fintype_card] using hSmall
  have hCases := small_regular_host_three f (cayley_regular S hZero hNeg) hSmall'
  rw [← Nat.card_eq_fintype_card] at hCases
  rcases hCases with ⟨hOrder, hd⟩ | ⟨hOrder, hd⟩ | ⟨hOrder, hLow, hHigh⟩
  · rcases equiv_order12 hOrder with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact no_embedding_of_model e S hZero hNeg
        (fun T hCard => no_labeling_zmod12 T (hCard.trans hd)) ⟨f⟩
    · exact no_embedding_of_model e S hZero hNeg
        (fun T hCard => no_labeling_zmod2_prod_zmod6 T (hCard.trans hd)) ⟨f⟩
  · obtain ⟨e⟩ := equiv_zmod13 hOrder
    exact no_embedding_of_model e S hZero hNeg
      (fun T hCard => no_labeling_zmod13 T (hCard.trans hd)) ⟨f⟩
  · obtain ⟨e⟩ := equiv_zmod14 hOrder
    exact no_embedding_of_model e S hZero hNeg
      (fun T hCard => no_labeling_zmod14 T (hCard ▸ hLow) (hCard ▸ hHigh)) ⟨f⟩

/-- Set formulation of the side-three lower bound. -/
theorem side_three_lower_bound_set {A : Type*} [AddCommGroup A] [Finite A]
    (S : Set A) (hZero : 0 ∉ S) (hNeg : ∀ x ∈ S, -x ∈ S)
    (f : grid 3 ↪g addCayley S) : 15 ≤ Nat.card A := by
  let hFinite := Set.toFinite S
  let T := hFinite.toFinset
  have hMem (x : A) : x ∈ T ↔ x ∈ S := hFinite.mem_toFinset
  have hSet : (T : Set A) = S := Set.ext hMem
  exact side_three_lower_bound T (fun h => hZero ((hMem 0).mp h))
    (fun x hx => (hMem (-x)).mpr (hNeg x ((hMem x).mp hx))) (hSet.symm ▸ f)


end CayleyGridThree
