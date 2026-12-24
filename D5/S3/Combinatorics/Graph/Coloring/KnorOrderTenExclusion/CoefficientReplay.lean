/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/CoefficientReplay
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/Coefficients/Residues17.one17_valid
   digest: Verify the proper-grid recurrence for modular coefficients. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorOrderTenExclusion.SingleSupport

/-! Verify the proper-grid recurrence for modular coefficients. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem mem_properGrid_replay {n : ℕ} {K : Type*} [DecidableEq K]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Fin n → Finset K) (x : Fin n → K) :
    x ∈ properGrid n G S ↔ (∀ i, x i ∈ S i) ∧ ∀ i j, G.Adj i j → x i ≠ x j := by
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    simp [properGrid, hx]
  | succ n ih =>
    unfold properGrid
    rw [Finset.mem_disjiUnion]
    change (∃ t ∈ properGrid n (G.comap Fin.succ) (fun i => S i.succ),
      x ∈ ((S 0).filter fun a => ∀ j : Fin n, G.Adj 0 j.succ → a ≠ t j).map
        ⟨fun a => Fin.cons a t, fun _ _ h => by simpa using congrFun h 0⟩) ↔ _
    simp only [Finset.mem_map, Finset.mem_filter, ih]
    constructor
    · rintro ⟨t, ⟨hm, hp⟩, a, ⟨ha, hc⟩, h⟩
      change Fin.cons a t = x at h
      subst x
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using hm j
      · intro i j
        refine Fin.cases ?_ (fun u => ?_) i
        · refine Fin.cases ?_ (fun v => ?_) j
          · exact fun h => False.elim (h.ne rfl)
          · simpa using hc v
        · refine Fin.cases ?_ (fun v => ?_) j
          · exact fun h => (hc u h.symm).symm
          · simpa using hp u v
    · rintro ⟨hm, hp⟩
      exact ⟨Fin.tail x, ⟨fun i => hm i.succ, fun i j => hp i.succ j.succ⟩,
        x 0, ⟨hm 0, fun j => hp 0 j.succ⟩, Fin.cons_self_tail x⟩


end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def verifyCoefficientWeighted {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Fin n → Finset F) (E : Finset (Fin n × Fin n)) (w : Fin n → F → F) : F :=
  ∑ x ∈ properGrid n H S,
    (∏ p ∈ E, (x p.1 - x p.2)) * ∏ i, w i (x i)

private theorem verifyCoefficient_eq_weighted {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Fin n → Finset F) (E : Finset (Fin n × Fin n)) (hE : E = orientedEdges H)
    (w : Fin n → F → F) (hw : ∀ i, ∀ a ∈ S i, w i a = (gridDenominator (S i) a)⁻¹) :
    verifyCoefficient H S = verifyCoefficientWeighted H S E w := by
  subst E
  unfold verifyCoefficient verifyCoefficientWeighted
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact (hw i (x i) (((mem_properGrid_replay H S x).mp hx).1 i)).symm

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def listExtend {n : ℕ} (neighbors : List (Fin n)) (colors : List F) (t : Fin n → F) :
    List (Fin (n+1) → F) :=
  (colors.filter fun a => neighbors.all fun j => a != t j).map (fun a => Fin.cons a t)

private def dropFirstIndex {n : ℕ} : Fin (n + 1) → Option (Fin n) :=
  Fin.cases none some

private def listGrid : (n : ℕ) → (Fin n → List (Fin n)) → (Fin n → List F) → List (Fin n → F)
  | 0, _, _ => [Fin.elim0]
  | n + 1, adj, colors => (listGrid n
      (fun i => (adj i.succ).filterMap dropFirstIndex )
      (fun i => colors i.succ)).flatMap
      (listExtend ((adj 0).filterMap dropFirstIndex) (colors 0))

private theorem mem_predList {n : ℕ} {j : Fin n} {l : List (Fin (n + 1))} :
    j ∈ l.filterMap dropFirstIndex ↔ j.succ ∈ l := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, he⟩
    revert hi he
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [dropFirstIndex]
    · simp [dropFirstIndex]
      rintro hk rfl
      exact hk
  · exact fun h => ⟨j.succ, h, by simp [dropFirstIndex]⟩

private theorem listExtend_nodup {n} (A : List (Fin n)) (C : List F)
    (hC : C.Nodup) (t : Fin n → F) : (listExtend A C t).Nodup := by
  apply (hC.filter _).map
  intro a b h
  simpa using congrFun h 0

private theorem listGrid_nodup :
    ∀ (n : ℕ) (A : Fin n → List (Fin n)) (C : Fin n → List F),
      (∀ i, (C i).Nodup) → (listGrid n A C).Nodup := by
  intro n
  induction n with
  | zero => simp [listGrid]
  | succ n ih =>
    intro A C hC
    rw [listGrid, List.nodup_flatMap]
    refine ⟨fun _ _ => listExtend_nodup _ _ (hC 0) _, ?_⟩
    refine (ih _ _ fun i => hC i.succ).imp ?_
    intro s t hst
    refine List.disjoint_left.mpr fun x hx hy => hst ?_
    simp only [listExtend, List.mem_map] at hx hy
    obtain ⟨a, _, ha⟩ := hx
    obtain ⟨b, _, hb⟩ := hy
    simpa using congrArg Fin.tail (ha.trans hb.symm)

private theorem mem_listGrid {n : ℕ} (H : SimpleGraph (Fin n))
    (A : Fin n → List (Fin n)) (C : Fin n → List F)
    (hA : ∀ i j, j ∈ A i ↔ H.Adj i j) (x : Fin n → F) :
    x ∈ listGrid n A C ↔ (∀ i, x i ∈ C i) ∧ ∀ i j, H.Adj i j → x i ≠ x j := by
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    simp [listGrid, hx]
  | succ n ih =>
    have hA' (i j : Fin n) :
        j ∈ (A i.succ).filterMap dropFirstIndex ↔ (H.comap Fin.succ).Adj i j :=
      mem_predList.trans (hA _ _)
    rw [listGrid, List.mem_flatMap]
    simp only [listExtend, List.mem_map, List.mem_filter, List.all_eq_true, bne_iff_ne,
      mem_predList, hA, ih _ _ _ hA']
    constructor
    · rintro ⟨t, ⟨hm, hp⟩, a, ⟨ha, hc⟩, h⟩
      subst x
      refine ⟨?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using hm j
      · intro i j
        refine Fin.cases ?_ (fun u => ?_) i
        · refine Fin.cases ?_ (fun v => ?_) j
          · exact fun h => False.elim (h.ne rfl)
          · simpa using hc v
        · refine Fin.cases ?_ (fun v => ?_) j
          · exact fun h => (hc u h.symm).symm
          · simpa using hp u v
    · rintro ⟨hm, hp⟩
      exact ⟨Fin.tail x, ⟨fun i => hm i.succ, fun i j => hp i.succ j.succ⟩,
        x 0, ⟨hm 0, fun j => hp 0 j.succ⟩, Fin.cons_self_tail x⟩

private theorem verifyCoefficient_eq_list {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Fin n → Finset F) (A : Fin n → List (Fin n)) (C : Fin n → List F)
    (hA : ∀ i j, j ∈ A i ↔ H.Adj i j) (hC : ∀ i a, a ∈ C i ↔ a ∈ S i)
    (huniq : ∀ i, (C i).Nodup)
    (E : Finset (Fin n × Fin n)) (hE : E = orientedEdges H)
    (w : Fin n → F → F) (hw : ∀ i, ∀ a ∈ S i, w i a = (gridDenominator (S i) a)⁻¹) :
    verifyCoefficient H S = ((listGrid n A C).map
      (fun x => (∏ p ∈ E, (x p.1 - x p.2)) * ∏ i, w i (x i))).sum := by
  classical
  have hn := listGrid_nodup n A C huniq
  have h : (listGrid n A C).toFinset = properGrid n H S := by
    ext x
    simp only [List.mem_toFinset, mem_listGrid H A C hA, hC, mem_properGrid_replay]
  rw [verifyCoefficient_eq_weighted H S E hE w hw, verifyCoefficientWeighted,
      ← h, List.sum_toFinset _ hn]

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support
open Finset
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def tailRows {n : ℕ} (A : Fin (n+1) → List (Fin (n+1))) (i : Fin n) :
    List (Fin n) := (A i.succ).filterMap dropFirstIndex

private def scoreAt {n : ℕ} (upper : List (Fin n)) (a : F) (x : Fin n → F) : F :=
  (upper.map fun j => a - x j).prod

private def scoredGrid : (n : ℕ) → (Fin n → List (Fin n)) → (Fin n → List (Fin n)) →
    (Fin n → List F) → (Fin n → F → F) → List ((Fin n → F) × F)
  | 0, _, _, _, _ => [(Fin.elim0, 1)]
  | n+1, A, U, C, w =>
    (scoredGrid n (tailRows A) (tailRows U) (fun i => C i.succ) (fun i => w i.succ)).flatMap
      fun (t, score) =>
        (listExtend ((A 0).filterMap dropFirstIndex) (C 0) t).map fun x =>
          (x, (w 0 (x 0) * scoreAt ((U 0).filterMap dropFirstIndex) (x 0) t) * score)

private def score {n : ℕ} (U : Fin n → List (Fin n)) (w : Fin n → F → F)
    (x : Fin n → F) : F :=
  ∏ i, w i (x i) * scoreAt (U i) (x i) x

private theorem filterMap_index {n : ℕ} (L : List (Fin (n+1))) (h : 0 ∉ L) :
    (L.filterMap dropFirstIndex).map Fin.succ = L := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have hj : j ≠ 0 := fun e => h (e ▸ List.mem_cons_self)
    have hL : (0 : Fin (n+1)) ∉ L := fun e => h (List.mem_cons_of_mem _ e)
    revert hj
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [dropFirstIndex, ih hL]

private theorem score_cons {n : ℕ} (U : Fin (n+1) → List (Fin (n+1))) (w : Fin (n+1) → F → F)
    (hU : ∀ i, 0 ∉ U i) (a : F) (t : Fin n → F) :
    score U w (Fin.cons a t) = (w 0 a * scoreAt ((U 0).filterMap dropFirstIndex) a t) *
        score (tailRows U) (fun i => w i.succ) t := by
  unfold score
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hf (i : Fin (n+1)) (b : F) :
      scoreAt (U i) b (Fin.cons a t) = scoreAt ((U i).filterMap dropFirstIndex) b t := by
    unfold scoreAt
    conv_lhs => rw [← filterMap_index (U i) (hU i)]
    simp [List.map_map, Function.comp_def]
  rw [hf]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hf]
  rfl

private theorem scoredGrid_spec :
    ∀ (n : ℕ) (A U : Fin n → List (Fin n)) (C : Fin n → List F) (w : Fin n → F → F),
      (∀ i j, j ∈ U i → i < j) →
      scoredGrid n A U C w = (listGrid n A C).map (fun x => (x, score U w x)) := by
  intro n
  induction n with
  | zero => simp [scoredGrid, listGrid, score]
  | succ n ih =>
    intro A U C w hU
    have hu : ∀ i, 0 ∉ U i := fun i hm => (Nat.not_lt_zero i.val) (hU i 0 hm)
    have htail : ∀ i j, j ∈ tailRows U i → i < j := by
      intro i j h
      have hm : j.succ ∈ U i.succ := by
        rw [← filterMap_index (U i.succ) (hu i.succ)]
        exact List.mem_map_of_mem h
      exact (Fin.succ_lt_succ_iff).mp (hU _ _ hm)
    rw [scoredGrid, listGrid, ih _ _ _ _ htail, List.flatMap_map, List.map_flatMap]
    apply congrArg (List.flatMap · _)
    funext t
    apply List.map_congr_left
    intro x hx
    simp only [listExtend, List.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    simp [Function.comp_def, score_cons U w hu]

theorem verifyCoefficient_eq_scoredGrid {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (S : Fin n → Finset F) (A U : Fin n → List (Fin n)) (C : Fin n → List F)
    (hA : ∀ i j, j ∈ A i ↔ H.Adj i j) (hC : ∀ i a, a ∈ C i ↔ a ∈ S i)
    (huniq : ∀ i, (C i).Nodup)
    (hu : ∀ i, (U i).Nodup) (hord : ∀ i j, j ∈ U i → i < j)
    (hE : (univ.biUnion fun i => (U i).toFinset.image (fun j => (i,j))) = orientedEdges H)
    (w : Fin n → F → F) (hw : ∀ i, ∀ a ∈ S i, w i a = (gridDenominator (S i) a)⁻¹) :
    verifyCoefficient H S = ((scoredGrid n A U C w).map Prod.snd).sum := by
  rw [verifyCoefficient_eq_list H S A C hA hC huniq _ hE w hw, scoredGrid_spec _ _ _ _ _ hord,
      List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change _ = score U w x
  unfold score scoreAt
  rw [Finset.prod_mul_distrib, mul_comm]
  congr 1
  rw [Finset.prod_biUnion]
  · apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_image]
    · rw [List.prod_toFinset _ (hu i)]
    · intro a _ b _ h
      exact congrArg Prod.snd h
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, _, he⟩ := Finset.mem_image.mp hj
    exact hij (congrArg Prod.fst he).symm

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support

namespace D5.S3.Combinatorics.Graph.Coloring.Knor.Support

private def singleAdj : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [0, 2, 3, 7, 8, 10, 11], [0, 1, 3, 7, 8, 9, 10, 12],
    [0, 1, 2, 4, 6, 7, 10, 11, 12], [3, 5, 6, 8, 9, 11, 12], [4, 6, 7, 8, 9, 10, 12],
    [3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11, 12],
    [1, 2, 4, 5, 6, 7, 9, 10, 11, 12], [0, 2, 4, 5, 6, 8, 10, 11, 12],
    [1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 12],
    [0, 2, 3, 4, 5, 7, 8, 9, 10, 11]]

private def singleUpper : Fin 13 → List (Fin 13) :=
  ![[1, 2, 3, 7, 9, 11, 12], [2, 3, 7, 8, 10, 11], [3, 7, 8, 9, 10, 12],
    [4, 6, 7, 10, 11, 12], [5, 6, 8, 9, 11, 12], [6, 7, 8, 9, 10, 12], [7, 8, 9, 10, 11],
    [8, 10, 11, 12], [9, 10, 11, 12], [10, 11, 12], [11, 12], [12], []]

private def singleColors (e : Nat) : List F :=
  if e = 4 then [0, 1, 2, 3, 4] else [0, 1, 2, 3, 4, 5]

private def singleWeight (e : Nat) (a : F) : F :=
  if e = 4 then (([967, 168, 757, 168, 967] : List Nat)[a.val]?.getD 0 : F)
  else (([412, 967, 84, 925, 42, 597] : List Nat)[a.val]?.getD 0 : F)

/-- The weighted, proper assignments on the common thirteen-vertex residual graph. -/
def singleCoefficient (e : Fin 13 → Nat) : F :=
  ((scoredGrid 13 singleAdj singleUpper (fun i => singleColors (e i))
      (fun i => singleWeight (e i))).map Prod.snd).sum

theorem verifyCoefficient_eq_singleCoefficient (e : Fin 13 → Nat)
    (he : ∀ i, e i = 4 ∨ e i = 5) :
    verifyCoefficient oneResidual0Graph (grid e) = singleCoefficient e := by
  have mem (k : Fin 2) (a : F) :
      a ∈ singleColors (4 + k.val) ↔ a ∈ grid (fun _ : Fin 13 => 4 + k.val) 0 := by
    revert k a
    decide +kernel
  have uniq (k : Fin 2) : (singleColors (4 + k.val)).Nodup := by
    revert k
    decide +kernel
  have weight (k : Fin 2) (a : F) :
      a ∈ grid (fun _ : Fin 13 => 4 + k.val) 0 →
        singleWeight (4 + k.val) a = (gridDenominator (grid (fun _ : Fin 13 => 4 + k.val) 0) a)⁻¹ := by
    revert k a
    decide +kernel
  have h0 : 4 + (0 : Fin 2).val = 4 := rfl
  have h1 : 4 + (1 : Fin 2).val = 5 := rfl
  change _ = ((scoredGrid 13 singleAdj singleUpper _ _).map Prod.snd).sum
  refine verifyCoefficient_eq_scoredGrid _ _ singleAdj singleUpper _ (by decide +kernel)
    ?_ ?_ (by decide +kernel) (by decide +kernel) (by decide +kernel) _ ?_
  · intro i a
    rcases he i with hi | hi
    · simpa only [grid, hi, h0, h1] using mem 0 a
    · simpa only [grid, hi, h0, h1] using mem 1 a
  · intro i
    rcases he i with hi | hi
    · simpa only [hi, h0, h1] using uniq 0
    · simpa only [hi, h0, h1] using uniq 1
  · intro i a ha
    rcases he i with hi | hi
    · simpa only [grid, hi, h0, h1] using weight 0 a (by simpa only [grid, hi, h0, h1] using ha)
    · simpa only [grid, hi, h0, h1] using weight 1 a (by simpa only [grid, hi, h0, h1] using ha)

end D5.S3.Combinatorics.Graph.Coloring.Knor.Support
