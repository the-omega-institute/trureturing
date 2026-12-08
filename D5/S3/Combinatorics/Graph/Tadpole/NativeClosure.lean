/- GID: D5/S3/Combinatorics/Graph/Tadpole/NativeClosure
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tadpole/NativeClosure
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Native tadpole detours and observer closure for detour different-distance sets. -/

/- proof_shape: content
   escape_witness: mixed_paths cuts each mixed simple walk at the attachment and joins
   extremal paths whose supports intersect only there, proving attainment and the upper bound.
   consumer: isGreatest_pathLengths_formula uses mixed_paths for the mixed endpoint cases.
   admission_basis: escape-witness -/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import D5.S3.Combinatorics.Graph.Barbell.DetourDistance
import D5.S3.Combinatorics.Graph.Lollipop.DetourDistance
import D5.S3.Combinatorics.Graph.Sunlet.DetourPath
import Lean.Elab.Tactic.Omega

/-! The native simple-path distance bridge for the tadpole clause of Problem 4.3. -/

@[expose] public section

namespace AlsinaiAhmed.Tadpole

open SimpleGraph SimpleGraph.Walk
open Barbell (support_on_side append_path)
open Lollipop (isGreatest_pathLengths)
open Sunlet (cycleCore cycle_of_core_path arc_add)

/-- Tail label `i` denotes the vertex at height `i.val + 1` above the attachment. -/
abbrev Vertex (m n : ℕ) := Fin m ⊕ Fin n

/-- A cycle and a path joined by the single edge between their zero labels. -/
def tadpole (m n : ℕ) : SimpleGraph (Vertex m n) where
  Adj x y := match x, y with
    | .inl a, .inl b => (cycleGraph m).Adj a b
    | .inr i, .inr j => (pathGraph n).Adj i j
    | .inl a, .inr i | .inr i, .inl a => a.val = 0 ∧ i.val = 0
  symm.symm := by
    rintro (a | i) (b | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl := by
    rintro (a | i) h
    · exact (cycleGraph m).loopless.irrefl a h
    · exact (pathGraph n).loopless.irrefl i h

/-- Lengths of native simple walks with the specified endpoints. -/
def pathLengths {m n : ℕ} (x y : Vertex m n) : Set ℕ :=
  {k | ∃ p : (tadpole m n).Walk x y, p.IsPath ∧ p.length = k}

noncomputable def detourDistance {m n : ℕ} (x y : Vertex m n) : ℕ :=
  sSup (pathLengths x y)

/-- The longer of the two cyclic offsets, with value zero on the diagonal. -/
def cycleDistance {m : ℕ} (a b : Fin m) : ℕ :=
  max (a - b).val (b - a).val

@[simp] private theorem cycleDistance_self {m : ℕ} (a : Fin m) : cycleDistance a a = 0 := by
  let : NeZero m := ⟨Nat.ne_zero_of_lt a.isLt⟩
  simp [cycleDistance]

/-- The longer arc is the cycle length minus the shorter arc. -/
theorem cycleDistance_eq_of_ne {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    let gap := (a.val - b.val) + (b.val - a.val)
    cycleDistance a b = m - min gap (m - gap) := by
  let : NeZero m := ⟨Nat.ne_zero_of_lt a.isLt⟩
  have hsum := arc_add hab
  dsimp only [cycleDistance]
  rcases le_total a.val b.val with h | h
  · have hsub := Fin.coe_sub_iff_le.mpr (show a ≤ b from h)
    omega
  · have hsub := Fin.coe_sub_iff_le.mpr (show b ≤ a from h)
    omega

private def detourFormula {m n : ℕ} : Vertex m n → Vertex m n → ℕ
  | .inl a, .inl b => cycleDistance a b
  | .inr i, .inr j => (i.val - j.val) + (j.val - i.val)
  | .inl a, .inr i | .inr i, .inl a =>
    cycleDistance a ⟨0, Nat.zero_lt_of_lt a.isLt⟩ + (i.val + 1)

private def cycleEmbedding (m n : ℕ) : cycleGraph m ↪g tadpole m n where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

private def tailVertex {m n : ℕ} [NeZero m] : Fin (n + 1) → Vertex m n :=
  Fin.cases (.inl 0) Sum.inr

@[simp] private theorem tailVertex_zero {m n : ℕ} [NeZero m] :
    tailVertex (0 : Fin (n + 1)) = (Sum.inl 0 : Vertex m n) := rfl

@[simp] private theorem tailVertex_succ {m n : ℕ} [NeZero m] (i : Fin n) :
    tailVertex i.succ = (Sum.inr i : Vertex m n) := rfl

private def tailEmbedding (m n : ℕ) [NeZero m] : pathGraph (n + 1) ↪g tadpole m n where
  toFun := tailVertex
  inj' := by
    intro i j
    induction i using Fin.cases <;> induction j using Fin.cases <;> simp
  map_rel_iff' := by
    intro i j
    change (tadpole m n).Adj (tailVertex i) (tailVertex j) ↔ (pathGraph (n + 1)).Adj i j
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact iff_of_false ((tadpole m n).loopless.irrefl _) ((pathGraph (n + 1)).loopless.irrefl _)
    · simp only [tailVertex_zero, tailVertex_succ, pathGraph_adj, Fin.val_zero, Fin.val_succ]
      change (0 = 0 ∧ _ = 0) ↔ _
      omega
    · simp only [tailVertex_zero, tailVertex_succ, pathGraph_adj, Fin.val_zero, Fin.val_succ]
      change (0 = 0 ∧ _ = 0) ↔ _
      omega
    · simp only [tailVertex_succ]
      change (pathGraph n).Adj _ _ ↔ (pathGraph (n + 1)).Adj _ _
      simp only [pathGraph_adj, Fin.val_succ]
      omega

private theorem cycle_cut {m n : ℕ} [NeZero m] {x y : Vertex m n}
    (h : (tadpole m n).Adj x y) (hx : x ∈ Set.range (cycleEmbedding m n))
    (hy : y ∉ Set.range (cycleEmbedding m n)) :
    x = Sum.inl 0 := by
  obtain ⟨a, rfl⟩ := hx
  rcases y with b | i
  · exact (hy ⟨b, rfl⟩).elim
  · exact congrArg Sum.inl (Fin.ext h.1)

private theorem tail_cut {m n : ℕ} [NeZero m] {x y : Vertex m n}
    (h : (tadpole m n).Adj x y) (hx : x ∈ Set.range (tailEmbedding m n))
    (hy : y ∉ Set.range (tailEmbedding m n)) :
    x = Sum.inl 0 := by
  obtain ⟨k, rfl⟩ := hx
  rcases y with b | i
  · induction k using Fin.cases with
    | zero => rfl
    | succ j =>
      have hb : b = 0 := Fin.ext h.1
      exact (hy ⟨0, congrArg Sum.inl hb.symm⟩).elim
  · exact (hy ⟨i.succ, rfl⟩).elim

private theorem cycle_support {m n : ℕ} [NeZero m] {a b : Fin m}
    {p : (tadpole m n).Walk (.inl a) (.inl b)} (hp : p.IsPath) :
    ∀ v ∈ p.support, v ∈ Set.range (cycleEmbedding m n) :=
  support_on_side (P := (· ∈ Set.range (cycleEmbedding m n))) (s := Sum.inl 0)
    ⟨0, rfl⟩ (fun {_ _} h hx hy => Or.inl (cycle_cut h hx hy)) hp ⟨a, rfl⟩ ⟨b, rfl⟩

private theorem tail_support {m n : ℕ} [NeZero m] {x y : Vertex m n}
    {p : (tadpole m n).Walk x y} (hp : p.IsPath)
    (hx : x ∈ Set.range (tailEmbedding m n)) (hy : y ∈ Set.range (tailEmbedding m n)) :
    ∀ v ∈ p.support, v ∈ Set.range (tailEmbedding m n) :=
  support_on_side (P := (· ∈ Set.range (tailEmbedding m n))) (s := Sum.inl 0)
    ⟨0, rfl⟩ (fun {_ _} h hx hy => Or.inl (tail_cut h hx hy)) hp hx hy

private theorem lengths_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) {x y : V}
    (hside : ∀ (p : H.Walk (e x) (e y)), p.IsPath → ∀ v ∈ p.support, v ∈ Set.range e) :
    {k | ∃ p : H.Walk (e x) (e y), p.IsPath ∧ p.length = k} =
    {k | ∃ q : G.Walk x y, q.IsPath ∧ q.length = k} := by
  ext k
  constructor
  · rintro ⟨p, hp, rfl⟩
    let q := p.induce (Set.range e) (hside p hp)
    have hqMap : q.map (Embedding.induce _).toHom = p := Walk.map_induce _ _
    have hq : q.IsPath := (hqMap.symm ▸ hp : (q.map (Embedding.induce _).toHom).IsPath).of_map
    have hlen : q.length = p.length :=
      (Walk.length_map (Embedding.induce _).toHom q).symm.trans (congrArg Walk.length hqMap)
    let f := e.isoInduceRange.symm
    have hx : f ⟨e x, hside p hp _ p.start_mem_support⟩ = x :=
      Equiv.ofInjective_symm_apply e.injective x
    have hy : f ⟨e y, hside p hp _ p.end_mem_support⟩ = y :=
      Equiv.ofInjective_symm_apply e.injective y
    exact ⟨(q.map f.toHom).copy hx hy, by simpa only [Walk.isPath_copy] using hq.map f.injective,
      by simpa only [Walk.length_copy, Walk.length_map] using hlen⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.map e.toHom, hq.map e.injective, Walk.length_map _ _⟩

private theorem cycle_isGreatest {m : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    IsGreatest {k | ∃ p : (cycleGraph m).Walk a b, p.IsPath ∧ p.length = k}
      (cycleDistance a b) := by
  by_cases hab : a = b
  · subst b
    rw [cycleDistance_self]
    refine ⟨⟨Walk.nil, Walk.IsPath.nil, rfl⟩, ?_⟩
    rintro k ⟨p, hp, rfl⟩
    simp [(Walk.isPath_iff_nil.mp hp).eq_nil]
  · have h := Sunlet.sunlet_isGreatest_pathLength_of_index_ne hm hab 0 0
    change IsGreatest _ (cycleDistance a b + 0 + 0) at h
    simp only [Nat.add_zero] at h
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp, hlen⟩ := h.1
      obtain ⟨q, hq, hqLen, _⟩ := cycle_of_core_path p hp rfl rfl
      exact ⟨q, hq, hqLen.trans hlen⟩
    · rintro k ⟨p, hp, rfl⟩
      exact h.2 ⟨p.map (cycleCore m), hp.map (fun _ _ h => congrArg Prod.fst h),
        Walk.length_map _ _⟩

private theorem cycle_paths {m n : ℕ} (hm : 3 ≤ m) (a b : Fin m) :
    IsGreatest (pathLengths (n := n) (.inl a) (.inl b)) (cycleDistance a b) := by
  let : NeZero m := ⟨by omega⟩
  have h := cycle_isGreatest hm a b
  rw [← lengths_of_embedding (cycleEmbedding m n) (x := a) (y := b)
    (fun _ hp => cycle_support hp)] at h
  exact h

private def lollipopPathIso (n : ℕ) : pathGraph (n + 1) ≃g Lollipop.lollipop 0 n where
  toEquiv := finCongr (by rw [Nat.zero_add])
  map_rel_iff' := by
    intro i j
    change ((finCongr _ i ≠ finCongr _ j) ∧
      ((i.val ≤ 0 ∧ j.val ≤ 0) ∨
        (0 ≤ i.val ∧ 0 ≤ j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))) ↔
      (pathGraph (n + 1)).Adj i j
    rw [pathGraph_adj]
    simp only [ne_eq, (finCongr _).injective.eq_iff, Fin.ext_iff]
    omega

private theorem line_isGreatest {n : ℕ} (i j : Fin (n + 1)) :
    IsGreatest {k | ∃ p : (pathGraph (n + 1)).Walk i j, p.IsPath ∧ p.length = k}
      ((i.val - j.val) + (j.val - i.val)) := by
  let e := (lollipopPathIso n).toEmbedding
  have h := isGreatest_pathLengths (d := 0) (n := n) (e i) (e j)
  have hformula : Lollipop.detourFormula (d := 0) (n := n) (e i) (e j) =
      (i.val - j.val) + (j.val - i.val) := by
    have hi : (e i).val = i.val := rfl
    have hj : (e j).val = j.val := rfl
    simp only [Lollipop.detourFormula, hi, hj, not_lt_zero, or_self, ite_false]
    split
    · rename_i hij
      rw [e.injective hij, Nat.sub_self, Nat.add_zero]
    · rfl
  rw [hformula] at h
  unfold Lollipop.pathLengths at h
  rw [lengths_of_embedding e (fun _ _ v _ => ⟨(lollipopPathIso n).symm v,
    (lollipopPathIso n).apply_symm_apply v⟩)] at h
  exact h

private theorem tail_paths {m n : ℕ} [NeZero m] (i j : Fin (n + 1)) :
    IsGreatest (pathLengths (tailVertex (m := m) i) (tailVertex (m := m) j))
      ((i.val - j.val) + (j.val - i.val)) := by
  have h := line_isGreatest i j
  rw [← lengths_of_embedding (tailEmbedding m n) (x := i) (y := j)
    (fun _ hp => tail_support hp ⟨i, rfl⟩ ⟨j, rfl⟩)] at h
  exact h

private theorem attachment_mem {m n : ℕ} [NeZero m] {a : Fin m} {i : Fin n}
    (p : (tadpole m n).Walk (.inl a) (.inr i)) : Sum.inl 0 ∈ p.support := by
  let S := Set.range (cycleEmbedding m n)
  have hi : (Sum.inr i : Vertex m n) ∉ S := by
    rintro ⟨b, hb⟩
    cases hb
  obtain ⟨d, hd, hfst, hsnd⟩ := p.exists_boundary_dart S ⟨a, rfl⟩ hi
  rw [← cycle_cut d.adj hfst hsnd]
  exact p.dart_fst_mem_support_of_mem_darts hd

private theorem range_intersection {m n : ℕ} [NeZero m] {v : Vertex m n}
    (hc : v ∈ Set.range (cycleEmbedding m n)) (ht : v ∈ Set.range (tailEmbedding m n)) :
    v = Sum.inl 0 := by
  obtain ⟨a, rfl⟩ := hc
  obtain ⟨i, hi⟩ := ht
  induction i using Fin.cases with
  | zero => exact hi.symm
  | succ j => cases hi

private theorem mixed_paths {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (a : Fin m) (i : Fin n) :
    IsGreatest (pathLengths (.inl a) (.inr i)) (cycleDistance a 0 + (i.val + 1)) := by
  have hc := cycle_paths (n := n) hm a 0
  have ht : IsGreatest (pathLengths (m := m) (.inl 0) (.inr i)) (i.val + 1) := by
    simpa using tail_paths (m := m) (0 : Fin (n + 1)) i.succ
  constructor
  · obtain ⟨p, hp, hlen⟩ := hc.1
    obtain ⟨q, hq, hqLen⟩ := ht.1
    have hjoin : (p.append q).IsPath :=
      append_path hp hq (fun z hz hz' => range_intersection (cycle_support hp z hz)
        (tail_support hq ⟨0, rfl⟩ ⟨i.succ, rfl⟩ z hz'))
    exact ⟨p.append q, hjoin, by rw [Walk.length_append, hlen, hqLen]⟩
  · classical
    rintro k ⟨p, hp, rfl⟩
    have hs := attachment_mem p
    have hpre := hc.2 ⟨p.takeUntil (.inl 0) hs, hp.takeUntil hs, rfl⟩
    have hpost := ht.2 ⟨p.dropUntil (.inl 0) hs, hp.dropUntil hs, rfl⟩
    have hlen := congrArg Walk.length (p.take_spec hs)
    rw [Walk.length_append] at hlen
    exact hlen.symm.trans_le (Nat.add_le_add hpre hpost)

private theorem pathLengths_comm {m n : ℕ} (x y : Vertex m n) :
    pathLengths x y = pathLengths y x := by
  ext k
  constructor <;> rintro ⟨p, hp, rfl⟩ <;> exact ⟨p.reverse, hp.reverse, p.length_reverse⟩

/-- Every case of the detour formula is attained by a simple path and bounds all such paths. -/
private theorem isGreatest_pathLengths_formula {m n : ℕ} (hm : 3 ≤ m) (x y : Vertex m n) :
    IsGreatest (pathLengths x y) (detourFormula x y) := by
  let : NeZero m := ⟨by omega⟩
  rcases x with a | i <;> rcases y with b | j
  · exact cycle_paths hm a b
  · exact mixed_paths hm a j
  · rw [pathLengths_comm]
    exact mixed_paths hm b i
  · simpa [detourFormula, Nat.succ_sub_succ_eq_sub] using tail_paths (m := m) i.succ j.succ

private theorem detourDistance_eq_formula {m n : ℕ} (hm : 3 ≤ m) (x y : Vertex m n) :
    detourDistance x y = detourFormula x y :=
  (isGreatest_pathLengths_formula hm x y).csSup_eq

end AlsinaiAhmed.Tadpole

namespace AlsinaiAhmed.Tadpole

open Lollipop (Feasible feasible_progression midpoint_collision_iff)

/-- Definition 1.1 of Alsinai and Ahmed for the native tadpole. -/
def IsDDD {m n : ℕ} (S : Finset (Vertex m n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      detourDistance w u ≠ detourDistance w v

/-- Orders of detour different-distance sets maximal under inclusion. -/
def maximalOrders (m n : ℕ) : Set ℕ :=
  {r | ∃ S : Finset (Vertex m n), Maximal IsDDD S ∧ S.card = r}

/-- Every observer tying two distinct members belongs to the finset. -/
private def TieClosed {m n : ℕ} (S : Finset (Vertex m n)) : Prop :=
  ∀ w, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    detourDistance w u = detourDistance w v → w ∈ S

private theorem isDDD_iff_tieClosed {m n : ℕ} (S : Finset (Vertex m n)) :
    IsDDD S ↔ S.Nonempty ∧ S ≠ Finset.univ ∧ TieClosed S := by
  constructor
  · rintro ⟨hne, hproper, hdist⟩
    refine ⟨hne, hproper, ?_⟩
    intro w u hu v hv huv htie
    by_contra hw
    exact hdist w hw u hu v hv huv htie
  · rintro ⟨hne, hproper, hclosed⟩
    exact ⟨hne, hproper, fun w hw u hu v hv huv htie => hw (hclosed w u hu v hv huv htie)⟩

/-- The detour distance from the cycle attachment to the cycle vertex. -/
def cycleDepth {m : ℕ} (u : Fin m) : ℕ :=
  cycleDistance ⟨0, Nat.zero_lt_of_lt u.isLt⟩ u

/-- The positive height of a tail label above the attachment. -/
def tailHeight {n : ℕ} (i : Fin n) : ℕ := i.val + 1

private theorem cycleDistance_to_attachment {m : ℕ} (u : Fin m) :
    cycleDistance u ⟨0, Nat.zero_lt_of_lt u.isLt⟩ = cycleDepth u := by
  unfold cycleDepth cycleDistance
  exact max_comm _ _

/-- Distinct cycle vertices tie exactly at their midpoints modulo the cycle length. -/
theorem cycleDistance_eq_iff_add_eq {m : ℕ} [NeZero m] {x u v : Fin m} (huv : u ≠ v) :
    cycleDistance x u = cycleDistance x v ↔ x + x = u + v := by
  have max_eq_one (a b : ℕ) : max a b = a ∨ max a b = b := by
    rcases le_total a b with hab | hba
    · exact Or.inr (max_eq_right hab)
    · exact Or.inl (max_eq_left hba)
  unfold cycleDistance
  constructor
  · intro h
    rcases max_eq_one (x - u).val (u - x).val with hu | hu <;>
      rcases max_eq_one (x - v).val (v - x).val with hv | hv
    · have he : x - u = x - v := Fin.ext (hu.symm.trans (h.trans hv))
      exact (huv (sub_right_inj.mp he)).elim
    · have he : x - u = v - x := Fin.ext (hu.symm.trans (h.trans hv))
      simpa only [add_comm v u] using (sub_eq_sub_iff_add_eq_add.mp he)
    · have he : u - x = x - v := Fin.ext (hu.symm.trans (h.trans hv))
      exact (sub_eq_sub_iff_add_eq_add.mp he).symm
    · have he : u - x = v - x := Fin.ext (hu.symm.trans (h.trans hv))
      exact (huv (sub_left_inj.mp he)).elim
  · intro h
    have hxu : x - u = v - x :=
      sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm v u] using h)
    have hux : u - x = x - v := sub_eq_sub_iff_add_eq_add.mpr h.symm
    rw [hxu, hux]
    exact max_comm _ _

private theorem cycle_observer_ties_cycle_pair_iff {m n : ℕ} (hm : 3 ≤ m)
    {x u v : Fin m} (huv : u ≠ v) :
    detourDistance (n := n) (.inl x) (.inl u) =
      detourDistance (n := n) (.inl x) (.inl v) ↔
      x + x = u + v := by
  let : NeZero m := ⟨by omega⟩
  simpa only [detourDistance_eq_formula hm, detourFormula] using
    (cycleDistance_eq_iff_add_eq (x := x) huv)

private theorem tail_observer_ties_cycle_pair_iff {m n : ℕ} (hm : 3 ≤ m)
    (k : Fin n) (u v : Fin m) :
    detourDistance (.inr k) (.inl u) = detourDistance (.inr k) (.inl v) ↔
      cycleDepth u = cycleDepth v := by
  simp only [detourDistance_eq_formula hm, detourFormula, cycleDistance_to_attachment,
    Nat.add_right_cancel_iff]

private theorem cycle_observer_distinguishes_tail_pair {m n : ℕ} (hm : 3 ≤ m)
    (x : Fin m) {i j : Fin n} (hij : i ≠ j) :
    detourDistance (.inl x) (.inr i) ≠ detourDistance (.inl x) (.inr j) := by
  simp only [detourDistance_eq_formula hm, detourFormula]
  intro h
  exact hij (Fin.ext (by omega))

private theorem tail_observer_ties_tail_pair_iff {m n : ℕ} (hm : 3 ≤ m)
    (k : Fin n) {i j : Fin n} (hij : i ≠ j) :
    detourDistance (m := m) (.inr k) (.inr i) =
      detourDistance (m := m) (.inr k) (.inr j) ↔
      2 * tailHeight k = tailHeight i + tailHeight j := by
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  simp only [detourDistance_eq_formula hm, detourFormula, tailHeight]
  rw [Nat.add_comm (k.val - i.val) (i.val - k.val),
    Nat.add_comm (k.val - j.val) (j.val - k.val), midpoint_collision_iff i.val j.val k.val hval]
  omega

private theorem cycle_observer_ties_mixed_pair_iff {m n : ℕ} (hm : 3 ≤ m)
    (x u : Fin m) (i : Fin n) :
    detourDistance (n := n) (.inl x) (.inl u) = detourDistance (.inl x) (.inr i) ↔
      cycleDistance x u = cycleDepth x + tailHeight i := by
  simp only [detourDistance_eq_formula hm, detourFormula, cycleDistance_to_attachment,
    tailHeight]

/-- A tail observer at height j ties a mixed pair exactly at tail height D(0,u) + 2*j. -/
private theorem tail_observer_ties_mixed_pair_iff {m n : ℕ} (hm : 3 ≤ m)
    (u : Fin m) (i j : Fin n) :
    detourDistance (.inr j) (.inl u) = detourDistance (m := m) (.inr j) (.inr i) ↔
      tailHeight i = cycleDepth u + 2 * tailHeight j := by
  simp only [detourDistance_eq_formula hm, detourFormula, cycleDistance_to_attachment,
    tailHeight]
  omega

/-- Every integral midpoint of selected positive tail heights is selected. -/
def TailMidpointClosed {n : ℕ} (T : Finset (Fin n)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ k : Fin n, 2 * tailHeight k = tailHeight i + tailHeight j → k ∈ T

/-- Closure under the five possible observer ties, expressed in the two finsets of labels. -/
structure ObserverConditions {m n : ℕ} (C : Finset (Fin m)) (T : Finset (Fin n)) : Prop where
  cycle_pair_cycle : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∀ x : Fin m, x + x = u + v → x ∈ C
  cycle_pair_tail : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → cycleDepth u = cycleDepth v →
    ∀ k : Fin n, k ∈ T
  tail_midpoint : TailMidpointClosed T
  mixed_pair_cycle : ∀ u ∈ C, ∀ i ∈ T, ∀ x : Fin m,
    cycleDistance x u = cycleDepth x + tailHeight i → x ∈ C
  mixed_pair_tail : ∀ u ∈ C, ∀ i ∈ T, ∀ j : Fin n,
    tailHeight i = cycleDepth u + 2 * tailHeight j → j ∈ T

private theorem tieClosed_iff_observerConditions {m n : ℕ} (hm : 3 ≤ m)
    (S : Finset (Vertex m n)) : TieClosed S ↔ ObserverConditions S.toLeft S.toRight := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv x he
      exact Finset.mem_toLeft.mpr (h (.inl x)
        (.inl u) (Finset.mem_toLeft.mp hu) (.inl v) (Finset.mem_toLeft.mp hv)
        (fun e => huv (Sum.inl.inj e)) ((cycle_observer_ties_cycle_pair_iff hm huv).mpr he))
    · intro u hu v hv huv he k
      exact Finset.mem_toRight.mpr (h (.inr k)
        (.inl u) (Finset.mem_toLeft.mp hu) (.inl v) (Finset.mem_toLeft.mp hv)
        (fun e => huv (Sum.inl.inj e)) ((tail_observer_ties_cycle_pair_iff hm k u v).mpr he))
    · intro i hi j hj k he
      by_cases hij : i = j
      · subst j
        have hk : k = i := Fin.ext (by dsimp [tailHeight] at he; omega)
        exact hk.symm ▸ hi
      · exact Finset.mem_toRight.mpr (h (.inr k)
          (.inr i) (Finset.mem_toRight.mp hi) (.inr j) (Finset.mem_toRight.mp hj)
          (fun e => hij (Sum.inr.inj e)) ((tail_observer_ties_tail_pair_iff hm k hij).mpr he))
    · intro u hu i hi x he
      exact Finset.mem_toLeft.mpr (h (.inl x)
        (.inl u) (Finset.mem_toLeft.mp hu) (.inr i) (Finset.mem_toRight.mp hi)
        (by simp) ((cycle_observer_ties_mixed_pair_iff hm x u i).mpr he))
    · intro u hu i hi j he
      exact Finset.mem_toRight.mpr (h (.inr j)
        (.inl u) (Finset.mem_toLeft.mp hu) (.inr i) (Finset.mem_toRight.mp hi)
        (by simp) ((tail_observer_ties_mixed_pair_iff hm u i j).mpr he))
  · intro h w u hu v hv huv htie
    rcases w with x | k <;> rcases u with u | i <;> rcases v with v | j
    · have huv' : u ≠ v := fun e => huv (congrArg Sum.inl e)
      exact Finset.mem_toLeft.mp (h.cycle_pair_cycle
        u (Finset.mem_toLeft.mpr hu) v (Finset.mem_toLeft.mpr hv) huv' x
        ((cycle_observer_ties_cycle_pair_iff hm huv').mp htie))
    · exact Finset.mem_toLeft.mp (h.mixed_pair_cycle
        u (Finset.mem_toLeft.mpr hu) j (Finset.mem_toRight.mpr hv) x
        ((cycle_observer_ties_mixed_pair_iff hm x u j).mp htie))
    · exact Finset.mem_toLeft.mp (h.mixed_pair_cycle
        v (Finset.mem_toLeft.mpr hv) i (Finset.mem_toRight.mpr hu) x
        ((cycle_observer_ties_mixed_pair_iff hm x v i).mp htie.symm))
    · have hij : i ≠ j := fun e => huv (congrArg Sum.inr e)
      exact (cycle_observer_distinguishes_tail_pair hm x hij htie).elim
    · have huv' : u ≠ v := fun e => huv (congrArg Sum.inl e)
      exact Finset.mem_toRight.mp (h.cycle_pair_tail
        u (Finset.mem_toLeft.mpr hu) v (Finset.mem_toLeft.mpr hv) huv'
        ((tail_observer_ties_cycle_pair_iff hm k u v).mp htie) k)
    · exact Finset.mem_toRight.mp (h.mixed_pair_tail
        u (Finset.mem_toLeft.mpr hu) j (Finset.mem_toRight.mpr hv) k
        ((tail_observer_ties_mixed_pair_iff hm u j k).mp htie))
    · exact Finset.mem_toRight.mp (h.mixed_pair_tail
        v (Finset.mem_toLeft.mpr hv) i (Finset.mem_toRight.mpr hu) k
        ((tail_observer_ties_mixed_pair_iff hm v i k).mp htie.symm))
    · have hij : i ≠ j := fun e => huv (congrArg Sum.inr e)
      exact Finset.mem_toRight.mp (h.tail_midpoint
        i (Finset.mem_toRight.mpr hu) j (Finset.mem_toRight.mpr hv) k
        ((tail_observer_ties_tail_pair_iff hm k hij).mp htie))

/-- A native DDD finset is exactly a nonempty proper finset satisfying the observer conditions. -/
theorem isDDD_iff_observerConditions {m n : ℕ} (hm : 3 ≤ m) (S : Finset (Vertex m n)) :
    IsDDD S ↔ S.Nonempty ∧ S ≠ Finset.univ ∧ ObserverConditions S.toLeft S.toRight := by
  rw [isDDD_iff_tieClosed, tieClosed_iff_observerConditions hm]

theorem isDDD_disjSum_iff {m n : ℕ} (hm : 3 ≤ m)
    (C : Finset (Fin m)) (T : Finset (Fin n)) :
    IsDDD (C.disjSum T) ↔
      (C.disjSum T).Nonempty ∧ C.disjSum T ≠ Finset.univ ∧ ObserverConditions C T := by
  simpa only [Finset.toLeft_disjSum, Finset.toRight_disjSum] using
    isDDD_iff_observerConditions hm (C.disjSum T)

/-- A midpoint-closed tail with at least two points is a progression with odd step. -/
theorem tail_heights_progression {n : ℕ} {T : Finset (Fin n)}
    (hmid : TailMidpointClosed T) (hsize : 2 ≤ T.card) :
    ∃ a s : ℕ, s % 2 = 1 ∧
      ∀ h : ℕ, h ∈ T.image tailHeight ↔ ∃ r < T.card, h = a + r * s := by
  let A := T.image tailHeight
  have hbounds : ∀ h ∈ A, 1 ≤ h ∧ h ≤ n := by
    intro h hh
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hh
    change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ n
    exact ⟨by omega, i.isLt⟩
  have hfeasible : Feasible (n + 1) n A := by
    refine ⟨hbounds, ?_, ?_⟩
    · intro a ha b hb h he
      obtain ⟨haPos, haBound⟩ := hbounds a ha
      obtain ⟨hbPos, hbBound⟩ := hbounds b hb
      let k : Fin n := ⟨h - 1, by omega⟩
      have hk : tailHeight k = h := by
        change h - 1 + 1 = h
        omega
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨k, hmid i hi j hj k (hk.symm ▸ he), hk⟩
    · intro h hh k he
      have hle := (hbounds h hh).2
      omega
  have hcard : A.card = T.card := Finset.card_image_of_injective T (by
    intro i j he
    change i.val + 1 = j.val + 1 at he
    exact Fin.ext (Nat.add_right_cancel he))
  have hsizeA : 2 ≤ A.card := hcard.symm ▸ hsize
  simpa only [hcard] using feasible_progression hfeasible hsizeA

end AlsinaiAhmed.Tadpole
