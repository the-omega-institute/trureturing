/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/TreeGrafting
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/TreeGrafting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relabelling and right grafting of Callan trees preserve the required tree structure. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.TreeReadouts

/-! Relabelling and right grafting of Callan trees preserve the required tree structure. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- Attach v as the last child of the root of u, keeping the labels. -/
def attachRight (u v : Tree) : Tree :=
  .node u.label (u.children ++ [v])

/-- Detach the rightmost root child and keep the two original label sets. -/
def detachRight (t : Tree) : Option (Tree × Tree) :=
  t.children.getLast?.map fun v => (.node t.label t.children.dropLast, v)

private theorem detachRight_attachRight (u v : Tree) :
    detachRight (attachRight u v) = some (u, v) := by
  cases u
  simp [detachRight, attachRight, Tree.label, Tree.children]

theorem attachRight_detachRight {t u v : Tree} (h : detachRight t = some (u, v)) :
    attachRight u v = t := by
  cases t with
  | node a cs =>
    simp only [detachRight, Tree.label, Tree.children] at h
    cases hl : cs.getLast? with
    | none => simp [hl] at h
    | some w =>
      obtain ⟨ls, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      simp [hl] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

theorem detachRight_eq_none {t : Tree} : detachRight t = none ↔ t.children = [] := by
  simp [detachRight]

theorem attachRight_labels (u v : Tree) :
    (attachRight u v).labels = u.labels ++ v.labels := by
  cases u
  simp [attachRight, Tree.label, Tree.children, Tree.labels]

theorem attachRight_leafLabels (u v : Tree) :
    (attachRight u v).leafLabels = forestLeaves u.children ++ v.leafLabels := by
  simp [attachRight, Tree.leafLabels]

private theorem attachRight_rightPath (u v : Tree) :
    (attachRight u v).rightPath = u.label :: v.rightPath := by
  simp [attachRight, Tree.rightPath_node, forestRightPath]

private theorem attachRight_heap (u v : Tree) :
    (attachRight u v).Heap ↔ u.Heap ∧ u.label < v.label ∧ v.Heap := by
  cases u
  simp only [attachRight, Tree.label, Tree.children, Tree.Heap, List.mem_append,
    List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun t ht => h t (Or.inl ht), h v (Or.inr rfl)⟩
  · rintro ⟨hu, hv⟩ t (ht | rfl)
    · exact hu t ht
    · exact hv

/-- Exact validity condition for an attachment with a fixed global labelling. -/
private theorem isCallanTree_attachRight_iff (n : Nat) (u v : Tree) :
    IsCallanTree n (attachRight u v) ↔
      (u.labels ++ v.labels).Perm (List.range (n + 1)) ∧
      (u.Heap ∧ u.label < v.label ∧ v.Heap) ∧
      (forestLeaves u.children).Pairwise (· < ·) ∧ v.leafLabels.Pairwise (· < ·) ∧
      (∀ a ∈ forestLeaves u.children, ∀ b ∈ v.leafLabels, a < b) := by
  rw [IsCallanTree, attachRight_labels, attachRight_heap, attachRight_leafLabels,
    List.pairwise_append]

theorem attachRight_root_degree (u v : Tree) :
    (attachRight u v).children.length = u.children.length + 1 := by
  simp [attachRight, Tree.children]

theorem attachRight_leafCount (u v : Tree) :
    (attachRight u v).leafLabels.length =
      (forestLeaves u.children).length + v.leafLabels.length := by
  simp [attachRight_leafLabels]

theorem attachRight_lastDepth (u v : Tree) :
    (attachRight u v).lastDepth = v.lastDepth + 1 := by
  rw [Tree.lastDepth, Tree.lastDepth, attachRight_rightPath]
  cases v
  simp [Tree.rightPath_node]

theorem attachRight_lastParent (u v : Tree) :
    (attachRight u v).lastParent = some (v.lastParent.getD u.label) := by
  rw [Tree.lastParent, Tree.lastParent, attachRight_rightPath]
  cases v with
  | node a cs =>
    rw [Tree.rightPath_node]
    cases h : forestRightPath cs with
    | nil => rfl
    | cons b bs =>
      rw [List.dropLast_cons_cons, List.getLast?_cons]

/-- Change vertex labels while retaining the entire ordered shape. -/
def Tree.relabel (f : Nat → Nat) : Tree → Tree
  | .node a cs => .node (f a) (cs.map (Tree.relabel f))

theorem Tree.labels_relabel (f : Nat → Nat) (t : Tree) :
    (t.relabel f).labels = t.labels.map f := by
  cases t with
  | node a cs =>
    simp only [Tree.relabel, Tree.labels, List.flatMap_map, List.map_cons, List.map_flatMap]
    exact congrArg (List.cons (f a)) (List.flatMap_congr fun c hc => c.labels_relabel f)
termination_by sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp only [Tree.node.sizeOf_spec]; omega)

theorem Tree.leafLabels_relabel (f : Nat → Nat) (t : Tree) :
    (t.relabel f).leafLabels = t.leafLabels.map f := by
  cases t with
  | node a cs =>
    simp only [Tree.relabel, Tree.leafLabels, List.isEmpty_map]
    by_cases h : cs.isEmpty
    · simp [h]
    · simp only [h, Bool.false_eq_true, ite_false, List.flatMap_map, List.map_flatMap]
      exact List.flatMap_congr fun c hc => c.leafLabels_relabel f
termination_by sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp only [Tree.node.sizeOf_spec]; omega)

theorem Tree.relabel_comp (f g : Nat → Nat) (t : Tree) :
    (t.relabel f).relabel g = t.relabel (g ∘ f) := by
  cases t with
  | node a cs =>
    simp only [Tree.relabel, Function.comp_apply, List.map_map, Tree.node.injEq, true_and]
    exact List.map_congr_left (fun c hc => c.relabel_comp f g)
termination_by sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by simp only [Tree.node.sizeOf_spec]; omega)

theorem Tree.relabel_eq_of_eqOn (f : Nat → Nat) (t : Tree)
    (hf : ∀ a ∈ t.labels, f a = a) : t.relabel f = t := by
  cases t with
  | node a cs =>
    simp only [Tree.relabel, Tree.labels] at hf ⊢
    rw [Tree.node.injEq]
    refine ⟨hf a (by simp), ?_⟩
    conv_rhs => rw [← List.map_id cs]
    apply List.map_congr_left
    intro c hc
    exact c.relabel_eq_of_eqOn f (fun b hb =>
      hf b (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩)))
termination_by sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by subst_vars; simp only [Tree.node.sizeOf_spec]; omega)

theorem Tree.relabel_heap (f : Nat → Nat) (t : Tree)
    (hf : ∀ a ∈ t.labels, ∀ b ∈ t.labels, a < b → f a < f b) (ht : t.Heap) :
    (t.relabel f).Heap := by
  cases t with
  | node a cs =>
    simp only [Tree.relabel, Tree.Heap, List.mem_map] at ht ⊢
    intro t' hm
    obtain ⟨c, hc, rfl⟩ := hm
    have hc' : ∀ b ∈ c.labels, b ∈ (Tree.node a cs).labels := by
      intro b hb
      rw [Tree.labels]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩)
    have ha : a ∈ (Tree.node a cs).labels := (Tree.node a cs).label_mem_labels
    refine ⟨?_, c.relabel_heap f (fun a ha b hb hab => hf a (hc' a ha) b (hc' b hb) hab) (ht c hc).2⟩
    have hl : (c.relabel f).label = f c.label := by cases c; simp [Tree.relabel, Tree.label]
    rw [hl]
    exact hf a ha c.label (hc' _ c.label_mem_labels) (ht c hc).1
termination_by sizeOf t
decreasing_by
  exact Nat.lt_trans (List.sizeOf_lt_of_mem hc) (by subst_vars; simp only [Tree.node.sizeOf_spec]; omega)

theorem Tree.relabel_leaves_increasing (f : Nat → Nat) (t : Tree)
    (hf : ∀ a ∈ t.labels, ∀ b ∈ t.labels, a < b → f a < f b)
    (ht : t.leafLabels.Pairwise (· < ·)) : (t.relabel f).leafLabels.Pairwise (· < ·) := by
  rw [Tree.leafLabels_relabel, List.pairwise_map]
  exact ht.imp_of_mem (fun ha hb hab =>
    hf _ (t.mem_labels_of_mem_leafLabels ha) _ (t.mem_labels_of_mem_leafLabels hb) hab)

theorem Tree.firstLeaf_ge_iff (t : Tree) (ht : t.leafLabels.Pairwise (· < ·)) (h : Nat) :
    h ≤ t.firstLeaf ↔ ∀ b ∈ t.leafLabels, h ≤ b := by
  obtain ⟨a, rest, he⟩ := List.exists_cons_of_ne_nil t.leafLabels_ne_nil
  rw [Tree.firstLeaf, he, List.head?_cons, Option.getD_some]
  rw [he, List.pairwise_cons] at ht
  constructor
  · intro ha b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact Nat.le_trans ha (Nat.le_of_lt (ht.1 _ hb))
  · exact fun hh => hh a (by simp)

theorem attachRight_firstLeaf (u v : Tree) :
    (attachRight u v).firstLeaf = if u.children = [] then v.firstLeaf else u.firstLeaf := by
  rw [Tree.firstLeaf, attachRight_leafLabels]
  cases u with
  | node a cs =>
    change ((forestLeaves cs ++ v.leafLabels).head?).getD 0 =
      if cs = [] then v.firstLeaf else (Tree.node a cs).firstLeaf
    cases cs with
    | nil => rfl
    | cons c cs =>
      have hn : forestLeaves (c :: cs) ≠ [] := by
        exact fun h => List.cons_ne_nil _ _ (forestLeaves_eq_nil.mp h)
      obtain ⟨b, ls, he⟩ := List.exists_cons_of_ne_nil hn
      simp [Tree.firstLeaf, Tree.leafLabels, he]

/-- A prescribed label set, with the same edge and leaf orders as a Callan tree. -/
def IsTreeOn (labels : List Nat) (t : Tree) : Prop :=
  t.labels.Perm labels ∧ t.Heap ∧ t.leafLabels.Pairwise (· < ·)

abbrev TreesOn (labels : List Nat) := {t : Tree // IsTreeOn labels t}

def ProductFactors (r l : List Nat) (uv : Tree × Tree) : Prop :=
  IsTreeOn (0 :: r) uv.1 ∧ IsTreeOn l uv.2 ∧
    ∀ a ∈ forestLeaves uv.1.children, ∀ b ∈ uv.2.leafLabels, a < b

def ProductTree (n : Nat) (r l : List Nat) (t : Tree) : Prop :=
  IsCallanTree n t ∧ ∃ u v, detachRight t = some (u, v) ∧
    u.labels.Perm (0 :: r) ∧ v.labels.Perm l

private theorem productFactors_attachRight {n : Nat} {r l : List Nat}
    (hp : ((0 :: r) ++ l).Perm (List.range (n + 1)))
    {u v : Tree} (hf : ProductFactors r l (u, v)) :
    ProductTree n r l (attachRight u v) := by
  rcases hf with ⟨⟨hu, hheapU, hleafU⟩, ⟨hv, hheapV, hleafV⟩, hcross⟩
  have hu0 : u.label = 0 :=
    Nat.eq_zero_of_le_zero (u.label_le_of_mem hheapU (hu.mem_iff.mpr (by simp)))
  have hv0 : 0 < v.label := by
    have nd := hp.nodup_iff.mpr List.nodup_range
    rw [List.cons_append, List.nodup_cons] at nd
    have hm := hv.mem_iff.mp v.label_mem_labels
    by_contra he
    have hzero : v.label = 0 := by omega
    exact nd.1 (List.mem_append_right _ (hzero ▸ hm))
  have hlu : (forestLeaves u.children).Pairwise (· < ·) := by
    cases u with
    | node a cs =>
      cases cs with
      | nil => exact .nil
      | cons c cs => simpa [Tree.leafLabels, Tree.children] using hleafU
  refine ⟨(isCallanTree_attachRight_iff n u v).mpr
    ⟨(hu.append hv).trans hp, ⟨hheapU, hu0 ▸ hv0, hheapV⟩, hlu, hleafV, hcross⟩, ?_⟩
  exact ⟨u, v, detachRight_attachRight u v, hu, hv⟩

private theorem ProductTree.factors {n : Nat} {r l : List Nat} {t u v : Tree}
    (ht : ProductTree n r l t) (hd : detachRight t = some (u, v)) :
    ProductFactors r l (u, v) := by
  obtain ⟨u', v', hd', hu, hv⟩ := ht.2
  have he : (u, v) = (u', v') := Option.some.inj (hd.symm.trans hd')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have ha := ht.1
  rw [← attachRight_detachRight hd] at ha
  have hs := (isCallanTree_attachRight_iff n _ _).mp ha
  refine ⟨⟨hu, hs.2.1.1, ?_⟩, ⟨hv, hs.2.1.2.2, hs.2.2.2.1⟩, hs.2.2.2.2⟩
  cases u with
  | node a cs =>
    cases cs with
    | nil => simp [Tree.leafLabels]
    | cons c cs => simpa [Tree.leafLabels, Tree.children] using hs.2.2.1

/-- The label-preserving product for a fixed partition of the global labels. -/
def labelledProductEquiv (n : Nat) (r l : List Nat)
    (hp : ((0 :: r) ++ l).Perm (List.range (n + 1))) :
    {uv : Tree × Tree // ProductFactors r l uv} ≃ {t : Tree // ProductTree n r l t} where
  toFun uv := ⟨attachRight uv.1.1 uv.1.2, productFactors_attachRight hp uv.2⟩
  invFun t := ⟨(detachRight t.1).getD default, by
    obtain ⟨u, v, hd, _, _⟩ := t.2.2
    rw [hd, Option.getD_some]
    exact t.2.factors hd⟩
  left_inv uv := by
    apply Subtype.ext
    change (detachRight (attachRight uv.1.1 uv.1.2)).getD default = uv.1
    rw [detachRight_attachRight, Option.getD_some]
  right_inv t := by
    apply Subtype.ext
    obtain ⟨u, v, hd, _, _⟩ := t.2.2
    change attachRight ((detachRight t.1).getD default).1
      ((detachRight t.1).getD default).2 = t.1
    rw [hd, Option.getD_some]
    exact attachRight_detachRight hd

end D5.S3.Combinatorics.Permutation.LinFu.Callan
