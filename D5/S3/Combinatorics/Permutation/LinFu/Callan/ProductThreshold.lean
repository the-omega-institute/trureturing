/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/ProductThreshold
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/ProductThreshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Thresholds in a grafted tree reduce to ranks in its two label sets. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.LabelRanks

/-! Thresholds in a grafted tree reduce to ranks in its two label sets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

theorem Tree.forestLeaves_children_of_ne_nil (t : Tree) (ht : t.children ≠ []) :
    forestLeaves t.children = t.leafLabels := by
  cases t with
  | node a cs =>
    have hc : ¬ cs.isEmpty = true := fun h => ht (List.isEmpty_iff.mp h)
    simp [Tree.children, Tree.leafLabels, hc]

theorem IsCallanTree.children_ne_nil {n : Nat} {t : Tree}
    (ht : IsCallanTree n t) (hn : 0 < n) : t.children ≠ [] := by
  intro h
  have hl := ht.1.length_eq
  cases t
  simp only [Tree.children] at h
  simp [Tree.labels, h] at hl
  omega

private theorem IsCallanTree.firstLeaf_pos {n : Nat} {t : Tree}
    (ht : IsCallanTree n t) (hn : 0 < n) : 0 < t.firstLeaf := by
  let x := treeToStream (⟨t, ht⟩ : Trees n)
  have he := congrArg Subtype.val ((streamTreeEquiv n).apply_symm_apply ⟨t, ht⟩)
  change (streamToTree x).1 = t at he
  have hx : x.1.ops ≠ [] := by
    intro he
    have hlen := x.2.2
    simp [he] at hlen
    omega
  rw [← he, streamToTree_firstLeaf]
  exact (firstLeaf_bounds x.2.1 hx).1

theorem relabelEquiv_children_ne_nil {n : Nat} {labels : List Nat}
    {hlen : labels.length = n + 1} {hs : labels.Pairwise (· < ·)}
    (t : Trees n) (hn : 0 < n) : (relabelEquiv n labels hlen hs t).1.children ≠ [] := by
  have ht := t.2.children_ne_nil hn
  change (t.1.relabel (labelAt labels)).children ≠ []
  cases ht' : t.1 with
  | node a cs =>
    rw [ht'] at ht
    simpa [ht', Tree.children, Tree.relabel] using ht

private theorem crossLeaves_iff {u v : Tree} {m : Nat}
    (hu : u.children ≠ []) (hsu : u.leafLabels.Pairwise (· < ·))
    (hsv : v.leafLabels.Pairwise (· < ·)) (hm : u.leafLabels.getLast? = some m) :
    (∀ a ∈ forestLeaves u.children, ∀ b ∈ v.leafLabels, a < b) ↔ m < v.firstLeaf := by
  rw [u.forestLeaves_children_of_ne_nil hu]
  constructor
  · intro h
    exact h m (List.mem_of_getLast? hm) _ v.firstLeaf_mem
  · intro h a ha b hb
    have hmin := (v.firstLeaf_ge_iff hsv v.firstLeaf).mp (Nat.le_refl _) b hb
    obtain ⟨pre, hp⟩ := List.getLast?_eq_some_iff.mp hm
    rw [hp, List.pairwise_append] at hsu
    rw [hp, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact Nat.lt_of_lt_of_le (Nat.lt_trans (hsu.2.2 _ ha _ (by simp)) h) hmin
    · exact Nat.lt_of_lt_of_le h hmin

/-- The cross-subtree leaf test in terms of the cut in the left factor's labels. -/
private theorem rankedProduct_cross_iff {m k : Nat} {right low high : List Nat}
    {hr : right.length = m + 1} {hsr : right.Pairwise (· < ·)}
    {hl : (low ++ high).length = k + 1} {hsl : (low ++ high).Pairwise (· < ·)}
    (hm : 0 < m)
    (hlo : ∀ b ∈ low, b < labelAt right m + 1)
    (hhi : ∀ b ∈ high, labelAt right m + 1 ≤ b)
    (U : Trees m) (V : Trees k) :
    let u := relabelEquiv m right hr hsr U
    let v := relabelEquiv k (low ++ high) hl hsl V
    (∀ a ∈ forestLeaves u.1.children, ∀ b ∈ v.1.leafLabels, a < b) ↔
      low.length ≤ V.1.firstLeaf := by
  dsimp only
  rw [crossLeaves_iff (relabelEquiv_children_ne_nil U hm)
    (relabelEquiv m right hr hsr U).2.2.2
    (relabelEquiv k (low ++ high) hl hsl V).2.2.2 (relabelEquiv_lastLeaf U)]
  exact relabelEquiv_firstLeaf_cut hlo hhi V

/-- With a nonempty right factor, the global first-leaf threshold is the
strict threshold on the standardized right factor. -/
private theorem rankedProduct_threshold_iff {m h : Nat} {low high : List Nat}
    {hlen : ((0 :: low) ++ high).length = m + 1}
    {hs : ((0 :: low) ++ high).Pairwise (· < ·)}
    (hm : 0 < m)
    (hlo : ∀ b ∈ low, b < h) (hhi : ∀ b ∈ high, h ≤ b)
    (U : Trees m) (v : Tree) :
    let u := relabelEquiv m ((0 :: low) ++ high) hlen hs U
    h ≤ (attachRight u.1 v).firstLeaf ↔ low.length < U.1.firstLeaf := by
  dsimp only
  by_cases hz : h = 0
  · have hnil : low = [] := by
      by_contra h
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h
      have := hlo b hb
      omega
    simpa only [hz, Nat.zero_le, hnil, List.length_nil, true_iff] using U.2.firstLeaf_pos hm
  rw [attachRight_firstLeaf, ite_eq_right (relabelEquiv_children_ne_nil U hm)]
  have hlo' : ∀ b ∈ 0 :: low, b < h := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact hlo b hb
  exact relabelEquiv_firstLeaf_cut hlo' hhi U

theorem rankedProduct_emptyRight_threshold_iff (h : Nat) (v : Tree) :
    h ≤ (attachRight (.node 0 []) (v.relabel (· + 1))).firstLeaf ↔
      h - 1 ≤ v.firstLeaf := by
  rw [attachRight_firstLeaf]
  change h ≤ (v.relabel (· + 1)).firstLeaf ↔ _
  rw [Tree.firstLeaf_relabel]
  omega

/-- Attach standardized factors at their prescribed ranks. The right factor
is positive in size. Each low list is the part below its specified cut. -/
def rankedProductEquiv (m k n h : Nat) (rlo rhi llo lhi : List Nat)
    (hr : ((0 :: rlo) ++ rhi).length = m + 1)
    (hsr : ((0 :: rlo) ++ rhi).Pairwise (· < ·))
    (hl : (llo ++ lhi).length = k + 1)
    (hsl : (llo ++ lhi).Pairwise (· < ·))
    (hp : ((0 :: (rlo ++ rhi)) ++ (llo ++ lhi)).Perm (List.range (n + 1)))
    (hm : 0 < m)
    (hrlo : ∀ b ∈ rlo, b < h) (hrhi : ∀ b ∈ rhi, h ≤ b)
    (hllo : ∀ b ∈ llo, b < labelAt ((0 :: rlo) ++ rhi) m + 1)
    (hlhi : ∀ b ∈ lhi, labelAt ((0 :: rlo) ++ rhi) m + 1 ≤ b) :
    {p : Trees m × Trees k // rlo.length < p.1.1.firstLeaf ∧ llo.length ≤ p.2.1.firstLeaf} ≃
      {t : Tree // ProductTree n (rlo ++ rhi) (llo ++ lhi) t ∧ h ≤ t.firstLeaf} := by
  let er := relabelEquiv m ((0 :: rlo) ++ rhi) hr hsr
  let el := relabelEquiv k (llo ++ lhi) hl hsl
  let ep := labelledProductEquiv n (rlo ++ rhi) (llo ++ lhi) hp
  have cross (U : Trees m) (V : Trees k) :
      (∀ a ∈ forestLeaves (er U).1.children, ∀ b ∈ (el V).1.leafLabels, a < b) ↔
        llo.length ≤ V.1.firstLeaf :=
    rankedProduct_cross_iff (hr := hr) (hsr := hsr) (hl := hl) (hsl := hsl) hm hllo hlhi U V
  have first (U : Trees m) (v : Tree) :
      h ≤ (attachRight (er U).1 v).firstLeaf ↔ rlo.length < U.1.firstLeaf :=
    rankedProduct_threshold_iff (hlen := hr) (hs := hsr) hm hrlo hrhi U v
  let factors (p : {p : Trees m × Trees k //
      rlo.length < p.1.1.firstLeaf ∧ llo.length ≤ p.2.1.firstLeaf}) :
      {uv : Tree × Tree // ProductFactors (rlo ++ rhi) (llo ++ lhi) uv} :=
    ⟨((er p.1.1).1, (el p.1.2).1), (er p.1.1).2, (el p.1.2).2,
      (cross p.1.1 p.1.2).mpr p.2.2⟩
  let split (t : {t : Tree //
      ProductTree n (rlo ++ rhi) (llo ++ lhi) t ∧ h ≤ t.firstLeaf}) :=
    ep.symm ⟨t.1, t.2.1⟩
  let U (t : {t : Tree // ProductTree n (rlo ++ rhi) (llo ++ lhi) t ∧ h ≤ t.firstLeaf}) :=
    er.symm ⟨(split t).1.1, (split t).2.1⟩
  let V (t : {t : Tree // ProductTree n (rlo ++ rhi) (llo ++ lhi) t ∧ h ≤ t.firstLeaf}) :=
    el.symm ⟨(split t).1.2, (split t).2.2.1⟩
  have hre (t) : (er (U t)).1 = (split t).1.1 :=
    congrArg Subtype.val (er.apply_symm_apply ⟨(split t).1.1, (split t).2.1⟩)
  have hle (t) : (el (V t)).1 = (split t).1.2 :=
    congrArg Subtype.val (el.apply_symm_apply ⟨(split t).1.2, (split t).2.2.1⟩)
  have hattach (t) : attachRight (split t).1.1 (split t).1.2 = t.1 :=
    congrArg Subtype.val (ep.apply_symm_apply ⟨t.1, t.2.1⟩)
  refine
    { toFun := fun p => ⟨(ep (factors p)).1, (ep (factors p)).2,
        (first p.1.1 _).mpr p.2.1⟩
      invFun := fun t => ⟨(U t, V t), ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · apply (first (U _) _).mp
    rw [hre, hattach]
    exact t.2.2
  · apply (cross (U _) (V _)).mp
    rw [hre, hle]
    exact (split t).2.2.2
  · intro p
    apply Subtype.ext
    change (U _, V _) = p.1
    have he : split ⟨(ep (factors p)).1, (ep (factors p)).2, (first p.1.1 _).mpr p.2.1⟩ =
        factors p := ep.symm_apply_apply _
    apply Prod.ext
    · change er.symm ⟨_, _⟩ = p.1.1
      apply er.injective
      rw [er.apply_symm_apply]
      exact Subtype.ext (congrArg (fun z => z.1.1) he)
    · change el.symm ⟨_, _⟩ = p.1.2
      apply el.injective
      rw [el.apply_symm_apply]
      exact Subtype.ext (congrArg (fun z => z.1.2) he)
  · intro t
    apply Subtype.ext
    change attachRight (er (U t)).1 (el (V t)).1 = t.1
    rw [hre, hle, hattach]

end D5.S3.Combinatorics.Permutation.LinFu.Callan
