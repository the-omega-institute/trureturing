/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/ThreeJunction/Pieces
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Piece labels and supporting sides of a junction triangle. -/

import D5.S3.Geometry.Polygons.Roldan.FourPiece.ThreeJunction.Triangle

/-! Piece labels and supporting sides of a junction triangle. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Interfaces
open Set

def labels (e : Fin 4 × Fin 4) : Finset (Fin 4) := {e.1,e.2}

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 60000 in
set_option maxHeartbeats 3000000 in
private theorem distinct_sides_of_labels :
    ∀ e f g : Fin 4 × Fin 4,
      e.1 < e.2 → f.1 < f.2 → g.1 < g.2 → e ≠ f → e ≠ g → f ≠ g →
      (labels e ∪ labels f).card ≤ 3 →
      (labels e ∪ labels g).card ≤ 3 →
      (labels f ∪ labels g).card ≤ 3 →
      (∃ r i j k : Fin 4, r ≠ i ∧ r ≠ j ∧ r ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        labels e = {r,i} ∧ labels f = {r,j} ∧ labels g = {r,k}) ∨
      (∃ r : Fin 4, r ∉ labels e ∧ r ∈ labels f ∧ r ∈ labels g) := by
  decide

namespace JunctionTriangle

variable {n : ℤ} {p : Pieces4} {hp : Partitions n p} (T : JunctionTriangle hp)

def sideLabels (i : Fin 3) : Finset (Fin 4) := labels (T.side i).val

theorem endpoint_other {i j : Fin 3} (h : j ≠ i) :
    (T.edge i).endpoint (T.corner j) := by
  have hfin : ∀ a b : Fin 3, b ≠ a → ∃ c, c ≠ a ∧ b ≠ c := by decide
  obtain ⟨k,hki,hjk⟩ := hfin i j h
  exact (T.joins i j k h hki hjk).1

theorem sideLabels_subset {i j : Fin 3} (h : j ≠ i) :
    T.sideLabels i ⊆ vertexLabels p (T.corner j) := by
  intro r hr
  have hm := (T.edge i).endpoint_mem (T.endpoint_other h)
  change (T.corner j).point ∈ (T.edge i).support at hm
  rw [FlatEdge.support, ← (T.edge i).interface_eq] at hm
  simp only [sideLabels, labels, Finset.mem_insert, Finset.mem_singleton] at hr
  exact mem_vertexLabels.mpr (hr.elim (fun h => h ▸ hm.1) (fun h => h ▸ hm.2))

private theorem union_labels_card {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) :
    (T.sideLabels i ∪ T.sideLabels j).card ≤ 3 := by
  simpa only [T.labels_card] using Finset.card_le_card
    (Finset.union_subset (T.sideLabels_subset hki) (T.sideLabels_subset hkj))

theorem side_injective : Function.Injective T.side := by
  intro i j hij
  have ha := T.axis i
  rw [hij, T.axis j] at ha
  have hn : Function.Injective triangleAxis := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  exact hn ha.symm

private theorem no_third_label_on_side (r : Fin 4) (hr : r ∉ T.sideLabels 0)
    (h₁ : r ∈ T.sideLabels 1) (h₂ : r ∈ T.sideLabels 2) : False := by
  have hv := mem_vertexLabels.mp (T.sideLabels_subset (i := 1) (j := 2) (by decide) h₁)
  have hw := mem_vertexLabels.mp (T.sideLabels_subset (i := 2) (j := 1) (by decide) h₂)
  let E := T.edge 0
  let z := (1/2 : ℝ) • E.first.point + (1/2 : ℝ) • E.last.point
  have hz : z ∈ openSegment ℝ E.first.point E.last.point :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hz' : z ∈ E.support := openSegment_subset_segment _ _ _ hz
  rw [FlatEdge.support_of_joins (T.joins 0 1 2 (by decide) (by decide) (by decide))] at hz'
  have hm := (hp.convex r).segment_subset hw hv hz'
  exact hr (by
    simpa [sideLabels,labels] using E.open_only_two hp (T.side 0).property hz hm)

/-- The central label appears on all three inner sides. Each side has its
own distinct exterior label. -/
structure Labels where
  center : Fin 4
  outside : Fin 3 → Fin 4
  outside_injective : Function.Injective outside
  distinct : ∀ i, center ≠ outside i
  side_labels : ∀ i, T.sideLabels i = {center,outside i}

set_option maxHeartbeats 2000000 in
theorem exists_labels : Nonempty (Labels T) := by
  classical
  have h := distinct_sides_of_labels (T.side 0).val (T.side 1).val (T.side 2).val
    (mem_flatEdgePairs.mp (T.side 0).property).1 (mem_flatEdgePairs.mp (T.side 1).property).1
    (mem_flatEdgePairs.mp (T.side 2).property).1
    (fun h => (by decide : (0 : Fin 3) ≠ 1) (T.side_injective (Subtype.ext h)))
    (fun h => (by decide : (0 : Fin 3) ≠ 2) (T.side_injective (Subtype.ext h)))
    (fun h => (by decide : (1 : Fin 3) ≠ 2) (T.side_injective (Subtype.ext h)))
    (T.union_labels_card (i := 0) (j := 1) (k := 2) (by decide) (by decide))
    (T.union_labels_card (i := 0) (j := 2) (k := 1) (by decide) (by decide))
    (T.union_labels_card (i := 1) (j := 2) (k := 0) (by decide) (by decide))
  rcases h with ⟨r,i,j,k,hr₀,hr₁,hr₂,hij,hik,hjk,h₀,h₁,h₂⟩ | ⟨r,hr,h₁,h₂⟩
  · refine ⟨⟨r,![i,j,k],?_,?_,?_⟩⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp_all
    · intro a
      fin_cases a <;> assumption
    · intro a
      fin_cases a <;> assumption
  · exact (T.no_third_label_on_side r hr h₁ h₂).elim

variable {T} (L : Labels T)

theorem Labels.center_corner (i : Fin 3) : (T.corner i).point ∈ piece p L.center := by
  have hfin : ∀ i : Fin 3, ∃ j, i ≠ j := by decide
  obtain ⟨j,hij⟩ := hfin i
  apply mem_vertexLabels.mp (T.sideLabels_subset hij ?_)
  simp [L.side_labels]

theorem Labels.corner_labels {i j k : Fin 3} (hji : j ≠ i) (hki : k ≠ i)
    (hjk : j ≠ k) : vertexLabels p (T.corner i) = {L.center,L.outside j,L.outside k} := by
  apply (Finset.eq_of_subset_of_card_le _ _).symm
  · have hj := T.sideLabels_subset (Ne.symm hji)
    have hk := T.sideLabels_subset (Ne.symm hki)
    rw [L.side_labels] at hj hk
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hj (by simp)
    · exact hj (by simp)
    · exact hk (by simp)
  · simp [T.labels_card, L.distinct, L.outside_injective.ne hjk]

/-- Signed coordinate perpendicular to the side indexed by `i`, with positive
sign pointing into the triangle. -/
noncomputable def gap (i : Fin 3) (z : Plane) : ℝ :=
  let x := ((T.edge 0).level : ℝ)
  let y := ((T.edge 1).level : ℝ)
  let s := ((T.edge 2).level : ℝ)
  let d := (![z.1 - x, z.2 - y, s - z.1 - z.2] : Fin 3 → ℝ) i
  if 0 < s - x - y then d else -d

noncomputable def length : ℝ :=
  |((T.edge 2).level : ℝ) - (T.edge 0).level - (T.edge 1).level|

theorem length_pos : 0 < T.length := by
  apply abs_pos.mpr
  exact_mod_cast T.positive_or_negative_size

theorem gap_sum (z : Plane) : T.gap 0 z + T.gap 1 z + T.gap 2 z = T.length := by
  simp only [gap,length,Matrix.cons_val_zero,Matrix.cons_val_one]
  change (if 0 < _ then z.1 - _ else _) + (if 0 < _ then z.2 - _ else _) +
    (if 0 < _ then ((T.edge 2).level : ℝ) - z.1 - z.2 else _) = _
  split_ifs with h
  · rw [abs_of_pos h]; ring
  · rw [abs_of_nonpos (le_of_not_gt h)]; change -(_ - _) + -(_ - _) + -(_ - z.1 - z.2) = _; ring

theorem gap_zero_iff (i : Fin 3) (z : Plane) :
    T.gap i z = 0 ↔ z ∈ (T.edge i).axis.line (T.edge i).level := by
  rw [T.axis]
  fin_cases i <;> simp only [gap,triangleAxis,Axis.line,Axis.coord,Set.mem_ofPred_eq]
  all_goals
    dsimp
    split_ifs <;> constructor <;> intro h <;> linarith

theorem gap_injective {z w : Plane} (hx : T.gap 0 z = T.gap 0 w)
    (hy : T.gap 1 z = T.gap 1 w) : z = w := by
  simp only [gap, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  split_ifs at hx hy <;> exact Prod.ext (by linarith) (by linarith)

theorem gap_corner (i j : Fin 3) :
    T.gap i (T.corner j).point = if i = j then T.length else 0 := by
  split_ifs with h
  · subst j
    have zero {a : Fin 3} (hna : i ≠ a) := (T.gap_zero_iff _ _).mpr (T.on_side hna)
    have hh := T.gap_sum (T.corner i).point
    fin_cases i
    · rw [zero (a := 1) (by decide), zero (a := 2) (by decide)] at hh; simpa using hh
    · rw [zero (a := 0) (by decide), zero (a := 2) (by decide)] at hh; simpa using hh
    · rw [zero (a := 0) (by decide), zero (a := 1) (by decide)] at hh; simpa using hh
  · exact (T.gap_zero_iff _ _).mpr (T.on_side (Ne.symm h))

theorem gap_eq_of_same_line (i : Fin 3) {l : ℤ} {z w : Plane}
    (hz : z ∈ (triangleAxis i).line l) (hw : w ∈ (triangleAxis i).line l) :
    T.gap i z = T.gap i w := by
  fin_cases i <;> simp only [gap,triangleAxis,Axis.line,Axis.coord,Set.mem_ofPred_eq] at hz hw ⊢
  all_goals dsimp at hz hw ⊢; split_ifs <;> linarith

theorem gap_combo (i : Fin 3) {a b c : ℝ} (h : a+b+c=1) (u v w : Plane) :
    T.gap i (a • u + b • v + c • w) =
      a * T.gap i u + b * T.gap i v + c * T.gap i w := by
  fin_cases i <;> simp only [gap]
  all_goals
    dsimp [Prod.fst_add,Prod.snd_add,Prod.fst_smul,Prod.snd_smul,smul_eq_mul]
    split_ifs
  all_goals
    first
    | nlinarith only [congrArg (fun t : ℝ => t * ((T.edge 0).level : ℝ)) h]
    | nlinarith only [congrArg (fun t : ℝ => t * ((T.edge 1).level : ℝ)) h]
    | nlinarith only [congrArg (fun t : ℝ => t * ((T.edge 2).level : ℝ)) h]

theorem gap_triangle_eq_hull :
    {z : Plane | ∀ i, 0 ≤ T.gap i z} =
      convexHull ℝ { (T.corner 0).point, (T.corner 1).point, (T.corner 2).point } := by
  apply Subset.antisymm
  · intro z hz
    let a := T.gap 0 z / T.length
    let b := T.gap 1 z / T.length
    let c := T.gap 2 z / T.length
    have hsum : a+b+c=1 := by
      dsimp [a,b,c]
      rw [← add_div, ← add_div, T.gap_sum, div_self T.length_pos.ne']
    have heq : a • (T.corner 0).point + b • (T.corner 1).point + c • (T.corner 2).point = z := by
      apply T.gap_injective
      · rw [T.gap_combo 0 hsum]
        simp [T.gap_corner, a, T.length_pos.ne']
      · rw [T.gap_combo 1 hsum]
        simp [T.gap_corner, b, T.length_pos.ne']
    rw [← heq]
    exact convex_three (convex_convexHull _ _)
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
      (div_nonneg (hz 0) T.length_pos.le) (div_nonneg (hz 1) T.length_pos.le)
      (div_nonneg (hz 2) T.length_pos.le) hsum
  · apply convexHull_min
    · intro z hz i
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl <;>
        rw [T.gap_corner] <;> split_ifs <;> first | exact T.length_pos.le | rfl
    · intro u hu v hv a b ha hb hab i
      have hx := T.gap_combo i (a := a) (b := b) (c := 0) (by linarith only [hab]) u v v
      simp only [zero_smul,add_zero,zero_mul] at hx
      exact hx.symm ▸ add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))

private theorem Labels.side_members (i : Fin 3) :
    (L.center = (T.side i).val.1 ∧ L.outside i = (T.side i).val.2) ∨
      (L.center = (T.side i).val.2 ∧ L.outside i = (T.side i).val.1) := by
  have h := L.side_labels i
  have hc : L.center ∈ T.sideLabels i := by simp [h]
  have ho : L.outside i ∈ T.sideLabels i := by simp [h]
  simp only [sideLabels,labels,Finset.mem_insert,Finset.mem_singleton] at hc ho
  rcases hc with hc | hc <;> rcases ho with ho | ho
  · exact (L.distinct i (hc.trans ho.symm)).elim
  · exact Or.inl ⟨hc,ho⟩
  · exact Or.inr ⟨hc,ho⟩
  · exact (L.distinct i (hc.trans ho.symm)).elim

private theorem Labels.side_separates (i : Fin 3) :
    (piece p L.center ⊆ (T.edge i).axis.lower (T.edge i).level ∧
      piece p (L.outside i) ⊆ (T.edge i).axis.upper (T.edge i).level) ∨
    (piece p L.center ⊆ (T.edge i).axis.upper (T.edge i).level ∧
      piece p (L.outside i) ⊆ (T.edge i).axis.lower (T.edge i).level) := by
  rcases L.side_members i with ⟨hc,ho⟩ | ⟨hc,ho⟩
  · rw [hc,ho]; exact (T.edge i).separates
  · rw [hc,ho]
    exact (T.edge i).separates.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩)

theorem gap_side_iff (i : Fin 3) :
    ({z : Plane | 0 ≤ T.gap i z} = (T.edge i).axis.lower (T.edge i).level ∧
      {z : Plane | T.gap i z ≤ 0} = (T.edge i).axis.upper (T.edge i).level) ∨
    ({z : Plane | 0 ≤ T.gap i z} = (T.edge i).axis.upper (T.edge i).level ∧
      {z : Plane | T.gap i z ≤ 0} = (T.edge i).axis.lower (T.edge i).level) := by
  rw [T.axis]
  fin_cases i <;> by_cases hs : (0 : ℝ) < (T.edge 2).level - (T.edge 0).level - (T.edge 1).level
  all_goals
    first
    | (left; constructor <;> ext z <;> simp only [gap,hs,ite_true,ite_false,triangleAxis,
        Axis.lower,Axis.upper,Axis.coord,Set.mem_ofPred_eq] <;> dsimp <;>
        constructor <;> intro h <;> linarith)
    | (right; constructor <;> ext z <;> simp only [gap,hs,ite_true,ite_false,triangleAxis,
        Axis.lower,Axis.upper,Axis.coord,Set.mem_ofPred_eq] <;> dsimp <;>
        constructor <;> intro h <;> linarith)

theorem Labels.gap_separates (i : Fin 3) :
    (∀ z ∈ piece p L.center, 0 ≤ T.gap i z) ∧
      (∀ z ∈ piece p (L.outside i), T.gap i z ≤ 0) := by
  have hn : ¬ (T.gap i (T.corner i).point ≤ 0) := by
    rw [T.gap_corner, ite_eq_left rfl]
    exact not_le.mpr T.length_pos
  rcases T.gap_side_iff i with ⟨hpos,hneg⟩ | ⟨hpos,hneg⟩ <;>
    rcases L.side_separates i with ⟨hc,ho⟩ | ⟨hc,ho⟩
  · rw [← hpos] at hc; rw [← hneg] at ho; exact ⟨fun _ hz => hc hz,fun _ hz => ho hz⟩
  · rw [← hneg] at hc; exact (hn (hc (L.center_corner i))).elim
  · rw [← hneg] at hc; exact (hn (hc (L.center_corner i))).elim
  · rw [← hpos] at hc; rw [← hneg] at ho; exact ⟨fun _ hz => hc hz,fun _ hz => ho hz⟩

/-- The actual central piece is the convex hull of the three strict lattice
junctions. Its sides are the extracted interfaces of the triangle. -/
theorem Labels.central_piece :
    piece p L.center =
      convexHull ℝ {(T.corner 0).point,(T.corner 1).point,(T.corner 2).point} := by
  apply Subset.antisymm
  · rw [← T.gap_triangle_eq_hull]
    exact fun _ hz i => (L.gap_separates i).1 _ hz
  · apply convexHull_min _ (hp.convex _)
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact L.center_corner 0
    · exact L.center_corner 1
    · exact L.center_corner 2

end JunctionTriangle
end D5.S3.Geometry.Polygons.Roldan.FourPiece
