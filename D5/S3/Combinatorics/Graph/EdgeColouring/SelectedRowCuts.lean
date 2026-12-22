/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native selected-row matchings and their intersections with residual cycles. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.OddDirectProductFactors
/-! The selected antipodal transitions carry a matching whose cuts are indexed by residual laps. -/

namespace OddDirectProductFactors

open SimpleGraph

variable {r n : ℕ} [NeZero r]

private def scaleTwo (ho : Odd n) : Equiv.Perm (ZMod n) :=
  (ZMod.unitOfCoprime 2 ho.coprime_two_left).mulLeft

private theorem scaleTwo_apply (ho : Odd n) (c : ZMod n) :
    scaleTwo ho c = 2 * c := rfl

/-- The column whose quadruple is one, defined at every odd modulus. -/
def quarterColumn (ho : Odd n) : ZMod n := (scaleTwo ho).symm ((scaleTwo ho).symm 1)

private theorem twice_quarter (ho : Odd n) : 2 * (2 * quarterColumn ho) = 1 := by
  change scaleTwo ho (scaleTwo ho (quarterColumn ho)) = 1
  simp [quarterColumn]

private theorem four_quarter (ho : Odd n) : 4 * quarterColumn ho = 1 := by
  calc
    _ = 2 * (2 * quarterColumn ho) := by ring
    _ = 1 := twice_quarter ho

private theorem half_ne_zero (ho : Odd n) [Fact (1 < n)] :
    2 * quarterColumn ho ≠ 0 := by
  intro h
  have hh := twice_quarter ho
  rw [h, mul_zero] at hh
  exact zero_ne_one hh

/-- The residual label corresponding to one half in the column ring. -/
def halfOffset (hn : 5 ≤ n) (ho : Odd n) [Fact (1 < n)] : ColumnPermutation.Offset n :=
  ⟨2 * quarterColumn ho, half_ne_zero ho, by
    intro h
    have he := twice_quarter ho
    rw [h, mul_one] at he
    have hv := congrArg ZMod.val he
    rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num,
      ZMod.val_natCast_of_lt (by omega : 2 < n), ZMod.val_one n] at hv
    omega⟩

/-- Negate the source column and exchange the targets at zero and minus one half. -/
def cutTarget (ho : Odd n) : Equiv.Perm (ZMod n) :=
  (Equiv.neg _).trans (Equiv.swap 0 (2 * quarterColumn ho))

private theorem cutTarget_def (ho : Odd n) (c : ZMod n) :
    cutTarget ho c =
      if c = 0 then 2 * quarterColumn ho
      else if c = -(2 * quarterColumn ho) then 0 else -c := by
  classical
  change Equiv.swap 0 (2 * quarterColumn ho) (-c) = _
  rw [Equiv.swap_apply_def]
  simp only [neg_eq_iff_eq_neg, neg_zero]

variable [Fact (1 < n)]

private theorem cut_offset (hn : 5 ≤ n) (ho : Odd n) (c : ZMod n) :
    cutTarget ho c - c =
      if c = 0 ∨ c = -(2 * quarterColumn ho) then (halfOffset hn ho).val else -(2 * c) := by
  classical
  rw [cutTarget_def]
  by_cases hz : c = 0
  · simp [hz, halfOffset]
  by_cases hh : c = -(2 * quarterColumn ho)
  · simp [hh, halfOffset]
  · simp only [hz, hh, false_or, ite_false]
    ring

private theorem cut_ne_self (hn : 5 ≤ n) (ho : Odd n) (c : ZMod n) : cutTarget ho c ≠ c := by
  intro h
  have hzero : cutTarget ho c - c = 0 := sub_eq_zero.mpr h
  rw [cut_offset hn ho] at hzero
  split at hzero
  · exact (halfOffset hn ho).property.1 hzero
  · rename_i hcuts
    have hc : scaleTwo ho c = scaleTwo ho 0 := by
      simpa only [scaleTwo_apply, mul_zero, neg_eq_zero] using hzero
    exact hcuts (Or.inl ((scaleTwo ho).injective hc))

private theorem selected_rows_ne (i : Fin r) : row i 0 ≠ row i 1 := by
  intro h
  have hv := congrArg Fin.val ((row i).injective h)
  have hr := NeZero.pos r
  rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * r + 1 by omega)] at hv
  omega

/-- The selected product matching of one Walecki row cycle. Its vertices are the
two selected rows and each source column is paired with its prescribed target. -/
def cutMatching (hn : 5 ≤ n) (ho : Odd n) (i : Fin r) : (directProduct r n).Subgraph where
  verts := {x | x.1 = row i 0 ∨ x.1 = row i 1}
  Adj x y :=
    (x.1 = row i 0 ∧ y.1 = row i 1 ∧ y.2 = cutTarget ho x.2) ∨
      (y.1 = row i 0 ∧ x.1 = row i 1 ∧ x.2 = cutTarget ho y.2)
  adj_sub := by
    rintro x y (⟨hx, hy, hc⟩ | ⟨hy, hx, hc⟩)
    · exact ⟨hx ▸ hy ▸ selected_rows_ne i, hc ▸ (cut_ne_self hn ho x.2).symm⟩
    · exact ⟨hx ▸ hy ▸ (selected_rows_ne i).symm, hc ▸ cut_ne_self hn ho y.2⟩
  edge_vert := by
    rintro x y (⟨hx, _, _⟩ | ⟨_, hx, _⟩)
    · exact Or.inl hx
    · exact Or.inr hx
  symm.symm _ _ := Or.symm

/-- A vertex has one cut neighbor precisely on the two selected rows. -/
theorem cutMatching_coverage (hn : 5 ≤ n) (ho : Odd n) (i : Fin r) (x : Vertex r n) :
    (∃! y, (cutMatching hn ho i).Adj x y) ↔ x.1 = row i 0 ∨ x.1 = row i 1 := by
  constructor
  · rintro ⟨y, hy, _⟩
    exact (cutMatching hn ho i).edge_vert hy
  · rintro (hx | hx)
    · refine ⟨(row i 1, cutTarget ho x.2), Or.inl ⟨hx, rfl, rfl⟩, ?_⟩
      rintro y (⟨_, hy, hc⟩ | ⟨_, hbad, _⟩)
      · exact Prod.ext hy hc
      · exact (selected_rows_ne i (hx.symm.trans hbad)).elim
    · refine ⟨(row i 0, (cutTarget ho).symm x.2),
        Or.inr ⟨rfl, hx, ((cutTarget ho).apply_symm_apply x.2).symm⟩, ?_⟩
      rintro y (⟨hbad, _, _⟩ | ⟨hy, _, hc⟩)
      · exact (selected_rows_ne i (hbad.symm.trans hx)).elim
      · exact Prod.ext hy ((cutTarget ho).injective
          (hc.symm.trans ((cutTarget ho).apply_symm_apply x.2).symm))

/-- The native unordered cut edge at source column `c`. -/
def cutEdge (ho : Odd n) (i : Fin r) (c : ZMod n) : Sym2 (Vertex r n) :=
  s((row i 0, c), (row i 1, cutTarget ho c))

/-- Every edge of the selected matching has this uniquely oriented source column. -/
theorem cutMatching_mem_iff (hn : 5 ≤ n) (ho : Odd n) (i : Fin r) (e : Sym2 (Vertex r n)) :
    e ∈ (cutMatching hn ho i).edgeSet ↔ ∃ c, e = cutEdge ho i c := by
  induction e using Sym2.ind with
  | h x y =>
    constructor
    · rintro (⟨hx, hy, hc⟩ | ⟨hy, hx, hc⟩)
      · exact ⟨x.2, Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext hx rfl, Prod.ext hy hc⟩)⟩
      · exact ⟨y.2, Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext hx hc, Prod.ext hy rfl⟩)⟩
    · rintro ⟨c, hc⟩
      rw [hc]
      exact Or.inl ⟨rfl, rfl, rfl⟩

omit [Fact (1 < n)] in
/-- Distinct source columns give distinct native cut edges. -/
theorem cutEdge_injective (ho : Odd n) (i : Fin r) : Function.Injective (cutEdge ho i) := by
  intro c b h
  rcases Sym2.eq_iff.mp h with ⟨hc, _⟩ | ⟨hc, _⟩
  · exact congrArg Prod.snd hc
  · exact (selected_rows_ne i (congrArg Prod.fst hc)).elim

omit [Fact (1 < n)] in
private theorem twice_neg_half (ho : Odd n) :
    2 * (-(2 * quarterColumn ho)) = -1 := by
  rw [mul_neg, twice_quarter]

private theorem cut_offset_ne_one (hn : 5 ≤ n) (ho : Odd n) (c : ZMod n) :
    cutTarget ho c - c ≠ 1 := by
  rw [cut_offset hn ho]
  split
  · exact (halfOffset hn ho).property.2
  · rename_i hcuts
    intro h
    apply hcuts
    right
    apply (scaleTwo ho).injective
    rw [scaleTwo_apply, scaleTwo_apply, twice_neg_half]
    exact neg_eq_iff_eq_neg.mp h

private def cutLabel (hn : 5 ≤ n) (ho : Odd n) (c : ZMod n) : ColumnPermutation.Offset n :=
  ⟨cutTarget ho c - c, sub_ne_zero.mpr (cut_ne_self hn ho c), cut_offset_ne_one hn ho c⟩

omit [NeZero r] in
private theorem offsets_selected (ho : Odd n) (w : ColumnPermutation.Witness n)
    (d : ColumnPermutation.Offset n) :
    (offsets ho w (0 : Position r) (some d)).val = d.val := by
  rw [offsets_residual]
  change 1 * (if (0 : ℕ) = 1 then (w.perm d).val else d.val) = d.val
  simp

private theorem cutEdge_label (hn : 5 ≤ n) (ho : Odd n) (i : Fin r) (c : ZMod n) :
    (edge ho (columnWitness hn ho) ((i, 0), some (cutLabel hn ho c), c)).val =
      cutEdge ho i c := by
  apply Sym2.eq_iff.mpr
  refine Or.inl ⟨rfl, Prod.ext (by rw [zero_add]) ?_⟩
  change c + (offsets ho _ (0 : Position r) (some (cutLabel hn ho c))).val = cutTarget ho c
  rw [offsets_selected]
  exact add_sub_cancel c (cutTarget ho c)

private theorem indexed_factor_iff (ho : Odd n) (w : ColumnPermutation.Witness n)
    (a : EdgeIndex r n) (f : Factor r n) :
    (edge ho w a).val ∈ (factorGraph ho w f).edgeSet ↔ a.factor = f := by
  constructor
  · rw [factorGraph, edgeSet_fromEdgeSet]
    rintro ⟨⟨b, hf, hb⟩, _⟩
    have hba : b = a := (edgeEquiv ho w).injective (Subtype.ext hb)
    exact hba ▸ hf
  · intro hf
    rw [factorGraph, edgeSet_fromEdgeSet]
    refine ⟨⟨a, hf, rfl⟩, ?_⟩
    have h := edgeSet_subset_edgeSet.mpr
      (le_top : directProduct r n ≤ ⊤) (edge ho w a).property
    simpa only [edgeSet_top, Set.mem_compl_iff] using h

/-- The selected matching contains no edge of the base factor. -/
theorem cutMatching_disjoint_base (hn : 5 ≤ n) (ho : Odd n) (i : Fin r) :
    Disjoint (cutMatching hn ho i).edgeSet (factorGraph ho (columnWitness hn ho) none).edgeSet := by
  rw [Set.disjoint_left]
  intro e he hb
  obtain ⟨c, rfl⟩ := (cutMatching_mem_iff hn ho i e).mp he
  rw [← cutEdge_label hn ho, indexed_factor_iff] at hb
  cases hb

omit [Fact (1 < n)] in
private theorem linear_offset_iff (ho : Odd n) (c d : ZMod n) :
    -(2 * c) = d ↔ c = -(2 * quarterColumn ho) * d := by
  have h : 2 * (-(2 * quarterColumn ho) * d) = -d := by
    calc
      _ = (2 * (-(2 * quarterColumn ho))) * d := by ring
      _ = -d := by rw [twice_neg_half]; ring
  rw [neg_eq_iff_eq_neg, ← h, ← scaleTwo_apply ho c, ← scaleTwo_apply ho]
  exact (scaleTwo ho).injective.eq_iff

private theorem quarter_ne_zero (ho : Odd n) : quarterColumn ho ≠ 0 := by
  intro h
  exact half_ne_zero ho (by rw [h, mul_zero])

private theorem neg_quarter_ne_neg_half (ho : Odd n) :
    -quarterColumn ho ≠ -(2 * quarterColumn ho) := by
  intro h
  apply quarter_ne_zero ho
  have he := neg_injective h
  rw [two_mul] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

private theorem cutLabel_iff (hn : 5 ≤ n) (ho : Odd n) (c : ZMod n)
    (d : ColumnPermutation.Offset n) :
    cutLabel hn ho c = d ↔
      if d = halfOffset hn ho then
        c = -(2 * quarterColumn ho) ∨ c = -quarterColumn ho ∨ c = 0
      else c = -(2 * quarterColumn ho) * d.val := by
  classical
  have hd : d.val = (halfOffset hn ho).val ↔ d = halfOffset hn ho := Subtype.ext_iff.symm
  have hq : -(2 * quarterColumn ho) * (halfOffset hn ho).val = -quarterColumn ho := by
    change -(2 * quarterColumn ho) * (2 * quarterColumn ho) = -quarterColumn ho
    calc
      _ = -(2 * (2 * quarterColumn ho)) * quarterColumn ho := by ring
      _ = _ := by rw [twice_quarter, neg_one_mul]
  rw [Subtype.ext_iff]
  change cutTarget ho c - c = d.val ↔ _
  rw [cut_offset hn ho]
  by_cases hc : c = 0 ∨ c = -(2 * quarterColumn ho)
  · rw [ite_eq_left hc]
    have hnsolve : c ≠ -(2 * quarterColumn ho) * d.val := by
      intro he
      have h := (linear_offset_iff ho c d.val).mpr he
      rcases hc with rfl | hc
      · exact d.property.1 (by simpa using h.symm)
      · rw [hc, twice_neg_half, neg_neg] at h
        exact d.property.2 h.symm
    by_cases he : d = halfOffset hn ho
    · subst d
      simp only [true_iff]
      exact hc.elim (fun h => Or.inr (Or.inr h)) Or.inl
    · rw [ite_eq_right he, eq_comm, hd]
      exact iff_of_false he hnsolve
  · rw [ite_eq_right hc, linear_offset_iff]
    by_cases he : d = halfOffset hn ho
    · subst d
      rw [ite_eq_left rfl, hq]
      obtain ⟨hz, hh⟩ := not_or.mp hc
      simp [hz, hh]
    · rw [ite_eq_right he]

/-- A native cut edge can only lie in a residual factor of its own row cycle.
Its source is unique at an ordinary offset and has exactly the three displayed
possibilities at the half offset. -/
theorem cutMatching_residual_iff (hn : 5 ≤ n) (ho : Odd n) (i j : Fin r)
    (d : ColumnPermutation.Offset n) (e : Sym2 (Vertex r n)) :
    e ∈ (cutMatching hn ho i).edgeSet ∩
        (factorGraph ho (columnWitness hn ho) (some (j, d))).edgeSet ↔
      i = j ∧ ∃ c, e = cutEdge ho i c ∧
        (if d = halfOffset hn ho then
          c = -(2 * quarterColumn ho) ∨ c = -quarterColumn ho ∨ c = 0
        else c = -(2 * quarterColumn ho) * d.val) := by
  classical
  rw [Set.mem_inter_iff, cutMatching_mem_iff]
  constructor
  · rintro ⟨⟨c, rfl⟩, hf⟩
    rw [← cutEdge_label hn ho, indexed_factor_iff] at hf
    obtain ⟨hij, hd⟩ := Prod.mk.inj (Option.some.inj hf)
    exact ⟨hij, c, rfl, (cutLabel_iff hn ho c d).mp hd⟩
  · rintro ⟨rfl, c, rfl, hc⟩
    refine ⟨⟨c, rfl⟩, ?_⟩
    rw [← cutEdge_label hn ho, indexed_factor_iff]
    exact congrArg (fun d => some (i, d)) ((cutLabel_iff hn ho c d).mpr hc)

/-- The three cut edges in the half-offset factor are pairwise distinct. -/
theorem half_cutEdges_distinct (ho : Odd n) (i : Fin r) :
    cutEdge ho i (-(2 * quarterColumn ho)) ≠ cutEdge ho i (-quarterColumn ho) ∧
      cutEdge ho i (-quarterColumn ho) ≠ cutEdge ho i 0 ∧
      cutEdge ho i (-(2 * quarterColumn ho)) ≠ cutEdge ho i 0 :=
  ⟨(cutEdge_injective ho i).ne (neg_quarter_ne_neg_half ho).symm,
    (cutEdge_injective ho i).ne (neg_ne_zero.mpr (quarter_ne_zero ho)),
    (cutEdge_injective ho i).ne (neg_ne_zero.mpr (half_ne_zero ho))⟩

end OddDirectProductFactors
