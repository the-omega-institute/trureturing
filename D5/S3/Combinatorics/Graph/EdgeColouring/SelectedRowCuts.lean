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
  · simp only [hc, ite_true]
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
  · rw [ite_eq_right hc, linear_offset_iff ho c d.val]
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

/-- Every ordinary residual factor meets its selected row matching in exactly one native edge. -/
theorem ordinary_cut_existsUnique (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (d : ColumnPermutation.Offset n) (hd : d ≠ halfOffset hn ho) :
    ∃! e, e ∈ (cutMatching hn ho i).edgeSet ∩
      (factorGraph ho (columnWitness hn ho) (some (i, d))).edgeSet := by
  simp only [cutMatching_residual_iff, eq_self, true_and, ite_eq_right hd]
  refine ⟨_, ⟨_, rfl, rfl⟩, ?_⟩
  rintro e ⟨c, rfl, rfl⟩
  rfl

/-- In lap coordinates, a cut must occur at the selected transition, with the
same source-column test as for the native factor intersection. -/
theorem cutMatching_lap_iff (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (d : ColumnPermutation.Offset n) (t : ZMod n) (p : Position r) :
    let c := (lapVertices (columnWitness hn ho) i d (t, p)).2
    (edge ho (columnWitness hn ho) ((i, p), some d, c)).val ∈ (cutMatching hn ho i).edgeSet ↔
      p = 0 ∧ (if d = halfOffset hn ho then
        c = -(2 * quarterColumn ho) ∨ c = -quarterColumn ho ∨ c = 0
      else c = -(2 * quarterColumn ho) * d.val) := by
  dsimp only
  rw [cutMatching_mem_iff]
  constructor
  · rintro ⟨c, he⟩
    rw [← cutEdge_label hn ho] at he
    have h : (((i, p), some d, (lapVertices (columnWitness hn ho) i d (t, p)).2) :
        EdgeIndex r n) = ((i, 0), some (cutLabel hn ho c), c) :=
      (edgeEquiv ho (columnWitness hn ho)).injective (Subtype.ext he)
    have hp := congrArg (fun a : EdgeIndex r n => a.1.2) h
    have hd := Option.some.inj (congrArg (fun a : EdgeIndex r n => a.2.1) h)
    have hc := congrArg (fun a : EdgeIndex r n => a.2.2) h
    refine ⟨hp, ?_⟩
    change (lapVertices (columnWitness hn ho) i d (t, p)).2 = c at hc
    rw [hc]
    exact (cutLabel_iff hn ho c d).mp hd.symm
  · rintro ⟨rfl, hc⟩
    let c := (lapVertices (columnWitness hn ho) i d (t, 0)).2
    have hd := (cutLabel_iff hn ho c d).mpr hc
    refine ⟨c, ?_⟩
    rw [← cutEdge_label hn ho i c, hd]

private theorem half_displacement (hn : 5 ≤ n) (ho : Odd n) :
    displacement (columnWitness hn ho) (halfOffset hn ho) = quarterColumn ho := by
  have ht : 4 * (halfOffset hn ho).val = (2 : ZMod n) := by
    change 4 * (2 * quarterColumn ho) = 2
    calc
      _ = 2 * (4 * quarterColumn ho) := by ring
      _ = _ := by rw [four_quarter, mul_one]
  have hf := columnWitness_half hn ho _ ht
  apply (ZMod.unitOfCoprime 4 (ho.coprime_two_left.pow_left 2)).mulLeft.injective
  change 4 * displacement (columnWitness hn ho) (halfOffset hn ho) = 4 * quarterColumn ho
  rw [displacement, mul_sub, hf, ht, four_quarter]
  ring

omit [Fact (1 < n)] in
private theorem lap_selected_column (w : ColumnPermutation.Witness n)
    (i : Fin r) (d : ColumnPermutation.Offset n) (t : ZMod n) :
    (lapVertices w i d (t, 0)).2 = t * displacement w d := by
  rw [lapVertices_apply]
  change t * displacement w d + (0 * d.val + 0) = _
  rw [zero_mul, add_zero, add_zero]

/-- The half-offset cycle is cut at the selected transition on laps −2, −1 and 0. -/
theorem half_cut_lap_iff (hn : 5 ≤ n) (ho : Odd n) (i : Fin r) (t : ZMod n) (p : Position r) :
    let w := columnWitness hn ho
    let d := halfOffset hn ho
    (edge ho w ((i, p), some d, (lapVertices w i d (t, p)).2)).val ∈ (cutMatching hn ho i).edgeSet ↔
      p = 0 ∧ (t = -2 ∨ t = -1 ∨ t = 0) := by
  have h := cutMatching_lap_iff hn ho i (halfOffset hn ho) t p
  dsimp only at h ⊢
  rw [h]
  apply and_congr_right
  intro hp
  subst p
  simp only [ite_true, lap_selected_column]
  have hmul : Function.Injective (fun a : ZMod n => a * quarterColumn ho) := by
    rw [← half_displacement hn ho]
    exact ((columnWitness hn ho).unit_displacement (halfOffset hn ho)).mul_left_injective
  rw [half_displacement hn ho]
  have h₂ : -(2 * quarterColumn ho) = -2 * quarterColumn ho := by ring
  have h₁ : -quarterColumn ho = -1 * quarterColumn ho := by ring
  have h₀ : t * quarterColumn ho = 0 ↔ t = 0 := by
    simpa only [zero_mul] using (hmul.eq_iff (a := t) (b := 0))
  simp only [h₂, h₁, hmul.eq_iff, h₀]

variable [NeZero n]

private theorem finEquiv_val (t : Fin n) : (ZMod.finEquiv n t).val = t.val := by
  cases n with
  | zero => exact t.elim0
  | succ n => rfl

private theorem negative_lap_values (hn : 5 ≤ n) :
    (-2 : ZMod n).val = n - 2 ∧ (-1 : ZMod n).val = n - 1 := by
  have ht : (2 : ZMod n).val = 2 := by
    rw [ZMod.val_two_eq_two_mod, Nat.mod_eq_of_lt (by omega)]
  have hz : (2 : ZMod n) ≠ 0 := by
    intro h
    rw [h, ZMod.val_zero] at ht
    omega
  rw [ZMod.neg_val, ZMod.neg_val, ite_eq_right hz, ite_eq_right one_ne_zero, ht, ZMod.val_one]
  exact ⟨rfl, rfl⟩

/-- In the native cyclic order based at column zero, the three exceptional edges
start at indices zero, `(n - 2) * (2 * r + 1)` and `(n - 1) * (2 * r + 1)`. -/
theorem half_cut_cycle_iff (hn : 5 ≤ n) (ho : Odd n) (i : Fin r)
    (k : Fin (n * (2 * r + 1))) :
    let f := residualCycleIso ho (columnWitness hn ho) i (halfOffset hn ho)
    s(f k, f (k + 1)) ∈ (cutMatching hn ho i).edgeSet ↔
      k.val = (n - 2) * (2 * r + 1) ∨ k.val = (n - 1) * (2 * r + 1) ∨ k.val = 0 := by
  obtain ⟨⟨t, p⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hs := residualCycleIso_step ho (columnWitness hn ho) i (halfOffset hn ho) t p
  have hc := half_cut_lap_iff hn ho i (ZMod.finEquiv n t) p
  dsimp only at hs hc ⊢
  rw [hs, hc]
  have ⟨h₂, h₁⟩ := negative_lap_values hn
  simp only [← (ZMod.val_injective n).eq_iff (a := ZMod.finEquiv n t),
    finEquiv_val, h₂, h₁, ZMod.val_zero, Fin.ext_iff, Fin.val_zero]
  change (p : ℕ) = 0 ∧ (t.val = n - 2 ∨ t.val = n - 1 ∨ t.val = 0) ↔
    p.val + (2 * r + 1) * t.val = (n - 2) * (2 * r + 1) ∨
      p.val + (2 * r + 1) * t.val = (n - 1) * (2 * r + 1) ∨
      p.val + (2 * r + 1) * t.val = 0
  have hindex (b : ℕ) : p.val + (2 * r + 1) * t.val = b * (2 * r + 1) ↔
      p.val = 0 ∧ t.val = b := by
    constructor
    · intro h
      have hm : 0 < 2 * r + 1 := by omega
      have hmod := congrArg (· % (2 * r + 1)) h
      have hp := p.isLt
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp, Nat.mul_mod_left] at hmod
      rw [hmod, zero_add, Nat.mul_comm b] at h
      exact ⟨hmod, Nat.eq_of_mul_eq_mul_left hm h⟩
    · rintro ⟨hp, rfl⟩
      rw [hp, zero_add, Nat.mul_comm]
  have hzero := hindex 0
  rw [zero_mul] at hzero
  rw [hindex, hindex, hzero]
  tauto

omit [Fact (1 < n)] [NeZero n] in
/-- In cyclic order from the minus-half cut, the remaining edge counts are
`m - 1`, `m - 1`, and `(n - 2) * m - 1` with `m = 2 * r + 1`.
Each open interval lists start indices strictly between consecutive cuts,
with cyclic index `n * m` representing index zero. The one-cut case
starts at its sole cut. All four counts are even. -/
theorem cut_segment_parities (hn : 5 ≤ n) (ho : Odd n) (r : ℕ) :
    let m := 2 * r + 1
    let a := (n - 2) * m
    let b := (n - 1) * m
    ((Finset.Ioo 0 (n * m)).card = n * m - 1 ∧ Even (Finset.Ioo 0 (n * m)).card) ∧
      ((Finset.Ioo a b).card = m - 1 ∧ Even (Finset.Ioo a b).card) ∧
      ((Finset.Ioo b (n * m)).card = m - 1 ∧ Even (Finset.Ioo b (n * m)).card) ∧
      ((Finset.Ioo 0 a).card = (n - 2) * m - 1 ∧ Even (Finset.Ioo 0 a).card) := by
  let m := 2 * r + 1
  have hm : Odd m := ⟨r, rfl⟩
  have hntwo : 2 ≤ n := by omega
  have hnone : 1 ≤ n := by omega
  have hb : (n - 1) * m = (n - 2) * m + m := by
    rw [show n - 1 = n - 2 + 1 by omega, Nat.add_mul, one_mul]
  have hn' := Nat.sub_add_cancel hnone
  have hnm : n * m = (n - 1) * m + m := by
    conv_lhs => rw [← hn', Nat.add_mul, one_mul]
  have hm' : Even (m - 1) := Nat.Odd.sub_odd hm odd_one
  have ha : Odd (n - 2) := Nat.Odd.sub_even hntwo ho (by simp)
  have hnpar : Even (n * m - 1) := Nat.Odd.sub_odd (ho.mul hm) odd_one
  have hapar : Even ((n - 2) * m - 1) := Nat.Odd.sub_odd (ha.mul hm) odd_one
  have hs₁ : (n - 1) * m - (n - 2) * m = m := by omega
  have hs₂ : n * m - (n - 1) * m = m := by omega
  simp only [Nat.card_Ioo, Nat.sub_zero, eq_self, true_and]
  change Even (n * m - 1) ∧
    ((n - 1) * m - (n - 2) * m - 1 = m - 1 ∧ Even ((n - 1) * m - (n - 2) * m - 1)) ∧
    (n * m - (n - 1) * m - 1 = m - 1 ∧ Even (n * m - (n - 1) * m - 1)) ∧
    Even ((n - 2) * m - 1)
  rw [hs₁, hs₂]
  exact ⟨hnpar, ⟨rfl, hm'⟩, ⟨rfl, hm'⟩, hapar⟩

end OddDirectProductFactors
