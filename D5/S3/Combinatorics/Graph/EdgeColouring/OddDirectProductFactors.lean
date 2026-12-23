/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Base matchings and residual cycles for odd complete graph direct products. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.ColumnPermutation
import D5.S3.Combinatorics.Graph.EdgeColouring.Walecki
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace OddDirectProductFactors

open SimpleGraph
open Walecki (Row)

variable {r n : ℕ} [NeZero r]

abbrev Position (r : ℕ) := Fin (2 * r + 1)
abbrev Vertex (r n : ℕ) := Row r × ZMod n

/-- The complete graph direct product on Walecki rows and cyclic columns. -/
def directProduct (r n : ℕ) : SimpleGraph (Vertex r n) where
  Adj x y := x.1 ≠ y.1 ∧ x.2 ≠ y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Rotate the row cycle so the selected antipodal transition starts at zero. -/
def row (i : Fin r) : Position r ≃ Row r :=
  (Equiv.addRight (Walecki.selectedPosition r)).trans (Walecki.rowCycle i)

private theorem row_next_ne (i : Fin r) (p : Position r) : row i p ≠ row i (p + 1) := by
  intro h
  have h' : p + 1 = p + 0 := ((row i).injective h).symm.trans (add_zero p).symm
  have hv := congrArg Fin.val (add_left_cancel h')
  rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * r + 1 by have := NeZero.pos r; omega)] at hv
  exact Nat.one_ne_zero hv

private theorem next_val (p : Position r) :
    (p + 1).val = if p.val < 2 * r then p.val + 1 else 0 := by
  have hr := NeZero.pos r
  have hp := p.isLt
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2 * r + 1 by omega)]
  split <;> split <;> omega

private theorem rowEdge_rotated (i : Fin r) (p : Position r) :
    (Walecki.rowEdge i (p + Walecki.selectedPosition r)).val = s(row i p, row i (p + 1)) := by
  change s(Walecki.rowCycle i (p + Walecki.selectedPosition r),
    Walecki.rowCycle i (p + Walecki.selectedPosition r + 1)) =
      s(Walecki.rowCycle i (p + Walecki.selectedPosition r),
        Walecki.rowCycle i (p + 1 + Walecki.selectedPosition r))
  rw [add_right_comm p]

/-- The successive base shifts, starting at the selected transition. -/
def baseShift (p : Position r) : ZMod n :=
  match p.val with
  | 0 | 1 => 1
  | 2 => -2
  | k + 3 => if k % 2 = 0 then 1 else -1

omit [NeZero r] in
private theorem baseShift_isUnit (ho : Odd n) (p : Position r) :
    IsUnit (baseShift (n := n) p) := by
  have htwo : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr ho.coprime_two_left
  unfold baseShift
  split
  · exact isUnit_one
  · exact isUnit_one
  · exact htwo.neg
  · split
    · exact isUnit_one
    · exact isUnit_one.neg

/-- Use the compiled exceptional permutations at five and seven and the uniform
construction at every larger odd modulus. -/
def columnWitness (hn : 5 ≤ n) (ho : Odd n) : ColumnPermutation.Witness n := by
  by_cases h5 : n = 5
  · subst n
    exact ColumnPermutation.witness5
  by_cases h7 : n = 7
  · subst n
    exact ColumnPermutation.witness7
  exact ColumnPermutation.witnessOdd (by obtain ⟨k, hk⟩ := ho; omega) ho

/-- In the uniform choice, the distinguished input and output scale by four to
two and three. This includes the exact witnesses at five and seven. -/
theorem columnWitness_half (hn : 5 ≤ n) (ho : Odd n) (d : ColumnPermutation.Offset n)
    (hd : 4 * d.val = (2 : ZMod n)) :
    4 * ((columnWitness hn ho).perm d).val = (3 : ZMod n) := by
  by_cases h5 : n = 5
  · subst n
    change 4 * (ColumnPermutation.witness5.perm d).val = (3 : ZMod 5)
    exact (by decide : ∀ a : ColumnPermutation.Offset 5, 4 * a.val = 2 →
      4 * (ColumnPermutation.witness5.perm a).val = 3) d hd
  by_cases h7 : n = 7
  · subst n
    change 4 * (ColumnPermutation.witness7.perm d).val = (3 : ZMod 7)
    exact (by decide : ∀ a : ColumnPermutation.Offset 7, 4 * a.val = 2 →
      4 * (ColumnPermutation.witness7.perm a).val = 3) d hd
  simp only [columnWitness, dite_eq_right h5, dite_eq_right h7]
  exact ColumnPermutation.witnessOdd_half _ ho d hd

private def permAt (w : ColumnPermutation.Witness n) (p : Position r) :
    Equiv.Perm (ColumnPermutation.Offset n) :=
  if p.val = 1 then w.perm else Equiv.refl _

private def nonzeroMul {n : ℕ} (u : (ZMod n)ˣ) :
    {a : ZMod n // a ≠ 0} ≃ {a : ZMod n // a ≠ 0} :=
  u.mulLeft.subtypeEquiv fun a => by
    change a ≠ 0 ↔ (u : ZMod n) * a ≠ 0
    have h : u.mulLeft a ≠ u.mulLeft 0 ↔ a ≠ 0 := u.mulLeft.injective.ne_iff
    change (u : ZMod n) * a ≠ (u : ZMod n) * 0 ↔ a ≠ 0 at h
    rw [mul_zero] at h
    exact h.symm

private def residualSubtype {n : ℕ} [Fact (1 < n)] :
    ColumnPermutation.Offset n ≃ {a : {a : ZMod n // a ≠ 0} // a ≠ ⟨1, one_ne_zero⟩} where
  toFun d := ⟨⟨d.val, d.property.1⟩, fun h => d.property.2 (congrArg Subtype.val h)⟩
  invFun d := ⟨d.val.val, d.val.property, fun h => d.property (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At each directed row transition the base and residual indices are equivalent to
all nonzero offsets. The column permutation acts only on the second transition. -/
noncomputable def offsets (ho : Odd n) [Fact (1 < n)] (w : ColumnPermutation.Witness n)
    (p : Position r) : Option (ColumnPermutation.Offset n) ≃ {a : ZMod n // a ≠ 0} :=
  (Equiv.optionCongr ((permAt w p).trans residualSubtype)).trans <|
    (Equiv.optionSubtypeNe (⟨1, one_ne_zero⟩ : {a : ZMod n // a ≠ 0})).trans <|
      nonzeroMul (baseShift_isUnit ho p).unit

variable [Fact (1 < n)]

omit [NeZero r] in
theorem offsets_base (ho : Odd n) (w : ColumnPermutation.Witness n) (p : Position r) :
    (offsets ho w p none).val = baseShift p := by
  change ((baseShift_isUnit ho p).unit : ZMod n) * 1 = _
  rw [mul_one, IsUnit.unit_spec]

omit [NeZero r] in
theorem offsets_residual (ho : Odd n) (w : ColumnPermutation.Witness n) (p : Position r)
    (d : ColumnPermutation.Offset n) :
    (offsets ho w p (some d)).val =
      baseShift p * (if p.val = 1 then (w.perm d).val else d.val) := by
  change ((baseShift_isUnit ho p).unit : ZMod n) * (permAt w p d).val = _
  rw [IsUnit.unit_spec]
  unfold permAt
  split <;> rfl

private def rowTransition (t : Fin r × Position r) : (⊤ : SimpleGraph (Row r)).edgeSet :=
  Walecki.rowEdge t.1 (t.2 + Walecki.selectedPosition r)

private theorem rowTransition_bijective :
    Function.Bijective (rowTransition (r := r)) := by
  let rotate : Fin r × Position r ≃ Fin r × Position r :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.addRight (Walecki.selectedPosition r))
  suffices h : Function.Bijective (fun t : Fin r × Position r => Walecki.rowEdge t.1 t.2) from
    h.comp rotate.bijective
  constructor
  · intro x y he
    obtain ⟨t, _, ht⟩ := Walecki.rowEdge_existsUnique (Walecki.rowEdge y.1 y.2)
    exact (ht x he).trans (ht y rfl).symm
  · intro e
    obtain ⟨t, ht, _⟩ := Walecki.rowEdge_existsUnique e
    exact ⟨t, ht⟩

/-- An edge index specifies a row transition, its base or residual label, and a source column. -/
abbrev EdgeIndex (r n : ℕ) := (Fin r × Position r) × Option (ColumnPermutation.Offset n) × ZMod n

/-- The native unordered edge specified by an oriented transition and a source column. -/
noncomputable def edge (ho : Odd n) (w : ColumnPermutation.Witness n) (a : EdgeIndex r n) :
    (directProduct r n).edgeSet :=
  let (⟨i, p⟩, d, c) := a
  let h := offsets ho w p d
  ⟨s((row i p, c), (row i (p + 1), c + h.val)), by
    change row i p ≠ row i (p + 1) ∧ c ≠ c + h.val
    exact ⟨row_next_ne i p, fun he => h.property (add_left_cancel (he.symm.trans (add_zero c).symm))⟩⟩

private theorem edge_injective (ho : Odd n) (w : ColumnPermutation.Witness n) :
    Function.Injective (edge (r := r) ho w) := by
  rintro ⟨⟨i, p⟩, d, c⟩ ⟨⟨j, q⟩, e, b⟩ h
  have he := Sym2.eq_iff.mp (congrArg Subtype.val h)
  have ht : (i, p) = (j, q) := rowTransition_bijective.injective (Subtype.ext (by
    change (Walecki.rowEdge i _).val = (Walecki.rowEdge j _).val
    rw [rowEdge_rotated, rowEdge_rotated]
    apply Sym2.eq_iff.mpr
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨congrArg Prod.fst h₁, congrArg Prod.fst h₂⟩
    · exact Or.inr ⟨congrArg Prod.fst h₁, congrArg Prod.fst h₂⟩))
  obtain ⟨hij, hpq⟩ := Prod.mk.inj ht
  subst j
  subst q
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · have hcb : c = b := congrArg Prod.snd h₁
    subst b
    have hde : d = e := (offsets ho w p).injective
      (Subtype.ext (add_left_cancel (congrArg Prod.snd h₂)))
    subst e
    rfl
  · exact (row_next_ne i p (congrArg Prod.fst h₁)).elim

private theorem edge_surjective (ho : Odd n) (w : ColumnPermutation.Witness n) :
    Function.Surjective (edge (r := r) ho w) := by
  rintro ⟨e, he⟩
  induction e using Sym2.ind with
  | h x y =>
    have hxy : x.1 ≠ y.1 ∧ x.2 ≠ y.2 := he
    let re : (⊤ : SimpleGraph (Row r)).edgeSet :=
      ⟨s(x.1, y.1), (top_adj _ _).mpr hxy.1⟩
    obtain ⟨⟨i, p⟩, hrow⟩ := rowTransition_bijective.surjective re
    have hv := congrArg Subtype.val hrow
    change (Walecki.rowEdge i (p + Walecki.selectedPosition r)).val = s(x.1, y.1) at hv
    rw [rowEdge_rotated] at hv
    rcases Sym2.eq_iff.mp hv with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · let a : {a : ZMod n // a ≠ 0} := ⟨y.2 - x.2, sub_ne_zero.mpr hxy.2.symm⟩
      refine ⟨((i, p), (offsets ho w p).symm a, x.2), Subtype.ext (Sym2.eq_iff.mpr
        (Or.inl ⟨Prod.ext hx rfl, Prod.ext hy ?_⟩))⟩
      change x.2 + ((offsets ho w p) ((offsets ho w p).symm a)).val = y.2
      rw [Equiv.apply_symm_apply]
      exact add_sub_cancel x.2 y.2
    · let a : {a : ZMod n // a ≠ 0} := ⟨x.2 - y.2, sub_ne_zero.mpr hxy.2⟩
      refine ⟨((i, p), (offsets ho w p).symm a, y.2), Subtype.ext (Sym2.eq_iff.mpr
        (Or.inr ⟨Prod.ext hy rfl, Prod.ext hx ?_⟩))⟩
      change y.2 + ((offsets ho w p) ((offsets ho w p).symm a)).val = x.2
      rw [Equiv.apply_symm_apply]
      exact add_sub_cancel y.2 x.2

/-- Each native edge has precisely one rotated transition, factor label, and source column. -/
noncomputable def edgeEquiv (ho : Odd n) (w : ColumnPermutation.Witness n) :
    EdgeIndex r n ≃ (directProduct r n).edgeSet :=
  Equiv.ofBijective (edge ho w) ⟨edge_injective ho w, edge_surjective ho w⟩

/-- The base matchings use one common label. Each residual factor belongs to one
row cycle and has its own nonzero offset index other than one. -/
abbrev Factor (r n : ℕ) := Option (Fin r × ColumnPermutation.Offset n)

/-- The factor label of an edge index. -/
def EdgeIndex.factor (a : EdgeIndex r n) : Factor r n :=
  a.2.1.map fun d => (a.1.1, d)

/-- The simple graph consisting of the edges with a given factor label. -/
noncomputable def factorGraph (ho : Odd n) (w : ColumnPermutation.Witness n)
    (f : Factor r n) : SimpleGraph (Vertex r n) :=
  fromEdgeSet {e | ∃ a : EdgeIndex r n, a.factor = f ∧ (edge ho w a).val = e}

private theorem factorGraph_mem_iff (ho : Odd n) (w : ColumnPermutation.Witness n)
    (f : Factor r n) (e : Sym2 (Vertex r n)) :
    e ∈ (factorGraph ho w f).edgeSet ↔
      ∃ a : EdgeIndex r n, a.factor = f ∧ (edge ho w a).val = e := by
  rw [factorGraph, edgeSet_fromEdgeSet]
  constructor
  · exact And.left
  · rintro ⟨a, h, rfl⟩
    refine ⟨⟨a, h, rfl⟩, ?_⟩
    have ht : (edge ho w a).val ∈ (⊤ : SimpleGraph (Vertex r n)).edgeSet :=
      edgeSet_subset_edgeSet.mpr le_top (edge ho w a).property
    simpa only [edgeSet_top, Set.mem_compl_iff] using ht

/-- The factor graphs consist entirely of edges of the complete graph direct product. -/
theorem factorGraph_le (ho : Odd n) (w : ColumnPermutation.Witness n) (f : Factor r n) :
    factorGraph (r := r) ho w f ≤ directProduct r n := by
  apply edgeSet_subset_edgeSet.mp
  intro e he
  obtain ⟨a, _, rfl⟩ := (factorGraph_mem_iff ho w f e).mp he
  exact (edge ho w a).property

/-- Every actual edge of the direct product belongs to one and only one factor. -/
theorem edge_existsUnique_factor (ho : Odd n) (w : ColumnPermutation.Witness n)
    (e : (directProduct r n).edgeSet) :
    ∃! f : Factor r n, e.val ∈ (factorGraph ho w f).edgeSet := by
  obtain ⟨a, ha⟩ := edge_surjective ho w e
  refine ⟨a.factor, (factorGraph_mem_iff ho w _ _).mpr ⟨a, rfl, congrArg Subtype.val ha⟩, ?_⟩
  intro f hf
  obtain ⟨b, hb, he⟩ := (factorGraph_mem_iff ho w f e.val).mp hf
  have hab : b = a := edge_injective ho w (Subtype.ext (he.trans (congrArg Subtype.val ha).symm))
  exact hb.symm.trans (congrArg EdgeIndex.factor hab)

private theorem base_adj_iff (ho : Odd n) (w : ColumnPermutation.Witness n)
    (i : Fin r) (p : Position r) (a b : ZMod n) :
    (factorGraph ho w none).Adj (row i p, a) (row i (p + 1), b) ↔ b = a + baseShift p := by
  change s((row i p, a), (row i (p + 1), b)) ∈ (factorGraph ho w none).edgeSet ↔ _
  rw [factorGraph_mem_iff]
  constructor
  · rintro ⟨⟨⟨j, q⟩, d, c⟩, hf, he⟩
    have hd : d = none := by
      cases d with
      | none => rfl
      | some d =>
        change some (j, d) = none at hf
        cases hf
    subst d
    have hrows := congrArg (Sym2.map Prod.fst) he
    change s(row j q, row j (q + 1)) = s(row i p, row i (p + 1)) at hrows
    have h : (j, q) = (i, p) := rowTransition_bijective.injective
      (Subtype.ext (by simpa only [rowTransition, rowEdge_rotated] using hrows))
    obtain ⟨hj, hq⟩ := Prod.mk.inj h
    subst j
    subst q
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · have hc : c = a := congrArg Prod.snd h₁
      subst c
      have hb : a + (offsets ho w p none).val = b := congrArg Prod.snd h₂
      simpa only [offsets_base] using hb.symm
    · exact (row_next_ne i p (congrArg Prod.fst h₁)).elim
  · rintro rfl
    refine ⟨((i, p), none, a), rfl, Sym2.eq_iff.mpr (Or.inl ⟨rfl, Prod.ext rfl ?_⟩)⟩
    change a + (offsets ho w p none).val = a + baseShift p
    rw [offsets_base]

/-- At every product vertex, the base graph has precisely one neighbor in each other row. -/
theorem base_existsUnique_neighbor (ho : Odd n) (w : ColumnPermutation.Witness n)
    (x : Vertex r n) (y : Row r) (hxy : x.1 ≠ y) :
    ∃! c : ZMod n, (factorGraph ho w none).Adj x (y, c) := by
  let re : (⊤ : SimpleGraph (Row r)).edgeSet := ⟨s(x.1, y), (top_adj _ _).mpr hxy⟩
  obtain ⟨⟨i, p⟩, ht⟩ := rowTransition_bijective.surjective re
  have h := congrArg Subtype.val ht
  change (Walecki.rowEdge i (p + Walecki.selectedPosition r)).val = s(x.1, y) at h
  rw [rowEdge_rotated] at h
  rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have ha : ∀ c, (factorGraph ho w none).Adj x (y, c) ↔ c = x.2 + baseShift p := by
      simpa only [hx, hy, Prod.eta] using base_adj_iff ho w i p x.2
    exact ⟨_, (ha _).mpr rfl, fun c hc => (ha c).mp hc⟩
  · have ha : ∀ c, (factorGraph ho w none).Adj x (y, c) ↔ x.2 = c + baseShift p := by
      intro c
      rw [(factorGraph ho w none).adj_comm x (y, c)]
      simpa only [hx, hy, Prod.eta] using base_adj_iff ho w i p c x.2
    refine ⟨x.2 - baseShift p, (ha _).mpr (sub_add_cancel _ _).symm, ?_⟩
    intro c hc
    exact eq_sub_of_add_eq ((ha c).mp hc).symm

/-- The column displacement after one complete traversal of the rotated row cycle. -/
def displacement (w : ColumnPermutation.Witness n) (d : ColumnPermutation.Offset n) : ZMod n :=
  (w.perm d).val - d.val

private def basePrefix : ℕ → ZMod n
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | k + 3 => if k % 2 = 0 then 0 else 1

omit [Fact (1 < n)] in
private theorem basePrefix_next (p : Position r) :
    basePrefix (n := n) (p + 1).val = basePrefix p.val + baseShift p := by
  have hr := NeZero.pos r
  have hp := p.isLt
  unfold baseShift
  rw [next_val]
  match hv : p.val with
  | 0 => simp [basePrefix, show 0 < 2 * r by omega]
  | 1 => simp [basePrefix, show 1 < 2 * r by omega, one_add_one_eq_two]
  | 2 => split <;> simp [basePrefix]
  | k + 3 =>
    by_cases hk : k % 2 = 0
    · have hlt : k + 3 < 2 * r := by omega
      have hodd : (k + 1) % 2 ≠ 0 := by omega
      simp [basePrefix, hlt, hk, hodd, Nat.add_assoc]
    · have heven : (k + 1) % 2 = 0 := by omega
      split <;> simp [basePrefix, hk, heven]

/-- The residual column at a position of the first lap, starting at column zero. -/
def residualPrefix (w : ColumnPermutation.Witness n) (d : ColumnPermutation.Offset n)
    (p : Position r) : ZMod n :=
  basePrefix p.val * d.val + if 2 ≤ p.val then displacement w d else 0

private theorem residualPrefix_next (ho : Odd n) (w : ColumnPermutation.Witness n)
    (d : ColumnPermutation.Offset n) (p : Position r) :
    residualPrefix w d (p + 1) + (if p.val = 2 * r then displacement w d else 0) =
      residualPrefix w d p + (offsets ho w p (some d)).val := by
  have hr := NeZero.pos r
  have hp := p.isLt
  rw [offsets_residual]
  unfold residualPrefix
  rw [basePrefix_next, next_val]
  by_cases hlast : p.val = 2 * r
  · simp only [ite_eq_right (show ¬ p.val < 2 * r by omega), ite_eq_left hlast,
      ite_eq_right (show ¬ 2 ≤ 0 by decide), ite_eq_right (show p.val ≠ 1 by omega),
      ite_eq_left (show 2 ≤ p.val by omega), add_zero]
    ring
  · have hlt : p.val < 2 * r := by omega
    by_cases hsecond : p.val = 1
    · have hshift : baseShift (n := n) p = 1 := by simp [baseShift, hsecond]
      simp only [ite_eq_left hlt, ite_eq_right hlast, ite_eq_left hsecond, hshift]
      rw [hsecond]
      norm_num [displacement]
      ring
    · have hs : 2 ≤ p.val + 1 ↔ 2 ≤ p.val := by omega
      simp only [ite_eq_left hlt, ite_eq_right hlast, ite_eq_right hsecond, hs, add_zero]
      ring

/-- Multiplication by the unit lap displacement followed by translation by the
prefix column gives a bijective vertex parametrization. The first coordinate
of the input is the lap, and the second is the position inside the row cycle. -/
noncomputable def lapVertices (w : ColumnPermutation.Witness n) (i : Fin r)
    (d : ColumnPermutation.Offset n) : ZMod n × Position r ≃ Vertex r n :=
  (Equiv.prodCongrLeft fun p =>
    (w.unit_displacement d).unit.mulRight.trans (Equiv.addRight (residualPrefix w d p))).trans <|
    (Equiv.prodComm _ _).trans (Equiv.prodCongr (row i) (Equiv.refl _))

omit [Fact (1 < n)] in
theorem lapVertices_apply (w : ColumnPermutation.Witness n) (i : Fin r)
    (d : ColumnPermutation.Offset n) (t : ZMod n) (p : Position r) :
    lapVertices w i d (t, p) = (row i p, t * displacement w d + residualPrefix w d p) := by
  change (row i p, t * ((w.unit_displacement d).unit : ZMod n) + residualPrefix w d p) = _
  rw [IsUnit.unit_spec]
  rfl

/-- The next step preserves the lap except at the closing transition, where it adds one. -/
theorem lapVertices_step (ho : Odd n) (w : ColumnPermutation.Witness n) (i : Fin r)
    (d : ColumnPermutation.Offset n) (t : ZMod n) (p : Position r) :
    (edge ho w ((i, p), some d, (lapVertices w i d (t, p)).2)).val =
      s(lapVertices w i d (t, p),
        lapVertices w i d (t + (if p.val = 2 * r then 1 else 0), p + 1)) := by
  simp only [lapVertices_apply]
  apply Sym2.eq_iff.mpr
  refine Or.inl ⟨rfl, Prod.ext rfl ?_⟩
  change t * displacement w d + residualPrefix w d p + (offsets ho w p (some d)).val =
    (t + (if p.val = 2 * r then 1 else 0)) * displacement w d + residualPrefix w d (p + 1)
  rw [add_mul, add_assoc, ← residualPrefix_next ho w d p, add_assoc, add_left_cancel_iff]
  split <;> simp [add_comm]

private theorem fin_next_val {m : ℕ} [NeZero m] (hm : 1 < m) (p : Fin m) :
    (p + 1).val = if p.val + 1 < m then p.val + 1 else 0 := by
  have hp := p.isLt
  rw [Fin.val_add_eq_ite, Fin.val_one', Nat.mod_eq_of_lt hm]
  split <;> split <;> omega

omit [Fact (1 < n)] in
private theorem flatten_next [NeZero n] (hn : 1 < n) (t : Fin n) (p : Position r) :
    finProdFinEquiv (t + (if p.val = 2 * r then 1 else 0), p + 1) =
      finProdFinEquiv (t, p) + 1 := by
  let m := 2 * r + 1
  have hm : 1 < m := by have := NeZero.pos r; dsimp [m]; omega
  have hnm : 1 < n * m := by
    have h := Nat.le_mul_of_pos_left m (by omega : 0 < n)
    omega
  have ht := t.isLt
  have hp : p.val < m := p.isLt
  have hle : m * (t.val + 1) ≤ m * n := Nat.mul_le_mul_left m (by omega)
  apply Fin.ext
  rw [fin_next_val hnm]
  change (p + 1).val + m * (t + (if p.val = 2 * r then 1 else 0)).val =
    if p.val + m * t.val + 1 < n * m then p.val + m * t.val + 1 else 0
  rw [fin_next_val hm, Nat.mul_comm n m]
  by_cases he : p.val = 2 * r
  · have hlast : p.val + 1 = m := by dsimp [m]; omega
    have hsplit : p.val + m * t.val + 1 = m * (t.val + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← hlast]
      omega
    rw [hlast, ite_eq_right (Nat.lt_irrefl m), ite_eq_left he, fin_next_val hn,
      hsplit, zero_add]
    by_cases h : t.val + 1 < n
    · rw [ite_eq_left h, ite_eq_left (Nat.mul_lt_mul_of_pos_left h (by omega))]
    · have heq : t.val + 1 = n := by omega
      rw [ite_eq_right h, mul_zero, heq, ite_eq_right (Nat.lt_irrefl _)]
  · have hnext : p.val + 1 < m := by dsimp [m] at *; omega
    have hlt : p.val + m * t.val + 1 < m * n := by
      rw [Nat.mul_add, Nat.mul_one] at hle
      omega
    rw [ite_eq_left hnext, ite_eq_right he, add_zero, ite_eq_left hlt]
    omega

private noncomputable def cycleVertices [NeZero n] (w : ColumnPermutation.Witness n)
    (i : Fin r) (d : ColumnPermutation.Offset n) : Fin (n * (2 * r + 1)) ≃ Vertex r n :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodCongr (ZMod.finEquiv n).toEquiv (Equiv.refl _)).trans (lapVertices w i d)

private theorem cycleVertices_next [NeZero n] (w : ColumnPermutation.Witness n)
    (i : Fin r) (d : ColumnPermutation.Offset n) (t : Fin n) (p : Position r) :
    cycleVertices w i d (finProdFinEquiv (t, p) + 1) =
      lapVertices w i d ((ZMod.finEquiv n t) + (if p.val = 2 * r then 1 else 0), p + 1) := by
  rw [← flatten_next (Fact.out : 1 < n)]
  simp only [cycleVertices, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  change lapVertices w i d
    (ZMod.finEquiv n (t + (if p.val = 2 * r then 1 else 0)), p + 1) = _
  rw [map_add]
  split <;> simp

omit [Fact (1 < n)] in
private theorem cycleVertices_at [NeZero n] (w : ColumnPermutation.Witness n)
    (i : Fin r) (d : ColumnPermutation.Offset n) (t : Fin n) (p : Position r) :
    cycleVertices w i d (finProdFinEquiv (t, p)) = lapVertices w i d (ZMod.finEquiv n t, p) := by
  simp [cycleVertices]

private theorem residual_edges [NeZero n] (ho : Odd n) (w : ColumnPermutation.Witness n)
    (i : Fin r) (d : ColumnPermutation.Offset n) (e : Sym2 (Vertex r n)) :
    e ∈ (factorGraph ho w (some (i, d))).edgeSet ↔
      ∃ k, e = s(cycleVertices w i d k, cycleVertices w i d (k + 1)) := by
  rw [factorGraph_mem_iff]
  constructor
  · rintro ⟨⟨⟨j, p⟩, a, c⟩, hf, rfl⟩
    cases a with
    | none => cases hf
    | some a =>
      have ⟨hj, ha⟩ := Prod.mk.inj (Option.some.inj hf)
      change j = i at hj
      subst j
      subst a
      obtain ⟨⟨t, q⟩, hv⟩ := (lapVertices w i d).surjective (row i p, c)
      have hq : q = p := (row i).injective (by simpa only [lapVertices_apply] using congrArg Prod.fst hv)
      subst q
      obtain ⟨z, rfl⟩ := (ZMod.finEquiv n).surjective t
      refine ⟨finProdFinEquiv (z, p), ?_⟩
      rw [cycleVertices_at, cycleVertices_next, ← lapVertices_step ho]
      rw [hv]
  · rintro ⟨k, rfl⟩
    obtain ⟨⟨t, p⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [cycleVertices_at, cycleVertices_next, ← lapVertices_step ho]
    exact ⟨_, rfl, rfl⟩

private theorem cycle_adj_iff {m : ℕ} [NeZero m] (hm : 1 < m) (x y : Fin m) :
    (cycleGraph m).Adj x y ↔ y = x + 1 ∨ x = y + 1 := by
  have h : (1 : Fin m).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt hm]
  rw [cycleGraph_adj', ← h, Fin.val_inj, Fin.val_inj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  rw [or_comm, add_comm (1 : Fin m) x, add_comm (1 : Fin m) y]

/-- Each residual factor is the native cycle on all product vertices. The cyclic
order advances the row position first and the lap index at the closing transition. -/
noncomputable def residualCycleIso [NeZero n] (ho : Odd n) (w : ColumnPermutation.Witness n)
    (i : Fin r) (d : ColumnPermutation.Offset n) :
    cycleGraph (n * (2 * r + 1)) ≃g factorGraph ho w (some (i, d)) where
  toEquiv := cycleVertices w i d
  map_rel_iff' := by
    intro x y
    let f := cycleVertices w i d
    change s(f x, f y) ∈ (factorGraph ho w (some (i, d))).edgeSet ↔ _
    have hn : 1 < n := Fact.out
    have hm : 1 < n * (2 * r + 1) := by
      have h := Nat.le_mul_of_pos_right n (by omega : 0 < 2 * r + 1)
      omega
    rw [residual_edges, cycle_adj_iff hm]
    constructor
    · rintro ⟨k, hk⟩
      rcases Sym2.eq_iff.mp hk with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ((f.injective hy).trans (congrArg (· + 1) (f.injective hx).symm))
      · exact Or.inr ((f.injective hx).trans (congrArg (· + 1) (f.injective hy).symm))
    · rintro (rfl | rfl)
      · exact ⟨x, rfl⟩
      · exact ⟨y, Sym2.eq_swap⟩

/-- A successor edge of the native cycle is the indexed product edge at the
corresponding lap and row position. -/
theorem residualCycleIso_step [NeZero n] (ho : Odd n) (w : ColumnPermutation.Witness n)
    (i : Fin r) (d : ColumnPermutation.Offset n) (t : Fin n) (p : Position r) :
    let k := finProdFinEquiv (t, p)
    s(residualCycleIso ho w i d k, residualCycleIso ho w i d (k + 1)) =
      (edge ho w ((i, p), some d, (lapVertices w i d (ZMod.finEquiv n t, p)).2)).val := by
  change s(cycleVertices w i d (finProdFinEquiv (t, p)),
    cycleVertices w i d (finProdFinEquiv (t, p) + 1)) = _
  rw [cycleVertices_at, cycleVertices_next, ← lapVertices_step ho]

end OddDirectProductFactors
