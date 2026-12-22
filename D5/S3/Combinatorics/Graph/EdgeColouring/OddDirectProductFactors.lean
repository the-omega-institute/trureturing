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

end OddDirectProductFactors
