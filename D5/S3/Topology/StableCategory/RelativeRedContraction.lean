/- GID: D5/S3/Topology/StableCategory/RelativeRedContraction
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/RelativeRedContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A simplex gate and private cap marks extend a categorical red region. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.ExceptionalEdgeCover

/-! Categorical extension over a simplex gate with isolated cap contacts. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.RelativeRedContraction

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open Relation (EqvGen)

open private map_fence from D5.S3.Topology.SubdivisionCategoricalCover
open private fence_pi from D5.S3.Topology.StableCategory.ExceptionalEdgeCover

private theorem categorical_of_partitioned_endpoint {P I : Type*} [PartialOrder P]
    [Finite I] {U T : Set P} {endRow : U →o P}
    (path : EqvGen (· ≤ ·) (OrderEmbedding.subtype U).toOrderHom endRow)
    (label : U → Option I)
    (constantOnComparables : ∀ ⦃s t⦄, s ≤ t → label s = label t)
    (endpoint : I → P)
    (lands : ∀ s, match label s with
      | none => endRow s ∈ T
      | some i => endRow s = endpoint i)
    (oldCat : Categorical T)
    (connected : ∀ i p, EqvGen (· ≤ ·) (endpoint i) p) :
    Categorical U := by
  obtain ⟨p, hp⟩ := oldCat
  classical
  have old {s : U} (h : label s = none) : endRow s ∈ T := by
    simpa only [h] using lands s
  let row (f : T →o P) : U →o P :=
    ⟨fun s => if h : label s = none then f ⟨endRow s, old h⟩ else endRow s, by
      intro s t hst
      have he := constantOnComparables hst
      by_cases hs : label s = none
      · have ht := he.symm.trans hs
        simp only [dite_eq_left hs, dite_eq_left ht]
        exact f.monotone (show (⟨endRow s, old hs⟩ : T) ≤ ⟨endRow t, old ht⟩
          from endRow.monotone hst)
      · have ht : label t ≠ none := fun h => hs (he.trans h)
        simpa only [dite_eq_right hs, dite_eq_right ht] using endRow.monotone hst⟩
  have start : row (OrderEmbedding.subtype T).toOrderHom = endRow := by
    ext s
    by_cases h : label s = none <;> simp [row, h] <;> rfl
  have rowMono : Monotone row := by
    intro f g h
    apply OrderHom.le_def.mpr
    intro s
    change (if h : label s = none then f ⟨endRow s, old h⟩ else endRow s) ≤
      (if h : label s = none then g ⟨endRow s, old h⟩ else endRow s)
    by_cases hs : label s = none
    · simpa only [dite_eq_left hs] using OrderHom.le_def.mp h (⟨endRow s, old hs⟩ : T)
    · simp only [dite_eq_right hs, le_refl]
  have middle := map_fence row (fun _ _ h => .rel _ _ (rowMono h)) hp
  rw [start] at middle
  let points (i : Option I) : P := match i with
    | none => p
    | some j => endpoint j
  let carry (f : Option I → P) : U →o P :=
    ⟨fun s => f (label s), fun s t h => le_of_eq (congrArg f (constantOnComparables h))⟩
  have aligned : EqvGen (· ≤ ·) points (fun _ => p) := by
    apply fence_pi
    intro i
    cases i with
    | none => exact .refl _
    | some j => exact connected j p
  have join : carry points = row (OrderHom.const T p) := by
    ext s
    change points (label s) =
      (if h : label s = none then (OrderHom.const T p) ⟨endRow s, old h⟩ else endRow s)
    by_cases hn : label s = none
    · rw [dite_eq_left hn]
      change points (label s) = p
      simp only [hn, points]
    · rw [dite_eq_right hn]
      have hs : ∃ i, label s = some i := by
        cases hi : label s with
        | none => exact (hn hi).elim
        | some i => exact ⟨i, rfl⟩
      obtain ⟨i, hi⟩ := hs
      have h : endRow s = endpoint i := by simpa only [hi] using lands s
      simpa only [hi, points] using h.symm
  have carryMono : Monotone carry := by
    intro f g h
    exact OrderHom.le_def.mpr (fun s => (show ∀ i, f i ≤ g i from h) (label s))
  have finish := map_fence carry (fun _ _ h => .rel _ _ (carryMono h)) aligned
  rw [join] at finish
  exact ⟨p, .trans _ _ _ path (.trans _ _ _ middle finish)⟩

variable {V I : Type*} [DecidableEq V] [Finite I]
  {K R : PreAbstractSimplicialComplex V}

/-- In a gluing along a simplex, keep the old red region and move the new
red faces through their nonempty intersection with the gate. A private
mark can first raise its cofaces to a unique cap. When a cap cannot
reach the old red region, its red interval is a separate component. -/
theorem categorical_of_cap_attachment
    (Red : Set (Face K)) (gate : Face K) (hgate : gate.val ∈ R)
    (mark cap : I → Face K)
    (private_mark : ∀ i, (mark i).val ∉ R)
    (bounded : ∀ i {s : Face K}, s ∈ Red → mark i ≤ s → s ≤ cap i)
    (different_caps : ∀ i j, mark i ≤ cap j → i = j)
    (old_below_new : ∀ {s t : Face K}, t ∈ Red → s.val ∈ R → t.val ∉ R → s ≤ t → s ≤ gate)
    (new_red : ∀ s ∈ Red, s.val ∉ R →
      (gate ∈ Red ∧ (s.val ∩ gate.val).Nonempty) ∨ ∃ i, mark i ≤ s)
    (detached : ∀ i, (gate ∉ Red ∨ Disjoint (cap i).val gate.val) →
      ∀ s ∈ Red, s ≤ cap i → mark i ≤ s)
    (oldCat : Categorical {s ∈ Red | s.val ∈ R})
    (connected : ∀ i p, EqvGen (· ≤ ·) (cap i) p) :
    Categorical Red := by
  classical
  let Detached (i : I) : Prop := gate ∉ Red ∨ Disjoint (cap i).val gate.val
  let owns (s : Red) : Prop := ∃ i, mark i ≤ s.val
  let owner (s : Red) : Option I := if h : owns s then some h.choose else none
  have owns_of {s : Red} {i : I} (hi : mark i ≤ s.val) : owner s = some i := by
    have h : owns s := ⟨i, hi⟩
    rw [show owner s = some h.choose from dite_eq_left h]
    exact congrArg some (different_caps _ _ (h.choose_spec.trans (bounded i s.property hi)))
  have mark_of {s : Red} {i : I} (hi : owner s = some i) : mark i ≤ s.val := by
    by_cases h : owns s
    · have he : h.choose = i := Option.some.inj (by simpa only [owner, dite_eq_left h] using hi)
      exact he ▸ h.choose_spec
    · simp [owner, h] at hi
  have owner_old {s : Red} (hs : s.val.val ∈ R) : owner s = none := by
    have h : ¬ owns s := by
      rintro ⟨i, hi⟩
      exact private_mark i ((R.isRelLowerSet_faces hs).2 hi
        (K.isRelLowerSet_faces (mark i).property).1)
    exact dite_eq_right h
  let raise : Red →o Face K :=
    ⟨fun s => (owner s).elim s.val cap, by
      intro s t hst
      change s.val ≤ t.val at hst
      cases hs : owner s with
      | none =>
        cases ht : owner t with
        | none => simpa only [hs, ht, Option.elim] using hst
        | some j => simpa only [hs, ht, Option.elim] using
            hst.trans (bounded j t.property (mark_of ht))
      | some i =>
        have ht := owns_of ((mark_of hs).trans hst)
        simp only [hs, ht, Option.elim, le_refl]⟩
  have leRaise (s : Red) : s.val ≤ raise s := by
    cases hs : owner s with
    | none => simp only [raise, OrderHom.coe_mk, hs, Option.elim, le_refl]
    | some i =>
      simpa only [raise, OrderHom.coe_mk, hs, Option.elim] using (bounded i s.property (mark_of hs))
  have raiseOld {s : Red} (hs : s.val.val ∈ R) : raise s = s.val := by
    simp only [raise, OrderHom.coe_mk, owner_old hs, Option.elim]
  let label (s : Red) := (owner s).filter (fun i => decide (Detached i))
  have labelled {s : Red} {i : I} (h : label s = some i) :
      owner s = some i ∧ Detached i := by
    cases hs : owner s with
    | none => simp [label, hs] at h
    | some j =>
      have h' : j = i ∧ Detached i := by simpa [label, hs] using h
      exact ⟨congrArg some h'.1, h'.2⟩
  have label_of {s : Red} {i : I} (hi : mark i ≤ s.val) (hd : Detached i) :
      label s = some i := by simp [label, owns_of hi, hd]
  have sameLabel ⦃s t : Red⦄ (hst : s ≤ t) : label s = label t := by
    have hv : s.val ≤ t.val := hst
    cases hs : label s with
    | none =>
      cases ht : label t with
      | none => rfl
      | some j =>
        obtain ⟨hj, hd⟩ := labelled ht
        have hc := hv.trans (bounded j t.property (mark_of hj))
        exact hs.symm.trans (label_of (detached j hd s.val s.property hc) hd)
    | some i =>
      obtain ⟨hi, hd⟩ := labelled hs
      exact (label_of ((mark_of hi).trans hv) hd).symm
  have oldGate {s : Red} {t : Red} (hs : s.val.val ∈ R) (ht : t.val.val ∉ R)
      (hst : s ≤ t) : s.val ≤ gate := old_below_new t.property hs ht hst
  have noNewBelowOld {s t : Red} (ht : t.val.val ∈ R) (hst : s ≤ t) :
      s.val.val ∈ R := (R.isRelLowerSet_faces ht).2 hst
        (K.isRelLowerSet_faces s.val.property).1
  have hit {s : Red} (hlabel : label s = none) (hs : s.val.val ∉ R) :
      gate ∈ Red ∧ ((raise s).val ∩ gate.val).Nonempty := by
    cases ho : owner s with
    | none =>
      rcases new_red s.val s.property hs with h | ⟨i, hi⟩
      · simpa only [raise, OrderHom.coe_mk, ho, Option.elim] using h
      · have he : (none : Option I) = some i := ho.symm.trans (owns_of hi)
        cases he
    | some i =>
      have hd : ¬ Detached i := by
        intro h
        have he : (none : Option I) = some i :=
          hlabel.symm.trans (label_of (mark_of ho) h)
        cases he
      refine ⟨not_not.mp (fun h => hd (Or.inl h)), ?_⟩
      simpa only [raise, OrderHom.coe_mk, ho, Option.elim, Finset.disjoint_iff_inter_eq_empty,
        Finset.nonempty_iff_ne_empty] using (fun h => hd (Or.inr h) :
          ¬ Disjoint (cap i).val gate.val)
  let cutOut (s : Red) (hl : label s = none) (hs : s.val.val ∉ R) : Face K :=
    ⟨(raise s).val ∩ gate.val, (K.isRelLowerSet_faces (raise s).property).2
      Finset.inter_subset_left (hit hl hs).2⟩
  let cutValue (s : Red) : Face K :=
    if hl : label s = none then
      if hs : s.val.val ∈ R then s.val else cutOut s hl hs
    else raise s
  let endValue (s : Red) : Face K :=
    if label s = none then
      if s.val.val ∈ R then s.val else gate
    else raise s
  have cutMono : Monotone cutValue := by
    intro s t hst
    have hv : s.val ≤ t.val := hst
    have he := sameLabel hst
    by_cases hs : label s = none
    · have ht := he.symm.trans hs
      by_cases hos : s.val.val ∈ R
      · by_cases hot : t.val.val ∈ R
        · simpa only [cutValue, dite_eq_left hs, dite_eq_left ht, dite_eq_left hos,
            dite_eq_left hot] using hv
        · simp only [cutValue, dite_eq_left hs, dite_eq_left ht, dite_eq_left hos,
            dite_eq_right hot]
          exact Finset.subset_inter (hv.trans (leRaise t)) (oldGate hos hot hst)
      · have hot : t.val.val ∉ R := fun h => hos (noNewBelowOld h hst)
        simp only [cutValue, dite_eq_left hs, dite_eq_left ht, dite_eq_right hos,
          dite_eq_right hot]
        exact Finset.inter_subset_inter (raise.monotone hst) (Finset.Subset.refl _)
    · have ht : label t ≠ none := fun h => hs (he.trans h)
      simpa only [cutValue, dite_eq_right hs, dite_eq_right ht] using raise.monotone hst
  have endMono : Monotone endValue := by
    intro s t hst
    have hv : s.val ≤ t.val := hst
    have he := sameLabel hst
    by_cases hs : label s = none
    · have ht := he.symm.trans hs
      by_cases hos : s.val.val ∈ R
      · by_cases hot : t.val.val ∈ R
        · simpa only [endValue, ite_eq_left hs, ite_eq_left ht, ite_eq_left hos, ite_eq_left hot]
            using hv
        · simpa only [endValue, ite_eq_left hs, ite_eq_left ht, ite_eq_left hos, ite_eq_right hot]
            using oldGate hos hot hst
      · have hot : t.val.val ∉ R := fun h => hos (noNewBelowOld h hst)
        simp only [endValue, ite_eq_left hs, ite_eq_left ht, ite_eq_right hos,
          ite_eq_right hot, le_refl]
    · have ht : label t ≠ none := fun h => hs (he.trans h)
      simpa only [endValue, ite_eq_right hs, ite_eq_right ht] using raise.monotone hst
  let cut : Red →o Face K := ⟨cutValue, cutMono⟩
  let endRow : Red →o Face K := ⟨endValue, endMono⟩
  have cut_le_raise : cut ≤ raise := by
    apply OrderHom.le_def.mpr
    intro s
    by_cases hs : label s = none
    · by_cases ho : s.val.val ∈ R
      · simpa only [cut, OrderHom.coe_mk, cutValue, dite_eq_left hs, dite_eq_left ho]
          using leRaise s
      · simp only [cut, OrderHom.coe_mk, cutValue, dite_eq_left hs, dite_eq_right ho]
        exact Finset.inter_subset_left
    · simp [cut, cutValue, hs]
  have cut_le_end : cut ≤ endRow := by
    apply OrderHom.le_def.mpr
    intro s
    by_cases hs : label s = none
    · by_cases ho : s.val.val ∈ R
      · simp [cut, cutValue, endRow, endValue, hs, ho]
      · simp only [cut, cutValue, endRow, endValue, OrderHom.coe_mk, dite_eq_left hs,
          dite_eq_right ho, ite_eq_left hs, ite_eq_right ho]
        exact Finset.inter_subset_right
    · simp [cut, cutValue, endRow, endValue, hs]
  have land (s : Red) : match label s with
      | none => endRow s ∈ {s ∈ Red | s.val ∈ R}
      | some i => endRow s = cap i := by
    cases hs : label s with
    | some i =>
      change endValue s = cap i
      simp only [endValue, hs, Option.some_ne_none, ite_false]
      change (owner s).elim s.val cap = cap i
      rw [(labelled hs).1]
      rfl
    | none =>
      by_cases ho : s.val.val ∈ R
      · simpa only [endRow, endValue, OrderHom.coe_mk, ite_eq_left hs, ite_eq_left ho]
          using (show s.val ∈ {s ∈ Red | s.val ∈ R} from ⟨s.property, ho⟩)
      · simpa only [endRow, endValue, OrderHom.coe_mk, ite_eq_left hs, ite_eq_right ho]
          using (show gate ∈ {s ∈ Red | s.val ∈ R} from ⟨(hit hs ho).1, hgate⟩)
  apply categorical_of_partitioned_endpoint (endRow := endRow) _ label sameLabel cap land oldCat
    connected
  exact .trans _ _ _ (.rel _ _ leRaise)
    (.trans _ _ _ (.symm _ _ (.rel _ _ cut_le_raise)) (.rel _ _ cut_le_end))

end D5.S3.Topology.StableCategory.RelativeRedContraction
