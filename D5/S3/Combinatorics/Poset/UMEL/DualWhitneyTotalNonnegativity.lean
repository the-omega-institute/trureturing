/- GID: D5/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The dual of a UMEL-shellable poset has a totally nonnegative Whitney matrix. -/

import D5.S3.Combinatorics.Poset.UMEL.Shellability
import D5.S3.Combinatorics.Poset.UMEL.RankGrid
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Cover
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Fin

/-! The dual of a UMEL-shellable poset has a totally nonnegative Whitney matrix. -/

namespace CFL

namespace Poset

open scoped CFL.Poset

section CoverCounting

open Quiver

variable {P Λ : Type*} [PartialOrder P] [LinearOrder Λ]

omit [LinearOrder Λ] in
private theorem labels_comp (label : EdgeLabel P Λ) {x y z : P} (p : Path x y) (q : Path y z) :
    labels label (p.comp q) = labels label p ++ labels label q := by
  induction q with
  | nil => simp [labels]
  | cons q e ih => simp [labels, ih, List.concat_eq_append, List.append_assoc]

omit [LinearOrder Λ] in
private theorem labels_first (label : EdgeLabel P Λ) {x y z : P} (e : x ⟶ y) (q : Path y z) :
    labels label (e.toPath.comp q) = label e :: labels label q := by
  rw [labels_comp]
  rfl

private theorem le_of_path {x y : P} (p : Path x y) : x ≤ y := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih => exact ih.trans e.down.le

section Rank

variable {n : ℕ} (rank : P → Fin (n + 1))
variable (step : ∀ {x y : P}, x ⋖ y → (rank y).val = (rank x).val + 1)

include step in
private theorem rank_path {x y : P} (p : Path x y) :
    (rank y).val = (rank x).val + p.length := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [step e.down, ih, Path.length_cons, Nat.add_assoc]

include step in
private theorem path_visits_rank {x y : P} (p : Path x y) (r : Fin (n + 1))
    (hx : rank x ≤ r) (hy : r ≤ rank y) : ∃ z, rank z = r := by
  induction p with
  | nil => exact ⟨x, le_antisymm hx hy⟩
  | @cons a b p e ih =>
    by_cases h : r ≤ rank a
    · exact ih h
    · have hr := step e.down
      refine ⟨b, Fin.ext ?_⟩
      change r.val ≤ (rank b).val at hy
      change ¬ r.val ≤ (rank a).val at h
      omega

include step in
private theorem rank_surjective [BoundedOrder P]
    (hbot : rank ⊥ = 0) (htop : rank ⊤ = Fin.last n)
    {label : EdgeLabel P Λ} (hel : IsEL label) : Function.Surjective rank := by
  intro r
  obtain ⟨p, _⟩ := hel ⊥ ⊤ bot_le
  apply path_visits_rank rank step p r
  · simp [hbot]
  · simpa [htop] using Fin.le_last r

variable [Fintype P]

@[instance_reducible] noncomputable def pathFintype (x y : P) : Fintype (Path x y) :=
  Path.fintypeOfRank (fun x => n - (rank x).val) (by
    intro a b e
    have hr := step e.down
    have hb := (rank b).isLt
    omega) x y

private noncomputable def chainCount (label : EdgeLabel P Λ) (lower : Option Λ) (x : P)
    (s : Fin (n + 1)) : ℤ := by
  classical
  letI (a b : P) := pathFintype rank step a b
  exact ∑ y : {y : P // rank y = s}, ∑ p : Path x y.val,
    if (lower.toList ++ labels label p).Pairwise (· ≤ ·) then 1 else 0

private noncomputable def upperCount (rank : P → Fin (n + 1)) (x : P) (s : Fin (n + 1)) : ℕ := by
  classical
  exact Fintype.card {y : P // x ≤ y ∧ rank y = s}

private theorem chainCount_none_eq_upperCount (label : EdgeLabel P Λ) (hel : IsEL label)
    (x : P) (s : Fin (n + 1)) :
    chainCount rank step label none x s = (upperCount rank x s : ℤ) := by
  classical
  let (a b : P) := pathFintype rank step a b
  have hterm (y : {y : P // rank y = s}) :
      (∑ p : Path x y.val, if Rising label p then (1 : ℤ) else 0) =
        if x ≤ y.val then 1 else 0 := by
    by_cases hxy : x ≤ y.val
    · obtain ⟨p, hp, uniq, _⟩ := hel x y.val hxy
      rw [Finset.sum_eq_single p]
      · simp [hp, hxy]
      · intro q _ hq
        simp [show ¬ Rising label q from fun hr => hq (uniq q hr)]
      · simp
    · have : IsEmpty (Path x y.val) := ⟨fun p => hxy (le_of_path p)⟩
      simp [hxy]
  calc
    _ = ∑ y : {y : P // rank y = s}, if x ≤ y.val then (1 : ℤ) else 0 :=
      by
        unfold chainCount
        simp only [Option.toList, List.nil_append]
        apply Finset.sum_congr rfl
        intro y _
        rw [← hterm y]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : Rising label p
        · simp [hp, show (labels label p).Pairwise (· ≤ ·) from hp]
        · simp [hp, show ¬ (labels label p).Pairwise (· ≤ ·) from hp]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      unfold upperCount
      rw [← Fintype.card_of_subtype (p := fun y : {y : P // rank y = s} => x ≤ y.val)
        _ (by simp)]
      exact Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
        (fun y : P => rank y = s) (fun y : P => x ≤ y)).trans
        (Equiv.subtypeEquivRight (fun _ => and_comm)))

end Rank

section LabelIndex
variable [Fintype P]

private noncomputable def outLabels (label : EdgeLabel P Λ) (x : P) : Finset Λ := by
  classical
  exact Finset.univ.image (fun y : {y : P // x ⋖ y} => label ⟨y.2⟩)

private theorem edgeLabel_mem (label : EdgeLabel P Λ) {x y : P} (e : x ⟶ y) :
    label e ∈ outLabels label x := by
  classical
  apply Finset.mem_image.2
  exact ⟨⟨y, e.down⟩, Finset.mem_univ _, rfl⟩

private noncomputable def labelIndex (label : EdgeLabel P Λ) {x y : P} (e : x ⟶ y) :
    Fin (outLabels label x).card :=
  ((outLabels label x).orderIsoOfFin rfl).symm ⟨label e, edgeLabel_mem label e⟩

private noncomputable def descentAt (label : EdgeLabel P Λ) (y : P) (v : Λ) : ℕ := by
  classical
  exact ((outLabels label y).filter (fun g => g < v)).card

private noncomputable def widthAt (label : EdgeLabel P Λ) (x : P) (i : ℕ) : ℕ := by
  classical
  exact Fintype.card {y : {y : P // x ⋖ y} // (labelIndex label (PLift.up y.2)).val + 1 = i}

section Uniform
variable {n : ℕ} (rank : P → Fin (n + 1))

private def UniformWidth (label : EdgeLabel P Λ) : Prop :=
  ∀ x y : P, rank x = rank y → ∀ i : ℕ, 0 < i → widthAt label x i = widthAt label y i

private def UniformDescent (label : EdgeLabel P Λ) : Prop :=
  ∀ {a b c d : P} (e : a ⟶ b) (f : c ⟶ d), rank a = rank c →
    (labelIndex label e).val = (labelIndex label f).val →
    descentAt label b (label e) = descentAt label d (label f)

private def MonotonicDescent (label : EdgeLabel P Λ) : Prop :=
  ∀ {a b c d : P} (e : a ⟶ b) (f : c ⟶ d), rank a = rank c →
    (labelIndex label e).val ≤ (labelIndex label f).val →
    descentAt label b (label e) ≤ descentAt label d (label f)

end Uniform
end LabelIndex

end CoverCounting

section LabelsSection

open Quiver

variable {P Λ : Type*} [PartialOrder P] [LinearOrder Λ] [Fintype P]
variable (label : EdgeLabel P Λ)

private theorem exists_labelIndex (x : P) (i : Fin (outLabels label x).card) :
    ∃ (y : P) (e : x ⟶ y), labelIndex label e = i := by
  classical
  let l := (outLabels label x).orderIsoOfFin rfl i
  have hl : l.val ∈ outLabels label x := l.2
  obtain ⟨y, _, hy⟩ := Finset.mem_image.1 hl
  refine ⟨y.val, ⟨y.2⟩, ?_⟩
  unfold labelIndex
  rw [← OrderIso.apply_eq_iff_eq ((outLabels label x).orderIsoOfFin rfl)]
  simp only [OrderIso.apply_symm_apply]
  exact Subtype.ext hy

private theorem widthAt_pos_iff (x : P) {i : ℕ} (hi : 0 < i) :
    0 < widthAt label x i ↔ i ≤ (outLabels label x).card := by
  classical
  unfold widthAt
  rw [Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨y, hy⟩, hj⟩⟩
    change (labelIndex label (x := x) (y := y) ⟨hy⟩).val + 1 = i at hj
    exact hj ▸ (labelIndex label (x := x) (y := y) ⟨hy⟩).isLt
  · intro h
    let j : Fin (outLabels label x).card := ⟨i - 1, by omega⟩
    obtain ⟨y, e, he⟩ := exists_labelIndex label x j
    refine ⟨⟨⟨y, e.down⟩, ?_⟩⟩
    have hj := congrArg Fin.val he
    change (labelIndex label (x := x) (y := y) ⟨e.down⟩).val + 1 = i
    change (labelIndex label e).val = i - 1 at hj
    rw [show PLift.up e.down = e from by cases e; rfl, hj]
    omega

private theorem outLabels_card_uniform {n : ℕ} (rank : P → Fin (n + 1))
    (hu : UniformWidth rank label) {x y : P} (hxy : rank x = rank y) :
    (outLabels label x).card = (outLabels label y).card := by
  apply Nat.le_antisymm
  · by_contra! h
    let i := (outLabels label y).card + 1
    have hi : 0 < i := Nat.succ_pos _
    have hix : i ≤ (outLabels label x).card := by omega
    have hp := (widthAt_pos_iff label x hi).2 hix
    rw [hu x y hxy i hi] at hp
    have bad := (widthAt_pos_iff label y hi).1 hp
    omega
  · by_contra! h
    let i := (outLabels label x).card + 1
    have hi : 0 < i := Nat.succ_pos _
    have hiy : i ≤ (outLabels label y).card := by omega
    have hp := (widthAt_pos_iff label y hi).2 hiy
    rw [hu y x hxy.symm i hi] at hp
    have bad := (widthAt_pos_iff label x hi).1 hp
    omega

private theorem descentAt_le_card (x : P) (v : Λ) :
    descentAt label x v ≤ (outLabels label x).card := by
  classical
  exact Finset.card_filter_le _ _

private theorem descentAt_label {x y : P} (e : x ⟶ y) :
    descentAt label x (label e) = (labelIndex label e).val := by
  classical
  let o := (outLabels label x).orderIsoOfFin rfl
  let i := labelIndex label e
  let t := (outLabels label x).filter (fun g => g < label e)
  have hi : (o i).val = label e :=
    congrArg Subtype.val (o.apply_symm_apply ⟨label e, edgeLabel_mem label e⟩)
  have hpre (j : Fin (outLabels label x).card) : j.val < i.val ↔ (o j).val < label e := by
    rw [← hi]
    exact (o.lt_iff_lt).symm
  let E := (o.toEquiv.subtypeEquiv hpre).trans (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun g : Λ => g ∈ outLabels label x) (fun g => g < label e))
  let _ : Fintype {g : Λ // g ∈ outLabels label x ∧ g < label e} :=
    Fintype.subtype t (fun _ => Finset.mem_filter)
  have hc := Fintype.card_congr E
  have hf₁ : Fintype.card {j : Fin (outLabels label x).card // j.val < i.val} = i.val := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun j : Fin (outLabels label x).card => j.val < i.val))
      (by simp), Fin.card_filter_val_lt, min_eq_right i.isLt.le]
  have hf₂ : Fintype.card {g : Λ // g ∈ outLabels label x ∧ g < label e} = t.card := by
    exact Fintype.card_of_subtype t (fun _ => Finset.mem_filter)
  change Fintype.card {j : Fin (outLabels label x).card // j.val < i.val} =
    Fintype.card {g : Λ // g ∈ outLabels label x ∧ g < label e} at hc
  rw [hf₁, hf₂] at hc
  exact hc.symm

private theorem le_label_iff_descentAt_le_index {x y : P} (e : x ⟶ y) (v : Λ) :
    v ≤ label e ↔ descentAt label x v ≤ (labelIndex label e).val := by
  classical
  rw [← descentAt_label label e]
  unfold descentAt
  constructor
  · intro h
    exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ hg => hg.trans_le h))
  · intro h
    by_contra hn
    have hv : label e < v := lt_of_not_ge hn
    have hsub : ((outLabels label x).filter (· < label e)) ⊂
        ((outLabels label x).filter (· < v)) := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.monotone_filter_right _ (fun _ _ hg => hg.trans hv), ?_⟩
      intro heq
      have hmem : label e ∈ (outLabels label x).filter (· < v) :=
        Finset.mem_filter.2 ⟨edgeLabel_mem label e, hv⟩
      rw [← heq] at hmem
      exact (lt_irrefl _) (Finset.mem_filter.1 hmem).2
    exact (Finset.card_lt_card hsub).not_ge h

end LabelsSection

section ChainRecurrenceSection

open Quiver
open scoped BigOperators

variable {P Λ : Type*} [PartialOrder P] [LinearOrder Λ] [Fintype P]
variable {n : ℕ} (rank : P → Fin (n + 1))
variable (step : ∀ {x y : P}, x ⋖ y → (rank y).val = (rank x).val + 1)
variable (label : EdgeLabel P Λ)

private def Eligible (lower : Option Λ) (a : Λ) : Prop :=
  ∀ x ∈ lower.toList, x ≤ a

private theorem eligible_none (a : Λ) : Eligible none a := by simp [Eligible]
private theorem eligible_some (v a : Λ) : Eligible (some v) a ↔ v ≤ a := by simp [Eligible]

omit [Fintype P] in
private theorem rising_first (lower : Option Λ) {x y z : P} (e : x ⟶ y) (q : Path y z) :
    (lower.toList ++ labels label (e.toPath.comp q)).Pairwise (· ≤ ·) ↔
      Eligible lower (label e) ∧
        ((some (label e)).toList ++ labels label q).Pairwise (· ≤ ·) := by
  rw [labels_first]
  cases lower with
  | none => simp [Eligible]
  | some v =>
    simp only [Option.toList, List.cons_append, List.nil_append, List.pairwise_cons,
      List.mem_cons, forall_eq_or_imp, eligible_some]
    constructor
    · rintro ⟨⟨hv, _⟩, htail⟩
      exact ⟨hv, htail⟩
    · rintro ⟨hv, htail⟩
      exact ⟨⟨hv, fun _ h => hv.trans (htail.1 _ h)⟩, htail⟩

open scoped Classical in
private theorem chainCount_step (lower : Option Λ) (x : P) (s : Fin (n + 1)) (hne : rank x ≠ s) :
    chainCount rank step label lower x s =
      ∑ y : {y : P // x ⋖ y}, if Eligible lower (label (PLift.up y.2)) then
        chainCount rank step label (some (label (PLift.up y.2))) y.val s else 0 := by
  classical
  let (a b : P) := pathFintype rank step a b
  let Target := {y : P // rank y = s}
  let coverEquiv : (Σ y : P, x ⟶ y) ≃ {y : P // x ⋖ y} :=
    { toFun := fun ⟨y, e⟩ => ⟨y, e.down⟩
      invFun := fun y => ⟨y.val, PLift.up y.2⟩
      left_inv := by rintro ⟨y, e⟩; cases e; rfl
      right_inv := by rintro ⟨y, e⟩; rfl }
  let F (y : P) (e : x ⟶ y) (z : Target) :=
    ∑ q : Path y z.val,
      if (lower.toList ++ labels label (e.toPath.comp q)).Pairwise (· ≤ ·) then (1 : ℤ) else 0
  calc
    _ = ∑ z : Target, ∑ y : P, ∑ e : x ⟶ y, F y e z := by
      unfold chainCount
      apply Finset.sum_congr rfl
      intro z _
      have hxz : x ≠ z.val := fun h => hne ((congrArg rank h).trans z.2)
      calc
        _ = ∑ f : Σ y : P, (x ⟶ y) × Path y z.val,
            if (lower.toList ++ labels label (f.2.1.toPath.comp f.2.2)).Pairwise (· ≤ ·)
              then (1 : ℤ) else 0 := by
          symm
          exact Fintype.sum_equiv (CFL.firstEdgeEquiv hxz) _ _ (fun _ => rfl)
        _ = _ := by simp only [Fintype.sum_sigma, Fintype.sum_prod_type, F]
    _ = ∑ z : Target, ∑ f : Σ y : P, x ⟶ y, F f.1 f.2 z := by
      simp only [Fintype.sum_sigma]
    _ = ∑ f : Σ y : P, x ⟶ y, ∑ z : Target, F f.1 f.2 z := Finset.sum_comm
    _ = _ := by
      apply Fintype.sum_equiv coverEquiv
      rintro ⟨y, e⟩
      change (∑ z : Target, F y e z) = if Eligible lower (label e) then _ else _
      by_cases h : Eligible lower (label e)
      · unfold chainCount
        simp only [h, ite_true]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro q _
        change (if (lower.toList ++ labels label (e.toPath.comp q)).Pairwise (· ≤ ·)
          then (1 : ℤ) else 0) =
          (if ((some (label e)).toList ++ labels label q).Pairwise (· ≤ ·) then 1 else 0)
        have hiff := rising_first label lower e q
        by_cases hq : ((some (label e)).toList ++ labels label q).Pairwise (· ≤ ·)
        · simp only [hiff.2 ⟨h, hq⟩, hq, ite_true]
        · simp only [show ¬ _ from fun hp => hq (hiff.1 hp).2, hq, ite_false]
      · simp only [h, ite_false]
        apply Finset.sum_eq_zero
        intro z _
        apply Finset.sum_eq_zero
        intro q _
        simp [show ¬ _ from fun hp => h (rising_first label lower e q |>.1 hp).1]

private theorem chainCount_after (lower : Option Λ) (x : P) (s : Fin (n + 1))
    (hs : s < rank x) : chainCount rank step label lower x s = 0 := by
  classical
  unfold chainCount
  let (a b : P) := pathFintype rank step a b
  apply Finset.sum_eq_zero
  intro y _
  have : IsEmpty (Path x y.val) := ⟨fun p => by
    have h := rank_path rank step p
    have hy := congrArg Fin.val y.2
    change s.val < (rank x).val at hs
    omega⟩
  exact Fintype.sum_empty _

private theorem chainCount_same (lower : Option Λ) (x : P) :
    chainCount rank step label lower x (rank x) = 1 := by
  classical
  unfold chainCount
  let (a b : P) := pathFintype rank step a b
  let t : {y : P // rank y = rank x} := ⟨x, rfl⟩
  rw [Finset.sum_eq_single t]
  · have hone (p : Path x x) : p = .nil := by
      have hr := rank_path rank step p
      exact p.eq_nil_of_length_zero (by omega)
    have huniv : (Finset.univ : Finset (Path x x)) = {Path.nil} := by
      ext p
      simp [hone p]
    change (∑ p : Path x x, if (lower.toList ++ labels label p).Pairwise (· ≤ ·)
      then (1 : ℤ) else 0) = 1
    rw [huniv, Finset.sum_singleton]
    cases lower <;> simp [labels]
  · intro y _ hy
    have : IsEmpty (Path x y.val) := ⟨fun p => by
      have h := rank_path rank step p
      have hr := congrArg Fin.val y.2
      have he := p.eq_of_length_zero (by omega)
      exact hy (Subtype.ext he.symm)⟩
    exact Fintype.sum_empty _
  · simp

end ChainRecurrenceSection

section RankGridSection

open Quiver
open scoped BigOperators

variable {P Λ : Type*} [PartialOrder P] [LinearOrder Λ] [Fintype P]
variable {n : ℕ} (rank : P → Fin (n + 1))
variable (step : ∀ {x y : P}, x ⋖ y → (rank y).val = (rank x).val + 1)
variable (label : EdgeLabel P Λ)
variable (rep : ℕ → P)
variable (hrep : ∀ r : Fin (n + 1), rank (rep r.val) = r)

private noncomputable def height (r : ℕ) : ℕ := (outLabels label (rep r)).card

private noncomputable def widths (r i : ℕ) : ℕ := widthAt label (rep r) i

private noncomputable def descents (r i : ℕ) : ℕ :=
  if hi : 0 < i ∧ i ≤ height label rep r then
    let j : Fin (outLabels label (rep r)).card := ⟨i - 1, by
      exact (Nat.sub_lt hi.1 Nat.one_pos).trans_le hi.2⟩
    let y := (exists_labelIndex label (rep r) j).choose
    let e := ((exists_labelIndex label (rep r) j).choose_spec).choose
    descentAt label y (label e)
  else 0

private theorem descents_get {r i : ℕ} (hi : 0 < i) (hr : i ≤ height label rep r) :
    ∃ (y : P) (e : rep r ⟶ y), (labelIndex label e).val + 1 = i ∧
      descents label rep r i = descentAt label y (label e) := by
  unfold descents
  rw [dite_eq_left ⟨hi, hr⟩]
  dsimp only
  let j : Fin (outLabels label (rep r)).card := ⟨i - 1, by
    exact (Nat.sub_lt hi Nat.one_pos).trans_le hr⟩
  let hex := exists_labelIndex label (rep r) j
  refine ⟨hex.choose, hex.choose_spec.choose, ?_, rfl⟩
  have h := congrArg Fin.val hex.choose_spec.choose_spec
  change _ = i - 1 at h
  omega

include hrep in
private theorem height_at_rank (hu : UniformWidth rank label) (x : P) :
    height label rep (rank x).val = (outLabels label x).card := by
  exact outLabels_card_uniform label rank hu (hrep (rank x))

include hrep in
private theorem widths_at_rank (hu : UniformWidth rank label) (x : P) (i : ℕ) (hi : 0 < i) :
    widths label rep (rank x).val i = widthAt label x i :=
  hu _ _ (hrep (rank x)) i hi

include hrep in
private theorem descents_at_edge (hu : UniformWidth rank label) (hd : UniformDescent rank label)
    {x y : P} (e : x ⟶ y) :
    descents label rep (rank x).val ((labelIndex label e).val + 1) =
      descentAt label y (label e) := by
  have hp := (labelIndex label e).isLt
  have hh := height_at_rank rank label rep hrep hu x
  have hi : (labelIndex label e).val + 1 ≤ height label rep (rank x).val :=
    hh.symm ▸ hp
  obtain ⟨v, f, hf, hv⟩ := descents_get label rep (Nat.succ_pos _) hi
  exact hv.trans (hd f e (hrep (rank x)) (Nat.add_right_cancel hf))

private theorem descents_monotone (hm : MonotonicDescent rank label) :
    ∀ r i j, i ≤ j → j ≤ height label rep r →
      descents label rep r i ≤ descents label rep r j := by
  intro r i j hij hj
  by_cases hi : i = 0
  · subst i
    have hz : descents label rep r 0 = 0 := by
      unfold descents
      split
      · rename_i hn
        exact (Nat.lt_irrefl _ hn.1).elim
      · rfl
    rw [hz]
    exact Nat.zero_le _
  · obtain ⟨a, e, he, ha⟩ := descents_get label rep (by omega : 0 < i) (hij.trans hj)
    obtain ⟨b, f, hf, hb⟩ := descents_get label rep (by omega : 0 < j) hj
    rw [ha, hb]
    exact hm e f rfl (Nat.le_of_succ_le_succ (he.trans_le (hij.trans_eq hf.symm)))

include step hrep in
private theorem descents_bound (hu : UniformWidth rank label)
    (r : Fin (n + 1)) (i : ℕ) (hi : 0 < i) (hL : i ≤ height label rep r.val) :
    r.val + 1 < n + 1 ∧
      descents label rep r.val i ≤ height label rep (r.val + 1) := by
  obtain ⟨y, e, _, hy⟩ := descents_get label rep hi hL
  have hr := congrArg Fin.val (hrep r)
  have hs := step e.down
  have hb := (rank y).isLt
  have heq : r.val + 1 = (rank y).val := by omega
  refine ⟨by omega, ?_⟩
  rw [hy, heq, height_at_rank rank label rep hrep hu y]
  exact descentAt_le_card label y (label e)

private noncomputable def chooseRank (surj : Function.Surjective rank) (r : ℕ) : P :=
  if hr : r < n + 1 then (surj ⟨r, hr⟩).choose else (surj 0).choose

omit [PartialOrder P] [Fintype P] in
private theorem chooseRank_spec (surj : Function.Surjective rank) (r : Fin (n + 1)) :
    rank (chooseRank rank surj r.val) = r := by
  unfold chooseRank
  rw [dite_eq_left r.isLt]
  exact (surj r).choose_spec

end RankGridSection

section CountBridgeSection

open Quiver
open scoped BigOperators

variable {P Λ : Type*} [PartialOrder P] [LinearOrder Λ] [Fintype P]
variable {n : ℕ} (rank : P → Fin (n + 1))
variable (step : ∀ {x y : P}, x ⋖ y → (rank y).val = (rank x).val + 1)
variable (label : EdgeLabel P Λ)
variable (rep : ℕ → P)
variable (hrep : ∀ r : Fin (n + 1), rank (rep r.val) = r)
variable (hu : UniformWidth rank label) (hd : UniformDescent rank label)

private noncomputable def threshold (x : P) : Option Λ → ℕ
  | none => 0
  | some v => descentAt label x v

include hrep hu in
private theorem threshold_bound (x : P) (lower : Option Λ) :
    threshold label x lower ≤ height label rep (rank x).val := by
  rw [height_at_rank rank label rep hrep hu x]
  cases lower with
  | none => exact Nat.zero_le _
  | some v => exact descentAt_le_card label x v

private theorem threshold_iff {x y : P} (e : x ⟶ y) (lower : Option Λ) :
    Eligible lower (label e) ↔
      threshold label x lower ≤ (labelIndex label e).val := by
  cases lower with
  | none => exact iff_of_true (eligible_none _) (Nat.zero_le _)
  | some v => exact (eligible_some _ _).trans (le_label_iff_descentAt_le_index label e v)

private noncomputable def rankIndex {x y : P} (e : x ⟶ y) :
    Fin (height label rep (rank x).val) :=
  (labelIndex label e).cast (height_at_rank rank label rep hrep hu x).symm

open scoped Classical in
private theorem sum_cover_fibers (x : P) (f : Fin (height label rep (rank x).val) → ℤ) :
    (∑ y : {y : P // x ⋖ y}, f (rankIndex rank label rep hrep hu (PLift.up y.2))) =
      ∑ i : Fin (height label rep (rank x).val),
        (widths label rep (rank x).val (i.val + 1) : ℤ) * f i := by
  classical
  let idx (y : {y : P // x ⋖ y}) := rankIndex rank label rep hrep hu (PLift.up y.2)
  rw [← Fintype.sum_fiberwise' idx f]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const, nsmul_eq_mul]
  congr 1
  norm_cast
  rw [widths_at_rank rank label rep hrep hu x _ (Nat.succ_pos _)]
  unfold widthAt
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro y
  constructor
  · intro he
    have hv := congrArg Fin.val he
    exact congrArg (fun j : ℕ => j + 1) hv
  · intro he
    exact Fin.ext (Nat.add_right_cancel he)

private noncomputable def state (x : P) (lower : Option Λ) :
    Grid.Vertex (n + 1) (height label rep) (descents label rep) :=
  ⟨rank x, ⟨threshold label x lower,
    Nat.lt_succ_of_le (threshold_bound rank label rep hrep hu x lower)⟩⟩

include step hrep hu hd in
private theorem chainCount_eq_weightedCount (x : P) (lower : Option Λ) (s : Fin (n + 1)) :
    chainCount rank step label lower x s =
      Grid.weightedCount (widths label rep) (state rank label rep hrep hu x lower) s := by
  classical
  generalize hx : n - (rank x).val = m
  induction m using Nat.strong_induction_on generalizing x lower with
  | h m ih =>
    let r := rank x
    let j : Fin (height label rep r + 1) :=
      ⟨threshold label x lower, Nat.lt_succ_of_le (threshold_bound rank label rep hrep hu x lower)⟩
    change chainCount rank step label lower x s =
      Grid.weightedCount (D := descents label rep) (widths label rep) ⟨r, j⟩ s
    rcases lt_trichotomy r s with hrs | hrs | hers
    · let hr : r.val + 1 < n + 1 := (Nat.succ_le_of_lt hrs).trans_lt s.isLt
      let hD (i : Fin (height label rep r)) :
          descents label rep r (i.val + 1) ≤ height label rep (r.val + 1) :=
        (descents_bound rank step label rep hrep hu r _ (Nat.succ_pos _) i.isLt).2
      let arrive (i : Fin (height label rep r)) :
          Grid.Vertex (n + 1) (height label rep) (descents label rep) :=
        ⟨⟨r.val + 1, hr⟩, ⟨descents label rep r (i.val + 1), Nat.lt_succ_of_le (hD i)⟩⟩
      let term (i : Fin (height label rep r)) : ℤ :=
        if j.val ≤ i.val then Grid.weightedCount (widths label rep) (arrive i) s else 0
      calc
        _ = ∑ y : {y : P // x ⋖ y},
            term (rankIndex rank label rep hrep hu (PLift.up y.2)) := by
          rw [chainCount_step rank step label lower x s hrs.ne]
          apply Finset.sum_congr rfl
          intro y _
          let e : x ⟶ y.val := ⟨y.2⟩
          let i := rankIndex rank label rep hrep hu e
          have hstep := step e.down
          have hy := (rank y.val).isLt
          have hm : n - (rank y.val).val < m := by omega
          have hi := ih _ hm y.val (some (label e)) rfl
          have harr : state rank label rep hrep hu y.val (some (label e)) = arrive i := by
            apply Grid.vertex_eq
            · exact hstep
            · exact (descents_at_edge rank label rep hrep hu hd e).symm
          rw [harr] at hi
          have helig : Eligible lower (label e) ↔ j.val ≤ i.val :=
            threshold_iff label e lower
          change (if Eligible lower (label e) then _ else 0) = term i
          unfold term
          rw [hi]
          by_cases h : Eligible lower (label e)
          · simp [h, helig.1 h]
          · have hno : ¬ j.val ≤ i.val := fun hh => h (helig.2 hh)
            simp [h, hno]
        _ = ∑ i : Fin (height label rep r), (widths label rep r (i.val + 1) : ℤ) * term i :=
          sum_cover_fibers rank label rep hrep hu x term
        _ = _ := by
          rw [Grid.weightedCount_sum_departures (widths label rep) r s hrs hD j]
          apply Finset.sum_congr rfl
          intro i _
          unfold term
          by_cases h : j.val ≤ i.val
          · simp only [h, ite_true]
            rfl
          · simp only [h, ite_false, mul_zero]
    · subst s
      rw [chainCount_same]
      exact (Grid.weightedCount_same_column (widths label rep)
        (⟨r, j⟩ : Grid.Vertex (n + 1) (height label rep) (descents label rep))).symm
    · rw [chainCount_after rank step label lower x s hers]
      exact (Grid.weightedCount_after (widths label rep)
        (⟨r, j⟩ : Grid.Vertex (n + 1) (height label rep) (descents label rep)) s hers).symm

end CountBridgeSection

section DualCounts

variable {P : Type u} [PartialOrder P] [BoundedOrder P] [Fintype P]
variable {n : ℕ}

private structure Grading (rank : P → Fin (n + 1)) : Prop where
  bot : rank ⊥ = 0
  top : rank ⊤ = Fin.last n
  cover : ∀ {x y : P}, x ⋖ y → (rank y).val = (rank x).val + 1

private def dualRank (rank : P → Fin (n + 1)) (x : Pᵒᵈ) : Fin (n + 1) :=
  (rank (OrderDual.ofDual x)).rev

private noncomputable def lowerCount (rank : P → Fin (n + 1)) (x : P) (s : Fin (n + 1)) : ℕ := by
  classical
  exact Fintype.card {y : P // y ≤ x ∧ rank y = s}

omit [BoundedOrder P] in
private theorem dual_lowerCount_eq (rank : P → Fin (n + 1)) (x : Pᵒᵈ) (s : Fin (n + 1)) :
    lowerCount (dualRank rank) x s = upperCount rank (OrderDual.ofDual x) s.rev := by
  classical
  unfold lowerCount upperCount
  apply Fintype.card_congr
  refine (show Pᵒᵈ ≃ P from Equiv.refl _).subtypeEquiv ?_
  intro y
  change (OrderDual.ofDual x ≤ OrderDual.ofDual y ∧
    (rank (OrderDual.ofDual y)).rev = s) ↔
    (OrderDual.ofDual x ≤ OrderDual.ofDual y ∧ rank (OrderDual.ofDual y) = s.rev)
  exact and_congr_right (fun _ => Fin.rev_eq_iff)

end DualCounts

end Poset

end CFL

namespace CFL.CoverBridge

open scoped CFL.Poset

section Rank
variable {V : Type u} [PartialOrder V] [BoundedOrder V] [GradeMinOrder ℕ V]

private def finRank (x : V) : Fin (grade ℕ (⊤ : V) + 1) :=
  ⟨grade ℕ x, Nat.lt_succ_of_le (grade_mono le_top)⟩

private theorem finRank_grading : CFL.Poset.Grading (finRank (V := V)) where
  bot := Fin.ext (grade_bot (𝕆 := ℕ))
  top := rfl
  cover h := (Nat.covBy_iff_add_one_eq.mp (h.grade ℕ)).symm

end Rank

section Labels
private theorem mem_covers {V : Type u} [PartialOrder V] [Fintype V] {x y : V} :
    y ∈ CoronFerroniLi.covers x ↔ x ⋖ y := by
  classical
  simp [CoronFerroniLi.covers]

variable {V : Type u} [PartialOrder V] [Fintype V] {Λ : Type v} [LinearOrder Λ]

private theorem outgoing_eq (f : CoronFerroniLi.CoverLabel V Λ) (x : V) :
    CFL.Poset.outLabels (edgeLabel f) x = CoronFerroniLi.coverOutgoing f x := by
  classical
  ext l
  simp only [CFL.Poset.outLabels, CoronFerroniLi.coverOutgoing, Finset.mem_image, Finset.mem_univ,
    Finset.mem_attach, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.val, mem_covers.mpr y.property⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.val, mem_covers.mp y.property⟩, rfl⟩

private theorem index_eq (f : CoronFerroniLi.CoverLabel V Λ) {x y : V} (h : x ⋖ y) :
    CoronFerroniLi.coverIndex f h = (CFL.Poset.labelIndex (edgeLabel f) (PLift.up h)).val + 1 := by
  unfold CoronFerroniLi.coverIndex
  rw [← CFL.Poset.descentAt_label (edgeLabel f) (PLift.up h)]
  unfold CFL.Poset.descentAt
  rw [outgoing_eq]

private theorem descent_eq (f : CoronFerroniLi.CoverLabel V Λ) {x y : V} (h : x ⋖ y) :
    CoronFerroniLi.coverDescents f h = CFL.Poset.descentAt (edgeLabel f) y (f ⟨(x,y),h⟩) := by
  unfold CoronFerroniLi.coverDescents CFL.Poset.descentAt
  rw [outgoing_eq]

private theorem width_eq (f : CoronFerroniLi.CoverLabel V Λ) (x : V) (i : ℕ) :
    CoronFerroniLi.coverWidth f x i = CFL.Poset.widthAt (edgeLabel f) x i := by
  classical
  unfold CoronFerroniLi.coverWidth CFL.Poset.widthAt
  rw [← Fintype.card_coe]
  apply Fintype.card_congr
  let e : (CoronFerroniLi.covers x) ≃ {y : V // x ⋖ y} :=
    Equiv.subtypeEquivRight (fun _ => mem_covers)
  exact e.subtypeEquiv (fun y => by simp only [Finset.mem_filter, Finset.mem_attach, true_and, index_eq]; rfl)

private theorem coverUMEL_to_pathUMEL [BoundedOrder V] [GradeMinOrder ℕ V]
    (f : CoronFerroniLi.CoverLabel V Λ) (h : CoronFerroniLi.CoverUMEL f) :
    CFL.Poset.IsEL (edgeLabel f) ∧ CFL.Poset.UniformWidth finRank (edgeLabel f) ∧
      CFL.Poset.UniformDescent finRank (edgeLabel f) ∧
      CFL.Poset.MonotonicDescent finRank (edgeLabel f) := by
  refine ⟨coverEL_to_pathEL f h.el, ?_, ?_, ?_⟩
  · intro x y hr i _
    simpa only [width_eq] using h.uniformWidth x y (congrArg Fin.val hr) i
  · intro x y z w e g hr hi
    simpa only [descent_eq] using h.uniformDescent e.down g.down (congrArg Fin.val hr)
      ((index_eq f e.down).trans ((congrArg (· + 1) hi).trans (index_eq f g.down).symm))
  · intro x y z w e g hr hi
    simpa only [descent_eq] using h.monotoneDescent e.down g.down (congrArg Fin.val hr)
      ((index_eq f e.down).le.trans ((Nat.succ_le_succ hi).trans (index_eq f g.down).ge))

end Labels

end CFL.CoverBridge

namespace CoronFerroniLi

open CFL
open scoped CFL.Poset

variable {V : Type u} [PartialOrder V] [BoundedOrder V] [Fintype V] [GradeMinOrder ℕ V]

private theorem lowerCount_finRank (x : V) (j : Fin (grade ℕ (⊤ : V) + 1)) :
    Poset.lowerCount CFL.CoverBridge.finRank x j = lowerCount (grade ℕ) x j.val := by
  classical
  unfold Poset.lowerCount lowerCount
  apply Fintype.card_of_subtype
  intro y
  simp [Fin.ext_iff, CFL.CoverBridge.finRank]

/-- The forward implication of Coron–Ferroni–Li Question 8.9. -/
theorem umel_dual_tn (umel : UMELShellable.{u,v} V) :
    TN (@grade ℕ Vᵒᵈ _ _ (dualGradeMin V).toGradeOrder) := by
  classical
  obtain ⟨Λ, inst, label, humel⟩ := umel
  let _ : LinearOrder Λ := inst
  obtain ⟨hel, hu, hd, hm⟩ := CFL.CoverBridge.coverUMEL_to_pathUMEL label humel
  let rank := CFL.CoverBridge.finRank (V := V)
  have g := CFL.CoverBridge.finRank_grading (V := V)
  let label : Poset.EdgeLabel V Λ := CFL.CoverBridge.edgeLabel label
  have hsur := Poset.rank_surjective rank g.cover g.bot g.top hel
  let rep := Poset.chooseRank rank hsur
  have hrep := Poset.chooseRank_spec rank hsur
  let L := Poset.height label rep
  let D := Poset.descents label rep
  let W := Poset.widths label rep
  let n := grade ℕ (⊤ : V)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    (Grid.network (L := L) (D := D) W id id).pathMatrix
  have hentry (x : V) (s : Fin (n + 1)) :
      A (rank x) s = (Poset.upperCount rank x s : ℤ) := by
    have h := Poset.chainCount_eq_weightedCount rank g.cover label rep hrep hu hd x none s
    rw [Poset.chainCount_none_eq_upperCount rank g.cover label hel x s] at h
    exact h.symm
  have hA : AllMinors A := by
    intro k rows cols hr hc
    exact Grid.det_network_nonneg (L := L) (D := D) W hr hc
      (Poset.descents_monotone rank label rep hm)
  let : GradeMinOrder ℕ Vᵒᵈ := dualGradeMin V
  have hheight : grade ℕ (⊤ : Vᵒᵈ) = n := by
    change n - grade ℕ (⊥ : V) = n
    rw [grade_bot]
    exact Nat.sub_zero n
  let e : Fin (grade ℕ (⊤ : Vᵒᵈ) + 1) ≃o Fin (n + 1) :=
    Fin.castOrderIso (congrArg (· + 1) hheight)
  have erank (x : Vᵒᵈ) : e (CFL.CoverBridge.finRank x) = Poset.dualRank rank x := by
    apply Fin.ext
    change grade ℕ x = (Poset.dualRank rank x).val
    rw [Poset.dualRank, Fin.val_rev]
    change n - grade ℕ (OrderDual.ofDual x) = n + 1 - (grade ℕ (OrderDual.ofDual x) + 1)
    omega
  let B := A.submatrix (Fin.rev ∘ e) (Fin.rev ∘ e)
  have hB (x : Vᵒᵈ) (j : Fin (grade ℕ (⊤ : Vᵒᵈ) + 1)) :
      B (CFL.CoverBridge.finRank x) j = lowerCount (grade ℕ) x j.val := by
    rw [← lowerCount_finRank]
    have hf : Poset.lowerCount (Poset.dualRank rank) x (e j) = Poset.lowerCount
        CFL.CoverBridge.finRank x j := by
      classical
      unfold Poset.lowerCount
      apply Fintype.card_congr
      apply (Equiv.refl Vᵒᵈ).subtypeEquiv
      intro y
      rw [← erank y, e.injective.eq_iff]
      rfl
    change A (e (CFL.CoverBridge.finRank x)).rev (e j).rev = _
    rw [erank, Poset.dualRank, Fin.rev_rev, ← hf, Poset.dual_lowerCount_eq]
    exact hentry (OrderDual.ofDual x) (e j).rev
  refine ⟨?_, B, ?_, ?_⟩
  · intro x y hr j hj
    let i : Fin (grade ℕ (⊤ : Vᵒᵈ) + 1) :=
      ⟨j, Nat.lt_succ_of_le (hj.trans (grade_mono le_top))⟩
    have hxy : CFL.CoverBridge.finRank x = CFL.CoverBridge.finRank y := Fin.ext hr
    exact Int.ofNat.inj ((hB x i).symm.trans (hxy.symm ▸ hB y i))
  · intro x i j hi
    have hx : CFL.CoverBridge.finRank x = i := Fin.ext hi
    exact hx ▸ hB x j
  · intro k rows cols hr hc
    exact totallyNonnegative_reverse hA k (e ∘ rows) (e ∘ cols)
      (e.strictMono.comp hr) (e.strictMono.comp hc)

end CoronFerroniLi
