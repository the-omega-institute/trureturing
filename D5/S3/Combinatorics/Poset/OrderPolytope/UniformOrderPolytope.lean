/- GID: D5/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/OrderPolytope/UniformOrderPolytope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Normalized order-polytope volume satisfies the marked-slice moment identities. -/
import D5.S3.Combinatorics.Poset.OrderPolytope.ConditionalWindow
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Fintype.Order

open Filter MeasureTheory Set
open scoped ENNReal Classical

namespace AiresKahn

noncomputable section

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- The induced poset on coordinates other than the mark. -/
abbrev Deletion (x : P) := {i : P // i ≠ x}

/-- The closed order polytope, with ambient product Lebesgue measure. -/
def orderPolytope (P : Type*) [Preorder P] : Set (P → ℝ) :=
  {z | Monotone z ∧ ∀ i, z i ∈ Icc 0 1}

theorem isClosed_orderPolytope {ι : Type*} [Preorder ι] :
    IsClosed (orderPolytope ι) := by
  have hm : {z : ι → ℝ | Monotone z} =
      ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {z | z i ≤ z j} := by
    ext z
    simp [Monotone]
  have hb : {z : ι → ℝ | ∀ i, z i ∈ Icc (0 : ℝ) 1} =
      ⋂ i, (fun z : ι → ℝ => z i) ⁻¹' Icc 0 1 := by
    ext z
    simp
  change IsClosed ({z | Monotone z} ∩ {z | ∀ i, z i ∈ Icc (0 : ℝ) 1})
  rw [hm, hb]
  exact (isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_iInter fun _ => isClosed_le (continuous_apply i) (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i))

private theorem orderPolytope_subset_box (ι : Type*) [Preorder ι] :
    orderPolytope ι ⊆ Icc (fun _ => 0) (fun _ => 1) :=
  fun _ hz => ⟨fun i => (hz.2 i).1, fun i => (hz.2 i).2⟩

theorem orderPolytope_volume_le_one (ι : Type*) [Fintype ι] [Preorder ι] :
    volume (orderPolytope ι) ≤ 1 := by
  apply (measure_mono (orderPolytope_subset_box ι)).trans
  rw [← pi_univ_Icc, volume_pi, Measure.pi_pi]
  simp

/-- Marked coordinate and deletion coordinates, via the product split at the singleton. -/
noncomputable def splitMark (x : P) : (P → ℝ) ≃ᵐ ℝ × (Deletion x → ℝ) := by
  classical
  letI : Unique {i : P // i = x} :=
    ⟨⟨⟨x, rfl⟩⟩, fun i => Subtype.ext i.property⟩
  exact (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : P => ℝ) (· = x)).trans
    ((MeasurableEquiv.funUnique {i : P // i = x} ℝ).prodCongr
      (MeasurableEquiv.refl (Deletion x → ℝ)))

omit [PartialOrder P] in
theorem measurePreserving_splitMark (x : P) : MeasurePreserving (splitMark x)
    volume ((volume : Measure ℝ).prod (volume : Measure (Deletion x → ℝ))) := by
  let : Unique {i : P // i = x} :=
    ⟨⟨⟨x, rfl⟩⟩, fun i => Subtype.ext i.property⟩
  have hs := volume_preserving_piEquivPiSubtypeProd (fun _ : P => ℝ) (· = x)
  rw [Measure.volume_eq_prod] at hs
  have hft : (Subtype.fintype (· = x) : Fintype {i : P // i = x}) = Unique.fintype :=
    Subsingleton.elim _ _
  rw [hft] at hs
  exact ((volume_preserving_funUnique {i : P // i = x} ℝ).prod
    (MeasurePreserving.id volume)).comp hs

omit [Fintype P] [PartialOrder P] in
@[simp] theorem splitMark_apply (x : P) (z : P → ℝ) :
    splitMark x z = (z x, fun i : Deletion x => z i) := by
  classical
  rfl

omit [Fintype P] [PartialOrder P] in
@[simp] theorem splitMark_symm_mark (x : P) (p : ℝ × (Deletion x → ℝ)) :
    (splitMark x).symm p x = p.1 := by
  have h := congrArg Prod.fst ((splitMark x).apply_symm_apply p)
  simpa only [splitMark_apply] using h

omit [Fintype P] [PartialOrder P] in
@[simp] theorem splitMark_symm_deleted (x : P) (p : ℝ × (Deletion x → ℝ))
    (i : Deletion x) : (splitMark x).symm p i = p.2 i := by
  have h := congrArg (fun q : ℝ × (Deletion x → ℝ) => q.2 i) ((splitMark x).apply_symm_apply p)
  simpa only [splitMark_apply] using h

/-- Strict predecessors of the mark in the deleted coordinate space. -/
def markPred (x : P) : Finset (Deletion x) := by
  classical
  exact Finset.univ.filter fun i => i.val < x

/-- Strict successors of the mark in the deleted coordinate space. -/
def markSucc (x : P) : Finset (Deletion x) := by
  classical
  exact Finset.univ.filter fun i => x < i.val

@[simp] theorem mem_markPred (x : P) (i : Deletion x) : i ∈ markPred x ↔ i.val < x := by
  classical
  simp [markPred]

@[simp] theorem mem_markSucc (x : P) (i : Deletion x) : i ∈ markSucc x ↔ x < i.val := by
  classical
  simp [markSucc]

/-- The full polytope expressed in the product coordinates of `splitMark`. -/
def insertionSet (x : P) : Set (ℝ × (Deletion x → ℝ)) :=
  (splitMark x).symm ⁻¹' orderPolytope P

private theorem measurableSet_insertionSet (x : P) : MeasurableSet (insertionSet x) :=
  isClosed_orderPolytope.measurableSet.preimage (splitMark x).symm.measurable

private theorem mem_insertionSet_slice (x : P) (t : ℝ) (z : Deletion x → ℝ) :
    (t, z) ∈ insertionSet x ↔
      t ∈ Icc 0 1 ∧ z ∈ Icc (fun _ => 0) (fun _ => 1) ∧
        z ∈ orderSlice (↑(markPred x) : Set (Deletion x)) ↑(markSucc x) t 1 := by
  constructor
  · intro h
    have hz : (splitMark x).symm (t, z) ∈ orderPolytope P := h
    refine ⟨by simpa using hz.2 x, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simpa using (hz.2 i).1
    · simpa using (hz.2 i).2
    · refine ⟨fun i j hij => ?_, fun i hi => ?_, fun i hi => ?_, fun i => ?_⟩
      · simpa using hz.1 (show i.val ≤ j.val from hij)
      · simpa using hz.1 (show i.val ≤ x from ((mem_markPred x i).1 hi).le)
      · simpa using hz.1 (show x ≤ i.val from ((mem_markSucc x i).1 hi).le)
      · simpa using (hz.2 i).2
  · rintro ⟨ht, hb, hs⟩
    change (splitMark x).symm (t, z) ∈ orderPolytope P
    refine ⟨?_, ?_⟩
    · intro i j hij
      by_cases hi : i = x
      · subst i
        by_cases hj : j = x
        · subst j
          rfl
        · let k : Deletion x := ⟨j, hj⟩
          have hk : k ∈ markSucc x := (mem_markSucc x k).2 (lt_of_le_of_ne hij (Ne.symm hj))
          change _ ≤ (splitMark x).symm (t, z) k.val
          simpa only [splitMark_symm_mark, splitMark_symm_deleted] using hs.2.2.1 k hk
      · let k : Deletion x := ⟨i, hi⟩
        by_cases hj : j = x
        · subst j
          have hk : k ∈ markPred x := (mem_markPred x k).2 (lt_of_le_of_ne hij hi)
          change (splitMark x).symm (t, z) k.val ≤ _
          simpa only [splitMark_symm_mark, splitMark_symm_deleted] using hs.2.1 k hk
        · let l : Deletion x := ⟨j, hj⟩
          change (splitMark x).symm (t, z) k.val ≤ (splitMark x).symm (t, z) l.val
          simpa only [splitMark_symm_deleted] using hs.1 (show k ≤ l from hij)
    · intro i
      by_cases hi : i = x
      · subst i
        simpa using ht
      · let k : Deletion x := ⟨i, hi⟩
        have hk : z k ∈ Icc (0 : ℝ) 1 := ⟨hb.1 k, hb.2 k⟩
        change (splitMark x).symm (t, z) k.val ∈ Icc 0 1
        simpa only [splitMark_symm_deleted] using hk

private theorem exists_strict_assignment (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ z : P → ℝ, StrictMono z ∧ (∀ i, z i ∈ Ioo 0 1) ∧ z x = t := by
  let : Fintype (LinearExtension P) := ‹Fintype P›
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension P) rfl).symm
  let rank (i : P) : ℝ := (e (toLinearExtension i)).val
  let n : ℝ := Fintype.card (LinearExtension P)
  have hrank (i : P) : 0 ≤ rank i ∧ rank i < n := by
    exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (e (toLinearExtension i)).isLt⟩
  have hmono : StrictMono rank := by
    intro i j hij
    apply Nat.cast_lt.mpr
    have h : toLinearExtension i < toLinearExtension j :=
      lt_of_le_of_ne ((toLinearExtension (α := P)).monotone hij.le) hij.ne
    exact e.strictMono h
  let d : ℝ := min t (1 - t) / (n + 1)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 < d := div_pos (lt_min ht.1 (sub_pos.mpr ht.2)) (by linarith)
  have hdn : d * (n + 1) = min t (1 - t) :=
    div_mul_cancel₀ _ (by linarith)
  refine ⟨fun i => t + d * (rank i - rank x), ?_, ?_, by simp⟩
  · intro i j hij
    dsimp only
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right (hmono hij) (rank x)) hd]
  · intro i
    have hlo : -(n + 1) < rank i - rank x := by linarith [(hrank i).1, (hrank x).2]
    have hhi : rank i - rank x < n + 1 := by linarith [(hrank i).2, (hrank x).1]
    have h₁ := mul_lt_mul_of_pos_left hlo hd
    have h₂ := mul_lt_mul_of_pos_left hhi hd
    rw [mul_neg, hdn] at h₁
    rw [hdn] at h₂
    exact ⟨by linarith [min_le_left t (1 - t)], by linarith [min_le_right t (1 - t)]⟩

private def strictPolytope (ι : Type*) [Preorder ι] : Set (ι → ℝ) :=
  {z | StrictMono z ∧ ∀ i, z i ∈ Ioo 0 1}

private theorem isOpen_strictPolytope (ι : Type*) [Fintype ι] [Preorder ι] :
    IsOpen (strictPolytope ι) := by
  have hm : {z : ι → ℝ | StrictMono z} =
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {z | z i < z j} := by
    ext z
    simp [StrictMono]
  have hb : {z : ι → ℝ | ∀ i, z i ∈ Ioo (0 : ℝ) 1} =
      ⋂ i, (fun z : ι → ℝ => z i) ⁻¹' Ioo 0 1 := by
    ext z
    simp
  change IsOpen ({z | StrictMono z} ∩ {z | ∀ i, z i ∈ Ioo (0 : ℝ) 1})
  rw [hm, hb]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)).inter
      (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i))

theorem orderPolytope_volume_pos (x : P) : 0 < volume (orderPolytope P) := by
  obtain ⟨z, hm, hb, _⟩ := exists_strict_assignment x (t := 1/2) (by norm_num)
  apply ((isOpen_strictPolytope P).measure_pos volume ⟨z, hm, hb⟩).trans_le
  apply measure_mono
  exact fun z hz => ⟨hz.1.monotone, fun i => Ioo_subset_Icc_self (hz.2 i)⟩


/-- The closed deletion-coordinate section at the fixed mark `t`. -/
def markedSlice (x : P) (t : ℝ) : Set (Deletion x → ℝ) :=
  Icc (fun _ => 0) (fun _ => 1) ∩ orderSlice ↑(markPred x) ↑(markSucc x) t 1

private def sliceRelation (x : P) : Set (ℝ × (Deletion x → ℝ)) :=
  {p | p.2 ∈ markedSlice x p.1}

private theorem isClosed_sliceRelation (x : P) : IsClosed (sliceRelation x) := by
  have heq : sliceRelation x =
      Prod.snd ⁻¹' orderPolytope (Deletion x) ∩
      (⋂ i : Deletion x, ⋂ (_ : i ∈ markPred x), {p | p.2 i ≤ p.1}) ∩
      (⋂ i : Deletion x, ⋂ (_ : i ∈ markSucc x), {p | p.1 ≤ p.2 i}) := by
    ext p
    simp only [sliceRelation, markedSlice, orderSlice, orderPolytope, mem_ofPred_eq, mem_inter_iff,
      mem_preimage, mem_iInter, mem_Icc]
    constructor
    · rintro ⟨hb, hm, hp, hs, _⟩
      exact ⟨⟨⟨hm, fun i => ⟨hb.1 i, hb.2 i⟩⟩, hp⟩, hs⟩
    · rintro ⟨⟨⟨hm, hb⟩, hp⟩, hs⟩
      exact ⟨⟨fun i => (hb i).1, fun i => (hb i).2⟩, hm, hp, hs, fun i => (hb i).2⟩
  rw [heq]
  exact ((isClosed_orderPolytope.preimage continuous_snd).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).comp continuous_snd) continuous_fst)).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_fst ((continuous_apply i).comp continuous_snd))

theorem measurableSet_markedSlice (x : P) (t : ℝ) :
    MeasurableSet (markedSlice x t) :=
  (isClosed_sliceRelation x).measurableSet.preimage (by
    fun_prop : Measurable (fun z : Deletion x → ℝ => (t, z)))

private theorem sliceMoment_eq_integral_markedSlice (x : P) (t : ℝ) (f : (Deletion x → ℝ) → ℝ) :
    sliceMoment (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t f = ∫ z in markedSlice x t, f z := by
  have hb : (unitCube : Set (Deletion x → ℝ)) =ᵐ[volume] Icc (fun _ => 0) (fun _ => 1) := by
    rw [volume_pi]
    simpa only [unitCube, ← pi_univ_Icc] using
      (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : Deletion x => (volume : Measure ℝ))
        (f := fun _ => 0) (g := fun _ => 1))
  let s := orderSlice (↑(markPred x) : Set (Deletion x)) ↑(markSucc x) t 1
  have hs : MeasurableSet s := by
    have heq : s = {z | Monotone z} ∩
        (⋂ i : Deletion x, ⋂ (_ : i ∈ markPred x), {z | z i ≤ t}) ∩
        (⋂ i : Deletion x, ⋂ (_ : i ∈ markSucc x), {z | t ≤ z i}) ∩
        (⋂ i : Deletion x, {z | z i ≤ 1}) := by
      ext z
      simp only [s, orderSlice, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      tauto
    have hm : {z : Deletion x → ℝ | Monotone z} =
        ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {z | z i ≤ z j} := by
      ext z
      simp [Monotone]
    rw [heq, hm]
    exact ((((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) continuous_const)).inter
      (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_apply i))).inter
      (isClosed_iInter fun i => isClosed_le (continuous_apply i) continuous_const)).measurableSet
  unfold sliceMoment
  rw [setIntegral_congr_set hb, integral_indicator hs, Measure.restrict_restrict hs]
  rw [inter_comm]
  rfl

/-- The slice moments are Borel measurable, including at the endpoints. -/
private theorem measurable_markedSliceMoment (x : P) {f : (Deletion x → ℝ) → ℝ}
    (hf : Measurable f) :
    Measurable (fun t => sliceMoment (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t f) := by
  have hmeas : Measurable ((sliceRelation x).indicator
      (fun p : ℝ × (Deletion x → ℝ) => f p.2)) :=
    (hf.comp measurable_snd).indicator (isClosed_sliceRelation x).measurableSet
  have h := hmeas.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Deletion x → ℝ)))
  convert h.measurable using 1
  funext t
  rw [sliceMoment_eq_integral_markedSlice, ← integral_indicator (measurableSet_markedSlice x t)]
  rfl

/-- Every interior mark value has a positive-volume section. -/
theorem markedSliceMoment_pos (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    0 < sliceMoment (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t (fun _ => 1) := by
  obtain ⟨z, hmono, hb, hx⟩ := exists_strict_assignment x ht
  let U : Set (Deletion x → ℝ) := strictPolytope (Deletion x) ∩
    (⋂ i : Deletion x, ⋂ (_ : i ∈ markPred x), {w | w i < t}) ∩
    (⋂ i : Deletion x, ⋂ (_ : i ∈ markSucc x), {w | t < w i})
  have ho : IsOpen U :=
    ((isOpen_strictPolytope _).inter (isOpen_iInter_of_finite fun i =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) continuous_const)).inter
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_lt continuous_const (continuous_apply i))
  have hn : U.Nonempty := by
    refine ⟨fun i => z i, ⟨⟨fun i j hij => hmono (show i.val < j.val from hij),
      fun i => hb i⟩, ?_⟩, ?_⟩
    · simp only [mem_iInter, mem_ofPred_eq]
      intro i hi
      rw [← hx]
      exact hmono ((mem_markPred x i).1 hi)
    · simp only [mem_iInter, mem_ofPred_eq]
      intro i hi
      rw [← hx]
      exact hmono ((mem_markSucc x i).1 hi)
  have hsub : U ⊆ markedSlice x t := by
    intro w hw
    rcases hw with ⟨⟨hw, hp⟩, hs⟩
    simp only [mem_iInter, mem_ofPred_eq] at hp hs
    refine ⟨⟨fun i => (hw.2 i).1.le, fun i => (hw.2 i).2.le⟩, hw.1.monotone,
      fun i hi => (hp i hi).le, fun i hi => (hs i hi).le, fun i => (hw.2 i).2.le⟩
  have hs : markedSlice x t ⊆ orderPolytope (Deletion x) :=
    fun _ hz => ⟨hz.2.1, fun i => ⟨hz.1.1 i, hz.1.2 i⟩⟩
  have hfin : volume (markedSlice x t) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono hs).trans
      (orderPolytope_volume_le_one (Deletion x)))
  rw [sliceMoment_eq_integral_markedSlice, integral_const, measureReal_def, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one]
  exact ENNReal.toReal_pos ((ho.measure_pos volume hn).trans_le (measure_mono hsub)).ne' hfin


/-- The last predecessor value, with zero as the empty predecessor value. -/
def insertionLower (x : P) (z : Deletion x → ℝ) : ℝ :=
  predecessorMaximum (markPred x) z

/-- The first successor value, with one as the empty successor value. -/
def insertionUpper (x : P) (z : Deletion x → ℝ) : ℝ :=
  1 - predecessorMaximum (markSucc x) (fun i => 1 - z i)

/-- The length of the interval available to the marked coordinate. -/
def insertionLength (x : P) (z : Deletion x → ℝ) : ℝ :=
  insertionUpper x z - insertionLower x z

private theorem continuous_predecessorMaximum {ι : Type*} (pred : Finset ι) :
    Continuous (predecessorMaximum pred) := by
  unfold predecessorMaximum
  apply Continuous.finset_sup'_apply
  intro i _
  cases i
  · exact continuous_const
  · exact continuous_apply _

private theorem predecessorMaximum_le_iff {ι : Type*} (pred : Finset ι) (z : ι → ℝ) (t : ℝ) :
    predecessorMaximum pred z ≤ t ↔ 0 ≤ t ∧ ∀ i ∈ pred, z i ≤ t := by
  classical
  let s := insert none (pred.image some)
  have hs : s.Nonempty := ⟨none, by simp [s]⟩
  change s.sup' hs (fun k => Option.elim k 0 z) ≤ t ↔ _
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    exact ⟨h none (by simp [s]), fun i hi => h (some i) (by simp [s, hi])⟩
  · rintro ⟨h₀, h⟩ (i | i) hi
    · exact h₀
    · exact h i (by simpa [s] using hi)

private theorem continuous_insertionLower (x : P) : Continuous (insertionLower x) :=
  continuous_predecessorMaximum _

private theorem continuous_insertionUpper (x : P) : Continuous (insertionUpper x) :=
  continuous_const.sub ((continuous_predecessorMaximum _).comp
    (continuous_pi fun i => continuous_const.sub (continuous_apply i)))

theorem continuous_insertionLength (x : P) : Continuous (insertionLength x) :=
  (continuous_insertionUpper x).sub (continuous_insertionLower x)

theorem insertionLower_le_iff (x : P) (z : Deletion x → ℝ) (t : ℝ) :
    insertionLower x z ≤ t ↔ 0 ≤ t ∧ ∀ i ∈ markPred x, z i ≤ t :=
  predecessorMaximum_le_iff _ _ _

theorem le_insertionUpper_iff (x : P) (z : Deletion x → ℝ) (t : ℝ) :
    t ≤ insertionUpper x z ↔ t ≤ 1 ∧ ∀ i ∈ markSucc x, t ≤ z i := by
  unfold insertionUpper
  rw [le_sub_comm, predecessorMaximum_le_iff]
  simp only [sub_nonneg, sub_le_sub_iff_left]

private theorem insertionLower_nonneg (x : P) (z : Deletion x → ℝ) : 0 ≤ insertionLower x z :=
  ((insertionLower_le_iff x z _).1 le_rfl).1

private theorem insertionUpper_le_one (x : P) (z : Deletion x → ℝ) : insertionUpper x z ≤ 1 :=
  ((le_insertionUpper_iff x z _).1 le_rfl).1

/-- The deleted law uses the full induced order, so every predecessor is below
every successor and the insertion interval has ordered endpoints. -/
private theorem endpoints_ordered (x : P) {z : Deletion x → ℝ}
    (hz : z ∈ orderPolytope (Deletion x)) : insertionLower x z ≤ insertionUpper x z := by
  apply (le_insertionUpper_iff x z _).2
  refine ⟨(insertionLower_le_iff x z _).2 ⟨zero_le_one, fun i _ => (hz.2 i).2⟩, ?_⟩
  intro j hj
  apply (insertionLower_le_iff x z _).2
  exact ⟨(hz.2 j).1, fun i hi => hz.1
    (show i.val ≤ j.val from (((mem_markPred x i).1 hi).trans ((mem_markSucc x j).1 hj)).le)⟩

private theorem mem_insertionSet_interval (x : P) (t : ℝ) (z : Deletion x → ℝ) :
    (t, z) ∈ insertionSet x ↔
      z ∈ orderPolytope (Deletion x) ∧ t ∈ Icc (insertionLower x z) (insertionUpper x z) := by
  rw [mem_insertionSet_slice]
  simp only [mem_Icc, insertionLower_le_iff, le_insertionUpper_iff, orderPolytope,
    orderSlice, mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨ht, hb, hm, hp, hs, _⟩
    exact ⟨⟨hm, fun i => ⟨hb.1 i, hb.2 i⟩⟩, ⟨ht.1, hp⟩, ht.2, hs⟩
  · rintro ⟨⟨hm, hb⟩, ⟨ht₀, hp⟩, ht₁, hs⟩
    exact ⟨⟨ht₀, ht₁⟩, ⟨fun i => (hb i).1, fun i => (hb i).2⟩, hm, hp, hs,
      fun i => (hb i).2⟩

/-- Uniform probability on the closed full order polytope. -/
def uniformOrderPolytope (_x : P) : Measure (P → ℝ) :=
  (volume (orderPolytope P))⁻¹ • volume.restrict (orderPolytope P)

private theorem orderPolytope_volume_ne_top : volume (orderPolytope P) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (orderPolytope_volume_le_one P)

instance uniformOrderPolytope_probability (x : P) :
    IsProbabilityMeasure (uniformOrderPolytope x) := by
  constructor
  rw [uniformOrderPolytope, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (orderPolytope_volume_pos x).ne' orderPolytope_volume_ne_top]

/-- The same uniform law in the split product coordinates. -/
def uniformInsertion (x : P) : Measure (ℝ × (Deletion x → ℝ)) :=
  (volume (orderPolytope P))⁻¹ • (volume : Measure (ℝ × (Deletion x → ℝ))).restrict (insertionSet x)

theorem splitMark_uniform (x : P) :
    MeasurePreserving (splitMark x) (uniformOrderPolytope x) (uniformInsertion x) := by
  have h := (measurePreserving_splitMark x).restrict_preimage (measurableSet_insertionSet x)
  have heq : splitMark x ⁻¹' insertionSet x = orderPolytope P := by
    ext z
    change (splitMark x).symm (splitMark x z) ∈ orderPolytope P ↔ _
    rw [MeasurableEquiv.symm_apply_apply]
  rw [heq] at h
  refine ⟨(splitMark x).measurable, ?_⟩
  unfold uniformOrderPolytope uniformInsertion
  rw [Measure.map_smul (volume (orderPolytope P))⁻¹ (splitMark x).measurable.aemeasurable]
  exact congrArg ((volume (orderPolytope P))⁻¹ • ·) h.map_eq

instance uniformInsertion_probability (x : P) : IsProbabilityMeasure (uniformInsertion x) := by
  rw [← (splitMark_uniform x).map_eq]
  infer_instance

/-- The marginal law of the marked coordinate under uniform volume. -/
def markLaw (x : P) : Measure ℝ := (uniformInsertion x).map Prod.fst

instance markLaw_probability (x : P) : IsProbabilityMeasure (markLaw x) := by
  unfold markLaw
  infer_instance

theorem markLaw_eq_map_eval (x : P) :
    markLaw x = (uniformOrderPolytope x).map (fun z => z x) := by
  unfold markLaw
  rw [← (splitMark_uniform x).map_eq, Measure.map_map measurable_fst (splitMark x).measurable]
  simp only [Function.comp_def, splitMark_apply]

private theorem ae_mem_insertionSet (x : P) : ∀ᵐ p ∂uniformInsertion x, p ∈ insertionSet x :=
  Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (measurableSet_insertionSet x))

private theorem uniformInsertion_ac (x : P) : uniformInsertion x ≪ volume :=
  Measure.smul_absolutelyContinuous.trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem ae_markLaw_interior (x : P) : ∀ᵐ t ∂markLaw x, t ∈ Ioo 0 1 := by
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).2
  have hb := (ae_mem_insertionSet x).mono fun p hp => ((mem_insertionSet_slice x _ _).1 hp).1
  have hne (a : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ a := by
    rw [ae_iff]
    simp only [not_ne_iff, ofPred_eq_eq_singleton, measure_singleton]
  have hboundary := (hne 0).and (hne 1)
  have h := (uniformInsertion_ac x).ae_le
    ((Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Deletion x → ℝ)))).ae hboundary)
  filter_upwards [hb, h] with p hp hn
  exact ⟨lt_of_le_of_ne hp.1 hn.1.symm, lt_of_le_of_ne hp.2 hn.2⟩


private theorem insertionSet_indicator_integrable (x : P)
    {f : ℝ × (Deletion x → ℝ) → ℝ} (hf : Continuous f) :
    Integrable ((insertionSet x).indicator f) volume := by
  apply (integrable_indicator_iff (measurableSet_insertionSet x)).2
  apply (hf.integrableOn_Icc (a := (0, fun _ => 0)) (b := (1, fun _ => 1))).mono_set
  intro p hp
  obtain ⟨ht, hz, _⟩ := (mem_insertionSet_slice x p.1 p.2).1 hp
  exact ⟨⟨ht.1, hz.1⟩, ht.2, hz.2⟩

/-- Fubini in deletion coordinates. The inner integral is over the actual
insertion interval with the strict predecessor and successor sentinels. -/
private theorem integral_uniformInsertion_interval (x : P)
    {f : ℝ × (Deletion x → ℝ) → ℝ} (hf : Continuous f) :
    (∫ p, f p ∂uniformInsertion x) =
      (volume.real (orderPolytope P))⁻¹ *
        ∫ z in orderPolytope (Deletion x), ∫ t in insertionLower x z..insertionUpper x z, f (t, z) := by
  unfold uniformInsertion
  rw [integral_smul_measure, ← integral_indicator (measurableSet_insertionSet x),
    Measure.volume_eq_prod, integral_prod_symm _ (insertionSet_indicator_integrable x hf),
    ENNReal.toReal_inv, smul_eq_mul, ← integral_indicator isClosed_orderPolytope.measurableSet]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  by_cases hz : z ∈ orderPolytope (Deletion x)
  · rw [indicator_of_mem hz, intervalIntegral.integral_of_le (endpoints_ordered x hz),
      setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply ae_of_all
    intro t
    dsimp only
    by_cases ht : t ∈ Icc (insertionLower x z) (insertionUpper x z)
    · rw [indicator_of_mem ((mem_insertionSet_interval x t z).2 ⟨hz, ht⟩), indicator_of_mem ht]
    · rw [indicator_of_notMem (fun hp => ht ((mem_insertionSet_interval x t z).1 hp).2),
        indicator_of_notMem ht]
  · rw [indicator_of_notMem hz]
    have hzero (t : ℝ) : (insertionSet x).indicator f (t, z) = 0 :=
      indicator_of_notMem (fun hp => hz ((mem_insertionSet_interval x t z).1 hp).1) _
    simp only [hzero, integral_zero]

private theorem integral_markedSliceContinuous (x : P) (t : ℝ)
    {f : (Deletion x → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f (markedSlice x t) volume :=
  hf.integrableOn_Icc.mono_set inter_subset_left

private theorem markedSlice_setIntegral_const (x : P) (t a : ℝ) :
    (∫ _ in markedSlice x t, a) =
      a * sliceMoment (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t (fun _ => 1) := by
  rw [sliceMoment_eq_integral_markedSlice, ← integral_const_mul]
  simp only [mul_one]

/-- Fubini in marked coordinates, including the identification of the
inner integral with the closed sections used by the FKG slice lemmas. -/
private theorem integral_uniformInsertion_slice (x : P)
    {f : ℝ × (Deletion x → ℝ) → ℝ}
    (hf : Integrable ((insertionSet x).indicator f) volume) :
    (∫ p, f p ∂uniformInsertion x) =
      (volume.real (orderPolytope P))⁻¹ *
        ∫ t in Icc (0 : ℝ) 1, ∫ z in markedSlice x t, f (t, z) := by
  unfold uniformInsertion
  rw [integral_smul_measure, ← integral_indicator (measurableSet_insertionSet x),
    Measure.volume_eq_prod, integral_prod _ hf, ENNReal.toReal_inv, smul_eq_mul,
    ← integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro t
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht, ← integral_indicator (measurableSet_markedSlice x t)]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    by_cases hz : z ∈ markedSlice x t
    · rw [indicator_of_mem ((mem_insertionSet_slice x t z).2 ⟨ht, hz⟩), indicator_of_mem hz]
    · rw [indicator_of_notMem (fun hp => hz ((mem_insertionSet_slice x t z).1 hp).2),
        indicator_of_notMem hz]
  · rw [indicator_of_notMem ht]
    have hzero (z : Deletion x → ℝ) : (insertionSet x).indicator f (t, z) = 0 :=
      indicator_of_notMem (fun hp => ht ((mem_insertionSet_slice x t z).1 hp).1) _
    simp only [hzero, integral_zero]

/-- Length bias in real integral form, with all moments referred to the
same uniform law. The denominator is the integral of the insertion length. -/
theorem integral_insertionLength_pow (x : P) (k : ℕ) :
    (∫ p, insertionLength x p.2 ^ k ∂uniformInsertion x) =
      (∫ z in orderPolytope (Deletion x), insertionLength x z ^ (k + 1)) /
        volume.real (orderPolytope P) := by
  rw [integral_uniformInsertion_interval x (f := fun p => insertionLength x p.2 ^ k)
    ((continuous_insertionLength x).comp continuous_snd |>.pow k)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [pow_succ, mul_comm]
  rfl

/-- All endpoint and normalization data for the two insertion gap moments. -/
def meanWindow (x : P) : ℝ := ∫ p, insertionLength x p.2 ∂uniformInsertion x

def secondWindowMoment (x : P) : ℝ := ∫ p, insertionLength x p.2 ^ 2 ∂uniformInsertion x


private theorem markedSlice_volume_le_one (x : P) (t : ℝ) :
    volume (markedSlice x t) ≤ 1 :=
  (measure_mono (show markedSlice x t ⊆ orderPolytope (Deletion x) from
    fun _ hz => ⟨hz.2.1, fun i => ⟨hz.1.1 i, hz.1.2 i⟩⟩)).trans
      (orderPolytope_volume_le_one (Deletion x))

private theorem sliceMass_eq (x : P) (t : ℝ) :
    sliceMoment (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t (fun _ => 1) =
      volume.real (markedSlice x t) := by
  rw [sliceMoment_eq_integral_markedSlice, integral_const, measureReal_def,
    Measure.restrict_apply_univ, smul_eq_mul, mul_one]
  rfl

/-- The density of the marked coordinate is the section volume divided by
the full volume. -/
private theorem markLaw_eq_withDensity (x : P) :
    markLaw x = (volume (orderPolytope P))⁻¹ •
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity (fun t => volume (markedSlice x t)) := by
  unfold markLaw uniformInsertion
  rw [Measure.map_smul _ measurable_fst.aemeasurable]
  congr 1
  ext A hA
  rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
    withDensity_apply _ hA, Measure.restrict_restrict hA, ← lintegral_indicator
      (hA.inter measurableSet_Icc), Measure.volume_eq_prod,
    Measure.prod_apply ((measurable_fst hA).inter (measurableSet_insertionSet x))]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ A ∩ Icc (0 : ℝ) 1
  · rw [indicator_of_mem ht]
    congr 1
    ext z
    change (t ∈ A ∧ (t, z) ∈ insertionSet x) ↔ z ∈ markedSlice x t
    rw [mem_insertionSet_slice]
    exact ⟨fun h => h.2.2, fun h => ⟨ht.1, ht.2, h⟩⟩
  · rw [indicator_of_notMem ht]
    have heq : Prod.mk t ⁻¹' (Prod.fst ⁻¹' A ∩ insertionSet x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact ht ⟨hz.1, ((mem_insertionSet_slice x t z).1 hz.2).1⟩
    rw [heq, measure_empty]

private theorem measurable_sliceVolume (x : P) :
    Measurable (fun t => volume (markedSlice x t)) := by
  have h := (measurable_markedSliceMoment x (f := fun _ => 1) measurable_const).ennreal_ofReal
  convert h using 1
  funext t
  rw [sliceMass_eq, measureReal_def, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (markedSlice_volume_le_one x t))]

/-- Averaging the section mean against the actual marginal law recovers the
expectation under the full joint law. -/
private theorem integral_markLaw_sectionMean (x : P) {f : ℝ × (Deletion x → ℝ) → ℝ}
    (hf : Continuous f) :
    (∫ t, (∫ z in markedSlice x t, f (t, z)) / volume.real (markedSlice x t) ∂markLaw x) =
      ∫ p, f p ∂uniformInsertion x := by
  rw [integral_uniformInsertion_slice x (insertionSet_indicator_integrable x hf),
    markLaw_eq_withDensity, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul (measurable_sliceVolume x)
      (ae_of_all _ fun t => (markedSlice_volume_le_one x t).trans_lt ENNReal.one_lt_top)]
  congr 1
  rw [setIntegral_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))).symm,
    setIntegral_congr_set (Ioo_ae_eq_Icc (μ := (volume : Measure ℝ))).symm]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have hmass := markedSliceMoment_pos x ht
  rw [sliceMass_eq] at hmass
  change volume.real (markedSlice x t) * (_ / volume.real (markedSlice x t)) = _
  rw [mul_div_left_comm, div_self hmass.ne', mul_one]

private theorem sectionAverage_bounds (x : P) (t : ℝ) {f : (Deletion x → ℝ) → ℝ}
    (hf : Continuous f) {c : ℝ} (hm : 0 < volume.real (markedSlice x t))
    (hb : ∀ z ∈ markedSlice x t, 0 ≤ f z ∧ f z ≤ c) :
    0 ≤ sliceAverage (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t f ∧
      sliceAverage (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t f ≤ c := by
  unfold sliceAverage
  rw [sliceMass_eq, sliceMoment_eq_integral_markedSlice]
  refine ⟨div_nonneg (setIntegral_nonneg (measurableSet_markedSlice x t)
    (fun z hz => (hb z hz).1)) hm.le, (div_le_iff₀ hm).2 ?_⟩
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (markedSlice_volume_le_one x t)
  have h := setIntegral_mono_on (integral_markedSliceContinuous x t hf) (integrableOn_const hfin)
    (measurableSet_markedSlice x t) (fun z hz => (hb z hz).2)
  rw [markedSlice_setIntegral_const, sliceMass_eq] at h
  exact h

private theorem measurable_lowerGapRatio_mark (x : P) :
    Measurable (lowerGapRatio (markPred x) (↑(markSucc x) : Set (Deletion x))) := by
  unfold lowerGapRatio sliceAverage
  exact measurable_const.sub (((measurable_markedSliceMoment x (continuous_insertionLower x).measurable).div
    (measurable_markedSliceMoment x measurable_const)).div measurable_id)

private theorem measurable_upperGapRatio_mark (x : P) :
    Measurable (upperGapRatio (↑(markPred x) : Set (Deletion x)) (markSucc x)) := by
  unfold upperGapRatio sliceAverage
  exact measurable_const.sub (((measurable_markedSliceMoment x
    ((continuous_predecessorMaximum (markSucc x)).comp
      (continuous_pi fun i => continuous_const.sub (continuous_apply i))).measurable).div
    (measurable_markedSliceMoment x measurable_const)).div (measurable_const.sub measurable_id))

private theorem gapRatios_mem_Icc (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    lowerGapRatio (markPred x) (↑(markSucc x) : Set (Deletion x)) t ∈ Icc 0 1 ∧
    upperGapRatio (↑(markPred x) : Set (Deletion x)) (markSucc x) t ∈ Icc 0 1 := by
  have hm := markedSliceMoment_pos x ht
  rw [sliceMass_eq] at hm
  have hl := sectionAverage_bounds x t (continuous_insertionLower x) hm (c := t)
    (fun z hz => ⟨insertionLower_nonneg x z,
      (insertionLower_le_iff x z t).2 ⟨ht.1.le, hz.2.2.1⟩⟩)
  have hu := sectionAverage_bounds x t
    (f := fun z => predecessorMaximum (markSucc x) (fun i => 1 - z i))
    ((continuous_predecessorMaximum (markSucc x)).comp
      (continuous_pi fun i => continuous_const.sub (continuous_apply i))) hm (c := 1 - t)
    (fun z hz => by
      have hlo := insertionUpper_le_one x z
      have hhi := (le_insertionUpper_iff x z t).2 ⟨ht.2.le, hz.2.2.2.1⟩
      have heq : predecessorMaximum (markSucc x) (fun i => 1 - z i) = 1 - insertionUpper x z := by
        unfold insertionUpper
        ring
      rw [heq]
      exact ⟨sub_nonneg.mpr hlo, sub_le_sub_left hhi 1⟩)
  refine ⟨⟨sub_nonneg.mpr ((div_le_one ht.1).2 hl.2),
    sub_le_self _ (div_nonneg hl.1 ht.1.le)⟩,
    ⟨sub_nonneg.mpr ((div_le_one (sub_pos.mpr ht.2)).2 hu.2),
      sub_le_self _ (div_nonneg hu.1 (sub_nonneg.mpr ht.2.le))⟩⟩


theorem ae_insertionLength_pos (x : P) :
    ∀ᵐ p ∂uniformInsertion x, 0 < insertionLength x p.2 := by
  have hgraph : MeasurableSet {p : ℝ × (Deletion x → ℝ) | p.1 = insertionLower x p.2} :=
    measurableSet_eq_fun measurable_fst ((continuous_insertionLower x).measurable.comp measurable_snd)
  have hnull : (volume : Measure (ℝ × (Deletion x → ℝ)))
      {p | p.1 = insertionLower x p.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hgraph]
    simp
  have hne : ∀ᵐ p : ℝ × (Deletion x → ℝ) ∂uniformInsertion x,
      p.1 ≠ insertionLower x p.2 := by
    apply (uniformInsertion_ac x).ae_le
    change ∀ᵐ p : ℝ × (Deletion x → ℝ) ∂volume, p.1 ≠ insertionLower x p.2
    rw [ae_iff]
    simpa only [not_ne_iff] using hnull
  filter_upwards [ae_mem_insertionSet x, hne] with p hp hn
  have ht := ((mem_insertionSet_interval x p.1 p.2).1 hp).2
  exact sub_pos.mpr ((lt_of_le_of_ne ht.1 hn.symm).trans_le ht.2)

theorem meanWindow_mem (x : P) : meanWindow x ∈ Ioc 0 1 := by
  have hb : ∀ᵐ p ∂uniformInsertion x, insertionLength x p.2 ∈ Icc 0 1 :=
    (ae_mem_insertionSet x).mono fun p hp => by
      have ht := ((mem_insertionSet_interval x p.1 p.2).1 hp).2
      exact ⟨sub_nonneg.mpr (ht.1.trans ht.2),
        sub_le_iff_le_add.mpr ((insertionUpper_le_one x p.2).trans
          (le_add_of_nonneg_right (insertionLower_nonneg x p.2)))⟩
  have hi : Integrable (fun p => insertionLength x p.2) (uniformInsertion x) :=
    Integrable.of_bound ((continuous_insertionLength x).comp continuous_snd).aestronglyMeasurable
      1 (hb.mono fun _ h => (Real.norm_of_nonneg h.1).trans_le h.2)
  have hmark : ∀ᵐ p ∂uniformInsertion x, p.1 ∈ Ioo (0 : ℝ) 1 :=
    (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).1 (ae_markLaw_interior x)
  have hid : Integrable (fun p : ℝ × (Deletion x → ℝ) => p.1) (uniformInsertion x) :=
    Integrable.of_bound continuous_fst.aestronglyMeasurable 1
      (hmark.mono fun _ h => (Real.norm_of_nonneg h.1.le).trans_le h.2.le)
  refine ⟨(window_and_coordinate_mean_bounds hid hi hmark (ae_insertionLength_pos x)).1, ?_⟩
  simpa [meanWindow] using integral_mono_ae hi (integrable_const (1 : ℝ)) (hb.mono fun _ h => h.2)

private theorem sectionMean_scaled_gap (x : P) {t : ℝ} (ht : t ∈ Ioo 0 1)
    (a b : ℝ) {q : (Deletion x → ℝ) → ℝ} (hq : Continuous q) :
    (∫ z in markedSlice x t, a * (b - q z)) / volume.real (markedSlice x t) =
      a * (b - sliceAverage (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t q) := by
  have hm := markedSliceMoment_pos x ht
  rw [sliceMass_eq] at hm
  rw [integral_const_mul, integral_sub
    (integrableOn_const (ne_top_of_le_ne_top ENNReal.one_ne_top (markedSlice_volume_le_one x t)))
    (integral_markedSliceContinuous x t hq), markedSlice_setIntegral_const, sliceMass_eq]
  unfold sliceAverage
  rw [sliceMass_eq, sliceMoment_eq_integral_markedSlice]
  field_simp

/-- Integrating the conditional lower gap under the actual marginal gives
the corresponding joint expectation, including a continuous mark weight. -/
private theorem integral_lowerGapRatio_mark (x : P) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t, g t * (t * lowerGapRatio (markPred x) (↑(markSucc x) : Set (Deletion x)) t)
      ∂markLaw x) =
      ∫ p, g p.1 * (p.1 - insertionLower x p.2) ∂uniformInsertion x := by
  rw [← integral_markLaw_sectionMean x (f := fun p => g p.1 * (p.1 - insertionLower x p.2))
    ((hg.comp continuous_fst).mul (continuous_fst.sub ((continuous_insertionLower x).comp continuous_snd)))]
  apply integral_congr_ae
  filter_upwards [ae_markLaw_interior x] with t ht
  rw [sectionMean_scaled_gap x ht (g t) t (continuous_insertionLower x)]
  unfold lowerGapRatio
  let m := sliceAverage (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t (insertionLower x)
  change g t * (t * (1 - m / t)) = g t * (t - m)
  field_simp [ht.1.ne']

/-- Integrating the conditional upper gap under the actual marginal gives
the corresponding joint expectation, including a continuous mark weight. -/
private theorem integral_upperGapRatio_mark (x : P) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t, g t * ((1 - t) * upperGapRatio (↑(markPred x) : Set (Deletion x)) (markSucc x) t)
      ∂markLaw x) =
      ∫ p, g p.1 * (insertionUpper x p.2 - p.1) ∂uniformInsertion x := by
  let q := fun z : Deletion x → ℝ => predecessorMaximum (markSucc x) (fun i => 1 - z i)
  have hq : Continuous q := (continuous_predecessorMaximum _).comp
    (continuous_pi fun i => continuous_const.sub (continuous_apply i))
  have heq (p : ℝ × (Deletion x → ℝ)) :
      g p.1 * (insertionUpper x p.2 - p.1) = g p.1 * ((1 - p.1) - q p.2) := by
    change g p.1 * (1 - q p.2 - p.1) = _
    ring
  simp_rw [heq]
  rw [← integral_markLaw_sectionMean x (f := fun p => g p.1 * ((1 - p.1) - q p.2))
    ((hg.comp continuous_fst).mul ((continuous_const.sub continuous_fst).sub (hq.comp continuous_snd)))]
  apply integral_congr_ae
  filter_upwards [ae_markLaw_interior x] with t ht
  rw [sectionMean_scaled_gap x ht (g t) (1 - t) hq]
  unfold upperGapRatio
  let m := sliceAverage (ι := Deletion x) ↑(markPred x) ↑(markSucc x) t q
  change g t * ((1 - t) * (1 - m / (1 - t))) = g t * ((1 - t) - m)
  have hn : 1 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  field_simp [hn]

/-- The three insertion identities required by the covariance argument. -/
private theorem uniformInsertion_gap_moments (x : P) :
    let A := lowerGapRatio (markPred x) (↑(markSucc x) : Set (Deletion x))
    let B := upperGapRatio (↑(markPred x) : Set (Deletion x)) (markSucc x)
    (∫ t, t * A t ∂markLaw x) = meanWindow x / 2 ∧
      (∫ t, (1 - t) * B t ∂markLaw x) = meanWindow x / 2 ∧
      (∫ t, t * (t * A t) ∂markLaw x) -
        (∫ t, (1 - t) * (t * B t) ∂markLaw x) = secondWindowMoment x / 6 := by
  let l : ℝ × (Deletion x → ℝ) → ℝ := fun p => p.1 - insertionLower x p.2
  let r : ℝ × (Deletion x → ℝ) → ℝ := fun p => insertionUpper x p.2 - p.1
  have hl : Continuous l := continuous_fst.sub ((continuous_insertionLower x).comp continuous_snd)
  have hr : Continuous r := ((continuous_insertionUpper x).comp continuous_snd).sub continuous_fst
  have hu (f : ℝ × (Deletion x → ℝ) → ℝ) (hf : Continuous f) :
      Integrable f (uniformInsertion x) := by
    unfold uniformInsertion
    exact ((integrable_indicator_iff (measurableSet_insertionSet x)).1
      (insertionSet_indicator_integrable x hf)).smul_measure
        (ENNReal.inv_ne_top.mpr (orderPolytope_volume_pos x).ne')
  have hw := integral_insertionLength_pow x 1
  simp only [pow_one, Nat.reduceAdd] at hw
  have h₂ := integral_insertionLength_pow x 2
  simp only [Nat.reduceAdd] at h₂
  have hl₁ := integral_lowerGapRatio_mark x (continuous_const (y := (1 : ℝ)))
  have hr₁ := integral_upperGapRatio_mark x (continuous_const (y := (1 : ℝ)))
  simp only [one_mul] at hl₁ hr₁
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [hl₁, integral_uniformInsertion_interval x
      (f := fun p => p.1 - insertionLower x p.2) hl, meanWindow, hw]
    dsimp only
    simp_rw [(insertion_interval_integrals _ _).1]
    simp only [insertionLength, div_eq_mul_inv, integral_mul_const]
    ring
  · rw [hr₁, integral_uniformInsertion_interval x
      (f := fun p => insertionUpper x p.2 - p.1) hr, meanWindow, hw]
    dsimp only
    simp_rw [(insertion_interval_integrals _ _).2.1]
    simp only [insertionLength, div_eq_mul_inv, integral_mul_const]
    ring
  · have heq (t : ℝ) (b : ℝ) : (1 - t) * (t * b) = t * ((1 - t) * b) := by ring
    simp_rw [heq]
    have hli := integral_lowerGapRatio_mark x continuous_id
    have hri := integral_upperGapRatio_mark x continuous_id
    simp only [id_eq] at hli hri
    rw [hli, hri]
    change (∫ p, p.1 * l p ∂uniformInsertion x) -
      (∫ p, p.1 * r p ∂uniformInsertion x) = _
    have hsub :
        (∫ p, p.1 * l p - p.1 * r p ∂uniformInsertion x) =
          (∫ p, p.1 * l p ∂uniformInsertion x) -
            (∫ p, p.1 * r p ∂uniformInsertion x) :=
      integral_sub (hu _ (continuous_fst.mul hl)) (hu _ (continuous_fst.mul hr))
    rw [← hsub, integral_uniformInsertion_interval x
      (f := fun p => p.1 * l p - p.1 * r p)
      ((continuous_fst.mul hl).sub (continuous_fst.mul hr)), secondWindowMoment, h₂]
    change (volume.real (orderPolytope P))⁻¹ *
      (∫ z in orderPolytope (Deletion x),
        ∫ t in insertionLower x z..insertionUpper x z,
          t * (t - insertionLower x z) - t * (insertionUpper x z - t)) = _
    simp_rw [(insertion_interval_integrals _ _).2.2]
    simp only [insertionLength, div_eq_mul_inv, integral_mul_const]
    ring

/-- The normalized variance bound from the FKG half of the proof holds for
the actual uniform order-polytope law, for every finite poset and mark. -/
theorem variance_le_window_of_uniform_orderPolytope (x : P) :
    let H := ∫ t, t ∂markLaw x
    ((∫ t, t ^ 2 ∂markLaw x) - H ^ 2) / (H * (1 - H)) ≤
      secondWindowMoment x / (3 * meanWindow x) := by
  obtain ⟨hl, hr, hd⟩ := uniformInsertion_gap_moments x
  have hunit := ae_markLaw_interior x
  exact variance_le_window_of_slice_gaps (markPred x) (markSucc x)
    (fun _ ht => markedSliceMoment_pos x ht) hunit
    (measurable_lowerGapRatio_mark x) (measurable_upperGapRatio_mark x)
    (hunit.mono fun _ ht => by
      have h := (gapRatios_mem_Icc x ht).1
      exact (Real.norm_of_nonneg h.1).trans_le h.2)
    (hunit.mono fun _ ht => by
      have h := (gapRatios_mem_Icc x ht).2
      exact (Real.norm_of_nonneg h.1).trans_le h.2)
    (meanWindow_mem x).1 hl hr hd

end
end AiresKahn
