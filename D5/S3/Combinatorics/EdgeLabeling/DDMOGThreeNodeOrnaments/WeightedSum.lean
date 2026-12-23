/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/WeightedSum
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedTwoSites.twoSites_minimum; premises=D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/WeightedSum.unshiftedAttachment_iff
   digest: The unshifted weighted sum and its cycle-label correspondence. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGSparsest24

/-! Upper bounds and the unshifted weighted-sum correspondence for arXiv:2611.10196v1,
Definitions 1.4–1.5 and Question 1.10. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum

open Finset
open D5.S3.Combinatorics.EdgeLabeling
open AceskaLortRippergerSparsest14

abbrev Positions (p L : ℕ) := Fin p × Fin L

section Cycles
variable {p L : ℕ} [NeZero L]

def next (x : Positions p L) : Positions p L := (x.1, x.2 + 1)

def prev (x : Positions p L) : Positions p L := (x.1, x.2 - 1)

@[simp] private theorem next_prev (x : Positions p L) : next (prev x) = x := by
  ext <;> simp [next, prev]

@[simp] private theorem prev_next (x : Positions p L) : prev (next x) = x := by
  ext <;> simp [next, prev]

/-- The order of the arc is the cyclic order within its own copy. -/
def cycles (p L : ℕ) [NeZero L] : Digraph (Positions p L) :=
  ⟨fun x y => y = next x⟩

private theorem cycles_asymm (hL : 3 ≤ L) : Std.Asymm (cycles p L).Adj := by
  apply asymm_def.mpr
  intro x y hxy hyx
  change y = next x at hxy
  change x = next y at hyx
  subst y
  have h := congrArg Prod.snd hyx
  change x.2 = (x.2 + 1) + 1 at h
  have hone : (1 : Fin L) + 1 = Fin.ofNat L 2 := by
    change Fin.ofNat L 1 + (1 : Fin L) = Fin.ofNat L 2
    have hval : (1 : Fin L).val = 1 := by
      change 1 % L = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.ofNat_add, hval]
  rw [add_assoc, hone] at h
  have hz : Fin.ofNat L 2 = 0 := by
    exact add_left_cancel (a := x.2) (h.symm.trans (add_zero _).symm)
  have hzval := congrArg Fin.val hz
  simp [Nat.mod_eq_of_lt (show 2 < L by omega)] at hzval

def shiftedLabels (n : ℕ) (o : Positions p L → ℤ) (x : Positions p L) : ℤ :=
  (n : ℤ) + o x

def cycleWeight (o : Positions p L → ℤ) (x : Positions p L) : ℤ :=
  o (prev x) - o (next x)

def magnitudes (o : Positions p L → ℤ) : Finset ℤ :=
  (univ.image fun x => |cycleWeight o x|).erase 0

theorem mem_magnitudes {o : Positions p L → ℤ} {a : ℤ} :
    a ∈ magnitudes o ↔ a ≠ 0 ∧ ∃ x, |cycleWeight o x| = a := by
  simp [magnitudes]

private theorem magnitude_pos {o : Positions p L → ℤ} {a : ℤ} (ha : a ∈ magnitudes o) : 0 < a := by
  obtain ⟨hne, x, hx⟩ := mem_magnitudes.mp ha
  exact lt_of_le_of_ne (hx ▸ abs_nonneg _) (Ne.symm hne)

def signedOffsets (o : Positions p L → ℤ) (a : ℤ) : Finset (Positions p L) :=
  univ.filter fun x => cycleWeight o x = a

def sideSum (n : ℕ) (o : Positions p L → ℤ) (a : ℤ) : ℤ :=
  ∑ x ∈ signedOffsets o a, shiftedLabels n o x

/-- Use every offset from 1 to pL once. Each active magnitude is a base label,
and its positive and negative signed classes have equal sums of shifted labels. -/
def CycleLabelAt (s n : ℕ) (o : Positions p L → ℤ) : Prop :=
  IsConsecutiveLabeling o ∧ (magnitudes o).card = s ∧
    ∀ a ∈ magnitudes o, a ≤ (n : ℤ) ∧ sideSum n o a = sideSum n o (-a)

def CycleLabel (n : ℕ) (o : Positions p L → ℤ) : Prop := CycleLabelAt 3 n o

private theorem cycleWeight_eq_weight (n : ℕ) (o : Positions p L → ℤ) (x : Positions p L) :
    weight (cycles p L) (shiftedLabels n o) x = cycleWeight o x := by
  classical
  rw [weight]
  simp only [Set.mem_ofPred_eq, cycles]
  have incoming (y : Positions p L) : x = next y ↔ prev x = y := by
    constructor
    · intro h
      simp [h]
    · intro h
      rw [← h, next_prev]
  have outgoing (y : Positions p L) : y = next x ↔ next x = y := eq_comm
  simp only [incoming, outgoing, sum_ite_eq, mem_univ, ite_true, shiftedLabels, cycleWeight]
  omega

end Cycles

/-- Use the same decision procedure on both sides of a weight calculation. -/
private theorem ite_classical {P : Prop} (d : Decidable P) (a b : ℤ) :
    @ite ℤ P d a b = @ite ℤ P (Classical.propDecidable P) a b := by
  rw [Subsingleton.elim d (Classical.propDecidable P)]

section Join

variable {V W : Type} [Fintype V] [Fintype W]

/-- Definition 1.4 at shift zero. A base label a receives arcs from the weight-a
class and sends arcs to the weight-(-a) class. -/
noncomputable def weightedJoin (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) :
    Digraph (V ⊕ W) where
  Adj
    | .inl v, .inl u => G.Adj v u
    | .inr x, .inr y => H.Adj x y
    | .inl v, .inr x => weight H h x = -g v
    | .inr x, .inl v => weight H h x = g v

private def joinLabels (g : V → ℤ) (h : W → ℤ) : V ⊕ W → ℤ := Sum.elim g h

open Classical in
/-- The base vertices incident to at least one cross arc of the weighted sum. -/
private noncomputable def attachmentNodes (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) :
    Finset V :=
  univ.filter fun v => ∃ x,
    (weightedJoin G g H h).Adj (.inl v) (.inr x) ∨
    (weightedJoin G g H h).Adj (.inr x) (.inl v)

/-- Definition 1.4's domain condition on the unshifted internal weights. -/
private def AdmissibleWeights (g : V → ℤ) (H : Digraph W) (h : W → ℤ) : Prop :=
  ∀ x, weight H h x = 0 ∨ ∃ v, |weight H h x| = g v

/-- Definition 1.5 for a given base DDM labeling and a given ornament labeling.
This includes Definition 1.4's domain condition on the weighted sum. -/
def UnshiftedAttachment (s : ℕ) (G : Digraph V) (g : V → ℤ) (H : Digraph W)
    (h : W → ℤ) : Prop :=
  Set.BijOn h Set.univ
    (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
  AdmissibleWeights g H h ∧
  Std.Asymm (weightedJoin G g H h).Adj ∧
  IsDDMLabeling (weightedJoin G g H h) (joinLabels g h) ∧
  (attachmentNodes G g H h).card = s

private theorem label_mem {g : V → ℤ} (hg : IsConsecutiveLabeling g) (v : V) :
    1 ≤ g v ∧ g v ≤ (Fintype.card V : ℤ) :=
  hg.mapsTo (Set.mem_univ v)

private theorem label_injective {g : V → ℤ} (hg : IsConsecutiveLabeling g) :
    Function.Injective g :=
  fun _ _ e => hg.injOn (Set.mem_univ _) (Set.mem_univ _) e

private theorem weightedJoin_asymm {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hG : Std.Asymm G.Adj) (hH : Std.Asymm H.Adj) (hg : IsConsecutiveLabeling g) :
    Std.Asymm (weightedJoin G g H h).Adj := by
  apply asymm_def.mpr
  intro v x huv hvu
  cases v with
  | inl v =>
    cases x with
    | inl x => exact asymm_def.mp hG huv hvu
    | inr x =>
      change weight H h x = -g v at huv
      change weight H h x = g v at hvu
      have := (label_mem hg v).1
      omega
  | inr v =>
    cases x with
    | inl x =>
      change weight H h v = g x at huv
      change weight H h v = -g x at hvu
      have := (label_mem hg x).1
      omega
    | inr x => exact asymm_def.mp hH huv hvu

private theorem joined_consecutive {g : V → ℤ} {h : W → ℤ}
    (hg : IsConsecutiveLabeling g)
    (hh : Set.BijOn h Set.univ
      (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W))) :
    IsConsecutiveLabeling (joinLabels g h) := by
  have hm (x : W) : (Fintype.card V : ℤ) + 1 ≤ h x ∧
      h x ≤ (Fintype.card V : ℤ) + Fintype.card W := hh.mapsTo (Set.mem_univ x)
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    simp only [Set.mem_Icc, Fintype.card_sum, Nat.cast_add]
    cases x with
    | inl v =>
      change 1 ≤ g v ∧ g v ≤ _
      have := label_mem hg v
      omega
    | inr x =>
      change 1 ≤ h x ∧ h x ≤ _
      have := hm x
      omega
  · intro x _ y _ e
    cases x with
    | inl v =>
      cases y with
      | inl u => exact congrArg Sum.inl (label_injective hg e)
      | inr x =>
        change g v = h x at e
        have := label_mem hg v
        have := hm x
        omega
    | inr x =>
      cases y with
      | inl v =>
        change h x = g v at e
        have := hm x
        have := label_mem hg v
        omega
      | inr y => exact congrArg Sum.inr (hh.injOn (Set.mem_univ x) (Set.mem_univ y) e)
  · intro z hz
    simp only [Set.mem_Icc, Fintype.card_sum, Nat.cast_add] at hz
    by_cases hsmall : z ≤ (Fintype.card V : ℤ)
    · obtain ⟨v, _, e⟩ := hg.surjOn (show z ∈ Set.Icc _ _ from ⟨hz.1, hsmall⟩)
      exact ⟨.inl v, Set.mem_univ _, e⟩
    · obtain ⟨x, _, e⟩ := hh.surjOn
        (show z ∈ Set.Icc _ _ from ⟨by omega, hz.2⟩)
      exact ⟨.inr x, Set.mem_univ _, e⟩

open Classical in
private noncomputable def labelSum (g : V → ℤ) (a : ℤ) : ℤ :=
  ∑ v, if a = g v then g v else 0

private theorem labelSum_eq {g : V → ℤ} (hg : IsConsecutiveLabeling g) (v : V) :
    labelSum g (g v) = g v := by
  classical
  have he (u : V) : g v = g u ↔ v = u := (label_injective hg).eq_iff
  simp [labelSum, he, sum_ite_eq]

private theorem labelSum_eq_zero {g : V → ℤ} (hg : IsConsecutiveLabeling g)
    {a : ℤ} (ha : a ≤ 0) : labelSum g a = 0 := by
  classical
  have he (v : V) : a ≠ g v := by
    have := (label_mem hg v).1
    omega
  simp [labelSum, he]

private theorem ornament_weight_zero {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} (hg : IsConsecutiveLabeling g) (hadm : AdmissibleWeights g H h) (x : W) :
    weight (weightedJoin G g H h) (joinLabels g h) (.inr x) = 0 := by
  classical
  have hcalc : weight (weightedJoin G g H h) (joinLabels g h) (.inr x) =
      weight H h x + labelSum g (-weight H h x) - labelSum g (weight H h x) := by
    let incoming : ℤ := ∑ y : W, if y ∈ {y | H.Adj y x} then h y else 0
    let outgoing : ℤ := ∑ y : W, if y ∈ {y | H.Adj x y} then h y else 0
    have hweight : weight H h x = incoming - outgoing := rfl
    calc
      _ = (labelSum g (-weight H h x) + incoming) -
          (labelSum g (weight H h x) + outgoing) := by
        rw [weight.eq_def (weightedJoin G g H h)]
        simp only [Fintype.sum_sum_type, Set.mem_ofPred_eq, weightedJoin, joinLabels,
          Sum.elim_inl, Sum.elim_inr, labelSum, incoming, outgoing]
        congr 2 <;> apply sum_congr rfl <;> intro y _
        · exact ite_cond_congr (propext (by omega))
        · exact ite_cond_congr rfl
      _ = _ := by
        generalize weight H h x = w at hweight ⊢
        omega
  rw [hcalc]
  rcases hadm x with hzero | ⟨v, hv⟩
  · simp [hzero, labelSum_eq_zero hg (le_refl 0)]
  have hvpos := (label_mem hg v).1
  rcases (abs_eq (show 0 ≤ g v by omega)).mp hv with hpos | hneg
  · rw [hpos, labelSum_eq hg, labelSum_eq_zero hg (by omega)]
    omega
  · rw [hneg, neg_neg, labelSum_eq hg, labelSum_eq_zero hg (by omega)]
    omega

/-- A base vertex gains the incoming ornament label sum and loses the outgoing one. -/
private theorem base_weight (G : Digraph V) (g : V → ℤ) (H : Digraph W) (h : W → ℤ) (v : V) :
    weight (weightedJoin G g H h) (joinLabels g h) (.inl v) =
      weight G g v + ((∑ x, if weight H h x = g v then h x else 0) -
        ∑ x, if weight H h x = -g v then h x else 0) := by
  classical
  rw [weight.eq_def (weightedJoin G g H h)]
  simp only [Fintype.sum_sum_type, Set.mem_ofPred_eq, weightedJoin, joinLabels,
    Sum.elim_inl, Sum.elim_inr, weight.eq_def G g v]
  calc
    _ = ((∑ x : V, if G.Adj x v then g x else 0) +
          (∑ x : W, if weight H h x = g v then h x else 0)) -
        ((∑ x : V, if G.Adj v x then g x else 0) +
          (∑ x : W, if weight H h x = -g v then h x else 0)) := by
      congr 2 <;> apply sum_congr rfl <;> intro x _ <;> exact ite_cond_congr rfl
    _ = _ := by
      simp only [ite_classical]
      omega

private theorem attachmentNodes_card {G : Digraph V} {g : V → ℤ} {H : Digraph W}
    {h : W → ℤ} (hg : IsConsecutiveLabeling g) (hadm : AdmissibleWeights g H h) :
    (attachmentNodes G g H h).card = ((univ.image fun x => |weight H h x|).erase 0).card := by
  classical
  have active (v : V) : v ∈ attachmentNodes G g H h ↔
      ∃ x, |weight H h x| = g v := by
    have hv := (label_mem hg v).1
    simp only [attachmentNodes, mem_filter, mem_univ, true_and, weightedJoin,
      abs_eq (show 0 ≤ g v by omega), or_comm]
  have himage : (attachmentNodes G g H h).image g =
      (univ.image fun x => |weight H h x|).erase 0 := by
    ext a
    simp only [mem_image, mem_erase, mem_univ, true_and, active]
    constructor
    · rintro ⟨v, hx, rfl⟩
      exact ⟨by have := (label_mem hg v).1; omega, hx⟩
    · rintro ⟨ha, x, hx⟩
      rcases hadm x with hz | ⟨v, hv⟩
      · exact (ha (by simpa [hz] using hx.symm)).elim
      · exact ⟨v, ⟨x, hv⟩, hv.symm.trans hx⟩
  rw [← himage, card_image_of_injective _ (label_injective hg)]

open Classical in
/-- Over a DDM base, an unshifted attachment is determined by the high-label
bijection, the orientation of both factors, admissibility and balance of internal
weights, and the number of distinct nonzero weight magnitudes. -/
theorem unshiftedAttachment_iff {s : ℕ} {G : Digraph V} {g : V → ℤ}
    {H : Digraph W} {h : W → ℤ} (hg : IsDDMLabeling G g) :
    UnshiftedAttachment s G g H h ↔
      Set.BijOn h Set.univ
        (Set.Icc ((Fintype.card V : ℤ) + 1) ((Fintype.card V : ℤ) + Fintype.card W)) ∧
      Std.Asymm G.Adj ∧ Std.Asymm H.Adj ∧
      (∀ x, weight H h x = 0 ∨ ∃ v, |weight H h x| = g v) ∧
      (∀ v, (∑ x, if weight H h x = g v then h x else 0) =
        ∑ x, if weight H h x = -g v then h x else 0) ∧
      ((univ.image fun x => |weight H h x|).erase 0).card = s := by
  constructor
  · rintro ⟨hh, hadm, hjoin, hddm, hcard⟩
    refine ⟨hh, asymm_def.mpr ?_, asymm_def.mpr ?_, hadm, ?_,
      (attachmentNodes_card hg.1 hadm).symm.trans hcard⟩
    · intro v u hvu huv
      exact asymm_def.mp hjoin
        (show (weightedJoin G g H h).Adj (.inl v) (.inl u) from hvu)
        (show (weightedJoin G g H h).Adj (.inl u) (.inl v) from huv)
    · intro x y hxy hyx
      exact asymm_def.mp hjoin
        (show (weightedJoin G g H h).Adj (.inr x) (.inr y) from hxy)
        (show (weightedJoin G g H h).Adj (.inr y) (.inr x) from hyx)
    · intro v
      have hw := base_weight G g H h v
      rw [DDMOGSparsest24.weight_eq_zero hddm, DDMOGSparsest24.weight_eq_zero hg] at hw
      omega
  · rintro ⟨hh, hG, hH, hadm, hbal, hcard⟩
    refine ⟨hh, hadm, weightedJoin_asymm hG hH hg.1,
      ⟨joined_consecutive hg.1 hh, 0, ?_⟩, (attachmentNodes_card hg.1 hadm).trans hcard⟩
    rintro (v | x)
    · simp only [base_weight, DDMOGSparsest24.weight_eq_zero hg, hbal, sub_self, add_zero,
        Nat.cast_zero]
    · exact ornament_weight_zero hg.1 hadm x

end Join

section Correspondence

variable {V : Type} [Fintype V]
variable {p L : ℕ} [NeZero L]

omit [NeZero L] in
private theorem shifted_bijOn_iff (n : ℕ) (o : Positions p L → ℤ) :
    Set.BijOn (shiftedLabels n o) Set.univ
      (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + Fintype.card (Positions p L))) ↔
    IsConsecutiveLabeling o := by
  have hshift : Set.BijOn (fun z : ℤ => (n : ℤ) + z)
      (Set.Icc 1 (Fintype.card (Positions p L) : ℤ))
      (Set.Icc ((n : ℤ) + 1) ((n : ℤ) + Fintype.card (Positions p L))) := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      simp only [Set.mem_Icc] at hz ⊢
      omega
    · intro x _ y _ h
      change (n : ℤ) + x = (n : ℤ) + y at h
      omega
    · intro z hz
      simp only [Set.mem_Icc] at hz
      refine ⟨z - n, ⟨by omega, by omega⟩, ?_⟩
      change (n : ℤ) + (z - n) = z
      omega
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hm := h.mapsTo hx
      simp only [Set.mem_Icc, shiftedLabels] at hm ⊢
      omega
    · intro x hx y hy e
      exact h.injOn hx hy (by simp [shiftedLabels, e])
    · intro z hz
      obtain ⟨x, hx, e⟩ := h.surjOn (hshift.mapsTo hz)
      exact ⟨x, hx, by simpa [shiftedLabels] using e⟩
  · intro h
    exact hshift.comp h

private theorem admissible_iff {g : V → ℤ} (hg : IsConsecutiveLabeling g)
    (o : Positions p L → ℤ) :
    (∀ x, weight (cycles p L) (shiftedLabels (Fintype.card V) o) x = 0 ∨
      ∃ v, |weight (cycles p L) (shiftedLabels (Fintype.card V) o) x| = g v) ↔
      ∀ a ∈ magnitudes o, a ≤ (Fintype.card V : ℤ) := by
  constructor
  · intro h a ha
    obtain ⟨hne, x, hx⟩ := mem_magnitudes.mp ha
    rcases h x with hw | ⟨v, hv⟩
    · rw [cycleWeight_eq_weight, ← abs_eq_zero] at hw
      exact (hne (hx.symm.trans hw)).elim
    · rw [cycleWeight_eq_weight, hx] at hv
      rw [hv]
      exact (label_mem hg v).2
  · intro h x
    rw [cycleWeight_eq_weight]
    by_cases hw : cycleWeight o x = 0
    · exact Or.inl hw
    · have ha := mem_magnitudes.mpr ⟨abs_ne_zero.mpr hw, x, rfl⟩
      obtain ⟨v, _, hv⟩ := hg.surjOn (show |cycleWeight o x| ∈ Set.Icc _ _ from
        ⟨by have := abs_pos.mpr hw; omega, h _ ha⟩)
      exact Or.inr ⟨v, hv.symm⟩

/-- At shift zero, the ordered-offset predicate is equivalent to the
graph condition on every base DDM labeling. -/
private theorem cycleLabelAt_iff_attachment {s : ℕ} {G : Digraph V} {g : V → ℤ}
    (hL : 3 ≤ L) (hG : Std.Asymm G.Adj)
    (hg : IsDDMLabeling G g) (o : Positions p L → ℤ) :
    CycleLabelAt s (Fintype.card V) o ↔
      UnshiftedAttachment s G g (cycles p L) (shiftedLabels (Fintype.card V) o) := by
  classical
  rw [unshiftedAttachment_iff hg, shifted_bijOn_iff, admissible_iff hg.1,
    show ((univ.image fun x => |weight (cycles p L) (shiftedLabels (Fintype.card V) o) x|).erase 0) =
      magnitudes o by simp only [magnitudes, cycleWeight_eq_weight]]
  have hsum (a : ℤ) :
      (∑ x, if weight (cycles p L) (shiftedLabels (Fintype.card V) o) x = a then
        shiftedLabels (Fintype.card V) o x else 0) = sideSum (Fintype.card V) o a := by
    simp only [sideSum, signedOffsets, sum_filter, cycleWeight_eq_weight]
  simp only [hsum]
  constructor
  · rintro ⟨ho, hcard, hbalance⟩
    refine ⟨ho, hG, cycles_asymm hL, fun a ha => (hbalance a ha).1, ?_, hcard⟩
    intro v
    by_cases ha : g v ∈ magnitudes o
    · exact (hbalance _ ha).2
    · have hpos := (label_mem hg.1 v).1
      have hne (x : Positions p L) : cycleWeight o x ≠ g v ∧ cycleWeight o x ≠ -g v := by
        have hx : |cycleWeight o x| ≠ g v :=
          fun e => ha (mem_magnitudes.mpr ⟨by omega, x, e⟩)
        rwa [ne_eq, abs_eq (show 0 ≤ g v by omega), not_or] at hx
      simp [sideSum, signedOffsets, fun x => (hne x).1, fun x => (hne x).2]
  · rintro ⟨ho, _, _, hadm, hbalance, hcard⟩
    refine ⟨ho, hcard, fun a ha => ⟨hadm a ha, ?_⟩⟩
    have hpos := magnitude_pos ha
    obtain ⟨v, _, rfl⟩ := hg.1.surjOn (show a ∈ Set.Icc _ _ from ⟨by omega, hadm a ha⟩)
    exact hbalance v

/-- Existential form with the graph's ornament label function as the witness. -/
theorem exists_cycleLabelAt_iff_attachment {s : ℕ} {G : Digraph V} {g : V → ℤ}
    (hL : 3 ≤ L) (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) :
    (∃ o : Positions p L → ℤ, CycleLabelAt s (Fintype.card V) o) ↔
      ∃ h : Positions p L → ℤ, UnshiftedAttachment s G g (cycles p L) h := by
  constructor
  · rintro ⟨o, ho⟩
    exact ⟨_, (cycleLabelAt_iff_attachment hL hG hg o).mp ho⟩
  · rintro ⟨h, hh⟩
    let o : Positions p L → ℤ := fun x => h x - Fintype.card V
    have he : shiftedLabels (Fintype.card V) o = h := by
      funext x
      simp only [shiftedLabels, o]
      omega
    exact ⟨o, (cycleLabelAt_iff_attachment hL hG hg o).mpr (he ▸ hh)⟩

/-- The three-attachment instance of the weighted-sum correspondence. -/
theorem exists_cycleLabel_iff_attachment {G : Digraph V} {g : V → ℤ}
    (hL : 3 ≤ L) (hG : Std.Asymm G.Adj) (hg : IsDDMLabeling G g) :
    (∃ o : Positions p L → ℤ, CycleLabel (Fintype.card V) o) ↔
      ∃ h : Positions p L → ℤ, UnshiftedAttachment 3 G g (cycles p L) h :=
  exists_cycleLabelAt_iff_attachment hL hG hg

end Correspondence

end D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum
