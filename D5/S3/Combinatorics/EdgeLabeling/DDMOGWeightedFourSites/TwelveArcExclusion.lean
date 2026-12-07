/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Concrete]
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion.four_sites_thirteen_le; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/ReplayThreeNineMixed.check_three_nine_mixed
   digest: Exclusion of twelve arcs in the original four-site weighted join. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.WordModel
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayThreeNineMixed
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayThreeNinePositive
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayFiveSevenMixed
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayFiveSevenPositive
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayTwelveMixed
import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayTwelvePositive
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites

open Finset AceskaLortRippergerSparsest14
open DDMOGThreeNodeOrnaments.WeightedSum (UnshiftedAttachment)
open Equiv.Perm

open private Digit Form zeroForm addForm negForm subForm evaluate rays profilePossible observations nonpos cutoff wForm minority inventory profile splits stepWords prefixes Entry localOK differences cutoffOK unique checkWord readoutTable chooseOrders minOrders pack crossOK survivors allProfiles full from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.Checker
open private Vertex Shape leftSize layout partition graph_word rightSize orbit_sizes leftVertex rightVertex leftWord rightWord orbit_square list_orbits step_word_get Anchored anchored_word from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.WordModel

open private check_three_nine_mixed from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayThreeNineMixed
open private check_three_nine_positive from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayThreeNinePositive
open private check_five_seven_mixed from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayFiveSevenMixed
open private check_five_seven_positive from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayFiveSevenPositive
open private check_twelve_mixed from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayTwelveMixed
open private check_twelve_positive from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.ReplayTwelvePositive

/-- The ray coordinates suffice to recover every linear form on the positive closure cone,
after multiplying by one positive integer. -/
private def RayRepresentation (row gap : Form) : Prop :=
  ∃ (scale : ℤ) (coefficients : Form), 0 < scale ∧
    0 ≤ coefficients.1 ∧ 0 ≤ coefficients.2.1 ∧ 0 ≤ coefficients.2.2 ∧
    ∀ f, evaluate (observations (rays row) f) coefficients = scale * evaluate f gap

private def SinglePositive (r : Form) : Prop :=
  (0 < r.1 ∧ r.2.1 ≤ 0 ∧ r.2.2 ≤ 0) ∨
  (0 < r.2.1 ∧ r.1 ≤ 0 ∧ r.2.2 ≤ 0) ∨
  (0 < r.2.2 ∧ r.1 ≤ 0 ∧ r.2.1 ≤ 0)

private theorem rays_neg (r : Form) : rays (negForm r) = rays r := by
  simp [rays, negForm]

private theorem sameSign_zero (r gap : Form)
    (pos : 0 < gap.1 ∧ 0 < gap.2.1 ∧ 0 < gap.2.2) (closed : evaluate r gap = 0)
    (sign : 0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2) : r = zeroForm := by
  have h₀ := mul_nonneg sign.1 pos.1.le
  have h₁ := mul_nonneg sign.2.1 pos.2.1.le
  have h₂ := mul_nonneg sign.2.2 pos.2.2.le
  unfold evaluate at closed
  have z₀ : r.1 * gap.1 = 0 := by omega
  have z₁ : r.2.1 * gap.2.1 = 0 := by omega
  have z₂ : r.2.2 * gap.2.2 = 0 := by omega
  exact Prod.ext ((mul_eq_zero.mp z₀).resolve_right pos.1.ne')
    (Prod.ext ((mul_eq_zero.mp z₁).resolve_right pos.2.1.ne')
      ((mul_eq_zero.mp z₂).resolve_right pos.2.2.ne'))

private theorem cone_one_positive (r gap : Form)
    (pos : 0 < gap.1 ∧ 0 < gap.2.1 ∧ 0 < gap.2.2) (closed : evaluate r gap = 0)
    (pivot : SinglePositive r) : RayRepresentation r gap := by
  obtain ⟨a, b, c⟩ := r
  obtain ⟨x, y, z⟩ := gap
  rcases pos with ⟨hx, hy, hz⟩
  simp only [SinglePositive] at pivot
  rcases pivot with ⟨ha, hb, hc⟩ | ⟨hb, ha, hc⟩ | ⟨hc, ha, hb⟩
  · rcases lt_or_eq_of_le hb with hb | rfl <;>
      rcases lt_or_eq_of_le hc with hc | rfl
    · refine ⟨a, (y, z, 0), ha, ?_, ?_, le_rfl, ?_⟩
      · exact hy.le
      · exact hz.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          ha, ha.ne', not_lt_of_ge ha.le, abs_of_pos ha, hb, hb.ne, not_lt_of_ge hb.le, abs_of_neg hb, hc, hc.ne, not_lt_of_ge hc.le, abs_of_neg hc]
        unfold evaluate at closed
        linear_combination -u * closed
    · refine ⟨a, (a * z, y, 0), ha, ?_, ?_, le_rfl, ?_⟩
      · exact mul_nonneg ha.le hz.le
      · exact hy.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          ha, ha.ne', not_lt_of_ge ha.le, abs_of_pos ha, hb, hb.ne, not_lt_of_ge hb.le, abs_of_neg hb]
        unfold evaluate at closed
        linear_combination -u * closed
    · refine ⟨a, (a * y, z, 0), ha, ?_, ?_, le_rfl, ?_⟩
      · exact mul_nonneg ha.le hy.le
      · exact hz.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          ha, ha.ne', not_lt_of_ge ha.le, abs_of_pos ha, hc, hc.ne, not_lt_of_ge hc.le, abs_of_neg hc]
        unfold evaluate at closed
        linear_combination -u * closed
    · have hzero : a * x = 0 := by simpa [evaluate] using closed
      exact ((mul_pos ha hx).ne' hzero).elim
  · rcases lt_or_eq_of_le ha with ha | rfl <;>
      rcases lt_or_eq_of_le hc with hc | rfl
    · refine ⟨b, (x, z, 0), hb, ?_, ?_, le_rfl, ?_⟩
      · exact hx.le
      · exact hz.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          hb, hb.ne', not_lt_of_ge hb.le, abs_of_pos hb, ha, ha.ne, not_lt_of_ge ha.le, abs_of_neg ha, hc, hc.ne, not_lt_of_ge hc.le, abs_of_neg hc]
        unfold evaluate at closed
        linear_combination -v * closed
    · refine ⟨b, (b * z, x, 0), hb, ?_, ?_, le_rfl, ?_⟩
      · exact mul_nonneg hb.le hz.le
      · exact hx.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          hb, hb.ne', not_lt_of_ge hb.le, abs_of_pos hb, ha, ha.ne, not_lt_of_ge ha.le, abs_of_neg ha]
        unfold evaluate at closed
        linear_combination -v * closed
    · refine ⟨b, (b * x, z, 0), hb, ?_, ?_, le_rfl, ?_⟩
      · exact mul_nonneg hb.le hx.le
      · exact hz.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          hb, hb.ne', not_lt_of_ge hb.le, abs_of_pos hb, hc, hc.ne, not_lt_of_ge hc.le, abs_of_neg hc]
        unfold evaluate at closed
        linear_combination -v * closed
    · have hzero : b * y = 0 := by simpa [evaluate] using closed
      exact ((mul_pos hb hy).ne' hzero).elim
  · rcases lt_or_eq_of_le ha with ha | rfl <;>
      rcases lt_or_eq_of_le hb with hb | rfl
    · refine ⟨c, (x, y, 0), hc, ?_, ?_, le_rfl, ?_⟩
      · exact hx.le
      · exact hy.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          hc, hc.ne', not_lt_of_ge hc.le, abs_of_pos hc, ha, ha.ne, not_lt_of_ge ha.le, abs_of_neg ha, hb, hb.ne, not_lt_of_ge hb.le, abs_of_neg hb]
        unfold evaluate at closed
        linear_combination -w * closed
    · refine ⟨c, (c * y, x, 0), hc, ?_, ?_, le_rfl, ?_⟩
      · exact mul_nonneg hc.le hy.le
      · exact hx.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          hc, hc.ne', not_lt_of_ge hc.le, abs_of_pos hc, ha, ha.ne, not_lt_of_ge ha.le, abs_of_neg ha]
        unfold evaluate at closed
        linear_combination -w * closed
    · refine ⟨c, (c * x, y, 0), hc, ?_, ?_, le_rfl, ?_⟩
      · exact mul_nonneg hc.le hx.le
      · exact hy.le
      · rintro ⟨u, v, w⟩
        simp [rays, observations, zeroForm, evaluate, mul_neg_iff,
          hc, hc.ne', not_lt_of_ge hc.le, abs_of_pos hc, hb, hb.ne, not_lt_of_ge hb.le, abs_of_neg hb]
        unfold evaluate at closed
        linear_combination -w * closed
    · have hzero : c * z = 0 := by simpa [evaluate] using closed
      exact ((mul_pos hc hz).ne' hzero).elim

private theorem positive_cone (r gap : Form)
    (pos : 0 < gap.1 ∧ 0 < gap.2.1 ∧ 0 < gap.2.2) (closed : evaluate r gap = 0) :
    profilePossible r = true ∧ RayRepresentation r gap := by
  by_cases hzero : r = zeroForm
  · subst r
    refine ⟨rfl, 1, gap, by decide, pos.1.le, pos.2.1.le, pos.2.2.le, ?_⟩
    intro f
    simp [rays, observations, zeroForm, evaluate]
  have hneg : evaluate (negForm r) gap = 0 := by
    simp only [evaluate, negForm, neg_mul] at closed ⊢
    omega
  have nneg : ¬ (0 ≤ r.1 ∧ 0 ≤ r.2.1 ∧ 0 ≤ r.2.2) :=
    fun hs => hzero (sameSign_zero r gap pos closed hs)
  have npos : ¬ (r.1 ≤ 0 ∧ r.2.1 ≤ 0 ∧ r.2.2 ≤ 0) := by
    rintro ⟨h₀, h₁, h₂⟩
    have h := sameSign_zero (negForm r) gap pos hneg
      ⟨neg_nonneg.mpr h₀, neg_nonneg.mpr h₁, neg_nonneg.mpr h₂⟩
    apply hzero
    obtain ⟨a, b, c⟩ := r
    simpa [negForm, zeroForm, Prod.mk.injEq, neg_eq_zero] using h
  refine ⟨?_, ?_⟩
  · simp only [profilePossible, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  have pivot : SinglePositive r ∨ SinglePositive (negForm r) := by
    simp only [SinglePositive, negForm]
    omega
  rcases pivot with hp | hp
  · exact cone_one_positive r gap pos closed hp
  · have rep := cone_one_positive (negForm r) gap pos hneg hp
    rwa [RayRepresentation, rays_neg] at rep


private theorem eval_add (a b gap : Form) :
    evaluate (addForm a b) gap = evaluate a gap + evaluate b gap := by
  simp only [evaluate, addForm, add_mul]
  omega

private theorem eval_sub (a b gap : Form) :
    evaluate (subForm a b) gap = evaluate a gap - evaluate b gap := by
  simp only [evaluate, subForm, addForm, negForm, add_mul, neg_mul]
  omega

private theorem eval_nonpos (a coeff : Form) (hn : nonpos a = true)
    (hc : 0 ≤ coeff.1 ∧ 0 ≤ coeff.2.1 ∧ 0 ≤ coeff.2.2) : evaluate a coeff ≤ 0 := by
  simp only [nonpos, Bool.and_eq_true, decide_eq_true_eq] at hn
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hn.1.1 hc.1)
    (mul_nonpos_of_nonpos_of_nonneg hn.1.2 hc.2.1))
    (mul_nonpos_of_nonpos_of_nonneg hn.2 hc.2.2)

private theorem eval_profile (mixed : Bool) (word : List Digit) (gap : Form) :
    evaluate (profile mixed word) gap = (word.map (fun d => evaluate (wForm mixed d) gap)).sum := by
  have aux (start : Form) :
      evaluate (word.foldl (fun f d => addForm f (wForm mixed d)) start) gap =
        evaluate start gap + (word.map (fun d => evaluate (wForm mixed d) gap)).sum := by
    induction word generalizing start with
    | nil => simp
    | cons a rest ih => simp [List.foldl_cons, ih, eval_add, add_assoc]
  simpa [profile, evaluate, zeroForm] using aux zeroForm

private theorem scan_labels (form : Digit → Form) (coeff : Form) (steps : List Digit)
    (L : ℕ → ℤ)
    (step : ∀ i (hi : i < steps.length), L (i + 1) = L i - evaluate (form steps[i]) coeff)
    (i : ℕ) (hi : i < (steps.scanl (fun offset d => subForm offset (form d)) zeroForm).length) :
    L i = L 0 + evaluate
      ((steps.scanl (fun offset d => subForm offset (form d)) zeroForm)[i]) coeff := by
  induction i with
  | zero => simp [zeroForm, evaluate]
  | succ i ih =>
    have hi' : i < steps.length := by simp only [List.length_scanl] at hi; omega
    rw [List.getElem_succ_scanl, eval_sub, step i hi', ih (by omega)]
    omega

private theorem step_sum (steps : List Digit) (W : Digit → ℤ) (L : ℕ → ℤ) :
    (∀ i (hi : i < steps.length), L (i+1) = L i - W steps[i]) →
    (steps.map W).sum = L 0 - L steps.length := by
  induction steps generalizing L with
  | nil => simp
  | cons a tail ih =>
    intro step
    have hb := step 0 (by simp)
    have hs := ih (fun i => L (i+1)) (fun i hi => step (i+1) (by simpa using hi))
    simp only [List.getElem_cons_zero, Nat.zero_add] at hb
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.zero_add] at hs ⊢
    omega

private theorem model_recurrence {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) (S : Bool) :
    let words := stepWords (leftWord k w) (rightWord k w) (k == 0)
    let steps := if S then words.2 else words.1
    let v := if S then rightVertex k else leftVertex k
    (∀ i (hi : i < steps.length), M.label (v (i+1)) =
      M.label (v i) - evaluate (wForm mixed steps[i]) M.gap) ∧ v steps.length = v 0 := by
  have h := step_word_get k w
  dsimp only at h ⊢
  cases S
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [h.2.2.1 i hi, ← orbit_square.1 k ⟨i, h.1 ▸ hi⟩, M.step]
    · simp [leftVertex, h.1]
  · simp only [↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro i hi
      rw [h.2.2.2 i hi, ← orbit_square.2 k ⟨i, h.2.1 ▸ hi⟩, M.step]
    · simp [rightVertex, h.2.1]

private theorem model_closure {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) : evaluate (profile mixed (leftWord k w)) M.gap = 0 := by
  rw [eval_profile]
  by_cases hk : k = 0
  · subst k
    have recurrence := model_recurrence M true
    change (∀ i (hi : i < ((leftWord 0 w).rotate 1).length), _) ∧
      rightVertex 0 ((leftWord 0 w).rotate 1).length = rightVertex 0 0 at recurrence
    have hs := step_sum _ (fun d => evaluate (wForm mixed d) M.gap)
      (M.label ∘ rightVertex 0) recurrence.1
    rw [Function.comp_apply, Function.comp_apply, recurrence.2, sub_self] at hs
    rwa [List.map_rotate, (List.rotate_perm _ _).sum_eq] at hs
  · have recurrence := model_recurrence M false
    dsimp only at recurrence
    have he : (k == 0) = false := by simpa using hk
    simp only [Bool.false_eq_true, ↓reduceIte, he, stepWords] at recurrence
    have hs := step_sum _ (fun d => evaluate (wForm mixed d) M.gap)
      (M.label ∘ leftVertex k) recurrence.1
    rw [Function.comp_apply, Function.comp_apply, recurrence.2, sub_self] at hs
    rwa [List.map_rotate, (List.rotate_perm _ _).sum_eq] at hs


private structure SiteEquations (mixed : Bool) (w : Vertex → Digit) (cut : ℤ) where
  label : Vertex → ℤ
  high : ∀ p, cut < label p
  separation : ∀ x z, minority mixed (w z) = true → w x = w z ^^^ 1 →
    label x + cut < label z
  balance : ∀ x y z, minority mixed (w z) = true → w x = w z ^^^ 1 →
    w y = w x → x ≠ y → label x + label y = label z

private def Represents {mixed : Bool} {w : Vertex → Digit} {cut : ℤ}
    (S : SiteEquations mixed w cut) (coeff : Form) (side : Vertex → Bool)
    (b : Bool) (offset : ℤ) (entries : List Entry) : Prop :=
  ∀ e ∈ entries, ∃ v, side v = b ∧ w v = e.1 ∧ S.label v = offset + evaluate e.2 coeff

private theorem local_sound {mixed : Bool} {w : Vertex → Digit} {cut coeff : Form}
    (S : SiteEquations mixed w (evaluate cut coeff)) {side : Vertex → Bool}
    {b : Bool} {t : ℤ} {es : List Entry} (he : Represents S coeff side b t es)
    (hc : 0 ≤ coeff.1 ∧ 0 ≤ coeff.2.1 ∧ 0 ≤ coeff.2.2) :
    localOK mixed cut es = true := by
  unfold localOK
  simp only [List.all_eq_true]
  intro ⟨zd, zf⟩ hz ⟨xd, xf⟩ hx
  split
  next cond =>
    obtain ⟨z, _, hzW, hzL⟩ := he _ hz
    obtain ⟨x, _, hxW, hxL⟩ := he _ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at cond
    have sep := S.separation x z (by rw [hzW]; exact cond.1) (by rw [hzW, hxW]; exact cond.2)
    rw [Bool.not_eq_true_eq_eq_false]
    apply Bool.eq_false_iff.mpr
    intro bad
    have impossible := eval_nonpos _ _ bad hc
    simp only [eval_sub] at impossible hzL hxL
    omega
  next => rfl

private theorem pair_sound {mixed : Bool} {w : Vertex → Digit} {cut coeff : Form}
    (S : SiteEquations mixed w (evaluate cut coeff)) {side : Vertex → Bool}
    {a b : Bool} {u v : ℤ} {es fs : List Entry}
    (he : Represents S coeff side a u es) (hf : Represents S coeff side b v fs)
    (f : Form) (hn : f ∈ differences mixed cut es fs) :
    0 < (v - u) + evaluate f coeff := by
  unfold differences at hn
  obtain ⟨⟨zd, zf⟩, hz, h⟩ := List.mem_flatMap.mp hn
  obtain ⟨⟨xd, xf⟩, hx, hi⟩ := List.mem_filterMap.mp h
  change (if (xd == zd ^^^ 1 && minority mixed zd) then _ else none) = some f at hi
  split at hi
  next cond =>
    have eq := Option.some.inj hi
    subst f
    obtain ⟨z, _, hzW, hzL⟩ := hf _ hz
    obtain ⟨x, _, hxW, hxL⟩ := he _ hx
    simp only [Bool.and_eq_true, beq_iff_eq] at cond
    have sep := S.separation x z (by rw [hzW]; exact cond.2) (by rw [hzW, hxW]; exact cond.1)
    simp only [eval_sub] at hzL hxL ⊢
    omega
  next => cases hi

private theorem opposing_sound {mixed : Bool} {w : Vertex → Digit} {cut coeff : Form}
    (S : SiteEquations mixed w (evaluate cut coeff)) {side : Vertex → Bool}
    {a b : Bool} {u v : ℤ} {es fs : List Entry}
    (he : Represents S coeff side a u es) (hf : Represents S coeff side b v fs)
    (hc : 0 ≤ coeff.1 ∧ 0 ≤ coeff.2.1 ∧ 0 ≤ coeff.2.2) :
    (differences mixed cut es fs).all (fun f => (differences mixed cut fs es).all
      fun g => !(nonpos (addForm f g))) = true := by
  simp only [List.all_eq_true]
  intro f hF g hG
  have hfg := pair_sound S he hf f hF
  have hgf := pair_sound S hf he g hG
  rw [Bool.not_eq_true_eq_eq_false]
  apply Bool.eq_false_iff.mpr
  intro bad
  have impossible := eval_nonpos _ _ bad hc
  rw [eval_add] at impossible
  omega

private theorem cutoff_sound {mixed : Bool} {w : Vertex → Digit} {cut coeff : Form}
    (S : SiteEquations mixed w (evaluate cut coeff)) {side : Vertex → Bool}
    {a b : Bool} {u v : ℤ} {es fs : List Entry}
    (ha : a ≠ b) (he : Represents S coeff side a u es) (hf : Represents S coeff side b v fs)
    (hc : 0 ≤ coeff.1 ∧ 0 ≤ coeff.2.1 ∧ 0 ≤ coeff.2.2) :
    cutoffOK mixed cut es fs = true := by
  unfold cutoffOK
  simp only [List.all_eq_true]
  intro ⟨zd, zf⟩ hz
  split
  next hminor =>
    simp only [List.all_eq_true]
    intro ⟨xd, xf⟩ hx
    split
    next hopp =>
      simp only [List.all_eq_true]
      intro ⟨yd, yf⟩ hy
      split
      next hsame =>
        simp only [List.all_eq_true]
        intro ⟨pd, pf⟩ hp
        obtain ⟨z, _, hzW, hzL⟩ := he _ hz
        obtain ⟨x, hxSide, hxW, hxL⟩ := he _ hx
        obtain ⟨y, hySide, hyW, hyL⟩ := hf _ hy
        obtain ⟨p, _, _, hpL⟩ := hf _ hp
        have hxy : x ≠ y := fun he => ha (hxSide.symm.trans (he ▸ hySide))
        simp only [beq_iff_eq] at hopp hsame
        have hb := S.balance x y z (by rw [hzW]; exact hminor) (by rw [hzW, hxW]; exact hopp)
          (by rw [hyW, hxW]; exact hsame.symm) hxy
        have high := S.high p
        rw [Bool.not_eq_true_eq_eq_false]
        apply Bool.eq_false_iff.mpr
        intro bad
        have impossible := eval_nonpos _ _ bad hc
        simp only [eval_add, eval_sub] at impossible hzL hxL hyL hpL
        omega
      next => rfl
    next => rfl
  next => rfl


private theorem table_get (mixed : Bool) (r : Form) (d : Digit) (hd : d < 8) :
    (readoutTable mixed r)[d]! = observations (rays r) (wForm mixed d) := by
  have h : d < (readoutTable mixed r).size := by simpa [readoutTable] using hd
  rw [getElem!_pos (readoutTable mixed r) d h]
  simp [readoutTable]

private theorem prefix_length (f : Digit → Form) (word : List Digit) :
    (prefixes f word).length = word.length := by
  simp [prefixes]

private theorem model_orbit_labels {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) {r coeff : Form} {scale : ℤ} (hs : 0 < scale)
    (project : ∀ f, evaluate (observations (rays r) f) coeff = scale * evaluate f M.gap)
    (S : SiteEquations mixed w (evaluate (observations (rays r) (cutoff mixed)) coeff))
    (scaled : ∀ u, S.label u = scale * M.label u)
    (side : Vertex → Bool) (part : Bool) (v : ℕ → Vertex)
    (word steps : List Digit) (len : word.length = steps.length)
    (code : ∀ i (hi : i < word.length), w (v i) = word[i])
    (region : ∀ i, side (v i) = part)
    (distinct : ∀ i j, i < steps.length → j < steps.length → v i = v j → i = j)
    (inrange : ∀ d ∈ steps, d < 8)
    (step : ∀ i (hi : i < steps.length), M.label (v (i+1)) =
      M.label (v i) - evaluate (wForm mixed steps[i]) M.gap) :
    let offsets := prefixes (fun d => (readoutTable mixed r)[d]!) steps
    unique offsets = true ∧
      Represents S coeff side part (S.label (v 0)) (word.zip offsets) := by
  intro offsets
  let f (d : Digit) := (readoutTable mixed r)[d]!
  have hlen : offsets.length = steps.length := prefix_length f steps
  have hs' (i : ℕ) (hi : i < steps.length) :
      S.label (v (i+1)) = S.label (v i) - evaluate (f steps[i]) coeff := by
    have h := step i hi
    have hd := inrange steps[i] (List.getElem_mem hi)
    rw [scaled, scaled, show f steps[i] = _ from table_get mixed r _ hd, project, ← mul_sub, h]
  have read (i : ℕ) (hi : i < offsets.length) :
      S.label (v i) = S.label (v 0) + evaluate offsets[i] coeff := by
    have ha : i < (steps.scanl (fun offset d => subForm offset (f d)) zeroForm).length := by
      rw [List.length_scanl]
      omega
    have h := scan_labels f coeff steps (S.label ∘ v) hs' i ha
    have hi' : i < ((steps.scanl (fun offset d => subForm offset (f d)) zeroForm).take
        steps.length).length := hi
    change S.label (v i) = S.label (v 0) + evaluate
      (((steps.scanl (fun offset d => subForm offset (f d)) zeroForm).take steps.length)[i]'hi') coeff
    simpa only [List.getElem_take, Function.comp_apply] using h
  constructor
  · apply decide_eq_true
    apply List.nodup_iff_eq_of_getElem_eq.mpr
    intro i j hi hj he
    apply distinct i j (hlen ▸ hi) (hlen ▸ hj)
    apply M.injective
    have leftLabel := read i hi
    rw [he] at leftLabel
    have eq := leftLabel.trans (read j hj).symm
    rw [scaled, scaled] at eq
    exact mul_left_cancel₀ hs.ne' eq
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hlenZip : (word.zip offsets).length = word.length := by
      simp [len, hlen]
    have hiWord : i < word.length := hlenZip ▸ hi
    have hiOffsets : i < offsets.length := by omega
    have hzip : (word.zip offsets)[i] = (word[i], offsets[i]) := by
      simp [List.zip, List.getElem_zipWith]
    rw [hzip]
    exact ⟨v i, region i, code i hiWord, read i hiOffsets⟩

private theorem model_digit_lt {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) (v : Vertex) : w v < 8 := by
  have hw : w v ∈ List.ofFn w := List.mem_ofFn.mpr ⟨v, rfl⟩
  have hb := M.counts.subset hw
  have all : ∀ b : Bool, ∀ d ∈ inventory b, d < 8 := by
    intro b
    cases b <;> simp [inventory]
  exact all mixed _ hb

private theorem model_checkWord {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) :
    let xs := leftWord k w
    let ys := rightWord k w
    let r := profile mixed xs
    profilePossible r = true ∧
    checkWord mixed (k == 0) (observations (rays r) (cutoff mixed))
      (readoutTable mixed r) xs ys = true := by
  intro xs ys r
  obtain ⟨possible, scale, coeff, hscale, h0, h1, h2, project⟩ :=
    positive_cone r M.gap M.positive (model_closure M)
  let cut := observations (rays r) (cutoff mixed)
  let S : SiteEquations mixed w (evaluate cut coeff) :=
    { label := fun u => scale * M.label u
      high := fun u => by
        rw [project]
        exact mul_lt_mul_of_pos_left (M.high u) hscale
      separation := fun x z hz hx => by
        rw [project, ← mul_add]
        exact mul_lt_mul_of_pos_left (M.separation x z hz hx) hscale
      balance := fun x y z hz hx hy hxy => by
        rw [← mul_add, M.balance x y z hz hx hy hxy] }
  let side (u : Vertex) : Bool := decide (leftSize k ≤ u.val)
  have leftSide (i : ℕ) : side (leftVertex k i) = false := by
    simp [side, leftVertex, Nat.mod_lt _ (orbit_sizes k).1]
  have rightSide (i : ℕ) : side (rightVertex k i) = true := by
    simp [side, rightVertex]
  have hleft (i j : ℕ) (hi : i < leftSize k) (hj : j < leftSize k)
      (eq : leftVertex k i = leftVertex k j) : i = j := by
    simpa [leftVertex, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val eq
  have hright (i j : ℕ) (hi : i < rightSize k) (hj : j < rightSize k)
      (eq : rightVertex k i = rightVertex k j) : i = j := by
    simpa [rightVertex, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg Fin.val eq
  obtain ⟨lenL, lenR, getL, getR⟩ := step_word_get k w
  let u := (stepWords xs ys (k == 0)).1
  let v := (stepWords xs ys (k == 0)).2
  have bL : ∀ d ∈ u, d < 8 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [getL i hi]
    exact model_digit_lt M _
  have bR : ∀ d ∈ v, d < 8 := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    rw [getR i hi]
    exact model_digit_lt M _
  have sizedL : xs.length = u.length := by rw [lenL]; simp [xs, leftWord]
  have sizedR : ys.length = v.length := by rw [lenR]; simp [ys, rightWord]
  have leftLabels := model_orbit_labels M hscale project S (fun _ => rfl)
    side false (leftVertex k) xs u sizedL
    (fun i hi => by simp [xs, leftWord]) leftSide
    (fun i j hi hj => hleft i j (lenL ▸ hi) (lenL ▸ hj)) bL (model_recurrence M false).1
  have rightLabels := model_orbit_labels M hscale project S (fun _ => rfl)
    side true (rightVertex k) ys v sizedR
    (fun i hi => by simp [ys, rightWord]) rightSide
    (fun i j hi hj => hright i j (lenR ▸ hi) (lenR ▸ hj)) bR (model_recurrence M true).1
  refine ⟨possible, ?_⟩
  unfold checkWord
  simp only [Bool.and_eq_true, and_assoc]
  have hc : 0 ≤ coeff.1 ∧ 0 ≤ coeff.2.1 ∧ 0 ≤ coeff.2.2 := ⟨h0, h1, h2⟩
  exact ⟨leftLabels.1, rightLabels.1, local_sound S leftLabels.2 hc,
    local_sound S rightLabels.2 hc, opposing_sound S leftLabels.2 rightLabels.2 hc,
    cutoff_sound S (by decide) leftLabels.2 rightLabels.2 hc,
    cutoff_sound S (by decide) rightLabels.2 leftLabels.2 hc⟩


private def walk (f : Digit → Form) (start : Form) (word : List Digit) : List Form :=
  (word.scanl (fun offset d => subForm offset (f d)) start).take word.length

private theorem walk_cons (f : Digit → Form) (s : Form) (x : Digit) (xs : List Digit) :
    walk f s (x :: xs) = s :: walk f (subForm s (f x)) xs := by
  simp [walk, List.scanl_cons]

private theorem chooseOrders_complete (f : Digit → Form) {xs word : List Digit}
    (perm : word.Perm xs) (current : Form) (seen : List Form)
    (distinct : (walk f current word).Nodup)
    (fresh : ∀ b ∈ walk f current word, b ∉ seen) :
    word ∈ chooseOrders f word.length xs current seen := by
  induction word generalizing xs current seen with
  | nil => simp [chooseOrders]
  | cons x tail ih =>
    have hx := perm.subset (List.mem_cons_self (l := tail))
    have hperm : tail.Perm (xs.erase x) :=
      List.Perm.cons_inv (perm.trans (List.perm_cons_erase hx))
    rw [walk_cons] at distinct fresh
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp distinct
    have nc : seen.contains current = false := by
      simpa using fresh current (by simp)
    simp only [List.length_cons, chooseOrders, nc, Bool.false_eq_true, ↓reduceIte]
    apply List.mem_flatMap.mpr
    refine ⟨x, List.mem_eraseDups.mpr hx, List.mem_map.mpr ⟨tail, ?_, rfl⟩⟩
    exact ih hperm _ _ htail (fun b hb => by
      simp only [List.mem_cons, not_or]
      exact ⟨fun he => hhead (he ▸ hb), fresh b (by simp [hb])⟩)

private theorem minOrders_complete (f : Digit → Form) {xs word : List Digit}
    (perm : word.Perm xs) (anchor : Bool)
    (minimal : anchor = true → ∀ d ∈ word, word.headD 0 ≤ d)
    (distinct : (prefixes f word).Nodup) :
    word ∈ minOrders f xs anchor := by
  cases anchor
  · simpa only [minOrders, Bool.false_eq_true, ↓reduceIte, ← perm.length_eq] using
      chooseOrders_complete f perm zeroForm [] distinct (fun _ _ => List.not_mem_nil)
  · cases word with
    | nil =>
      have he : xs = [] := (List.Perm.nil_eq perm).symm
      subst xs
      simp [minOrders]
    | cons x tail =>
      have hx := perm.subset (List.mem_cons_self (l := tail))
      have least : xs.min? = some x := List.min?_eq_some_iff.mpr
        ⟨hx, fun d hd => minimal rfl d (perm.symm.subset hd)⟩
      have hperm : tail.Perm (xs.erase x) :=
        List.Perm.cons_inv (perm.trans (List.perm_cons_erase hx))
      change (walk f zeroForm (x :: tail)).Nodup at distinct
      rw [walk_cons] at distinct
      obtain ⟨h₀, hrest⟩ := List.nodup_cons.mp distinct
      simp only [minOrders, ↓reduceIte, least, ← perm.length_eq, List.length_cons,
        Nat.add_sub_cancel, List.mem_map]
      refine ⟨tail, ?_, rfl⟩
      exact chooseOrders_complete f hperm _ _ hrest
        (fun b hb he => h₀ ((List.mem_singleton.mp he) ▸ hb))

private theorem splits_complete {xs ys inventory : List Digit} (hp : (xs ++ ys).Perm inventory) :
    ∃ a b, (a,b) ∈ splits xs.length inventory ∧ xs.Perm a ∧ ys.Perm b := by
  induction inventory generalizing xs ys with
  | nil =>
    have e := List.Perm.eq_nil hp
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e
    exact ⟨[], [], by simp [splits], .refl _, .refl _⟩
  | cons d rest ih =>
    cases xs with
    | nil =>
      exact ⟨[], d :: rest, by simp [splits], .refl _, by simpa using hp⟩
    | cons x tail =>
      have hd : d ∈ (x :: tail) ++ ys := hp.symm.subset (by simp)
      rcases List.mem_append.mp hd with hleft | hright
      · have pe := List.perm_cons_erase hleft
        have mid := (pe.append_right ys).symm.trans hp
        obtain ⟨a, b, ab, ha, hb⟩ := ih (List.Perm.cons_inv mid)
        have hlen : ((x :: tail).erase d).length = tail.length := by
          have h := pe.length_eq
          simp only [List.length_cons] at h
          omega
        rw [hlen] at ab
        refine ⟨d :: a, b, ?_, pe.trans (ha.cons _), hb⟩
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(a,b), ab, rfl⟩)
      · have pe := List.perm_cons_erase hright
        have mid : ((x :: tail) ++ ys).Perm (d :: ((x :: tail) ++ ys.erase d)) :=
          ((List.Perm.refl _).append pe).trans List.perm_middle
        obtain ⟨a, b, ab, ha, hb⟩ := ih (List.Perm.cons_inv (mid.symm.trans hp))
        exact ⟨a, d :: b, List.mem_append_right _ (List.mem_map.mpr ⟨(a,b), ab, rfl⟩),
          ha, pe.trans (hb.cons _)⟩

private theorem profile_perm (mixed : Bool) {x y : List Digit} (h : x.Perm y) :
    profile mixed x = profile mixed y := by
  have eq (coeff : Form) : evaluate (profile mixed x) coeff = evaluate (profile mixed y) coeff := by
    rw [eval_profile, eval_profile]
    exact (h.map _).sum_eq
  apply Prod.ext
  · simpa [evaluate] using eq (1,0,0)
  · apply Prod.ext
    · simpa [evaluate] using eq (0,1,0)
    · simpa [evaluate] using eq (0,0,1)

private theorem packed_word {mixed even : Bool} {cut : Form} {forms : Array Form}
    {xs ys : List Digit} (h : checkWord mixed even cut forms xs ys = true) :
    ∃ x y, pack mixed even true cut forms xs = some x ∧
      pack mixed even false cut forms ys = some y ∧ crossOK mixed even cut x y = true := by
  cases even <;> simp only [checkWord, stepWords, ↓reduceIte, Bool.false_eq_true,
    Bool.and_eq_true, and_assoc] at h
  · obtain ⟨hx, hy, hl, hr, opp, cutL, cutR⟩ := h
    refine ⟨(xs, prefixes (fun d => forms[d]!) (xs.rotate ((xs.length + 1) / 2))),
      (ys, prefixes (fun d => forms[d]!) (ys.rotate ((ys.length + 1) / 2))),
      ?_, ?_, ?_⟩
    · simp [pack, hx, hl]
    · simp [pack, hy, hr]
    · simp only [crossOK, Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true,
        and_assoc]
      exact ⟨opp, cutL, cutR⟩
  · obtain ⟨hy, hx, hl, hr, opp, cutL, cutR⟩ := h
    refine ⟨(xs, prefixes (fun d => forms[d]!) (xs.rotate 1)),
      (ys, prefixes (fun d => forms[d]!) ys), ?_, ?_, ?_⟩
    · simp [pack, hx]
    · simp [pack, hy]
    · simp only [crossOK, ↓reduceIte, Bool.and_eq_true, and_assoc]
      exact ⟨hl, hr, opp, cutL, cutR⟩


private theorem raw_prefixes_distinct {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) (row : Form)
    (representation : RayRepresentation row M.gap) (S : Bool) :
    let word := if S then rightWord k w else leftWord k w
    (prefixes (fun d => (readoutTable mixed row)[d]!) word).Nodup := by
  intro word
  obtain ⟨scale, coeff, hs, _, _, _, project⟩ := representation
  let vertex (i : ℕ) := if S then rightVertex k i else leftVertex k i
  let size := if S then rightSize k else leftSize k
  have len : word.length = size := by cases S <;> simp [word, size, leftWord, rightWord]
  let p := layout k
  have code (i : ℕ) (hi : i < word.length) : word[i] = w (vertex i) := by
    cases S <;> simp [word, vertex, leftWord, rightWord]
  have square (i : ℕ) (hi : i < word.length) : vertex (i+1) = p (p (vertex i)) := by
    rw [len] at hi
    cases S
    · exact (orbit_square.1 k ⟨i, hi⟩).symm
    · exact (orbit_square.2 k ⟨i, hi⟩).symm
  have distinct (i j : ℕ) (hi : i < word.length) (hj : j < word.length)
      (eq : vertex i = vertex j) : i = j := by
    rw [len] at hi hj
    have he := congrArg Fin.val eq
    cases S
    · change i < leftSize k at hi
      change j < leftSize k at hj
      simpa [vertex, leftVertex, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he
    · change i < rightSize k at hi
      change j < rightSize k at hj
      simpa [vertex, rightVertex, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using he
  let L (i : ℕ) := scale * M.label (p.symm (vertex i))
  let f (d : Digit) := (readoutTable mixed row)[d]!
  have step (i : ℕ) (hi : i < word.length) :
      L (i+1) = L i - evaluate (f word[i]) coeff := by
    have h := M.step (p.symm (vertex i))
    change M.label (p (p (p.symm (vertex i)))) =
      M.label (p.symm (vertex i)) - evaluate (wForm mixed (w (p (p.symm (vertex i))))) M.gap at h
    rw [p.apply_symm_apply] at h
    have hd := model_digit_lt M (vertex i)
    change scale * M.label (p.symm (vertex (i+1))) =
      scale * M.label (p.symm (vertex i)) - evaluate (f word[i]) coeff
    rw [square i hi, p.symm_apply_apply, code i hi, show f (w (vertex i)) = _ from table_get _ _ _ hd,
      project, ← mul_sub, h]
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj eq
  have bind (i : ℕ) (hi : i < (prefixes f word).length) :
      L i = L 0 + evaluate (prefixes f word)[i] coeff := by
    have hscan : i < (word.scanl (fun offset d => subForm offset (f d)) zeroForm).length := by
      rw [prefix_length] at hi
      simp only [List.length_scanl]
      omega
    have ht : i < ((word.scanl (fun offset d => subForm offset (f d)) zeroForm).take
        word.length).length := hi
    change L i = L 0 + evaluate
      (((word.scanl (fun offset d => subForm offset (f d)) zeroForm).take word.length)[i]'ht) coeff
    simpa only [List.getElem_take] using scan_labels f coeff word L step i hscan
  have li := bind i hi
  rw [eq] at li
  have he := li.trans (bind j hj).symm
  have same := (p.symm.injective (M.injective (mul_left_cancel₀ hs.ne' he)))
  rw [prefix_length] at hi hj
  exact distinct i j hi hj same

private theorem full_of_model {k : Shape} {mixed : Bool} {w : Vertex → Digit}
    (M : WordModel k mixed w) : full mixed (leftSize k) = true := by
  obtain ⟨w', ⟨N⟩, anchorL, anchorR⟩ := anchored_word M
  let xs := leftWord k w'
  let ys := rightWord k w'
  obtain ⟨a, b, hp, hx, hy⟩ := splits_complete
    (show (xs ++ ys).Perm (inventory mixed) by
      rw [list_orbits k w']
      exact N.counts)
  have hxlen : xs.length = leftSize k := List.length_ofFn
  rw [hxlen] at hp
  let row := profile mixed a
  have hr : profile mixed xs = row := profile_perm mixed hx
  have br : evaluate row N.gap = 0 := hr ▸ model_closure N
  obtain ⟨possible, representation⟩ := positive_cone row N.gap N.positive br
  unfold full
  apply List.any_eq_true.mpr
  refine ⟨(a, b), ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hp, possible⟩
  have he : (leftSize k == 6) = (k == 0) :=
    (by decide +kernel : ∀ k : Shape, (leftSize k == 6) = (k == 0)) k
  have hne : (leftSize k != 6) = true → k ≠ 0 := by
    simp only [bne, he, Bool.not_eq_true_eq_eq_false, beq_eq_false_iff_ne, imp_self]
  have readyL := minOrders_complete (fun d => (readoutTable mixed row)[d]!) hx true
    (fun _ => anchorL) (raw_prefixes_distinct N row representation false)
  have readyR := minOrders_complete (fun d => (readoutTable mixed row)[d]!) hy (leftSize k != 6)
    (fun hh => anchorR (hne hh)) (raw_prefixes_distinct N row representation true)
  have pass := (model_checkWord N).2
  change checkWord mixed (k == 0) (observations (rays (profile mixed xs)) (cutoff mixed))
    (readoutTable mixed (profile mixed xs)) xs ys = true at pass
  rw [hr, ← he] at pass
  obtain ⟨x, y, ex, ey, pass⟩ := packed_word pass
  unfold survivors
  simp only [Bool.and_eq_true]
  exact ⟨possible, List.any_eq_true.mpr ⟨x, List.mem_filterMap.mpr ⟨xs, readyL, ex⟩,
    List.any_eq_true.mpr ⟨y, List.mem_filterMap.mpr ⟨ys, readyR, ey⟩, pass⟩⟩⟩


open Classical in
private theorem four_sites_bound_from_checks
    (rejects : ∀ (mixed : Bool) (k : Shape), full mixed (leftSize k) = false)
    {W : Type} [Fintype W] {V : Type} [Fintype V]
    {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hg : IsDDMLabeling G g) (ha : UnshiftedAttachment 4 G g H h) :
    13 ≤ edgeCount H := by
  by_contra! short
  obtain ⟨_, C, cases⟩ := twelve_arc_structure hg ha (by omega)
  have shape : ∃ k : Shape, C.successor.cycleType = partition k := by
    rcases cases with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨k, hk⟩ := shape
  obtain ⟨mixed, _, ⟨M⟩⟩ := graph_word C k hk
  have possible := full_of_model M
  rw [rejects mixed k] at possible
  cases possible


private theorem all_words_rejected (mixed : Bool) (k : Shape) :
    full mixed (leftSize k) = false := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 :=
    (by decide +kernel : ∀ k : Shape, k = 0 ∨ k = 1 ∨ k = 2) k
  rcases cases with rfl | rfl | rfl
  · cases mixed
    · exact check_twelve_positive
    · exact check_twelve_mixed
  · cases mixed
    · exact check_three_nine_positive
    · exact check_three_nine_mixed
  · cases mixed
    · exact check_five_seven_positive
    · exact check_five_seven_mixed

/-- An original unshifted attachment with four occupied sites has at least thirteen
internal arcs, with the original labels on the full ornament. -/
theorem four_sites_thirteen_le {W : Type} [Fintype W] {V : Type} [Fintype V]
    {G : Digraph V} {g : V → ℤ} {H : Digraph W} {h : W → ℤ}
    (hg : IsDDMLabeling G g) (ha : UnshiftedAttachment 4 G g H h) : 13 ≤ edgeCount H :=
  four_sites_bound_from_checks all_words_rejected hg ha

#print axioms four_sites_thirteen_le

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
