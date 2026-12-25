/- GID: D5/S3/Combinatorics/Polycubes/FiveRowRadiusSpectrum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowRadiusSpectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp five-row rectangle has exact real and lattice scores at each radius. -/
import D5.S3.Combinatorics.Polycubes.FiveRowSharpness
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum

private def oddGrid (r p : ℤ) : Prop :=
  ∃ a b c d e : ℤ,
    (1 ≤ a ∧ a ≤ r ∧ a % 2 = 1) ∧ (1 ≤ b ∧ b ≤ r ∧ b % 2 = 1) ∧
    (1 ≤ c ∧ c ≤ r ∧ c % 2 = 1) ∧ (1 ≤ d ∧ d ≤ r ∧ d % 2 = 1) ∧
    (1 ≤ e ∧ e ≤ r ∧ e % 2 = 1) ∧
    p ≤ a + b + c + d - e ∧ p ≤ -a + b + c - d + e ∧
    p ≤ a - b + c - d + e ∧ p ≤ a + b - c - d + e ∧ p ≤ -a - b - c + d + e

private theorem grid_radius_one_mod_six (n p : ℤ) (hn : 0 ≤ n) :
    oddGrid (6 * n + 1) p ↔ p ≤ 4 * n - 1 := by
  constructor
  · rintro ⟨a, b, c, d, e, ha, hb, hc, hd, he, hA, hB, hC, hD, hE⟩
    obtain ⟨_, _, ha'⟩ := ha
    obtain ⟨_, _, hb'⟩ := hb
    obtain ⟨_, _, hc'⟩ := hc
    obtain ⟨_, _, hd'⟩ := hd
    obtain ⟨_, heR, he'⟩ := he
    by_contra! hp
    have hp' : 4 * n + 1 ≤ p ∨ p = 4 * n := by omega
    have upper : 6 * (4 * n + 1) ≤ 4 * e := by
      have hA' : 4 * n + 1 ≤ a + b + c + d - e := by omega
      have hB' : 4 * n + 1 ≤ -a + b + c - d + e := by omega
      have hC' : 4 * n + 1 ≤ a - b + c - d + e := by omega
      have hD' : 4 * n + 1 ≤ a + b - c - d + e := by omega
      have hE' : 4 * n + 1 ≤ -a - b - c + d + e := by omega
      omega
    omega
  · intro hp
    refine ⟨2 * n + 1, 2 * n + 1, 2 * n + 1, 4 * n + 1, 6 * n + 1,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem grid_radius_three_mod_six (n p : ℤ) (hn : 0 ≤ n) :
    oddGrid (6 * n + 3) p ↔ p ≤ 4 * n + 1 := by
  constructor
  · rintro ⟨a, b, c, d, e, ⟨_, _, ha⟩, ⟨_, _, hb⟩, ⟨_, _, hc⟩, ⟨_, _, hd⟩,
      ⟨_, heR, he⟩, hA, hB, hC, hD, hE⟩
    by_contra! hp
    have hA' : 4 * n + 3 ≤ a + b + c + d - e := by omega
    have hB' : 4 * n + 3 ≤ -a + b + c - d + e := by omega
    have hC' : 4 * n + 3 ≤ a - b + c - d + e := by omega
    have hD' : 4 * n + 3 ≤ a + b - c - d + e := by omega
    have hE' : 4 * n + 3 ≤ -a - b - c + d + e := by omega
    omega
  · intro hp
    refine ⟨2 * n + 1, 2 * n + 1, 2 * n + 1, 4 * n + 1, 6 * n + 3,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem grid_radius_five_mod_six (n p : ℤ) (hn : 0 ≤ n) :
    oddGrid (6 * n + 5) p ↔ p ≤ 4 * n + 1 := by
  constructor
  · rintro ⟨a, b, c, d, e, ⟨_, _, ha⟩, ⟨_, _, hb⟩, ⟨_, _, hc⟩, ⟨_, _, hd⟩,
      ⟨_, heR, he⟩, hA, hB, hC, hD, hE⟩
    by_contra! hp
    have raise (score : ℤ) (hscore : p ≤ score) (hodd : score % 2 = 1) :
        4 * n + 3 ≤ score := by
      clear * - hp hscore hodd
      omega
    have hA' := raise _ hA (by clear * - ha hb hc hd he; omega)
    have hB' := raise _ hB (by clear * - ha hb hc hd he; omega)
    have hC' := raise _ hC (by clear * - ha hb hc hd he; omega)
    have hD' := raise _ hD (by clear * - ha hb hc hd he; omega)
    have hE' := raise _ hE (by clear * - ha hb hc hd he; omega)
    have hdLower : 4 * n + 3 ≤ d := by linarith only [hA', hE']
    have hdUpper : d ≤ 4 * n + 4 := by linarith only [hB', hC', hD', hE', heR]
    have hd' : d = 4 * n + 3 := by
      clear * - hdLower hdUpper hd
      omega
    have hs : a + b + c = e := by linarith only [hA', hE', hd']
    have tighten (v : ℤ) (hodd : v % 2 = 1) (hupper : v ≤ e - (4 * n + 3)) :
        v ≤ e - (4 * n + 4) := by
      clear * - hodd hupper he
      omega
    have ha' := tighten a ha (by linarith only [hs, hd', hB'])
    have hb' := tighten b hb (by linarith only [hs, hd', hC'])
    have hc' := tighten c hc (by linarith only [hs, hd', hD'])
    linarith only [hs, ha', hb', hc', heR]
  · intro hp
    refine ⟨2 * n + 3, 2 * n + 3, 2 * n + 3, 4 * n + 5, 6 * n + 5,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem box_real_scores (l r p : ℝ) (hl : 0 ≤ l) (hr : l ≤ r / 3) :
    (∃ a b c d e : ℝ,
      (l ≤ a ∧ a ≤ r) ∧ (l ≤ b ∧ b ≤ r) ∧ (l ≤ c ∧ c ≤ r) ∧
      (l ≤ d ∧ d ≤ r) ∧ (l ≤ e ∧ e ≤ r) ∧
      p ≤ a + b + c + d - e ∧ p ≤ -a + b + c - d + e ∧
      p ≤ a - b + c - d + e ∧ p ≤ a + b - c - d + e ∧ p ≤ -a - b - c + d + e) ↔
      p ≤ 2 * r / 3 := by
  constructor
  · rintro ⟨a, b, c, d, e, ha, hb, hc, hd, he, hA, hB, hC, hD, hE⟩
    linarith only [he.2, hA, hB, hC, hD, hE]
  · intro hp
    refine ⟨r / 3, r / 3, r / 3, 2 * r / 3, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (try constructor) <;> linarith only [hl, hr, hp]


open Finset
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FiveRowSharpness
open D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
open D5.S3.Combinatorics.Polycubes.FiveRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

private def feasible : Finset (Finset (Fin 5)) :=
  (thresholdSigns (marginGap exampleLeftMargins exampleRightMargins ∘ exampleAxes)
    (2 * (10 : ℤ) - baseCapacity exampleLeftMargins exampleRightMargins)).image posSet

private theorem masks_injective : Function.Injective (mask exampleCover) := by decide

private theorem singleton_group (i : Fin 5) : axesAt exampleCover (mask exampleCover i) = {i} := by
  ext j
  simp only [axesAt, mem_filter, mem_univ, true_and, mem_singleton]
  exact masks_injective.eq_iff

private theorem row_values (w : Finset (Finset (Fin 5)) → ℤ) (S : Finset (Fin 5))
    (hs : S ∈ exampleCover) :
    (∑ W ∈ groups exampleCover, coefficient S W * w W) =
      ∑ i : Fin 5, (if i ∈ S then (1 : ℤ) else -1) * w (mask exampleCover i) := by
  rw [groups, sum_image (fun i _ j _ h => masks_injective h)]
  apply sum_congr rfl
  intro i _
  simp [coefficient, mask, hs]

private abbrev rowA : Finset (Fin 5) := {0, 1, 2, 3}
private abbrev rowB : Finset (Fin 5) := {1, 2, 4}
private abbrev rowC : Finset (Fin 5) := {0, 2, 4}
private abbrev rowD : Finset (Fin 5) := {0, 1, 4}
private abbrev rowE : Finset (Fin 5) := {3, 4}

private theorem cover_rows :
    exampleCover = {rowA, rowB, rowC, rowD, rowE} := rfl

private theorem scores_equiv (p : ℤ) (z : Fin 5 → ℤ) :
    (∀ S ∈ exampleCover, p ≤ ∑ i, (if i ∈ S then (1 : ℤ) else -1) * z i) ↔
      p ≤ z 0 + z 1 + z 2 + z 3 - z 4 ∧ p ≤ -z 0 + z 1 + z 2 - z 3 + z 4 ∧
      p ≤ z 0 - z 1 + z 2 - z 3 + z 4 ∧ p ≤ z 0 + z 1 - z 2 - z 3 + z 4 ∧
      p ≤ -z 0 - z 1 - z 2 + z 3 + z 4 := by
  rw [cover_rows]
  simp only [Finset.forall_mem_insert]
  norm_num [Fin.sum_univ_succ]
  constructor <;> rintro ⟨ha,hb,hc,hd,he⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private theorem original_odd_grid (r : ℕ) (hr : r % 2 = 1) :
    ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
      ∀ p, (p ≤ gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS r) ↔
        oddGrid (r : ℤ) p := by
  have hsub : exampleCover ⊆ feasible := by decide
  have hgen : ∀ S ∈ feasible, ∃ U ∈ exampleCover, U ⊆ S := by decide
  obtain ⟨hS, _⟩ := rectangle_loss_attained
  refine ⟨hS, fun p => ?_⟩
  rw [rectangle_score_test exampleLeftMargins exampleRightMargins 10 r exampleAxes exampleCover
    hS hsub hgen]
  have hlegal_all (i : Fin 5) (v : ℤ) :
      parityOK (low exampleCover r (mask exampleCover i)) (high exampleCover r (mask exampleCover i)) v ↔
        (1 ≤ v ∧ v ≤ (r : ℤ) ∧ v % 2 = 1) := by
    simp only [low, high, parityOK, singleton_group, card_singleton, Nat.cast_one, hr, one_mul]
    omega
  constructor
  · rintro ⟨w, hw, hrow⟩
    let z (i : Fin 5) := w (mask exampleCover i)
    have hz (i : Fin 5) : 1 ≤ z i ∧ z i ≤ r ∧ z i % 2 = 1 :=
      (hlegal_all i _).mp (hw _ (mem_image_of_mem _ (mem_univ i)))
    have hs := (scores_equiv p z).mp (fun S hS' => by
      rw [← row_values w S hS']
      exact hrow S hS')
    exact ⟨z 0, z 1, z 2, z 3, z 4, hz 0, hz 1, hz 2, hz 3, hz 4, hs⟩
  · rintro ⟨a, b, c, d, e, ha, hb, hc, hd, he, hrows⟩
    let z : Fin 5 → ℤ := ![a,b,c,d,e]
    let w (W : Finset (Finset (Fin 5))) : ℤ := ∑ i ∈ axesAt exampleCover W, z i
    have hread (i : Fin 5) : w (mask exampleCover i) = z i := by
      simp [w, singleton_group]
    have hbounds : ∀ i, 1 ≤ z i ∧ z i ≤ (r : ℤ) ∧ z i % 2 = 1 := by
      intro i
      fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
    have hs := (scores_equiv p z).mpr hrows
    refine ⟨w, ?_, fun S hS' => ?_⟩
    · intro W hW
      obtain ⟨i, _, rfl⟩ := mem_image.mp hW
      rw [hread, hlegal_all]
      exact hbounds i
    · rw [row_values w S hS']
      simpa only [hread] using hs S hS'

private theorem real_row_scores (p : ℝ) (z : Fin 5 → ℝ) :
    (∀ S ∈ exampleCover, p ≤ ∑ i, (if i ∈ S then (1 : ℝ) else -1) * z i) ↔
      p ≤ z 0 + z 1 + z 2 + z 3 - z 4 ∧ p ≤ -z 0 + z 1 + z 2 - z 3 + z 4 ∧
      p ≤ z 0 - z 1 + z 2 - z 3 + z 4 ∧ p ≤ z 0 + z 1 - z 2 - z 3 + z 4 ∧
      p ≤ -z 0 - z 1 - z 2 + z 3 + z 4 := by
  rw [cover_rows]
  simp only [Finset.forall_mem_insert]
  norm_num [Fin.sum_univ_succ]
  constructor <;> rintro ⟨ha,hb,hc,hd,he⟩ <;> exact ⟨by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private theorem all_mixed : mixed exampleCover = groups exampleCover := by decide

private noncomputable def groupedAxis : Fin 5 ≃ mixed exampleCover :=
  Equiv.ofBijective (fun i => ⟨mask exampleCover i, all_mixed ▸ mem_image_of_mem _ (mem_univ i)⟩)
    ⟨fun i j h => masks_injective (congrArg Subtype.val h), fun W => by
      have hw : W.val ∈ groups exampleCover := all_mixed ▸ W.property
      obtain ⟨i, _, hi⟩ := mem_image.mp hw
      exact ⟨i, Subtype.ext hi⟩⟩

/-- The real score polyhedron for the fixed sharp rectangle at radius r. -/
def realScoreBox (r : ℕ) : Set (Option (mixed exampleCover) → ℝ) :=
  boundedScore (fun W => (low exampleCover r W.val : ℝ))
    (fun W => (high exampleCover r W.val : ℝ))
    (fun (S : exampleCover) W => (coefficient S.val W.val : ℝ))
    (fun (S : exampleCover) => ((∑ W ∈ groups exampleCover \ mixed exampleCover,
      coefficient S.val W * fixedValue exampleCover r W : ℤ) : ℝ))

private theorem grouped_row (v : Option (mixed exampleCover) → ℝ) (S : exampleCover) :
    (∑ W : mixed exampleCover, (coefficient S.val W.val : ℝ) * v (some W)) =
      ∑ i : Fin 5, (if i ∈ S.val then (1 : ℝ) else -1) * v (some (groupedAxis i)) := by
  rw [← Equiv.sum_comp groupedAxis]
  apply sum_congr rfl
  intro i _
  change (coefficient S.val (mask exampleCover i) : ℝ) * v (some (groupedAxis i)) = _
  by_cases hi : i ∈ S.val <;> simp [coefficient, mask, S.property, hi]

private theorem realBox_membership (r : ℕ) (v : Option (mixed exampleCover) → ℝ) :
    let z (i : Fin 5) := v (some (groupedAxis i))
    let a := z 0
    let b := z 1
    let c := z 2
    let d := z 3
    let e := z 4
    v ∈ realScoreBox r ↔
      (∀ i, ((r % 2 : ℕ) : ℝ) ≤ z i ∧ z i ≤ r) ∧
      v none ≤ a + b + c + d - e ∧ v none ≤ -a + b + c - d + e ∧
      v none ≤ a - b + c - d + e ∧ v none ≤ a + b - c - d + e ∧
      v none ≤ -a - b - c + d + e := by
  intro z a b c d e
  have hlow (i : Fin 5) : low exampleCover r (groupedAxis i).val = (r % 2 : ℕ) := by
    change low exampleCover r (mask exampleCover i) = _
    simp [low, singleton_group]
  have hhigh (i : Fin 5) : high exampleCover r (groupedAxis i).val = r := by
    change high exampleCover r (mask exampleCover i) = _
    simp [high, singleton_group]
  have hb (i : Fin 5) :
      ((low exampleCover r (groupedAxis i).val : ℤ) : ℝ) = ((r % 2 : ℕ) : ℝ) ∧
        ((high exampleCover r (groupedAxis i).val : ℤ) : ℝ) = (r : ℝ) := by
    exact ⟨by rw [hlow i, Int.cast_natCast], by rw [hhigh i, Int.cast_natCast]⟩
  have hrow (S : exampleCover) :
      ((∑ W ∈ groups exampleCover \ mixed exampleCover,
        coefficient S.val W * fixedValue exampleCover r W : ℤ) : ℝ) +
        ∑ W : mixed exampleCover, (coefficient S.val W.val : ℝ) * v (some W) =
          ∑ i : Fin 5, (if i ∈ S.val then (1 : ℝ) else -1) * z i := by
    have hempty : groups exampleCover \ mixed exampleCover = ∅ := by rw [all_mixed]; simp
    rw [grouped_row, hempty, sum_empty, Int.cast_zero, zero_add]
  constructor
  · intro hv
    refine ⟨fun i => ?_, (real_row_scores _ z).mp (fun S hS => ?_)⟩
    · simpa only [(hb i).1,(hb i).2] using Set.mem_Icc.mp (hv.1 (groupedAxis i))
    · rw [← hrow ⟨S,hS⟩]
      exact hv.2 ⟨S,hS⟩
  · rintro ⟨hz, hs⟩
    exact ⟨(fun W => by
      obtain ⟨i, rfl⟩ := groupedAxis.surjective W
      apply Set.mem_Icc.mpr
      simpa only [(hb i).1, (hb i).2] using hz i), (fun S => by
        rw [hrow S]
        exact (real_row_scores _ z).mpr hs S.val S.property)⟩

private noncomputable def scorePoint (q : ℝ) (z : Fin 5 → ℝ) : Option (mixed exampleCover) → ℝ :=
  fun o => o.elim q (z ∘ groupedAxis.symm)

private theorem point_scores (r : ℕ) (p : ℝ) :
    (∃ v ∈ realScoreBox r, v none = p) ↔
      ∃ a b c d e : ℝ,
        (((r % 2 : ℕ) : ℝ) ≤ a ∧ a ≤ r) ∧ (((r % 2 : ℕ) : ℝ) ≤ b ∧ b ≤ r) ∧
        (((r % 2 : ℕ) : ℝ) ≤ c ∧ c ≤ r) ∧ (((r % 2 : ℕ) : ℝ) ≤ d ∧ d ≤ r) ∧
        (((r % 2 : ℕ) : ℝ) ≤ e ∧ e ≤ r) ∧
        p ≤ a + b + c + d - e ∧ p ≤ -a + b + c - d + e ∧
        p ≤ a - b + c - d + e ∧ p ≤ a + b - c - d + e ∧ p ≤ -a - b - c + d + e := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨hw, hrows⟩ := (realBox_membership r v).mp hv
    let z (i : Fin 5) := v (some (groupedAxis i))
    exact ⟨z 0,z 1,z 2,z 3,z 4,hw 0,hw 1,hw 2,hw 3,hw 4,hrows⟩
  · rintro ⟨a,b,c,d,e,ha,hb,hc,hd,he,hrows⟩
    let z : Fin 5 → ℝ := ![a,b,c,d,e]
    refine ⟨scorePoint p z, (realBox_membership r (scorePoint p z)).mpr ⟨?_, ?_⟩, rfl⟩
    · intro i
      simp only [scorePoint, Option.elim_some, Function.comp_apply, Equiv.symm_apply_apply]
      fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he
    · simp only [scorePoint, Option.elim_some, Option.elim_none, Function.comp_apply,
        Equiv.symm_apply_apply]
      exact hrows

private theorem original_real_scores (r : ℕ) (p : ℝ) :
    (∃ v ∈ realScoreBox r, v none = p) ↔ p ≤ if r = 1 then -1 else 2 * (r : ℝ) / 3 := by
  rw [point_scores]
  by_cases hr : r = 1
  · subst r
    have hmod : (((1 % 2 : ℕ) : ℝ)) = 1 := by norm_num
    simp only [hmod, ite_true]
    constructor
    · rintro ⟨a,b,c,d,e,ha,hb,hc,hd,he,_,_,_,_,h⟩
      linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2,he.1,he.2,h]
    · intro hp
      refine ⟨1,1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
        ?_,?_,?_,?_,?_⟩ <;> linarith only [hp]
  · rw [ite_eq_right hr]
    have h : 3 * (r % 2) ≤ r := by omega
    have hcast : 3 * ((r % 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h
    exact box_real_scores _ _ _ (by positivity) (by linarith only [hcast])


private theorem original_odd_optimum (r : ℕ) (hr : r % 2 = 1) :
    ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
      gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS r =
        4 * ((r / 6 : ℕ) : ℤ) + (if r % 6 = 1 then -1 else 1) := by
  obtain ⟨hS, htest⟩ := original_odd_grid r hr
  let n := ((r / 6 : ℕ) : ℤ)
  let score := gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS r
  have hn : 0 ≤ n := by positivity
  have hcases : r % 6 = 1 ∨ r % 6 = 3 ∨ r % 6 = 5 := by omega
  have hshape : (r : ℤ) = 6 * n + ((r % 6 : ℕ) : ℤ) := by dsimp [n]; omega
  refine ⟨hS, ?_⟩
  change score = 4 * n + (if r % 6 = 1 then -1 else 1)
  rcases hcases with hr1 | hr3 | hr5
  · rw [ite_eq_left hr1]
    have ht (p : ℤ) : p ≤ score ↔ p ≤ 4 * n - 1 := by
      rw [htest, hshape, hr1, Nat.cast_one]
      exact grid_radius_one_mod_six n p hn
    exact le_antisymm ((ht _).mp le_rfl) ((ht _).mpr le_rfl)
  · rw [ite_eq_right (by omega : r % 6 ≠ 1)]
    have ht (p : ℤ) : p ≤ score ↔ p ≤ 4 * n + 1 := by
      rw [htest, hshape, hr3]
      exact grid_radius_three_mod_six n p hn
    exact le_antisymm ((ht _).mp le_rfl) ((ht _).mpr le_rfl)
  · rw [ite_eq_right (by omega : r % 6 ≠ 1)]
    have ht (p : ℤ) : p ≤ score ↔ p ≤ 4 * n + 1 := by
      rw [htest, hshape, hr5]
      exact grid_radius_five_mod_six n p hn
    exact le_antisymm ((ht _).mp le_rfl) ((ht _).mpr le_rfl)

theorem original_rectangle_optima (r : ℕ) :
    ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
      ∃ x ∈ (realScoreBox r).extremePoints ℝ, (∀ y ∈ realScoreBox r, y none ≤ x none) ∧
        x none = (if r = 1 then -1 else 2 * (r : ℝ) / 3) ∧
        gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS r =
          (if r % 2 = 0 then 2 * ⌊(r : ℝ) / 3⌋
            else 4 * ((r / 6 : ℕ) : ℤ) + (if r % 6 = 1 then -1 else 1)) := by
  have hM : exampleCover.Nonempty := by decide
  have hcard : exampleCover.card ≤ 5 := by decide
  have hsub : exampleCover ⊆ feasible := by decide
  have hgen : ∀ S ∈ feasible, ∃ U ∈ exampleCover, U ⊆ S := by decide
  obtain ⟨hS, x, hx, hmax, _, _⟩ := rectangle_sharp_loss exampleLeftMargins exampleRightMargins
    10 r exampleAxes exampleCover hM hcard hsub hgen
  have hx' : x ∈ (realScoreBox r).extremePoints ℝ := hx
  let U := if r = 1 then (-1 : ℝ) else 2 * (r : ℝ) / 3
  obtain ⟨u, hu, hU⟩ := (original_real_scores r U).mpr le_rfl
  have hreal : x none = U := le_antisymm
    ((original_real_scores r (x none)).mp ⟨x, (mem_extremePoints_iff_left.mp hx').1, rfl⟩)
    (by rw [← hU]; exact hmax u hu)
  refine ⟨hS, x, hx', hmax, hreal, ?_⟩
  by_cases he : r % 2 = 0
  · obtain ⟨ht, v, hv, hvmax, hg, _⟩ := rectangle_even_floor exampleLeftMargins exampleRightMargins
      10 r exampleAxes exampleCover hM hcard he hsub hgen
    have hv' : v ∈ (realScoreBox r).extremePoints ℝ := hv
    have hs : v none = x none := le_antisymm (hmax v (mem_extremePoints_iff_left.mp hv').1)
      (hvmax x (mem_extremePoints_iff_left.mp hx').1)
    have hr : r ≠ 1 := by omega
    have hU' : U = 2 * (r : ℝ) / 3 := by simp [U, hr]
    rw [hs, hreal, hU', show (2 * (r : ℝ) / 3) / 2 = (r : ℝ) / 3 by ring] at hg
    simpa [he] using hg
  · obtain ⟨ht, hg⟩ := original_odd_optimum r (by omega)
    simpa [he] using hg

/-- The loss spectrum of the fixed attaining rectangle, with radius one separated. -/
theorem original_rectangle_loss (r : ℕ) :
    ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
      ∃ x ∈ (realScoreBox r).extremePoints ℝ, (∀ y ∈ realScoreBox r, y none ≤ x none) ∧
        x none - (gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS r : ℝ) =
          if r = 1 then 0 else
            (![0, 5 / 3, 4 / 3, 1, 2 / 3, 7 / 3] : Fin 6 → ℝ)
              ⟨r % 6, Nat.mod_lt _ (by decide)⟩ := by
  obtain ⟨hS, x, hx, hmax, hU, hP⟩ := original_rectangle_optima r
  refine ⟨hS, x, hx, hmax, ?_⟩
  by_cases hr : r = 1
  · subst r
    rw [hU, hP]
    norm_num
  let n := r / 6
  let s := r % 6
  have hs : s < 6 := Nat.mod_lt _ (by decide)
  have hdecomp : r = 6 * n + s := by dsimp [n, s]; omega
  have hcast : (r : ℝ) = 6 * (n : ℝ) + (s : ℝ) := by exact_mod_cast hdecomp
  have hparity : r % 2 = s % 2 := by dsimp [s]; omega
  have hfloor : ⌊(6 * (n : ℝ) + (s : ℝ)) / 3⌋ = 2 * (n : ℤ) + (s / 3 : ℕ) := by
    have hlo : 3 * (s / 3) ≤ s := by omega
    have hup : s < 3 * (s / 3 + 1) := by omega
    have hlo' : 3 * ((s / 3 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hlo
    have hup' : (s : ℝ) < 3 * (((s / 3 : ℕ) : ℝ) + 1) := by exact_mod_cast hup
    apply Int.floor_eq_iff.mpr
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    exact ⟨by linarith only [hlo'], by linarith only [hup']⟩
  rw [hU, hP, ite_eq_right hr, ite_eq_right hr, hparity, hcast, hfloor]
  change 2 * (6 * (n : ℝ) + (s : ℝ)) / 3 -
    ((if s % 2 = 0 then 2 * (2 * (n : ℤ) + (s / 3 : ℕ))
      else 4 * (n : ℤ) + (if s = 1 then -1 else 1)) : ℤ) =
      (![0, 5 / 3, 4 / 3, 1, 2 / 3, 7 / 3] : Fin 6 → ℝ) ⟨s, hs⟩
  interval_cases s <;> norm_num <;> ring

end D5.S3.Combinatorics.Polycubes.FiveRowRadiusSpectrum
