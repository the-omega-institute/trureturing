/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/Certificate
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/Certificate
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/NegativeGapCurvature.attained_gap_deriv2_neg; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/CertificateLow.entries_checked
   digest: Every point in the certified optimizer boxes has a strictly negative factored curvature numerator. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateLow
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateMiddle
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.CertificateWide

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate

open CertificateCore
open AnchoredSamplingWideGapComparison (ProfileExpr RationalBox values)
open AnchoredSamplingWideGapComparison.ProfileExpr (eval sqrtEnclosure sqrtEnclosure_sound enclosure_binary)
open AnchoredSamplingWideGapComparison.RationalBox

private theorem roundBox_sound {p : RationalBox} {x : ℝ} (hx : p.Holds x) :
    (roundBox p).Holds x := by
  have hg : 0 < grid := by norm_num [grid]
  have hlo : (⌊p.lo * grid⌋ : ℚ) / grid ≤ p.lo :=
    (div_le_iff₀ hg).2 (Int.floor_le _)
  have hhi : p.hi ≤ (⌈p.hi * grid⌉ : ℚ) / grid :=
    (le_div_iff₀ hg).2 (Int.le_ceil _)
  exact ⟨(Rat.cast_le.mpr hlo).trans hx.1, hx.2.trans (Rat.cast_le.mpr hhi)⟩

private theorem eval_enclosed {boxes : Nat → RationalBox} {x : Nat → ℝ}
    (hx : ∀ i, (boxes i).Holds (x i)) :
    ∀ (e : ProfileExpr) {out : RationalBox}, enclosure boxes e = some out → out.Holds (eval x e) := by
  intro e
  induction e <;> intro out h
  case var i =>
    cases h
    exact roundBox_sound (hx i)
  case rat q =>
    cases h
    exact roundBox_sound (RationalBox.holds_point q)
  case add a b ha hb =>
    obtain ⟨A,B,hA,hB,rfl⟩ := enclosure_binary (op := fun x y => roundBox (RationalBox.add x y)) h
    exact roundBox_sound (holds_add (ha hA) (hb hB))
  case sub a b ha hb =>
    obtain ⟨A,B,hA,hB,rfl⟩ := enclosure_binary (op := fun x y => roundBox (RationalBox.sub x y)) h
    exact roundBox_sound (holds_sub (ha hA) (hb hB))
  case mul a b ha hb =>
    obtain ⟨A,B,hA,hB,rfl⟩ := enclosure_binary (op := fun x y => roundBox (RationalBox.mul x y)) h
    exact roundBox_sound (holds_mul (ha hA) (hb hB))
  case div a b ha hb =>
    cases hA : enclosure boxes a with
    | none => simp [enclosure,hA] at h
    | some A =>
      cases hB : enclosure boxes b with
      | none => simp [enclosure,hA,hB] at h
      | some B =>
        by_cases hpos : 0 < B.lo
        · have he : roundBox (RationalBox.div A B) = out := by simpa [enclosure,hA,hB,hpos] using h
          exact he ▸ roundBox_sound (holds_div (ha hA) (hb hB) hpos)
        · simp [enclosure,hA,hB,hpos] at h
  case neg a ha =>
    cases hA : enclosure boxes a with
    | none => simp [enclosure,hA] at h
    | some A =>
      have he : roundBox (RationalBox.neg A) = out := by simpa [enclosure,hA] using h
      exact he ▸ roundBox_sound (holds_neg (ha hA))
  case pow a n ha =>
    cases hA : enclosure boxes a with
    | none => simp [enclosure,hA] at h
    | some A =>
      by_cases hpos : 0 ≤ A.lo
      · have he : roundBox (RationalBox.pow A n) = out := by simpa [enclosure,hA,hpos] using h
        exact he ▸ roundBox_sound (holds_pow (ha hA) hpos n)
      · simp [enclosure,hA,hpos] at h
  case sqrt a ha =>
    cases hA : enclosure boxes a with
    | none => simp [enclosure,hA] at h
    | some A =>
      cases hS : sqrtEnclosure A with
      | none => simp [enclosure, hA, hS] at h
      | some S =>
        have he : roundBox S = out := by simpa [enclosure, hA, hS] using h
        exact he ▸ roundBox_sound (sqrtEnclosure_sound (ha hA) hS)

variable {ι : Type} [DecidableEq ι]

private theorem in_halves (box : RationalBox) {x : ℝ} (hx : box.Holds x) :
    (lowerHalf box).Holds x ∨ (upperHalf box).Holds x := by
  rcases le_total x (midpoint box : ℝ) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

private theorem in_split {B : ι → RationalBox} {x : ι → ℝ}
    (hx : ∀ i, (B i).Holds (x i)) (j : ι) :
    (∀ i, (Function.update B j (lowerHalf (B j)) i).Holds (x i)) ∨
      (∀ i, (Function.update B j (upperHalf (B j)) i).Holds (x i)) := by
  have lift_half {side : RationalBox} (hs : side.Holds (x j)) (i : ι) :
      (Function.update B j side i).Holds (x i) := by
    by_cases hi : i = j
    · subst i
      simpa using hs
    · simpa only [Function.update_of_ne hi] using hx i
  exact (in_halves (B j) (hx j)).imp lift_half lift_half

private theorem roundedLeaf_sound (B : Fin 3 → RationalBox) (x : Fin 3 → ℝ)
    (hb : roundedLeaf B = true) (hx : ∀ i, (B i).Holds (x i)) :
    eval (values (x 0) (x 1) (x 2)) curvatureNumerator ≤ -(1 / 10^9 : ℝ) := by
  let boxes : Nat → RationalBox := fun i => if i = 0 then B 0 else if i = 1 then B 1 else B 2
  have hv : ∀ i, (boxes i).Holds (values (x 0) (x 1) (x 2) i) := by
    intro i
    match i with
    | 0 => exact hx 0
    | 1 => exact hx 1
    | _ + 2 => exact hx 2
  change (match enclosure boxes curvatureNumerator with
    | none => false
    | some out => decide (out.hi ≤ -(1/10^9 : ℚ))) = true at hb
  cases h : enclosure boxes curvatureNumerator with
  | none => simp [h] at hb
  | some out =>
    rw [h] at hb
    have hout := eval_enclosed hv curvatureNumerator h
    have hq : (out.hi : ℝ) ≤ ((-(1/10^9 : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr (of_decide_eq_true hb)
    have hi : (out.hi : ℝ) ≤ -(1/10^9 : ℝ) := by
      push_cast at hq
      exact hq
    exact hout.2.trans hi


private theorem checkedTree_negative (tree : VerificationTree) (B : Box)
    (hcheck : tree.check B = true) (x : Fin 3 → ℝ) (hx : ∀ i, (B i).Holds (x i)) :
    eval (values (x 0) (x 1) (x 2)) curvatureNumerator ≤ -(1 / 10^9 : ℝ) := by
  induction tree generalizing B with
  | leaf => exact roundedLeaf_sound B x hcheck hx
  | split i lower upper il iu =>
    have hBoth := Bool.and_eq_true_iff.mp hcheck
    rcases in_split hx i with hl | hu
    · exact il (lowerPart B i) hBoth.1 hl
    · exact iu (upperPart B i) hBoth.2 hu

/-- The root boxes retain the order of the low, middle, and near-unit optimizer tables. -/
def allEntries : List (Box × VerificationTree) :=
  CertificateLow.entries ++ CertificateMiddle.entries ++ CertificateWide.entries

private theorem allEntries_checked : allEntries.all entryCheck = true := by
  simp only [allEntries, List.all_append, CertificateLow.entries_checked, CertificateMiddle.entries_checked,
    CertificateWide.entries_checked, Bool.and_true]

theorem allRoots_negative {B : Box}
    (hB : B ∈ allEntries.map Prod.fst) (x : Fin 3 → ℝ)
    (hx : ∀ i, (B i).Holds (x i)) :
    eval (values (x 0) (x 1) (x 2)) curvatureNumerator ≤ -(1 / 10^9 : ℝ) := by
  obtain ⟨⟨C, tree⟩, hentry, rfl⟩ := List.mem_map.mp hB
  have h := List.all_eq_true.mp allEntries_checked (C, tree) hentry
  exact checkedTree_negative tree C h x hx

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.Certificate
