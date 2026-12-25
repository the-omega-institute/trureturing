/- GID: D5/S3/Combinatorics/Polycubes/FiveRowSharpness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FiveRowSharpness
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/FiveRowSharpness.claim; result=D5/S3/Combinatorics/Polycubes/FiveRowSharpness.refutes_two_unit_bound; claim=D5/S3/Combinatorics/Polycubes/FiveRowSharpness.claim
   digest: A radius-five rectangle attains the seven-thirds loss and refutes the two-unit bound. -/
import D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
import Mathlib.Data.Fin.VecNotation

/-! The grid optimum for the attaining rectangle follows from the five
signed inequalities and odd-coordinate constraints. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FiveRowSharpness

open Finset Set
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.FiveRowSharpRounding
open D5.S3.Combinatorics.Polycubes.FourRowEvenRadius
open D5.S3.Combinatorics.Polycubes.FourRowParityFill
open D5.S3.Combinatorics.Polycubes.MembershipParityFill
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding

/-- Left margins of the rectangle attaining the five-row loss bound. -/
def exampleLeftMargins : Fin 5 → ℕ := fun _ => 1
/-- Right margins of the rectangle attaining the five-row loss bound. -/
def exampleRightMargins : Fin 5 → ℕ := ![2, 2, 2, 3, 4]
/-- Its five axes have bilateral margins in the natural order. -/
def exampleAxes : Fin 5 ≃ Axis exampleLeftMargins exampleRightMargins where
  toFun i := ⟨i, by fin_cases i <;> decide⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private def A : Finset (Fin 5) := {0, 1, 2, 3}
private def B₀ : Finset (Fin 5) := {1, 2, 4}
private def B₁ : Finset (Fin 5) := {0, 2, 4}
private def B₂ : Finset (Fin 5) := {0, 1, 4}
private def C : Finset (Fin 5) := {3, 4}
/-- The five minimal feasible positive sets of the attaining rectangle. -/
def exampleCover : Finset (Finset (Fin 5)) := {A, B₀, B₁, B₂, C}
private def F : Finset (Finset (Fin 5)) :=
  (thresholdSigns (marginGap exampleLeftMargins exampleRightMargins ∘ exampleAxes) (2 * (10 : ℤ) - baseCapacity exampleLeftMargins exampleRightMargins)).image posSet

private theorem hsub : exampleCover ⊆ F := by decide
private theorem hgen : ∀ S ∈ F, ∃ U ∈ exampleCover, U ⊆ S := by decide

private theorem no_grid_above_one {a b c d e : ℤ}
    (ha : parityOK 1 5 a) (hb : parityOK 1 5 b) (hc : parityOK 1 5 c)
    (hd : parityOK 1 5 d) (he : parityOK 1 5 e)
    (hA : 2 ≤ a + b + c + d - e)
    (hB₀ : 2 ≤ -a + b + c - d + e) (hB₁ : 2 ≤ a - b + c - d + e)
    (hB₂ : 2 ≤ a + b - c - d + e) (hC : 2 ≤ -a - b - c + d + e) : False := by
  simp only [parityOK] at ha hb hc hd he
  have ha' : 3 ≤ a + b + c + d - e := by omega
  have hb₀' : 3 ≤ -a + b + c - d + e := by omega
  have hb₁' : 3 ≤ a - b + c - d + e := by omega
  have hb₂' : 3 ≤ a + b - c - d + e := by omega
  have hc' : 3 ≤ -a - b - c + d + e := by omega
  have hd' : d = 3 := by omega
  have hs : a + b + c = e := by omega
  have he' : e = 5 := by omega
  omega

private theorem read_axes (w : Finset (Finset (Fin 5)) → ℤ) (S : Finset (Fin 5)) (hS : S ∈ exampleCover) :
    (∑ W ∈ groups exampleCover, coefficient S W * w W) =
      ∑ i : Fin 5, (if i ∈ S then (1 : ℤ) else -1) * w (mask exampleCover i) := by
  have hm : Function.Injective (mask exampleCover) := by decide
  rw [groups, Finset.sum_image (fun i _ j _ h => hm h)]
  apply Finset.sum_congr rfl
  intro i _
  simp [coefficient, mask, hS]

private theorem rectangle_grid_is_one : ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
    gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5 = 1 := by
  have hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty := by
    obtain ⟨s, hs, _⟩ := mem_image.mp (hsub (show A ∈ exampleCover by decide))
    obtain ⟨q, hq, _⟩ := exists_originalSign exampleAxes hs
    exact ⟨q, hq⟩
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · by_contra! h
    have h2 : 2 ≤ gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5 := by omega
    obtain ⟨w, hlegal, hs⟩ := (rectangle_score_test exampleLeftMargins exampleRightMargins 10 5 exampleAxes exampleCover hS hsub hgen 2).mp h2
    let y (i : Fin 5) := w (mask exampleCover i)
    have hp (i : Fin 5) : parityOK 1 5 (y i) := by
      have hp' : ∀ i : Fin 5, mask exampleCover i ∈ groups exampleCover ∧
          low exampleCover 5 (mask exampleCover i) = 1 ∧ high exampleCover 5 (mask exampleCover i) = 5 := by decide
      have h := hlegal _ (hp' i).1
      rw [(hp' i).2.1, (hp' i).2.2] at h
      exact h
    have hs' (S : Finset (Fin 5)) (hS : S ∈ exampleCover) :
        2 ≤ ∑ i : Fin 5, (if i ∈ S then (1 : ℤ) else -1) * y i := by
      rw [← read_axes w S hS]
      exact hs S hS
    refine no_grid_above_one (hp 0) (hp 1) (hp 2) (hp 3) (hp 4) ?_ ?_ ?_ ?_ ?_
    · have h := hs' A (by decide)
      norm_num [A, Fin.sum_univ_succ] at h
      linarith
    · have h := hs' B₀ (by decide)
      norm_num [B₀, Fin.sum_univ_succ] at h
      linarith
    · have h := hs' B₁ (by decide)
      norm_num [B₁, Fin.sum_univ_succ] at h
      linarith
    · have h := hs' B₂ (by decide)
      norm_num [B₂, Fin.sum_univ_succ] at h
      linarith
    · have h := hs' C (by decide)
      norm_num [C, Fin.sum_univ_succ] at h
      linarith
  · apply (rectangle_score_test exampleLeftMargins exampleRightMargins 10 5 exampleAxes exampleCover hS hsub hgen 1).mpr
    let w (W : Finset (Finset (Fin 5))) : ℤ :=
      if W = mask exampleCover 0 ∨ W = mask exampleCover 1 ∨ W = mask exampleCover 2 then 3 else 5
    have hl : ∀ i : Fin 5, parityOK (low exampleCover 5 (mask exampleCover i)) (high exampleCover 5 (mask exampleCover i))
        (w (mask exampleCover i)) := by
      simp only [parityOK]
      decide
    have hr : ∀ S : exampleCover, (1 : ℤ) ≤ ∑ W ∈ groups exampleCover, coefficient S.val W * w W := by
      decide
    refine ⟨w, ?_, fun S hS => hr ⟨S, hS⟩⟩
    intro W hW
    obtain ⟨i, _, rfl⟩ := mem_image.mp hW
    exact hl i

private def pointNumer (o : Option (mixed exampleCover)) : ℤ :=
  o.elim 10 (fun W => if W.val = mask exampleCover 4 then 15
    else if W.val = mask exampleCover 3 then 10 else 5)

theorem rectangle_loss_attained :
    let lo (W : mixed exampleCover) : ℝ := low exampleCover 5 W.val
    let hi (W : mixed exampleCover) : ℝ := high exampleCover 5 W.val
    let a (S : exampleCover) (W : mixed exampleCover) : ℤ := coefficient S.val W.val
    let c (S : exampleCover) : ℤ := ∑ W ∈ groups exampleCover \ mixed exampleCover, coefficient S.val W * fixedValue exampleCover 5 W
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily exampleLeftMargins exampleRightMargins 10).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        (gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5 : ℝ) = 1 ∧ x none = 10 / 3 := by
  intro lo hi a c K
  have hM : exampleCover.Nonempty := by decide
  have hcard : exampleCover.card ≤ 5 := by decide
  obtain ⟨hS, x, hx, hmax, _, hu⟩ :=
    rectangle_sharp_loss exampleLeftMargins exampleRightMargins 10 5 exampleAxes exampleCover hM hcard hsub hgen
  obtain ⟨_, hp⟩ := rectangle_grid_is_one
  have hp' : gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hS 5 = 1 := hp
  have hbox : ∀ W : mixed exampleCover, 3 * low exampleCover 5 W.val ≤ pointNumer (some W) ∧
      pointNumer (some W) ≤ 3 * high exampleCover 5 W.val := by decide
  have hrows : ∀ S : exampleCover, pointNumer none ≤ 3 * c S + ∑ W, a S W * pointNumer (some W) := by
    dsimp [a, c]
    decide
  have hw : (fun o => (pointNumer o : ℝ) / 3) ∈ K := by
    constructor
    · intro W
      have h₁ : (3 : ℝ) * (low exampleCover 5 W.val : ℝ) ≤ (pointNumer (some W) : ℝ) := by
        exact_mod_cast (hbox W).1
      have h₂ : (pointNumer (some W) : ℝ) ≤ (3 : ℝ) * (high exampleCover 5 W.val : ℝ) := by
        exact_mod_cast (hbox W).2
      change (low exampleCover 5 W.val : ℝ) ≤ (pointNumer (some W) : ℝ) / 3 ∧
        (pointNumer (some W) : ℝ) / 3 ≤ (high exampleCover 5 W.val : ℝ)
      exact ⟨by linarith only [h₁], by linarith only [h₂]⟩
    · intro S
      have h : (pointNumer none : ℝ) ≤ 3 * (c S : ℝ) +
          ∑ W, (a S W : ℝ) * (pointNumer (some W) : ℝ) := by exact_mod_cast hrows S
      change (pointNumer none : ℝ) / 3 ≤ (c S : ℝ) +
        ∑ W, (a S W : ℝ) * ((pointNumer (some W) : ℝ) / 3)
      have hs : (∑ W, (a S W : ℝ) * ((pointNumer (some W) : ℝ) / 3)) =
          (∑ W, (a S W : ℝ) * (pointNumer (some W) : ℝ)) / 3 := by
        simp only [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
      rw [hs]
      linarith only [h]
  have hlo : (10 / 3 : ℝ) ≤ x none := by
    simpa [pointNumer] using hmax _ hw
  have hup : x none ≤ (10 / 3 : ℝ) := by
    rw [hp', Int.cast_one] at hu
    linarith only [hu]
  exact ⟨hS, x, hx, hmax, by exact_mod_cast hp', le_antisymm hup hlo⟩

/-- The proposed all-radius two-unit upper bound for a cover of at most five rows. -/
def claim : Prop :=
  ∀ {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (M : Finset (Finset (Fin k))),
    M.Nonempty → M.card ≤ 5 →
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℤ := coefficient S.val W.val
    let c (S : M) : ℤ := ∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W
    let lo (W : mixed M) : ℝ := low M r W.val
    let hi (W : mixed M) : ℝ := high M r W.val
    let K := boundedScore lo hi (fun j i => a j i) (fun j => c j)
    ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        x none - (gridLevel (signFamily L R D) hS r : ℝ) ≤ 2

/-- The radius-five attaining rectangle disproves the proposed two-unit bound. -/
theorem refutes_two_unit_bound : Not claim := by
  intro h
  have hn : exampleCover.Nonempty := by decide
  have hc : exampleCover.card ≤ 5 := by decide
  obtain ⟨hs, x, _, hmax, hgap⟩ :=
    h exampleLeftMargins exampleRightMargins 10 5 exampleAxes exampleCover hn hc hsub hgen
  obtain ⟨ht, y, hy, _, hp, hu⟩ := rectangle_loss_attained
  have hle : y none ≤ x none := hmax y (mem_extremePoints_iff_left.mp hy).1
  have hp' : (gridLevel (signFamily exampleLeftMargins exampleRightMargins 10) hs 5 : ℝ) = 1 := hp
  rw [hp'] at hgap
  linarith only [hgap, hu, hle]

end D5.S3.Combinatorics.Polycubes.FiveRowSharpness
