/- GID: D5/S3/Geometry/ProbabilityTransport/JointFourSiteLoss
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointFourSiteLoss
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: The sharp two-moment four-site loss is attained under endpoint baseline capacities. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Four-site loss with nonnegativity and two conserved moments -/

namespace CostTransport.JointFourSiteLoss

private theorem feasible_mass_iff {a b c d A D M : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hM : 0 ≤ M) :
    (∃ x y p q : ℝ, 0 ≤ x ∧ x ≤ A ∧ 0 ≤ y ∧ y ≤ D ∧ 0 ≤ p ∧ 0 ≤ q ∧
      x+y = M ∧ p+q = M ∧ a*x+d*y = b*p+c*q) ↔
    M ≤ A+D ∧ (b-a)*M ≤ (d-a)*D ∧ (d-c)*M ≤ (d-a)*A := by
  have hd : 0 < d-a := sub_pos.mpr (hab.trans (hbc.trans hcd))
  have hba : 0 < b-a := sub_pos.mpr hab
  have hca : 0 < c-a := sub_pos.mpr (hab.trans hbc)
  have hdc : 0 < d-c := sub_pos.mpr hcd
  have hcb : 0 < c-b := sub_pos.mpr hbc
  constructor
  · rintro ⟨x,y,p,q,_,hx,_,hy,hp,hq,hxy,hpq,hm⟩
    have lower : (d-a)*y = (b-a)*M+(c-b)*q := by
      calc
        (d-a)*y = (a*x+d*y)-a*(x+y) := by ring
        _ = (b-a)*M+(c-b)*q := by rw [hm,hxy,← hpq]; ring
    have upper : (d-a)*x = (d-c)*M+(c-b)*p := by
      calc
        (d-a)*x = d*(x+y)-(a*x+d*y) := by ring
        _ = (d-c)*M+(c-b)*p := by rw [hm,hxy,← hpq]; ring
    exact ⟨by linarith,
      (le_add_of_nonneg_right (mul_nonneg hcb.le hq)).trans
        (lower.ge.trans (mul_le_mul_of_nonneg_left hy hd.le)),
      (le_add_of_nonneg_right (mul_nonneg hcb.le hp)).trans
        (upper.ge.trans (mul_le_mul_of_nonneg_left hx hd.le))⟩
  · rintro ⟨hm,hR,hL⟩
    let y := max ((b-a)*M/(d-a)) (M-A)
    have hyl : (b-a)*M/(d-a) ≤ y := le_max_left _ _
    have hyu : y ≤ (c-a)*M/(d-a) := by
      apply max_le
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hM) hd.le
      · apply (le_div_iff₀ hd).mpr
        nlinarith only [hL]
    have hyD : y ≤ D := max_le ((div_le_iff₀ hd).mpr (by simpa [mul_comm] using hR)) (by linarith)
    have hy0 : 0 ≤ y := (div_nonneg (mul_nonneg hba.le hM) hd.le).trans hyl
    have hyM : y ≤ M := hyu.trans ((div_le_iff₀ hd).mpr
      (by nlinarith only [mul_nonneg hdc.le hM]))
    let q := ((d-a)*y-(b-a)*M)/(c-b)
    have hq0 : 0 ≤ q :=
      div_nonneg (sub_nonneg.mpr (by simpa [mul_comm] using (div_le_iff₀ hd).mp hyl)) hcb.le
    have hqM : q ≤ M := (div_le_iff₀ hcb).mpr (by
      have h := (le_div_iff₀ hd).mp hyu
      nlinarith only [h])
    refine ⟨M-y,y,M-q,q,sub_nonneg.mpr hyM,?_,hy0,hyD,sub_nonneg.mpr hqM,
      hq0,by ring,by ring,?_⟩
    · have h := le_max_right ((b-a)*M/(d-a)) (M-A)
      change M-A ≤ y at h
      linarith
    · have hq : q*(c-b) = (d-a)*y-(b-a)*M := div_mul_cancel₀ _ hcb.ne'
      nlinarith only [hq]

noncomputable section

/-- Maximum mass movable under the cost budget and the endpoint capacities. -/
def maxMass (a b c d A D ρ : ℝ) : ℝ :=
  min (ρ/2) (min (A+D) (min ((d-a)*D/(b-a)) ((d-a)*A/(d-c))))

/-- With baseline mass at the two endpoints, the best feasible pairing with the
two interior sites of value one and endpoints of value minus one is attained. -/
theorem exists_greatest_four_site_loss (a b c d A D ρ : ℝ)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) :
    IsGreatest {loss : ℝ | ∃ ua ub uc ud : ℝ,
      0 ≤ A+ua ∧ 0 ≤ ub ∧ 0 ≤ uc ∧ 0 ≤ D+ud ∧
      ua+ub+uc+ud = 0 ∧ a*ua+b*ub+c*uc+d*ud = 0 ∧
      |ua|+|ub|+|uc|+|ud| ≤ ρ ∧ loss = -ua+ub+uc-ud}
      (2 * maxMass a b c d A D ρ) := by
  have hspan : 0 < d-a := sub_pos.mpr (hab.trans (hbc.trans hcd))
  have hba : 0 < b-a := sub_pos.mpr hab
  have hdc : 0 < d-c := sub_pos.mpr hcd
  let M := maxMass a b c d A D ρ
  have hM : 0 ≤ M := by
    dsimp [M,maxMass]
    positivity
  constructor
  · have hBounds := min_le_right (ρ/2)
        (min (A+D) (min ((d-a)*D/(b-a)) ((d-a)*A/(d-c))))
    have hR : M ≤ (d-a)*D/(b-a) :=
      hBounds.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hL : M ≤ (d-a)*A/(d-c) :=
      hBounds.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨x,y,p,q,hx0,hxA,hy0,hyD,hp,hq,hxy,hpq,hm⟩ :=
      (feasible_mass_iff (A := A) (D := D) hab hbc hcd hM).mpr
        ⟨hBounds.trans (min_le_left _ _),
          by simpa [mul_comm] using (le_div_iff₀ hba).mp hR,
          by simpa [mul_comm] using (le_div_iff₀ hdc).mp hL⟩
    refine ⟨-x,p,q,-y,by linarith,hp,hq,by linarith,by linarith,by linarith,?_,by linarith⟩
    rw [abs_neg, abs_neg, abs_of_nonneg hx0, abs_of_nonneg hp,
      abs_of_nonneg hq, abs_of_nonneg hy0]
    have hb : M ≤ ρ/2 := min_le_left _ _
    linarith
  · rintro loss ⟨ua,ub,uc,ud,ha,hb,hc,hd,h0,h1,hCost,rfl⟩
    let P := ub+uc
    have hP : 0 ≤ P := add_nonneg hb hc
    have hxa : 0 ≤ -ua := by
      have heq : (d-a)*(-ua) = (d-b)*ub+(d-c)*uc := by
        nlinarith only [congrArg (d*·) h0,h1]
      have hn : 0 ≤ (d-a)*(-ua) := by
        rw [heq]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hbc.trans hcd).le) hb)
          (mul_nonneg hdc.le hc)
      exact nonneg_of_mul_nonneg_right hn hspan
    have hyd : 0 ≤ -ud := by
      have heq : (d-a)*(-ud) = (b-a)*ub+(c-a)*uc := by
        nlinarith only [congrArg (a*·) h0,h1]
      have hn : 0 ≤ (d-a)*(-ud) := by
        rw [heq]
        exact add_nonneg (mul_nonneg hba.le hb) (mul_nonneg (sub_nonneg.mpr (hab.trans hbc).le) hc)
      exact nonneg_of_mul_nonneg_right hn hspan
    have hFeas := (feasible_mass_iff (A := A) (D := D) hab hbc hcd hP).mp
      ⟨-ua,-ud,ub,uc,hxa,by linarith,hyd,by linarith,hb,hc,by dsimp [P]; linarith,
        rfl,by linarith⟩
    rw [abs_of_nonpos (by linarith only [hxa]), abs_of_nonneg hb, abs_of_nonneg hc,
      abs_of_nonpos (by linarith only [hyd])] at hCost
    have hBudget : P ≤ ρ/2 := by dsimp [P]; linarith
    have hUpper : P ≤ M := by
      dsimp [M,maxMass]
      exact le_min hBudget (le_min hFeas.1 (le_min
        ((le_div_iff₀ hba).mpr (by simpa [mul_comm] using hFeas.2.1))
        ((le_div_iff₀ hdc).mpr (by simpa [mul_comm] using hFeas.2.2))))
    dsimp [P] at hUpper
    linarith

end

end CostTransport.JointFourSiteLoss
