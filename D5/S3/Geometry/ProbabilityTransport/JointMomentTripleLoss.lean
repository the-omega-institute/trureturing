/- GID: D5/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointMomentTripleLoss
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Three support points attain the sharp finite-carrier loss under two conserved moments. -/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sharp signed loss with two conserved moments on a finite carrier -/

namespace CostTransport.JointMomentTripleLoss

open Set

private theorem exists_affine_three_iff {F : ℝ → ℝ} {x y z d : ℝ}
    (hxy : x < y) (hyz : y < z) :
    (∃ a b : ℝ, |F x - (a+b*x)| ≤ d ∧ |F y - (a+b*y)| ≤ d ∧
      |F z - (a+b*z)| ≤ d) ↔
      |(z-y)*F x - (z-x)*F y + (y-x)*F z| ≤ 2*d*(z-x) := by
  let u := (y-x)/(z-x)
  have hxz := hxy.trans hyz
  have hpos : 0 < z-x := sub_pos.mpr hxz
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxy.le) hpos.le
  have hu' : u ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hyz.le x)
  have huy : (1-u)*x + u*z = y := by
    calc
      _ = x + u*(z-x) := by ring
      _ = x + (y-x) := by rw [show u=(y-x)/(z-x) from rfl, div_mul_cancel₀ _ hpos.ne']
      _ = y := by ring
  let δ := F y - ((1-u)*F x + u*F z)
  have δden : (z-x)*δ = -((z-y)*F x - (z-x)*F y + (y-x)*F z) := by
    dsimp [δ,u]
    field_simp
    ring
  have δiff : |δ| ≤ 2*d ↔
      |(z-y)*F x - (z-x)*F y + (y-x)*F z| ≤ 2*d*(z-x) := by
    have habs : (z-x)*|δ| = |(z-y)*F x - (z-x)*F y + (y-x)*F z| := by
      rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, δden, abs_neg]
    rw [← habs, mul_comm (z-x) |δ|, mul_le_mul_iff_of_pos_right hpos]
  rw [← δiff]
  constructor
  · rintro ⟨a,b,hx,hy,hz⟩
    have hlinear :
        (1-u)*(a+b*x) + u*(a+b*z) = a+b*y := by
      rw [← huy]
      ring
    have haff : δ = (F y-(a+b*y))-((1-u)*(F x-(a+b*x))+u*(F z-(a+b*z))) := by
      dsimp [δ]
      linarith [hlinear]
    rw [haff, abs_le]
    rw [abs_le] at hx hy hz
    have h0 := sub_nonneg.mpr hu'
    have hxlo := mul_le_mul_of_nonneg_left hx.1 h0
    have hxhi := mul_le_mul_of_nonneg_left hx.2 h0
    have hzlo := mul_le_mul_of_nonneg_left hz.1 hu
    have hzhi := mul_le_mul_of_nonneg_left hz.2 hu
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · intro h
    let b := (F z-F x)/(z-x)
    let a := F x-b*x+δ/2
    have hb : b*(z-x) = F z-F x := div_mul_cancel₀ _ hpos.ne'
    have hx : a+b*x = F x+δ/2 := by dsimp [a]; ring
    have hz : a+b*z = F z+δ/2 := by dsimp [a]; nlinarith [hb]
    have hy : a+b*y = (1-u)*F x + u*F z + δ/2 := by
      calc
        _ = (1-u)*(a+b*x)+u*(a+b*z) := by rw [← huy]; ring
        _ = _ := by rw [hx,hz]; ring
    rw [abs_le] at h
    refine ⟨a,b,?_,?_,?_⟩
    · rw [hx, abs_le]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · rw [hy, abs_le]
      dsimp [δ] at h ⊢
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [hz, abs_le]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem affine_fit_iff_triples (F : ℝ → ℝ) (S : Finset ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (∃ a b : ℝ, ∀ x ∈ S, |F x - (a+b*x)| ≤ d) ↔
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
      |(z-y)*F x - (z-x)*F y + (y-x)*F z| ≤ 2*d*(z-x) := by
  classical
  constructor
  · rintro ⟨a,b,h⟩ x hx y hy z hz hxy hyz
    exact (exists_affine_three_iff hxy hyz).mp ⟨a,b,h _ hx,h _ hy,h _ hz⟩
  · intro h
    let strip (x : ℝ) : Set (ℝ × ℝ) := {p | |F x - (p.1+p.2*x)| ≤ d}
    have hconv (x : ℝ) : Convex ℝ (strip x) := by
      intro p hp q hq a b ha hb hab
      change |F x-(p.1+p.2*x)| ≤ d at hp
      change |F x-(q.1+q.2*x)| ≤ d at hq
      change |F x-((a*p.1+b*q.1)+(a*p.2+b*q.2)*x)| ≤ d
      have hfit : F x-((a*p.1+b*q.1)+(a*p.2+b*q.2)*x) =
          a*(F x-(p.1+p.2*x))+b*(F x-(q.1+q.2*x)) := by
        calc
          _ = (a+b)*F x-((a*p.1+b*q.1)+(a*p.2+b*q.2)*x) := by rw [hab, one_mul]
          _ = _ := by ring
      rw [hfit, abs_le]
      rw [abs_le] at hp hq
      have hsum : (a+b)*d = d := by rw [hab, one_mul]
      exact ⟨by linarith [mul_le_mul_of_nonneg_left hp.1 ha, mul_le_mul_of_nonneg_left hq.1 hb],
        by linarith [mul_le_mul_of_nonneg_left hp.2 ha, mul_le_mul_of_nonneg_left hq.2 hb]⟩
    have sub (T : Finset ℝ) (hTS : T ⊆ S) (hcard : T.card ≤ 3) :
        (⋂ x ∈ T, strip x).Nonempty := by
      by_cases hT : T.Nonempty
      · let x := T.min' hT
        let z := T.max' hT
        have hx : x ∈ T := Finset.min'_mem T hT
        have hz : z ∈ T := Finset.max'_mem T hT
        have hxz : x ≤ z := Finset.min'_le T z hz
        by_cases hmid : ∃ y ∈ T, x < y ∧ y < z
        · obtain ⟨y,hy,hxy,hyz⟩ := hmid
          have hSub : ({x,y,z} : Finset ℝ) ⊆ T := by simp [Finset.insert_subset_iff,hx,hy,hz]
          have hThree : ({x,y,z} : Finset ℝ).card = 3 := by
            simp [Finset.card_insert_of_notMem, hxy.ne, (hxy.trans hyz).ne, hyz.ne]
          have hEq := Finset.eq_of_subset_of_card_le hSub (hThree ▸ hcard)
          obtain ⟨a,b,ha,hb,hc⟩ := (exists_affine_three_iff hxy hyz).mpr
            (h x (hTS hx) y (hTS hy) z (hTS hz) hxy hyz)
          refine ⟨(a,b), ?_⟩
          simp only [mem_iInter, strip, mem_ofPred_eq]
          intro t ht
          rw [← hEq] at ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact ha
          · exact hb
          · exact hc
        · let b := (F z-F x)/(z-x)
          let a := F x-b*x
          have hx' : a+b*x = F x := by dsimp [a]; ring
          have hz' : a+b*z = F z := by
            rcases eq_or_lt_of_le hxz with heq | hlt
            · rw [← heq, hx']
            · have hb : b*(z-x) = F z-F x := div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
              dsimp [a]
              nlinarith [hb]
          refine ⟨(a,b), ?_⟩
          simp only [mem_iInter, strip, mem_ofPred_eq]
          intro t ht
          have hxt := Finset.min'_le T t ht
          have htz := Finset.le_max' T t ht
          rcases eq_or_lt_of_le hxt with heq | hlt
          · rw [← heq, hx', sub_self, abs_zero]
            exact hd
          rcases eq_or_lt_of_le htz with heq | hlt'
          · rw [heq, hz', sub_self, abs_zero]
            exact hd
          · exact (hmid ⟨t,ht,hlt,hlt'⟩).elim
      · exact ⟨(0,0), by simp [Finset.not_nonempty_iff_eq_empty.mp hT]⟩
    have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
    have ha := Convex.helly_theorem' (𝕜 := ℝ) (s := S) (F := strip) (fun x _ => hconv x)
      (fun T hTS hT => sub T hTS (by simpa only [hdim] using hT))
    obtain ⟨⟨a,b⟩,hab⟩ := ha
    exact ⟨a,b,by simpa [strip] using hab⟩

open scoped BigOperators

private theorem upper_of_affine_fit (F u : ℝ → ℝ) (S : Finset ℝ) {a b d ρ : ℝ}
    (hd : 0 ≤ d) (hFit : ∀ x ∈ S, |F x - (a+b*x)| ≤ d)
    (h0 : ∑ x ∈ S, u x = 0) (h1 : ∑ x ∈ S, x*u x = 0)
    (hCost : ∑ x ∈ S, |u x| ≤ ρ) :
    ∑ x ∈ S, u x * F x ≤ ρ*d := by
  have hAffine : ∑ x ∈ S, u x * (a+b*x) = 0 := by
    calc
      _ = ∑ x ∈ S, (a*u x + b*(x*u x)) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = a*(∑ x ∈ S, u x) + b*(∑ x ∈ S, x*u x) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 0 := by rw [h0,h1]; ring
  have hLoss :
      ∑ x ∈ S, u x * F x = ∑ x ∈ S, u x * (F x-(a+b*x)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,hAffine,sub_zero]
  rw [hLoss]
  calc
    _ ≤ ∑ x ∈ S, |u x| * d := by
      apply Finset.sum_le_sum
      intro x hx
      calc
        _ ≤ |u x * (F x-(a+b*x))| := le_abs_self _
        _ = |u x| *|F x-(a+b*x)| := abs_mul _ _
        _ ≤ |u x| *d := mul_le_mul_of_nonneg_left (hFit x hx) (abs_nonneg _)
    _ = (∑ x ∈ S, |u x|)*d := by rw [Finset.sum_mul]
    _ ≤ ρ*d := mul_le_mul_of_nonneg_right hCost hd

private theorem sum_supported_three {S : Finset ℝ} {x y z : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (f : ℝ → ℝ) (ho : ∀ w ∈ S, w ∉ ({x,y,z} : Finset ℝ) → f w = 0) :
    ∑ w ∈ S, f w = f x + f y + f z := by
  classical
  have hs : ({x,y,z} : Finset ℝ) ⊆ S := by simp [Finset.insert_subset_iff,hx,hy,hz]
  rw [← Finset.sum_subset hs ho]
  simp [Finset.sum_insert, hxy,hxz,hyz,add_assoc]

private theorem triple_witness (F : ℝ → ℝ) (S : Finset ℝ) {ρ x y z : ℝ}
    (hρ : 0 ≤ ρ) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : x < y) (hyz : y < z) :
    ∃ v : ℝ → ℝ, (∑ w ∈ S, v w) = 0 ∧ (∑ w ∈ S, w*v w) = 0 ∧
      (∑ w ∈ S, |v w|) ≤ ρ ∧
      (∑ w ∈ S, v w * F w) =
        (ρ/(2*(z-x)))*((z-y)*F x - (z-x)*F y + (y-x)*F z) := by
  classical
  have hxz := hxy.trans hyz
  let denominator := 2*(z-x)
  have hden : 0 < denominator := mul_pos (by norm_num) (sub_pos.mpr hxz)
  let k := ρ/denominator
  have hk : 0 ≤ k := div_nonneg hρ hden.le
  have hkden : k*denominator = ρ := div_mul_cancel₀ _ hden.ne'
  let v (w : ℝ) := if w = x then k*(z-y) else if w = y then -k*(z-x)
    else if w = z then k*(y-x) else 0
  have hvx : v x = k*(z-y) := by simp [v]
  have hvy : v y = -k*(z-x) := by simp [v,hxy.ne']
  have hvz : v z = k*(y-x) := by simp [v,hxz.ne',hyz.ne']
  have hAway (w : ℝ) (hw : w ∉ ({x,y,z} : Finset ℝ)) : v w = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [v,hw.1,hw.2.1,hw.2.2]
  have hsum := sum_supported_three hx hy hz hxy.ne hxz.ne hyz.ne
  have h0 : ∑ w ∈ S, v w = 0 := by
    rw [hsum v (fun w _ hw => hAway w hw),hvx,hvy,hvz]
    ring
  have h1 : ∑ w ∈ S, w*v w = 0 := by
    rw [hsum (fun w => w*v w) (fun w _ hw => by rw [hAway w hw,mul_zero])]
    simp only [hvx,hvy,hvz]
    ring
  have hCost : ∑ w ∈ S, |v w| ≤ ρ := by
    rw [hsum (fun w => |v w|) (fun w _ hw => by rw [hAway w hw,abs_zero])]
    simp only [hvx,hvy,hvz]
    rw [abs_of_nonneg (mul_nonneg hk (sub_nonneg.mpr hyz.le)),
      abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) (sub_nonneg.mpr hxz.le)),
      abs_of_nonneg (mul_nonneg hk (sub_nonneg.mpr hxy.le)),← hkden]
    dsimp [denominator]
    linarith
  have hvF :
      ∑ w ∈ S, v w * F w = k*((z-y)*F x - (z-x)*F y + (y-x)*F z) := by
    rw [hsum (fun w => v w*F w) (fun w _ hw => by rw [hAway w hw,zero_mul])]
    simp only [hvx,hvy,hvz]
    ring
  exact ⟨v,h0,h1,hCost,hvF⟩

private noncomputable def tripleDefects (F : ℝ → ℝ) (S : Finset ℝ) : Finset ℝ := by
  classical
  exact insert 0 (((S ×ˢ (S ×ˢ S)).filter fun p => p.1 < p.2.1 ∧ p.2.1 < p.2.2).image
    fun p => |(p.2.2-p.2.1)*F p.1 - (p.2.2-p.1)*F p.2.1 + (p.2.1-p.1)*F p.2.2| /
      (2*(p.2.2-p.1)))

private theorem defects_nonempty (F : ℝ → ℝ) (S : Finset ℝ) : (tripleDefects F S).Nonempty := by
  classical
  exact ⟨0, by simp [tripleDefects]⟩

noncomputable def maxTripleDefect (F : ℝ → ℝ) (S : Finset ℝ) : ℝ :=
  (tripleDefects F S).max' (defects_nonempty F S)

theorem exact_two_moment_loss (F : ℝ → ℝ) (S : Finset ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsGreatest
      {L : ℝ | ∃ u : ℝ → ℝ, (∑ x ∈ S, u x) = 0 ∧ (∑ x ∈ S, x*u x) = 0 ∧
        (∑ x ∈ S, |u x|) ≤ ρ ∧ L = ∑ x ∈ S, u x*F x}
      (ρ*maxTripleDefect F S) := by
  classical
  let d := maxTripleDefect F S
  have hzero : (0 : ℝ) ∈ tripleDefects F S := by simp [tripleDefects]
  have hmax (a : ℝ) (ha : a ∈ tripleDefects F S) : a ≤ d :=
    Finset.le_max' _ _ ha
  have hd0 := hmax 0 hzero
  have htriples (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (z : ℝ) (hz : z ∈ S)
      (hxy : x < y) (hyz : y < z) :
      |(z-y)*F x - (z-x)*F y + (y-x)*F z| ≤ 2*d*(z-x) := by
    have hm : |(z-y)*F x - (z-x)*F y + (y-x)*F z| / (2*(z-x)) ∈ tripleDefects F S := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(x,y,z), by simp [hx,hy,hz,hxy,hyz], rfl⟩
    have hpos : 0 < 2*(z-x) := mul_pos (by norm_num) (sub_pos.mpr (hxy.trans hyz))
    have hb := (div_le_iff₀ hpos).mp (hmax _ hm)
    linarith only [hb]
  obtain ⟨a,b,hFit⟩ := (affine_fit_iff_triples F S hd0).mpr htriples
  constructor
  · change ∃ u : ℝ → ℝ, _ ∧ _ ∧ _ ∧ ρ*d = _
    by_cases hd : d = 0
    · refine ⟨0,by simp,by simp,by simpa using hρ,by simp [hd]⟩
    have hmem : d ∈ tripleDefects F S := Finset.max'_mem _ _
    change d ∈ insert 0 _ at hmem
    rcases Finset.mem_insert.mp hmem with h0 | hmem
    · exact (hd h0).elim
    obtain ⟨⟨x,y,z⟩,hxyz,hdDef⟩ := Finset.mem_image.mp hmem
    simp only [Finset.mem_filter, Finset.mem_product] at hxyz
    obtain ⟨⟨hx,hy,hz⟩,hxy,hyz⟩ := hxyz
    obtain ⟨u,h0,h1,hCost,hLoss⟩ := triple_witness F S hρ hx hy hz hxy hyz
    let D := (z-y)*F x - (z-x)*F y + (y-x)*F z
    change |D|/(2*(z-x)) = d at hdDef
    change (∑ w ∈ S, u w * F w) = (ρ/(2*(z-x)))*D at hLoss
    by_cases hD : 0 ≤ D
    · refine ⟨u,h0,h1,hCost,?_⟩
      rw [hLoss,← hdDef,abs_of_nonneg hD]
      ring
    · refine ⟨fun w => -u w, by simp [Finset.sum_neg_distrib,h0],
        by simp [Finset.sum_neg_distrib,h1], by simpa only [abs_neg] using hCost, ?_⟩
      simp only [neg_mul,Finset.sum_neg_distrib,hLoss]
      rw [← hdDef,abs_of_nonpos (le_of_not_ge hD)]
      ring
  · rintro L ⟨u,h0,h1,hCost,rfl⟩
    exact upper_of_affine_fit F u S hd0 hFit h0 h1 hCost

end CostTransport.JointMomentTripleLoss
