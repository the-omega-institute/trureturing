/- GID: D5/S3/Geometry/ProbabilityTransport/JointPositivityRadius
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointPositivityRadius
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Explicit coordinate depletion factors give the exact automatic positivity budget. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss

/-! # Automatic positivity under two conserved moments -/

namespace CostTransport.JointPositivityRadius

open JointMomentTripleLoss
open scoped BigOperators
open private CostTransport.JointMomentTripleLoss.tripleDefects
  from D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss

private noncomputable def depletion (a x : ℝ) : ℝ := if x = a then -1 else 0

private theorem depletion_pairing (S : Finset ℝ) (i : ℝ) (hi : i ∈ S) (u : ℝ → ℝ) :
    (∑ w ∈ S, u w * depletion i w) = -u i := by
  classical
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [depletion]
  · intro w _ hw
    simp [depletion, hw]

private theorem positivity_iff (S : Finset ℝ) (h : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ u : ℝ → ℝ, (∑ x ∈ S, u x) = 0 → (∑ x ∈ S, x*u x) = 0 →
      (∑ x ∈ S, |u x|) ≤ ρ → ∀ i ∈ S, 0 ≤ h i+u i) ↔
      ∀ i ∈ S, ρ*maxTripleDefect (depletion i) S ≤ h i := by
  constructor
  · intro hAll i hi
    have h := exact_two_moment_loss (depletion i) S hρ
    obtain ⟨u,h0,h1,hc,hl⟩ := h.1
    rw [depletion_pairing S i hi u] at hl
    linarith only [hAll u h0 h1 hc i hi,hl]
  · intro hAll u h0 h1 hc i hi
    have h := (exact_two_moment_loss (depletion i) S hρ).2 ⟨u,h0,h1,hc,rfl⟩
    change (∑ w ∈ S, u w*depletion i w) ≤ ρ*maxTripleDefect (depletion i) S at h
    rw [depletion_pairing S i hi u] at h
    linarith only [h,hAll i hi]

private theorem min_ratio {x y z v w : ℝ} (hxy : x < y) (hyv : y ≤ v)
    (hvw : v < w) (hwz : w ≤ z) :
    (w-v)/(2*(w-x)) ≤ (z-y)/(2*(z-x)) := by
  have hxw : x < w := hxy.trans (hyv.trans_lt hvw)
  have hxz : x < z := hxw.trans_le hwz
  have h1 : 0 < 2*(w-x) := mul_pos (by norm_num) (sub_pos.mpr hxw)
  have h2 : 0 < 2*(z-x) := mul_pos (by norm_num) (sub_pos.mpr hxz)
  apply (div_le_div_iff₀ h1 h2).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hyv) (sub_nonneg.mpr hxz.le),
    mul_nonneg (sub_nonneg.mpr hwz) (sub_nonneg.mpr hxy.le)]

private theorem min_defect (S : Finset ℝ) {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x < y) (hyz : y < z)
    (hSecond : ∀ w ∈ S, w ≠ x → y ≤ w)
    (hMax : ∀ w ∈ S, w ≤ z) :
    maxTripleDefect (depletion x) S = (z-y)/(2*(z-x)) := by
  classical
  let T := CostTransport.JointMomentTripleLoss.tripleDefects (depletion x) S
  have hNonempty : T.Nonempty := ⟨0, by simp [T,CostTransport.JointMomentTripleLoss.tripleDefects]⟩
  change T.max' hNonempty = _
  have hAt : (z-y)/(2*(z-x)) ∈ T := by
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨(x,y,z), by simp [hx,hy,hz,hxy,hyz], ?_⟩
    simp [depletion,hxy.ne', (hxy.trans hyz).ne', abs_of_nonpos (sub_nonpos.mpr hyz.le), neg_sub]
  refine le_antisymm ?_ (Finset.le_max' _ _ hAt)
  apply Finset.max'_le
  intro a ha
  change a ∈ insert 0 _ at ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact div_nonneg (sub_nonneg.mpr hyz.le) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hxy.trans hyz).le))
  obtain ⟨⟨u,v,w⟩,ht,rfl⟩ := Finset.mem_image.mp ha
  simp only [Finset.mem_filter,Finset.mem_product] at ht
  obtain ⟨⟨hu,hv,hw⟩,huv,hvw⟩ := ht
  have hvx : v ≠ x := by
    intro hvx
    have hux : u ≠ x := (huv.trans_le (le_of_eq hvx)).ne
    linarith only [hSecond u hu hux,huv,hxy,hvx]
  have hwx : w ≠ x := by
    intro hwx
    linarith only [hSecond v hv hvx,hvw,hxy,hwx]
  by_cases hux : u = x
  · subst u
    simpa [depletion,hvx,hwx, abs_of_nonpos (sub_nonpos.mpr hvw.le), neg_sub] using
      min_ratio hxy (hSecond v hv hvx) hvw (hMax w hw)
  · simpa [depletion,hux,hvx,hwx] using
      (div_nonneg (sub_nonneg.mpr hyz.le) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hxy.trans hyz).le)))

private theorem max_ratio {x y z u v : ℝ} (hyz : y < z) (hx : x ≤ u)
    (huv : u < v) (hy : v ≤ y) :
    (v-u)/(2*(z-u)) ≤ (y-x)/(2*(z-x)) := by
  have huz : u < z := (huv.trans_le hy).trans hyz
  have hxz := hx.trans_lt huz
  have h1 : 0 < 2*(z-u) := mul_pos (by norm_num) (sub_pos.mpr huz)
  have h2 : 0 < 2*(z-x) := mul_pos (by norm_num) (sub_pos.mpr hxz)
  apply (div_le_div_iff₀ h1 h2).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hxz.le),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hyz.le)]

private theorem max_defect (S : Finset ℝ) {x y z : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : x < y) (hyz : y < z)
    (hMin : ∀ w ∈ S, x ≤ w)
    (hPrev : ∀ w ∈ S, w ≠ z → w ≤ y) :
    maxTripleDefect (depletion z) S = (y-x)/(2*(z-x)) := by
  classical
  let T := CostTransport.JointMomentTripleLoss.tripleDefects (depletion z) S
  have hNonempty : T.Nonempty := ⟨0, by simp [T,CostTransport.JointMomentTripleLoss.tripleDefects]⟩
  change T.max' hNonempty = _
  have hAt : (y-x)/(2*(z-x)) ∈ T := by
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨(x,y,z), by simp [hx,hy,hz,hxy,hyz], ?_⟩
    simp [depletion,(hxy.trans hyz).ne, hyz.ne, abs_of_nonpos (sub_nonpos.mpr hxy.le), neg_sub]
  have hNonneg : 0 ≤ (y-x)/(2*(z-x)) :=
    div_nonneg (sub_nonneg.mpr hxy.le) (mul_nonneg (by norm_num) (sub_nonneg.mpr (hxy.trans hyz).le))
  refine le_antisymm ?_ (Finset.le_max' _ _ hAt)
  apply Finset.max'_le
  intro a ha
  change a ∈ insert 0 _ at ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact hNonneg
  obtain ⟨⟨u,v,w⟩,ht,rfl⟩ := Finset.mem_image.mp ha
  simp only [Finset.mem_filter,Finset.mem_product] at ht
  obtain ⟨⟨hu,hv,hw⟩,huv,hvw⟩ := ht
  have hvz : v ≠ z := by
    intro hvz
    have hwz : w ≠ z := (hvw.trans_le' (le_of_eq hvz.symm)).ne'
    linarith only [hPrev w hw hwz,hvw,hyz,hvz]
  have huz : u ≠ z := by
    intro huz
    linarith only [hPrev v hv hvz,huv,hyz,huz]
  by_cases hwz : w = z
  · subst w
    simpa [depletion,huz,hvz,abs_of_nonpos (sub_nonpos.mpr huv.le), neg_sub] using
      max_ratio hyz (hMin u hu) huv (hPrev v hv hvz)
  · simpa [depletion,huz,hvz,hwz] using hNonneg

private theorem interior_defect (S : Finset ℝ) {x i z : ℝ} (hx : x ∈ S) (hi : i ∈ S)
    (hz : z ∈ S) (hxi : x < i) (hiz : i < z) :
    maxTripleDefect (depletion i) S = 1/2 := by
  classical
  let T := CostTransport.JointMomentTripleLoss.tripleDefects (depletion i) S
  have hNonempty : T.Nonempty := ⟨0, by simp [T,CostTransport.JointMomentTripleLoss.tripleDefects]⟩
  change T.max' hNonempty = _
  have hAt : (1/2 : ℝ) ∈ T := by
    apply Finset.mem_insert_of_mem
    refine Finset.mem_image.mpr ⟨(x,i,z), by simp [hx,hi,hz,hxi,hiz], ?_⟩
    simp [depletion,hxi.ne,hiz.ne', abs_of_nonneg (sub_nonneg.mpr (hxi.trans hiz).le)]
    field_simp [(sub_ne_zero.mpr (hxi.trans hiz).ne')]
  refine le_antisymm ?_ (Finset.le_max' _ _ hAt)
  apply Finset.max'_le
  intro a ha
  change a ∈ insert 0 _ at ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · norm_num
  obtain ⟨⟨u,v,w⟩,ht,rfl⟩ := Finset.mem_image.mp ha
  simp only [Finset.mem_filter,Finset.mem_product] at ht
  obtain ⟨_,huv,hvw⟩ := ht
  have huw : u < w := huv.trans hvw
  apply (div_le_iff₀ (mul_pos (by norm_num) (sub_pos.mpr huw))).mpr
  by_cases hui : u = i
  · subst u
    rw [show |(w-v)*depletion i i - (w-i)*depletion i v + (v-i)*depletion i w| =
      w-v by simp [depletion,huv.ne',huw.ne', abs_of_nonpos (sub_nonpos.mpr hvw.le),neg_sub]]
    linarith only [huv]
  by_cases hvi : v = i
  · subst v
    simp [depletion,hui,hvw.ne', abs_of_nonneg (sub_nonneg.mpr huw.le)]
  by_cases hwi : w = i
  · subst w
    rw [show |(i-v)*depletion i u - (i-u)*depletion i v + (v-u)*depletion i i| =
      v-u by simp [depletion,hui,hvi, abs_of_nonpos (sub_nonpos.mpr huv.le), neg_sub]]
    linarith only [hvw]
  · simp [depletion,hui,hvi,hwi]
    linarith only [huw]

private theorem small_defect (S : Finset ℝ) (i : ℝ) (hCard : S.card < 3) :
    maxTripleDefect (depletion i) S = 0 := by
  classical
  let T := CostTransport.JointMomentTripleLoss.tripleDefects (depletion i) S
  have hNonempty : T.Nonempty := ⟨0, by simp [T,CostTransport.JointMomentTripleLoss.tripleDefects]⟩
  change T.max' hNonempty = _
  refine le_antisymm ?_ (Finset.le_max' _ _ (by simp [T,CostTransport.JointMomentTripleLoss.tripleDefects]))
  apply Finset.max'_le
  intro a ha
  change a ∈ insert 0 _ at ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · rfl
  obtain ⟨⟨x,y,z⟩,ht,_⟩ := Finset.mem_image.mp ha
  simp only [Finset.mem_filter,Finset.mem_product] at ht
  obtain ⟨⟨hx,hy,hz⟩,hxy,hyz⟩ := ht
  have hSub : {x,y,z} ⊆ S := by simp [Finset.insert_subset,hx,hy,hz]
  have h3 := Finset.card_le_card hSub
  simp [hxy.ne,hyz.ne,(hxy.trans hyz).ne] at h3
  omega

/-- The greatest fraction of signed error budget that can be removed at a site
while preserving both moments. The other sites' extremes determine the coefficient. -/
noncomputable def siteDepletion (sites : Finset ℝ) (i : ℝ) : ℝ := by
  classical
  let rest := sites.erase i
  exact if nonempty : rest.Nonempty then
    let left := rest.min' nonempty
    let right := rest.max' nonempty
    if left < right then
      if i < left then (right-left)/(2*(right-i))
      else if right < i then (right-left)/(2*(i-left))
      else 1/2
    else 0
  else 0

private theorem siteDepletion_eq (sites : Finset ℝ) {i : ℝ} (hi : i ∈ sites) :
    siteDepletion sites i = maxTripleDefect (depletion i) sites := by
  classical
  unfold siteDepletion
  dsimp only
  split
  next restNonempty =>
    let rest := sites.erase i
    let left := rest.min' restNonempty
    let right := rest.max' restNonempty
    have hLeft := Finset.min'_mem rest restNonempty
    have hRight := Finset.max'_mem rest restNonempty
    have hLL : left ∈ sites := (Finset.mem_erase.mp hLeft).2
    have hRR : right ∈ sites := (Finset.mem_erase.mp hRight).2
    have hLne : left ≠ i := (Finset.mem_erase.mp hLeft).1
    have hRne : right ≠ i := (Finset.mem_erase.mp hRight).1
    have hBound (w : ℝ) (hw : w ∈ sites) (hne : w ≠ i) : left ≤ w ∧ w ≤ right := by
      have h := Finset.mem_erase.mpr ⟨hne, hw⟩
      exact ⟨rest.min'_le w h, rest.le_max' w h⟩
    change (if left < right then _ else _) = _
    by_cases hlr : left < right
    · rw [ite_eq_left hlr]
      by_cases hil : i < left
      · rw [ite_eq_left hil]
        symm
        apply min_defect sites hi hLL hRR hil hlr (fun w hw hne => (hBound w hw hne).1)
        intro w hw
        by_cases he : w = i
        · exact he ▸ (hil.trans hlr).le
        · exact (hBound w hw he).2
      · rw [ite_eq_right hil]
        by_cases hri : right < i
        · rw [ite_eq_left hri]
          symm
          apply max_defect sites hLL hRR hi hlr hri _ (fun w hw hne => (hBound w hw hne).2)
          intro w hw
          by_cases he : w = i
          · exact he ▸ (hlr.trans hri).le
          · exact (hBound w hw he).1
        · rw [ite_eq_right hri]
          exact (interior_defect sites hLL hi hRR
            (lt_of_le_of_ne (le_of_not_gt hil) hLne)
            (lt_of_le_of_ne (le_of_not_gt hri) hRne.symm)).symm
    · rw [ite_eq_right hlr]
      symm
      apply small_defect
      have hSub : sites ⊆ {left,i} := by
        intro w hw
        by_cases he : w = i
        · simp [he]
        · have h := hBound w hw he
          have hwLeft : w = left := le_antisymm (h.2.trans (le_of_not_gt hlr)) h.1
          simp [hwLeft]
      have hCard := Finset.card_le_card hSub
      simp [hLne] at hCard
      omega
  next restEmpty =>
    symm
    apply small_defect
    have hSub : sites ⊆ {i} := by
      intro w hw
      have he : w = i := by
        by_contra hne
        exact restEmpty ⟨w, Finset.mem_erase.mpr ⟨hne,hw⟩⟩
      simp [he]
    have hCard := Finset.card_le_card hSub
    simp at hCard
    omega

/-- Every signed perturbation with two zero moments remains nonnegative
after addition to the baseline if and only if the baseline covers the
largest depletion at each site. -/
theorem automatic_positivity_iff (S : Finset ℝ) (h : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (∀ u : ℝ → ℝ, (∑ x ∈ S, u x) = 0 → (∑ x ∈ S, x*u x) = 0 →
      (∑ x ∈ S, |u x|) ≤ ρ → ∀ i ∈ S, 0 ≤ h i+u i) ↔
      ∀ i ∈ S, ρ*siteDepletion S i ≤ h i := by
  rw [positivity_iff S h hρ]
  constructor
  · intro hAll i hi
    simpa only [siteDepletion_eq S hi] using hAll i hi
  · intro hAll i hi
    simpa only [siteDepletion_eq S hi] using hAll i hi

end CostTransport.JointPositivityRadius
