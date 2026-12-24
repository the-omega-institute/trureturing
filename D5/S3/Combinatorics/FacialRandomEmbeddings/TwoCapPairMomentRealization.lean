/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/TwoCapPairMomentRealization
   mirror-E: none(waiver:finite-cap-moment-law)
   anchors: []
   utility: none
   digest: Attained finite field-box pair and singleton-complement moment optimization. -/

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace TwoCapPairMomentRealization

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Any feasible variance at fixed mean in a bounded interval has an exact
two-atom witness, one atom at the floor. The upper atom need not be the ceiling. -/
theorem two_atom_with_floor (l μ h V : F)
    (hl : l < μ) (hV : 0 ≤ V) (hcap : V ≤ (μ-l)*(h-μ)) :
    ∃ b a : F, μ ≤ b ∧ b ≤ h ∧ 0 ≤ a ∧ a ≤ 1 ∧
      (1-a)*l+a*b = μ ∧ (1-a)*l^2+a*b^2 = μ^2+V := by
  let d := μ-l
  have hd : 0 < d := sub_pos.mpr hl
  let b := μ+V/d
  have hb : μ ≤ b := le_add_of_nonneg_right (div_nonneg hV hd.le)
  have hbh : b ≤ h := by
    have hx : V/d ≤ h-μ := (div_le_iff₀ hd).2 (by dsimp [d]; simpa [mul_comm] using hcap)
    dsimp [b]
    linarith
  have hbl : 0 < b-l := sub_pos.mpr (hl.trans_le hb)
  let a := d/(b-l)
  have ha : 0 ≤ a := div_nonneg hd.le hbl.le
  have ha₁ : a ≤ 1 := (div_le_iff₀ hbl).2 (by dsimp [d]; linarith)
  have haa : a*(b-l)=μ-l := by
    dsimp [a,d]
    field_simp [hbl.ne']
  have hbb : (b-μ)*(μ-l)=V := by
    have hk : (V/d)*d=V := by field_simp [hd.ne']
    change (b-μ)*d=V
    dsimp [b]
    rw [add_sub_cancel_left]
    exact hk
  refine ⟨b,a,hb,hbh,ha,ha₁,?_,?_⟩
  · linarith only [haa]
  · calc
      (1-a)*l^2+a*b^2 = l^2+(a*(b-l))*(b+l) := by ring
      _ = μ^2+(b-μ)*(μ-l) := by rw [haa]; ring
      _ = _ := by rw [hbb]

def pairN (A D R M : F) := A*M-D*M^2-R

/-- For pair covariance the worst second moment is the vertex, clipped to the feasible
interval; unlike the block test it need not lie at the upper endpoint. -/
theorem pair_vertex_dominates (A D R lo hi M : F)
    (hd : 0 < D) (hl : lo ≤ M) (hh : M ≤ hi) :
    pairN A D R M ≤ pairN A D R (min hi (max lo (A/(2*D)))) := by
  let v := A/(2*D)
  have hv : 2*D*v=A := by
    dsimp [v]
    field_simp [hd.ne']
  change _ ≤ pairN A D R (min hi (max lo v))
  have he (x y : F) :
      pairN A D R y - pairN A D R x = D*((x-v)^2-(y-v)^2) := by
    unfold pairN
    linear_combination -(y-x)*hv
  apply sub_nonneg.mp
  rw [he]
  apply mul_nonneg hd.le
  by_cases hvl : v ≤ lo
  · rw [max_eq_left hvl, min_eq_right (hl.trans hh)]
    have hp := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ M+lo-2*v by linarith)
    nlinarith only [hp]
  · rw [max_eq_right (le_of_not_ge hvl)]
    by_cases hvh : hi ≤ v
    · rw [min_eq_left hvh]
      have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*v-M-hi by linarith)
      nlinarith only [hp]
    · rw [min_eq_right (le_of_not_ge hvh)]
      nlinarith only [sq_nonneg (M-v)]

/-- A single, attained scalar test for pairwise nonpositive covariance at fixed
tilted mean. The witness mixture stays in the original allowed field interval. -/
theorem sharp_attained_pair_test (A D R l μ h : F)
    (hd : 0 < D) (hl : l < μ) (hh : μ ≤ h) :
    pairN A D R (min ((l+h)*μ-l*h) (max (μ^2) (A/(2*D)))) ≤ 0 ↔
      ∀ M : F, μ^2 ≤ M → M ≤ (l+h)*μ-l*h → pairN A D R M ≤ 0 := by
  let top := (l+h)*μ-l*h
  have hBounds : μ^2 ≤ top := by
    have hz := mul_nonneg (sub_nonneg.mpr hl.le) (sub_nonneg.mpr hh)
    dsimp [top]
    nlinarith only [hz]
  change pairN A D R (min top (max (μ^2) (A/(2*D)))) ≤ 0 ↔
      ∀ M : F, μ^2 ≤ M → M ≤ top → pairN A D R M ≤ 0
  constructor
  · intro h M hlo hhi
    exact (pair_vertex_dominates A D R _ _ M hd hlo hhi).trans h
  · intro h
    exact h _ (le_min hBounds (le_max_left _ _)) (min_le_left _ _)

theorem every_pair_moment_attained (l μ h M : F)
    (hl : l < μ) (hM : μ^2 ≤ M) (hcap : M ≤ (l+h)*μ-l*h) :
    ∃ b a : F, μ ≤ b ∧ b ≤ h ∧ 0 ≤ a ∧ a ≤ 1 ∧
      (1-a)*l+a*b = μ ∧ (1-a)*l^2+a*b^2 = M := by
  obtain ⟨b,a,hb,hbh,ha,ha₁,he,he'⟩ :=
    two_atom_with_floor l μ h (M-μ^2) hl (sub_nonneg.mpr hM) (by nlinarith only [hcap])
  exact ⟨b,a,hb,hbh,ha,ha₁,he,by linarith only [he']⟩

def endpointMean (l h M : F) := (M+l*h)/(l+h)

def pairScore (K B D E μ M : F) := pairN (K-B*μ) D (E*μ^2) M

/-- Although the worst variance need not be maximal at a prescribed mean,
minimizing the mean at a prescribed second moment cannot worsen the pair
score. The optimal support for a whole field box is therefore its two ends. -/
theorem endpoint_mean_dominates (K B D E l h μ M : F)
    (hl : 0 ≤ l) (hh : 0 < h) (hM : 0 ≤ M)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hcap : M ≤ (l+h)*μ-l*h) :
    pairScore K B D E μ M ≤ pairScore K B D E (endpointMean l h M) M := by
  have hp : 0 < l+h := by linarith
  have h0 : 0 ≤ endpointMean l h M := div_nonneg (by positivity) hp.le
  have h1 : endpointMean l h M ≤ μ := (div_le_iff₀ hp).2 (by linarith)
  have h2 : 0 ≤ B*M*(μ-endpointMean l h M) := by positivity
  have hs := mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ μ+endpointMean l h M by linarith)
  have h3 := mul_nonneg hE hs
  unfold pairScore pairN
  nlinarith only [h2,h3]

/-- Every second moment in the interval is attained by mixing just the two
endpoints, and that mixture has exactly the minimal feasible first moment. -/
theorem endpoint_attainment (l h M : F) (hl : 0 ≤ l) (hlh : l < h)
    (hlo : l^2 ≤ M) (hhi : M ≤ h^2) :
    ∃ a : F, 0 ≤ a ∧ a ≤ 1 ∧
      (1-a)*l^2+a*h^2=M ∧ (1-a)*l+a*h=endpointMean l h M := by
  have hp : 0 < l+h := by linarith
  have hs : 0 < h^2-l^2 := by
    have hx := mul_pos (sub_pos.mpr hlh) hp
    nlinarith only [hx]
  let a := (M-l^2)/(h^2-l^2)
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hs.le
  have ha1 : a ≤ 1 := (div_le_iff₀ hs).2 (by linarith)
  have he : a*(h^2-l^2)=M-l^2 := by
    dsimp [a]
    field_simp [hs.ne']
  have he1 : (1-a)*l^2+a*h^2=M := by linarith only [he]
  refine ⟨a,ha0,ha1,he1,?_⟩
  unfold endpointMean
  apply (eq_div_iff hp.ne').2
  nlinarith only [he]

def chordA (K B E l h : F) :=
  K-(B*(l*h))/(l+h)-2*E*(l*h)/(l+h)^2

def chordD (B D E l h : F) := D+B/(l+h)+E/(l+h)^2

def chordR (E l h : F) := E*(l*h)^2/(l+h)^2

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem endpoint_pair_quadratic (K B D E l h M : F) (hn : l+h ≠ 0) :
    pairScore K B D E (endpointMean l h M) M =
      pairN (chordA K B E l h) (chordD B D E l h) (chordR E l h) M := by
  unfold pairScore endpointMean pairN chordA chordD chordR
  field_simp [hn]
  ring

/-- The entire feasible two-moment region has an attained, closed algebraic
maximum for the pair sign numerator. Output its second moment by clipping a
single rational expression to the squared field interval. -/
theorem box_pair_maximum (K B D E l h μ M : F) (hl : 0 ≤ l) (hlh : l < h)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hD : 0 < D)
    (hlo : l^2 ≤ M) (hhi : M ≤ h^2) (hcap : M ≤ (l+h)*μ-l*h) :
    let Mstar := min (h^2) (max (l^2) (chordA K B E l h / (2*chordD B D E l h)))
    ∃ a : F, 0 ≤ a ∧ a ≤ 1 ∧ (1-a)*l^2+a*h^2=Mstar ∧
      pairScore K B D E μ M ≤ pairScore K B D E ((1-a)*l+a*h) Mstar := by
  have hp : 0 < l+h := by linarith
  have hp2 : 0 < (l+h)^2 := sq_pos_of_pos hp
  have hx : 0 ≤ M := (sq_nonneg l).trans hlo
  have hd : 0 < chordD B D E l h := by
    unfold chordD
    have hb := div_nonneg hB hp.le
    have he := div_nonneg hE hp2.le
    linarith
  dsimp only
  let mstar := min (h^2) (max (l^2) (chordA K B E l h / (2*chordD B D E l h)))
  have hL : l^2 ≤ mstar := le_min (hlo.trans hhi) (le_max_left _ _)
  have hH : mstar ≤ h^2 := min_le_left _ _
  obtain ⟨a,ha0,ha1,hem,heμ⟩ := endpoint_attainment l h mstar hl hlh hL hH
  refine ⟨a,ha0,ha1,hem,?_⟩
  rw [heμ]
  apply (endpoint_mean_dominates K B D E l h μ M hl (by linarith) hx hB hE hcap).trans
  rw [endpoint_pair_quadratic _ _ _ _ _ _ _ hp.ne', endpoint_pair_quadratic _ _ _ _ _ _ _ hp.ne']
  exact pair_vertex_dominates _ _ _ _ _ _ hd hlo hhi

/-- For the singleton-complement test the explicit quadratic term vanishes
at fixed mean. It returns, strictly, on the endpoint chord. -/
theorem block_box_critical_test (K B E l h : F) (hl : 0 ≤ l) (hlh : l < h)
    (hB : 0 ≤ B) (hE : 0 < E) :
    let A := chordA K B E l h
    let D := chordD B 0 E l h
    let R := chordR E l h
    let Mstar := min (h^2) (max (l^2) (A/(2*D)))
    pairN A D R Mstar ≤ 0 ↔
      ∀ μ M : F, l^2 ≤ M → M ≤ h^2 → M ≤ (l+h)*μ-l*h →
        pairScore K B 0 E μ M ≤ 0 := by
  have hp : 0 < l+h := by linarith
  have hsq : 0 < (l+h)^2 := sq_pos_of_pos hp
  let A := chordA K B E l h
  let D := chordD B 0 E l h
  let R := chordR E l h
  let S := min (h^2) (max (l^2) (A/(2*D)))
  have hd : 0 < D := by
    dsimp [D,chordD]
    have hb := div_nonneg hB hp.le
    have he := div_pos hE hsq
    linarith
  have hends : l^2 ≤ h^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlh.le) hp.le]
  change pairN A D R S ≤ 0 ↔ _
  constructor
  · intro hbound μ M hm hh hc
    have hx : 0 ≤ M := (sq_nonneg l).trans hm
    have ha := endpoint_mean_dominates K B 0 E l h μ M hl (by linarith) hx hB hE.le hc
    rw [endpoint_pair_quadratic _ _ _ _ _ _ _ hp.ne'] at ha
    exact ha.trans ((pair_vertex_dominates A D R _ _ _ hd hm hh).trans hbound)
  · intro hbound
    have hm : l^2 ≤ S := le_min hends (le_max_left _ _)
    have hh : S ≤ h^2 := min_le_left _ _
    have he : S ≤ (l+h)*endpointMean l h S-l*h := by
      unfold endpointMean
      have hh' : (l+h)*((S+l*h)/(l+h))=S+l*h := by field_simp [hp.ne']
      linarith
    have hm' := hbound (endpointMean l h S) S hm hh he
    rwa [endpoint_pair_quadratic _ _ _ _ _ _ _ hp.ne'] at hm'

theorem block_box_optimizer_attained (K B E l h : F) (hl : 0 ≤ l) (hlh : l < h) :
    let S := min (h^2) (max (l^2)
      (chordA K B E l h / (2*chordD B 0 E l h)))
    ∃ a : F, 0 ≤ a ∧ a ≤ 1 ∧
      (1-a)*l^2+a*h^2=S ∧
      (1-a)*l+a*h=endpointMean l h S := by
  dsimp only
  have hp : 0 ≤ l+h := by linarith
  have hh : l^2 ≤ h^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlh.le) hp]
  exact endpoint_attainment _ _ _ hl hlh (le_min hh (le_max_left _ _)) (min_le_left _ _)

def pairZ (K C m μ M : F) := K+C*m*μ+m*(m-1)/2*M

theorem normalized_covariance (K C m μ M : F) (hZ : pairZ K C m μ M ≠ 0) :
    M / pairZ K C m μ M - ((C*μ+(m-1)*M)/pairZ K C m μ M)^2 =
      pairScore K (C*(m-2)) ((m-1)*(m-2)/2) (C^2) μ M /
        (pairZ K C m μ M)^2 := by
  field_simp [hZ]
  unfold pairZ pairScore pairN
  ring

theorem finite_moment_box {I : Type*} (U : Finset I) (w x : I → F) (l h : F)
    (hl : 0 ≤ l) (hlh : l ≤ h) (hw : ∀ i ∈ U, 0 ≤ w i)
    (hx : ∀ i ∈ U, l ≤ x i ∧ x i ≤ h) (hn : ∑ i ∈ U, w i = 1) :
    let μ := ∑ i ∈ U, w i*x i
    let M := ∑ i ∈ U, w i*(x i)^2
    l^2 ≤ M ∧ M ≤ h^2 ∧ M ≤ (l+h)*μ-l*h := by
  dsimp
  have hlo : ∀ i ∈ U, w i*l^2 ≤ w i*(x i)^2 := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    have hp := mul_nonneg (sub_nonneg.mpr (hx i hi).1) (show 0 ≤ x i+l by linarith [(hx i hi).1])
    nlinarith only [hp]
  have hhi : ∀ i ∈ U, w i*(x i)^2 ≤ w i*h^2 := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    have hp := mul_nonneg (sub_nonneg.mpr (hx i hi).2)
      (show 0 ≤ h+x i by linarith [(hx i hi).1])
    nlinarith only [hp]
  have hc : ∀ i ∈ U, w i*(x i)^2 ≤ (l+h)*(w i*x i)-l*h*w i := by
    intro i hi
    have hp := mul_nonneg (sub_nonneg.mpr (hx i hi).1) (sub_nonneg.mpr (hx i hi).2)
    have hp' := mul_nonneg (hw i hi) hp
    nlinarith only [hp']
  refine ⟨?_,?_,?_⟩
  · have hh := Finset.sum_le_sum hlo
    rwa [← Finset.sum_mul, hn, one_mul] at hh
  · have hh := Finset.sum_le_sum hhi
    rwa [← Finset.sum_mul, hn, one_mul] at hh
  · have hh := Finset.sum_le_sum hc
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn, mul_one] at hh

/-- Any finite common-field mixture on the box is bounded, for the sign
criterion, by the same explicit two-endpoint candidate. -/
theorem finite_box_pair_dominated {I : Type*} (U : Finset I) (w x : I → F)
    (K B D E l h : F) (hl : 0 ≤ l) (hlh : l < h)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hD : 0 < D)
    (hw : ∀ i ∈ U, 0 ≤ w i) (hx : ∀ i ∈ U, l ≤ x i ∧ x i ≤ h)
    (hn : ∑ i ∈ U, w i = 1) :
    let Mstar := min (h^2) (max (l^2) (chordA K B E l h / (2*chordD B D E l h)))
    ∃ a : F, 0 ≤ a ∧ a ≤ 1 ∧ (1-a)*l^2+a*h^2=Mstar ∧
      pairScore K B D E (∑ i ∈ U,w i*x i) (∑ i ∈ U,w i*(x i)^2)
        ≤ pairScore K B D E ((1-a)*l+a*h) Mstar := by
  obtain ⟨hlo,hhi,hM⟩ := finite_moment_box U w x l h hl hlh.le hw hx hn
  exact box_pair_maximum _ _ _ _ _ _ _ _ hl hlh hB hE hD hlo hhi hM

/-- Lift the exact two-endpoint tilted optimizer back to the original
normalized probability laws, using their own positive normalizers. -/
theorem reverse_endpoint_tilt (a Zl Zh : F) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hl : 0 < Zl) (hh : 0 < Zh) :
    ∃ p : F, 0 ≤ p ∧ p ≤ 1 ∧ 0 < ((1-p)/Zl+p/Zh) ∧
      (p/Zh)/((1-p)/Zl+p/Zh)=a := by
  let N := (1-a)*Zl+a*Zh
  have hn : 0 < N := by
    by_cases ha0 : a = 0
    · simp [N, ha0, hl]
    · have hp := mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) hh
      have hq := mul_nonneg (sub_nonneg.mpr hb) hl.le
      exact add_pos_of_nonneg_of_pos hq hp
  let p := a*Zh/N
  have hp0 : 0 ≤ p := div_nonneg (mul_nonneg ha hh.le) hn.le
  have hp1 : p ≤ 1 := (div_le_iff₀ hn).2 (by
    dsimp [N]
    simpa using (mul_nonneg (sub_nonneg.mpr hb) hl.le))
  have hr : p/Zh=a/N := by
    dsimp [p]
    field_simp [hh.ne']
  have hq : (1-p)/Zl=(1-a)/N := by
    dsimp [p]
    field_simp [hn.ne',hl.ne']
    unfold N
    ring
  have hs : (1-p)/Zl+p/Zh=1/N := by
    rw [hq,hr,←add_div]
    ring
  refine ⟨p,hp0,hp1,hs ▸ div_pos one_pos hn,?_⟩
  rw [hs,hr]
  field_simp [hn.ne']

theorem cap_three_interior_rational_witness :
    (1-13/35 : ℚ)*1+(13/35)*36 = 14 ∧
    (1-13/35 : ℚ)*1^2+(13/35)*36^2 = 482 ∧
    (1+(986/13 : ℚ))*14-986/13 = 1000 ∧
    pairN (F := ℚ) (1356-28*14) 1 (28^2*14^2) 482 = 78660 ∧
    pairN (F := ℚ) (1356-28*14) 1 (28^2*14^2) 196 = -3136 ∧
    pairN (F := ℚ) (1356-28*14) 1 (28^2*14^2) 1000 = -189664 := by
  norm_num [pairN]

#print axioms block_box_critical_test
#print axioms block_box_optimizer_attained
#print axioms reverse_endpoint_tilt
#print axioms normalized_covariance
#print axioms finite_box_pair_dominated
#print axioms finite_moment_box
#print axioms box_pair_maximum
#print axioms endpoint_attainment
#print axioms endpoint_mean_dominates
#print axioms endpoint_pair_quadratic
#print axioms sharp_attained_pair_test
#print axioms every_pair_moment_attained
#print axioms two_atom_with_floor
#print axioms pair_vertex_dominates
#print axioms cap_three_interior_rational_witness
end TwoCapPairMomentRealization
