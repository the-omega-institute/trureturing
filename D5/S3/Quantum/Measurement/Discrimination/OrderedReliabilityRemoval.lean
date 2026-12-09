/- GID: D5/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Discrimination/OrderedReliabilityRemoval
   mirror-E: none(waiver:finite-ordered-reliability-removal)
   anchors: []
   utility: none
   digest: Contiguous finite reliability removals preserve call domination, with top budget and exact affine interpolation certificates. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace ShadowRemoval

variable {R I J K : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Fintype I] [Fintype J] [Fintype K]

def call {L : Type*} [Fintype L] (a x : L → R) (t : R) : R :=
  ∑ i, a i * max (x i - t) 0

private theorem calls_on_left {L : Type*} [Fintype L] (a x : L → R)
    (t : R) (h : ∀ i, t ≤ x i) :
    call a x t = (∑ i, a i * x i) - (∑ i, a i) * t := by
  unfold call
  simp_rw [max_eq_left (sub_nonneg.mpr (h _)), mul_sub]
  rw [Finset.sum_sub_distrib,Finset.sum_mul]

private theorem calls_on_right {L : Type*} [Fintype L] (a x : L → R)
    (t : R) (h : ∀ i, x i ≤ t) : call a x t = 0 := by
  unfold call
  simp_rw [max_eq_right (sub_nonpos.mpr (h _)),mul_zero,Finset.sum_const_zero]

private theorem chord_hinge (x l u h : R) (h0 : 0≤h) (h1 : h≤1) :
    max (x-((1-h)*l+h*u)) 0 ≤ (1-h)*max (x-l) 0+h*max (x-u) 0 := by
  have h01 : 0≤1-h := sub_nonneg.mpr h1
  apply max_le
  · calc
      _ = (1-h)*(x-l)+h*(x-u) := by ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h01)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
  · exact add_nonneg (mul_nonneg h01 (le_max_right _ _)) (mul_nonneg h0 (le_max_right _ _))

private theorem chord_call {L : Type*} [Fintype L] (a x : L → R)
    (ha : ∀ i, 0≤a i) (l u h : R) (h0 : 0≤h) (h1 : h≤1) :
    call a x ((1-h)*l+h*u) ≤ (1-h)*call a x l+h*call a x u := by
  unfold call
  calc
    _ ≤ ∑ i, a i * ((1-h)*max (x i-l) 0+h*max (x i-u) 0) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (chord_hinge _ _ _ _ h0 h1) (ha i)
    _ = _ := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring

private theorem gap_call {L : Type*} [Fintype L] (a x : L → R)
    (l u h : R) (hlu : l≤u) (h0 : 0≤h) (h1 : h≤1)
    (hs : ∀ i, x i≤l ∨ u≤x i) :
    call a x ((1-h)*l+h*u) = (1-h)*call a x l+h*call a x u := by
  let t := (1-h)*l+h*u
  have hl : l≤t := by dsimp [t]; nlinarith only [mul_nonneg h0 (sub_nonneg.mpr hlu)]
  have hu : t≤u := by dsimp [t]; nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hlu)]
  unfold call
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change a i * max (x i-t) 0 = _
  rcases hs i with hlo|hhi
  · rw [max_eq_right (sub_nonpos.mpr (hlo.trans hl)),
        max_eq_right (sub_nonpos.mpr hlo),max_eq_right (sub_nonpos.mpr (hlo.trans hlu))]
    ring
  · rw [max_eq_left (sub_nonneg.mpr (hu.trans hhi)),
        max_eq_left (sub_nonneg.mpr (hlu.trans hhi)),max_eq_left (sub_nonneg.mpr hhi)]
    dsimp [t]; ring

/-- Exact-mean extraction. In the open interval between the block endpoints,
    the remaining source has no mass; endpoint dominance therefore extends across it. -/
theorem remove_exact (a x : I → R) (b y : J → R) (c z : K → R)
    (m v l u : R) (hl : l≤v) (hu : v≤u)
    (hb : ∀ j, 0≤b j) (hBlock : ∀ k, l≤z k ∧ z k≤u)
    (hResidual : ∀ i, x i≤l ∨ u≤x i)
    (hm : (∑ k, c k)=m) (hMoment : (∑ k, c k*z k)=m*v)
    (hDom : ∀ t, call b y t + m*max (v-t) 0 ≤ call a x t + call c z t) :
    ∀ t, call b y t ≤ call a x t := by
  have hlo (t : R) (h : t≤l) : call b y t ≤ call a x t := by
    have hx := hDom t
    rw [calls_on_left _ _ _ (fun k => h.trans (hBlock k).1),hm,hMoment,
      max_eq_left (sub_nonneg.mpr (h.trans hl))] at hx
    linarith only [hx]
  have hhi (t : R) (h : u≤t) : call b y t ≤ call a x t := by
    have hx := hDom t
    rw [calls_on_right _ _ _ (fun k => (hBlock k).2.trans h),
      max_eq_right (sub_nonpos.mpr (hu.trans h)),mul_zero,add_zero,add_zero] at hx
    exact hx
  intro t
  by_cases htl : t≤l
  · exact hlo _ htl
  by_cases hut : u≤t
  · exact hhi _ hut
  have hlu : l<u := (lt_of_not_ge htl).trans (lt_of_not_ge hut)
  let h := (t-l)/(u-l)
  have hd : 0<u-l := sub_pos.mpr hlu
  have h0 : 0≤h := div_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge htl))) hd.le
  have h1 : h≤1 := (div_le_iff₀ hd).2 (by linarith only [lt_of_not_ge hut])
  have heq : (1-h)*l+h*u=t := by
    dsimp [h]; field_simp [hd.ne']; ring
  have hgap := gap_call a x l u h hlu.le h0 h1 hResidual
  have hch := chord_call b y hb l u h h0 h1
  rw [heq] at hgap hch
  rw [hgap]
  exact hch.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hlo l le_rfl) (sub_nonneg.mpr h1))
    (mul_le_mul_of_nonneg_left (hhi u le_rfl) h0))

/-- Individual hinges can grow leftward by no more than one unit per unit of shift. -/
private theorem hinge_mass_bound {L : Type*} [Fintype L] (b y : L → R)
    (hb : ∀ j, 0≤b j) (t u : R) (h : t≤u) :
    call b y t ≤ call b y u+(∑ j, b j)*(u-t) := by
  unfold call
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hb j)
  apply max_le
  · linarith only [le_max_left (y j-u) 0]
  · exact add_nonneg (le_max_right _ _) (sub_nonneg.mpr h)

/-- Overshooting bottom extraction. Matching the residual masses gives exactly
    the required upper bound on the leftward growth of the target call. -/
theorem remove_bottom (a x : I → R) (b y : J → R) (c z : K → R) (m v u : R)
    (hv : v≤u) (hb : ∀ j, 0≤b j) (hBlock : ∀ k, z k≤u)
    (hResidual : ∀ i, u≤x i) (hMass : (∑ i, a i)=(∑ j, b j))
    (hDom : ∀ t, call b y t + m*max (v-t) 0 ≤ call a x t + call c z t) :
    ∀ t, call b y t ≤ call a x t := by
  have hhi (t : R) (ht : u≤t) : call b y t ≤ call a x t := by
    have hd := hDom t
    rw [calls_on_right _ _ _ (fun k => (hBlock k).trans ht),
        max_eq_right (sub_nonpos.mpr (hv.trans ht)),mul_zero,add_zero,add_zero] at hd
    exact hd
  intro t
  by_cases ht : u≤t
  · exact hhi _ ht
  have htu := (lt_of_not_ge ht).le
  have hlin : call a x t = call a x u+(∑ i, a i)*(u-t) := by
    rw [calls_on_left _ _ _ (fun i => htu.trans (hResidual i)),
        calls_on_left _ _ _ hResidual]
    ring
  rw [hlin,hMass]
  exact (hinge_mass_bound b y hb _ _ htu).trans
    (add_le_add (hhi u le_rfl) le_rfl)

/-- The highest block of the required mass cannot undershoot the target mean. -/
theorem top_block_budget (a x : I → R) (c z : K → R) (m v l : R)
    (hm0 : 0≤m) (hm : (∑ k, c k)=m)
    (ha : ∀ i, x i≤l) (hc : ∀ k, l≤z k)
    (hDom : m*max (v-l) 0 ≤ call a x l+call c z l) :
    m*v ≤ ∑ k, c k*z k := by
  rw [calls_on_right _ _ _ ha,calls_on_left _ _ _ hc,hm,zero_add] at hDom
  have h := (mul_le_mul_of_nonneg_left (le_max_left (v-l) 0) hm0).trans hDom
  linarith only [h]

/-- Rational ordered fields need no analytic root search on an affine segment:
    if its endpoint values bracket the target, this explicit coefficient hits it. -/
theorem exact_segment_parameter (p q x : R) (hp : p≤x) (hq : x≤q) (hpq : p<q) :
    let h := (x-p)/(q-p)
    0≤h ∧ h≤1 ∧ (1-h)*p+h*q=x := by
  let h := (x-p)/(q-p)
  have hd := sub_pos.mpr hpq
  refine ⟨div_nonneg (sub_nonneg.mpr hp) hd.le,
    (div_le_iff₀ hd).2 (by linarith only [hq]),?_⟩
  field_simp [hd.ne']; ring

end ShadowRemoval
