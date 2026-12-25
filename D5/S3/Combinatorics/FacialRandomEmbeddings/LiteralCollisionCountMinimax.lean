/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountMinimax
   mirror-E: none(waiver:literal-signed-word-collision-decoder)
   anchors: []
   utility: none
   digest: Exact finite minimax reconstruction for actual cap count fibres of the pinned signed word model. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondCapLabelledDeficit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace FiniteThreshold
open scoped BigOperators
variable {A : Type*} [Fintype A]
def geMass (w t : A → ℚ) (x : ℚ) :=
  ∑ a ∈ Finset.univ.filter (fun a => x≤t a), w a
def gtMass (w t : A → ℚ) (x : ℚ) :=
  ∑ a ∈ Finset.univ.filter (fun a => x<t a), w a

theorem pivot_exists (w t : A → ℚ) (T : ℚ)
    (hw : ∀ a,0≤w a) (ht : ∀ a,0≤t a ∧ t a≤1)
    (h0 : 0≤T) (h1 : T≤∑ a,w a) :
    ∃ x : ℚ, 0≤x ∧ x≤1 ∧ gtMass w t x≤T ∧ T≤geMass w t x := by
  classical
  by_cases hT : T=0
  · refine ⟨1,by norm_num,le_rfl,?_,?_⟩
    · unfold gtMass
      have h : Finset.univ.filter (fun a => (1:ℚ)<t a)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact not_lt_of_ge (ht a).2 (Finset.mem_filter.mp ha).2
      rw [h,Finset.sum_empty,hT]
    · rw [hT]
      exact Finset.sum_nonneg (fun a _ => hw a)
  · let C : Finset ℚ := insert 0 (Finset.univ.image t)
    let D := C.filter (fun x => T≤geMass w t x)
    have mem0 : (0:ℚ)∈D := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_insert_self ..,?_⟩
      have he : Finset.univ.filter (fun a => (0:ℚ)≤t a)=Finset.univ := by
        ext a; simp [(ht a).1]
      unfold geMass
      rw [he]
      exact h1
    have hD : D.Nonempty := ⟨0,mem0⟩
    let x := D.max' hD
    have hx : x∈D := Finset.max'_mem D hD
    have hC := (Finset.mem_filter.mp hx).1
    have hx01 : 0≤x ∧ x≤1 := by
      rcases Finset.mem_insert.mp hC with h|h
      · rw [h]; norm_num
      · obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h
        rw [←ha]; exact ht a
    refine ⟨x,hx01.1,hx01.2,?_,(Finset.mem_filter.mp hx).2⟩
    by_contra hh
    have hg : T < gtMass w t x := lt_of_not_ge hh
    let E : Finset A := Finset.univ.filter (fun a => x<t a)
    have hE : E.Nonempty := by
      by_contra hn
      have he : E=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      change T < ∑ a ∈ E, w a at hg
      rw [he,Finset.sum_empty] at hg
      linarith
    let V := E.image t
    have hV : V.Nonempty := hE.image _
    let y := V.min' hV
    have hy : y∈V := Finset.min'_mem V hV
    obtain ⟨a,ha,hay⟩ := Finset.mem_image.mp hy
    have hxy : x<y := by rw [←hay]; exact (Finset.mem_filter.mp ha).2
    have hsame : Finset.univ.filter (fun a => y≤t a)=E := by
      ext a
      simp only [E,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · exact fun h => hxy.trans_le h
      · intro h
        apply Finset.min'_le
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    have hyD : y∈D := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,hay⟩)
      · unfold geMass
        rw [hsame]
        exact le_of_lt hg
    exact (not_lt_of_ge (Finset.le_max' D _ hyD)) hxy

#print axioms pivot_exists

def tieMix (w t : A → ℚ) (T x : ℚ) (a : A) :=
  if x<t a then 1 else if x=t a then (T-gtMass w t x)/(geMass w t x-gtMass w t x) else 0

theorem tieMass (w t : A → ℚ) (x : ℚ) : geMass w t x - gtMass w t x =
    ∑ a ∈ Finset.univ.filter (fun a => x=t a), w a := by
  classical
  have h : geMass w t x = gtMass w t x +
      ∑ a ∈ Finset.univ.filter (fun a => x=t a), w a := by
    unfold geMass gtMass
    rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases lt_trichotomy x (t a) with h|h|h
    · simp [h,h.le,ne_of_lt h]
    · simp [h]
    · simp [not_le_of_gt h,not_lt_of_ge h.le,ne_of_gt h]
  linarith

theorem tieMix_range (w t : A → ℚ) (T x : ℚ)
    (hlo : gtMass w t x≤T) (hhi : T≤geMass w t x) :
    ∀ a,0≤tieMix w t T x a ∧ tieMix w t T x a≤1 := by
  intro a
  unfold tieMix
  split
  · norm_num
  split
  · have hn : 0≤T-gtMass w t x := sub_nonneg.mpr hlo
    have hd : 0≤geMass w t x-gtMass w t x := by linarith
    refine ⟨div_nonneg hn hd,?_⟩
    by_cases h : geMass w t x-gtMass w t x=0
    · simp [h]
    · apply (div_le_iff₀ (lt_of_le_of_ne hd (Ne.symm h))).mpr
      linarith
  · norm_num

theorem tieMix_balance (w t : A → ℚ) (T x : ℚ)
    (hlo : gtMass w t x≤T) (hhi : T≤geMass w t x) :
    ∑ a,w a*tieMix w t T x a=T := by
  classical
  let r := (T-gtMass w t x)/(geMass w t x-gtMass w t x)
  have h : (∑ a,w a*tieMix w t T x a)=gtMass w t x+
      r*(geMass w t x-gtMass w t x) := by
    rw [tieMass w t x]
    unfold gtMass
    rw [Finset.sum_filter,Finset.sum_filter,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    unfold tieMix r
    rcases lt_trichotomy x (t a) with h|h|h
    · simp [h,ne_of_lt h]
    · simp [h]; ring
    · simp [not_lt_of_ge h.le,ne_of_gt h]
  rw [h]
  by_cases hd : geMass w t x-gtMass w t x=0
  · have hT : T=gtMass w t x := by linarith
    simp [hd,hT]
  · have hr : r*(geMass w t x-gtMass w t x)=T-gtMass w t x := by
      unfold r
      exact div_mul_cancel₀ _ hd
    rw [hr]; ring

def lossP (a θ : A → ℚ) := ∑ i,a i*θ i
def lossQ (b θ : A → ℚ) := ∑ i,b i*(1-θ i)
def threshold (a b : A → ℚ) (i : A) := b i/(a i+b i)

omit [Fintype A] in
theorem threshold_range (a b : A → ℚ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) :
    ∀ i,0≤threshold a b i ∧ threshold a b i≤1 := by
  intro i
  unfold threshold
  have h := add_nonneg (ha i) (hb i)
  refine ⟨div_nonneg (hb i) h,?_⟩
  by_cases hz : a i+b i=0
  · simp [hz]
  · apply (div_le_iff₀ (lt_of_le_of_ne h (Ne.symm hz))).mpr
    linarith [ha i]

theorem weighted_scalar_min (a b θ x : ℚ) (_ha : 0≤a) (_hb : 0≤b)
    (hθ : 0≤θ ∧ θ≤1) :
    min (x*a) ((1-x)*b)≤x*a*θ+(1-x)*b*(1-θ) := by
  have h1 := mul_le_mul_of_nonneg_right (min_le_left (x*a) ((1-x)*b)) hθ.1
  have h2 := mul_le_mul_of_nonneg_right (min_le_right (x*a) ((1-x)*b)) (sub_nonneg.mpr hθ.2)
  nlinarith

/-- Finite minimax frontier without compactness, integration, or approximate
optimization. The tied pivot row may be fractional, all other rows deterministic. -/
theorem exact_minimax (a b : A → ℚ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) :
    ∃ (x : ℚ) (θ : A → ℚ), 0≤x ∧ x≤1 ∧
      (∀ i,0≤θ i ∧ θ i≤1) ∧ lossP a θ=lossQ b θ ∧
      lossP a θ=(∑ i,min (x*a i) ((1-x)*b i)) ∧
      ∀ φ : A → ℚ, (∀ i,0≤φ i ∧ φ i≤1) →
      lossP a θ≤max (lossP a φ) (lossQ b φ) := by
  let w : A → ℚ := fun i => a i+b i
  let t := threshold a b
  let T := ∑ i,b i
  have hw : ∀ i,0≤w i := fun i => add_nonneg (ha i) (hb i)
  have ht := threshold_range a b ha hb
  have hT0 : 0≤T := Finset.sum_nonneg (fun i _ => hb i)
  have hT1 : T≤∑ i,w i := Finset.sum_le_sum fun i _ => by dsimp [w]; linarith [ha i]
  obtain ⟨x,hx0,hx1,hlo,hhi⟩ := pivot_exists w t T hw ht hT0 hT1
  let θ := tieMix w t T x
  have hθ := tieMix_range w t T x hlo hhi
  have hbal := tieMix_balance w t T x hlo hhi
  have hEq : lossP a θ=lossQ b θ := by
    unfold lossP lossQ
    change (∑ i,(a i+b i)*θ i)=∑ i,b i at hbal
    simp_rw [add_mul] at hbal
    rw [Finset.sum_add_distrib] at hbal
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib]
    linarith
  have hrow (i : A) :
      x*a i*θ i+(1-x)*b i*(1-θ i)=min (x*a i) ((1-x)*b i) := by
    by_cases hzero : w i=0
    · have ha0 : a i=0 := by dsimp [w] at hzero; linarith [ha i,hb i]
      have hb0 : b i=0 := by dsimp [w] at hzero; linarith [ha i,hb i]
      simp [ha0,hb0]
    · have hpos : 0<w i := lt_of_le_of_ne (hw i) (Ne.symm hzero)
      have ht' : t i=b i/w i := rfl
      unfold θ tieMix
      by_cases hlt : x<t i
      · have hmul := (lt_div_iff₀ hpos).mp (ht' ▸ hlt)
        have hle : x*a i≤(1-x)*b i := by dsimp [w] at hmul; nlinarith
        simp [hlt,min_eq_left hle]
      · by_cases heq : x=t i
        · have hmul := (eq_div_iff (ne_of_gt hpos)).mp (ht' ▸ heq)
          have hE : x*a i=(1-x)*b i := by dsimp [w] at hmul; nlinarith
          rw [ite_eq_right hlt, ite_eq_left heq]
          rw [min_eq_left hE.le,←hE]
          ring
        · have hge := (div_le_iff₀ hpos).mp (ht' ▸ le_of_not_gt hlt)
          have hle : (1-x)*b i≤x*a i := by dsimp [w] at hge; nlinarith
          simp [hlt,heq,min_eq_right hle]
  have hweighted (φ : A → ℚ) : (∑ i,(x*a i*φ i+(1-x)*b i*(1-φ i)))=
      x*lossP a φ+(1-x)*lossQ b φ := by
    unfold lossP lossQ
    rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  have hv : lossP a θ=∑ i,min (x*a i) ((1-x)*b i) := by
    rw [←Finset.sum_congr rfl (fun i _ => hrow i),hweighted,hEq]
    ring
  refine ⟨x,θ,hx0,hx1,hθ,hEq,hv,?_⟩
  intro φ hφ
  have hh := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    weighted_scalar_min (a i) (b i) (φ i) x (ha i) (hb i) (hφ i))
  rw [hweighted,←hv] at hh
  have hp := mul_le_mul_of_nonneg_left (le_max_left (lossP a φ) (lossQ b φ)) hx0
  have hq := mul_le_mul_of_nonneg_left (le_max_right (lossP a φ) (lossQ b φ)) (sub_nonneg.mpr hx1)
  nlinarith

#print axioms tieMix_balance
#print axioms exact_minimax

/-- The exact dual value of any prior is bounded by a balanced interpolating
decoder, including all rational priors not in the finite breakpoint set. -/
theorem balanced_dual_upper (a b θ : A → ℚ) (hθ : ∀ i,0≤θ i ∧ θ i≤1)
    (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) (he : lossP a θ=lossQ b θ) (x : ℚ) :
    (∑ i,min (x*a i) ((1-x)*b i))≤lossP a θ := by
  have h := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) =>
    weighted_scalar_min (a i) (b i) (θ i) x (ha i) (hb i) (hθ i))
  have hw : (∑ i,(x*a i*θ i+(1-x)*b i*(1-θ i)))=
      x*lossP a θ+(1-x)*lossQ b θ := by
    unfold lossP lossQ
    rw [Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [hw,←he] at h
  linarith

theorem exact_primal_dual (a b : A → ℚ) (ha : ∀ i,0≤a i) (hb : ∀ i,0≤b i) :
    ∃ (x : ℚ) (θ : A → ℚ), 0≤x ∧ x≤1 ∧ (∀ i,0≤θ i ∧ θ i≤1) ∧
      lossP a θ=lossQ b θ ∧ lossP a θ=(∑ i,min (x*a i) ((1-x)*b i)) ∧
      (∀ y : ℚ, (∑ i,min (y*a i) ((1-y)*b i))≤lossP a θ) ∧
      ∀ φ : A → ℚ, (∀ i,0≤φ i ∧ φ i≤1) →
      lossP a θ≤max (lossP a φ) (lossQ b φ) := by
  obtain ⟨x,θ,h0,h1,hθ,he,hv,hmin⟩ := exact_minimax a b ha hb
  exact ⟨x,θ,h0,h1,hθ,he,hv,balanced_dual_upper a b θ hθ ha hb he,hmin⟩
#print axioms exact_primal_dual
end FiniteThreshold

namespace FiniteDecoder
open scoped BigOperators
open FiniteThreshold
variable {A W : Type*} [Fintype A] [Fintype W]
def tv (f g : W → ℚ) := (∑ w,|f w-g w|)/2
def risk (p : A → ℚ) (F K : A → W → ℚ) := ∑ a,p a*tv (F a) (K a)
def mix (θ : A → ℚ) (F G : A → W → ℚ) (a : A) (w : W) :=
  (1-θ a)*F a w+θ a*G a w

theorem tv_triangle (f g k : W → ℚ) : tv f g≤tv f k+tv g k := by
  have h (w : W) : |f w-g w| ≤ |f w-k w|+|g w-k w| := by
    have h := abs_add_le (f w-k w) (k w-g w)
    rw [show f w-k w+(k w-g w)=f w-g w by ring, abs_sub_comm (k w) (g w)] at h
    exact h
  have hs := Finset.sum_le_sum (fun w (_ : w∈Finset.univ) => h w)
  rw [Finset.sum_add_distrib] at hs
  unfold tv
  linarith

theorem tv_nonneg (f g : W → ℚ) : 0≤tv f g := by
  unfold tv
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

omit [Fintype A] in
theorem mix_tv_left (θ : A → ℚ) (F G : A → W → ℚ) (a : A) (h : 0≤θ a) :
    tv (F a) (mix θ F G a)=θ a*tv (F a) (G a) := by
  unfold tv
  have hh (w : W) : |F a w-mix θ F G a w|=θ a*|F a w-G a w| := by
    rw [show F a w-mix θ F G a w=θ a*(F a w-G a w) by unfold mix; ring,abs_mul,abs_of_nonneg h]
  simp_rw [hh,←Finset.mul_sum]
  ring

omit [Fintype A] in
theorem mix_tv_right (θ : A → ℚ) (F G : A → W → ℚ) (a : A) (h : θ a≤1) :
    tv (G a) (mix θ F G a)=(1-θ a)*tv (F a) (G a) := by
  unfold tv
  have hh (w : W) : |G a w-mix θ F G a w|=(1-θ a)*|F a w-G a w| := by
    rw [show G a w-mix θ F G a w=(1-θ a)*(G a w-F a w) by unfold mix; ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (G a w) (F a w)]
  simp_rw [hh,←Finset.mul_sum]
  ring

theorem mix_risks (p q : A → ℚ) (F G : A → W → ℚ) (θ : A → ℚ)
    (hθ : ∀ a,0≤θ a ∧ θ a≤1) :
    risk p F (mix θ F G)=lossP (fun a=>p a*tv (F a) (G a)) θ ∧
    risk q G (mix θ F G)=lossQ (fun a=>q a*tv (F a) (G a)) θ := by
  constructor
  · unfold risk lossP
    apply Finset.sum_congr rfl
    intro a _
    rw [mix_tv_left θ F G a (hθ a).1]
    ring
  · unfold risk lossQ
    apply Finset.sum_congr rfl
    intro a _
    rw [mix_tv_right θ F G a (hθ a).2]
    ring

theorem weighted_lower (p q : A → ℚ) (F G K : A → W → ℚ) (x : ℚ)
    (hp : ∀ a,0≤p a) (hq : ∀ a,0≤q a) (hx0 : 0≤x) (hx1 : x≤1) :
    (∑ a,min (x*(p a*tv (F a) (G a))) ((1-x)*(q a*tv (F a) (G a))))≤
      x*risk p F K+(1-x)*risk q G K := by
  have hh (a : A) :
      min (x*(p a*tv (F a) (G a))) ((1-x)*(q a*tv (F a) (G a)))≤
      x*(p a*tv (F a) (K a))+(1-x)*(q a*tv (G a) (K a)) := by
    have hd := tv_nonneg (F a) (G a)
    have hm : 0≤min (x*p a) ((1-x)*q a) :=
      le_min (mul_nonneg hx0 (hp a)) (mul_nonneg (sub_nonneg.mpr hx1) (hq a))
    have h := mul_le_mul_of_nonneg_left (tv_triangle (F a) (G a) (K a)) hm
    rw [mul_add] at h
    have h' := add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left (x*p a) ((1-x)*q a)) (tv_nonneg (F a) (K a)))
      (mul_le_mul_of_nonneg_right (min_le_right (x*p a) ((1-x)*q a)) (tv_nonneg (G a) (K a)))
    have hm' : min (x*(p a*tv (F a) (G a))) ((1-x)*(q a*tv (F a) (G a))) =
        min (x*p a) ((1-x)*q a)*tv (F a) (G a) := by
      rw [←mul_assoc,←mul_assoc]
      rcases le_total (x*p a) ((1-x)*q a) with hle|hle
      · rw [min_eq_left hle,min_eq_left (mul_le_mul_of_nonneg_right hle hd)]
      · rw [min_eq_right hle,min_eq_right (mul_le_mul_of_nonneg_right hle hd)]
    rw [hm']
    nlinarith only [h,h']
  have h := Finset.sum_le_sum (fun a (_ : a∈Finset.univ) => hh a)
  unfold risk
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h
  exact h

/-- Every finite common decoder (not necessarily normalized) is dominated
by a balanced rowwise interpolation of the two conditional distributions. -/
theorem exact_decoder (p q : A → ℚ) (F G : A → W → ℚ)
    (hp : ∀ a,0≤p a) (hq : ∀ a,0≤q a) :
    ∃ (x : ℚ) (θ : A → ℚ), 0≤x ∧ x≤1 ∧ (∀ a,0≤θ a ∧ θ a≤1) ∧
      risk p F (mix θ F G)=risk q G (mix θ F G) ∧
      risk p F (mix θ F G)=(∑ a,min (x*(p a*tv (F a) (G a))) ((1-x)*(q a*tv (F a) (G a)))) ∧
      ∀ K : A → W → ℚ,
      risk p F (mix θ F G)≤max (risk p F K) (risk q G K) := by
  let a : A → ℚ := fun i=>p i*tv (F i) (G i)
  let b : A → ℚ := fun i=>q i*tv (F i) (G i)
  obtain ⟨x,θ,h0,h1,hθ,he,hv,_⟩ := exact_minimax a b
    (fun i => mul_nonneg (hp i) (tv_nonneg (F i) (G i)))
    (fun i => mul_nonneg (hq i) (tv_nonneg (F i) (G i)))
  have hr := mix_risks p q F G θ hθ
  refine ⟨x,θ,h0,h1,hθ,hr.1.trans (he.trans hr.2.symm),hr.1.trans hv,?_⟩
  intro K
  have hl := weighted_lower p q F G K x hp hq h0 h1
  change (∑ i,min (x*a i) ((1-x)*b i))≤_ at hl
  rw [←hv,←hr.1] at hl
  have hP := mul_le_mul_of_nonneg_left (le_max_left (risk p F K) (risk q G K)) h0
  have hQ := mul_le_mul_of_nonneg_left (le_max_right (risk p F K) (risk q G K)) (sub_nonneg.mpr h1)
  nlinarith

omit [Fintype A] in
theorem mix_is_legal (θ : A → ℚ) (F G : A → W → ℚ) (legal : A → W → Prop)
    (hθ : ∀ a,0≤θ a ∧ θ a≤1)
    (hF : ∀ a,∑ w,F a w=1) (hG : ∀ a,∑ w,G a w=1)
    (hFn : ∀ a w,0≤F a w) (hGn : ∀ a w,0≤G a w)
    (hFs : ∀ a w,¬legal a w → F a w=0) (hGs : ∀ a w,¬legal a w → G a w=0) :
    (∀ a,∑ w,mix θ F G a w=1) ∧ (∀ a w,0≤mix θ F G a w) ∧
    (∀ a w,¬legal a w → mix θ F G a w=0) := by
  refine ⟨?_,?_,?_⟩
  · intro a
    unfold mix
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hF,hG]
    ring
  · intro a w
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hθ a).2) (hFn a w))
      (mul_nonneg (hθ a).1 (hGn a w))
  · intro a w h
    simp [mix,hFs a w h,hGs a w h]
#print axioms exact_decoder
#print axioms mix_is_legal

/-- Complete finite theorem: the decoder attains exact minimax risk while
respecting every shared allowed-support constraint, including count fibres. -/
theorem exact_legal_decoder (p q : A → ℚ) (F G : A → W → ℚ) (legal : A → W → Prop)
    (hp : ∀ a,0≤p a) (hq : ∀ a,0≤q a)
    (hF : ∀ a,∑ w,F a w=1) (hG : ∀ a,∑ w,G a w=1)
    (hFn : ∀ a w,0≤F a w) (hGn : ∀ a w,0≤G a w)
    (hFs : ∀ a w,¬legal a w → F a w=0) (hGs : ∀ a w,¬legal a w → G a w=0) :
    ∃ (x : ℚ) (K : A → W → ℚ), 0≤x ∧ x≤1 ∧
      (∀ a,∑ w,K a w=1) ∧ (∀ a w,0≤K a w) ∧
      (∀ a w,¬legal a w → K a w=0) ∧
      risk p F K=risk q G K ∧
      risk p F K=(∑ a,min (x*(p a*tv (F a) (G a))) ((1-x)*(q a*tv (F a) (G a)))) ∧
      ∀ L : A → W → ℚ, risk p F K≤max (risk p F L) (risk q G L) := by
  obtain ⟨x,θ,h0,h1,hθ,he,hv,hmin⟩ := exact_decoder p q F G hp hq
  obtain ⟨hm,hn,hs⟩ := mix_is_legal θ F G legal hθ hF hG hFn hGn hFs hGs
  exact ⟨x,mix θ F G,h0,h1,hm,hn,hs,he,hv,hmin⟩
#print axioms exact_legal_decoder
end FiniteDecoder

namespace UniformFibreDecoder
open scoped BigOperators
open FiniteDecoder
variable {W A : Type*} [Fintype W] [DecidableEq W] [DecidableEq A]
noncomputable section

def fibre (S : Finset W) (f : W→A) (a : A) := S.filter (fun w=>f w=a)
def labels (S : Finset W) (f : W→A) := S.image f
def uniform (S : Finset W) (w : W) : ℚ := if w∈S then 1/(S.card:ℚ) else 0

omit [Fintype W] [DecidableEq A] in
theorem uniform_nonneg (S : Finset W) (w : W) : 0≤uniform S w := by unfold uniform; split <;> positivity

omit [DecidableEq A] in
theorem uniform_mass (S : Finset W) (hS : S.Nonempty) : ∑ w,uniform S w=1 := by
  have h : (∑ w∈S, uniform S w)=∑ w,uniform S w :=
    Finset.sum_subset (Finset.subset_univ _) (fun w _ hw=>by simp [uniform,hw])
  rw [←h]
  have hpos : (S.card:ℚ)≠0 := by exact_mod_cast hS.card_ne_zero
  calc
    _ = ∑ _w∈S, 1/(S.card:ℚ) := Finset.sum_congr rfl fun w hw=>by simp [uniform,hw]
    _ = 1 := by simp [hpos]

def row (S H : Finset W) (f : W→A) (a : labels S f) : W→ℚ :=
  if (fibre H f a.val).Nonempty then uniform (fibre H f a.val)
  else uniform (fibre S f a.val)

def weight (S H : Finset W) (f : W→A) (a : labels S f) : ℚ :=
  (fibre H f a.val).card/(H.card:ℚ)

omit [Fintype W] [DecidableEq W] in
theorem source_nonempty (S : Finset W) (f : W→A) (a : labels S f) :
    (fibre S f a.val).Nonempty := by
  obtain ⟨w,hw,h⟩ := Finset.mem_image.mp a.property
  exact ⟨w,Finset.mem_filter.mpr ⟨hw,h⟩⟩

theorem row_mass (S H : Finset W) (f : W→A) (a : labels S f) :
    ∑ w,row S H f a w=1 := by
  by_cases h:(fibre H f a.val).Nonempty
  · simp only [row,h,ite_true]; exact uniform_mass _ h
  · simp only [row,h,ite_false]; exact uniform_mass _ (source_nonempty S f a)

omit [Fintype W] in
theorem row_nonneg (S H : Finset W) (f : W→A) (a : labels S f) (w : W) :
    0≤row S H f a w := by
  by_cases h:(fibre H f a.val).Nonempty <;> simp only [row,h,ite_true,ite_false] <;> exact uniform_nonneg _ _

omit [Fintype W] in
theorem row_legal (S H : Finset W) (f : W→A) (a : labels S f) (w : W) (h:f w≠a.val) :
    row S H f a w=0 := by
  by_cases he:(fibre H f a.val).Nonempty <;> simp only [row,he,ite_true,ite_false] <;> simp [uniform,fibre,h]

omit [Fintype W] [DecidableEq W] in
theorem weight_nonneg (S H : Finset W) (f : W→A) (a : labels S f) :
    0≤weight S H f a := by unfold weight; positivity

omit [Fintype W] in
theorem factor (S H : Finset W) (f : W→A) (a : labels S f) (w : W) :
    weight S H f a * row S H f a w =
      if f w=a.val then uniform H w else 0 := by
  by_cases hn : (fibre H f a.val).Nonempty
  · have hcard : ((fibre H f a.val).card:ℚ)≠0 := by exact_mod_cast hn.card_ne_zero
    by_cases h : f w=a.val
    · by_cases hw : w∈H
      · have hm : w∈fibre H f a.val := Finset.mem_filter.mpr ⟨hw,h⟩
        simp only [weight,row,ite_eq_left hn,uniform,ite_eq_left h,ite_eq_left hw,ite_eq_left hm]
        have hS : (H.card:ℚ)≠0 := by exact_mod_cast (Finset.card_ne_zero.mpr ⟨w,hw⟩)
        field_simp
      · rw [row,ite_eq_left hn]; simp [weight,uniform,fibre,h,hw]
    · rw [row,ite_eq_left hn]; simp [weight,uniform,fibre,h]
  · have he : fibre H f a.val=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    by_cases h : f w=a.val
    · have hw : w∉H := by
        intro hw
        have hm : w∈fibre H f a.val := Finset.mem_filter.mpr ⟨hw,h⟩
        rw [he] at hm
        exact Finset.notMem_empty _ hm
      simp [weight,he,uniform,h,hw]
    · simp [weight,he,h]

omit [Fintype W] in
theorem label_sum (S H : Finset W) (hHS : H⊆S) (f : W→A) (w : W) :
    (∑ a : labels S f, if f w=a.val then uniform H w else 0)=uniform H w := by
  classical
  by_cases hw : w∈H
  · let a0 : labels S f := ⟨f w,Finset.mem_image.mpr ⟨w,hHS hw,rfl⟩⟩
    rw [Finset.sum_eq_single a0]
    · simp [a0]
    · intro a _ ha
      have h : f w≠a.val := by
        intro h
        apply ha
        apply Subtype.ext
        exact h.symm
      simp [h]
    · simp
  · simp [uniform,hw]

theorem mass (S H : Finset W) (hHS : H⊆S) (f : W→A) (hH : H.Nonempty) :
    ∑ a,weight S H f a=1 := by
  calc
    _ = ∑ a,∑ w,weight S H f a*row S H f a w := by
      apply Finset.sum_congr rfl
      intro a _
      rw [←Finset.mul_sum,row_mass,mul_one]
    _ = ∑ w,∑ a,weight S H f a*row S H f a w := Finset.sum_comm
    _ = ∑ w,uniform H w := by
      apply Finset.sum_congr rfl
      intro w _
      simp_rw [factor]
      exact label_sum S H hHS f w
    _ = 1 := uniform_mass _ hH

theorem exact_uniform_count_decoder (S E : Finset W) (hES : E⊆S) (f : W→A) (hE : E.Nonempty) :
    (∑ a,weight S S f a=1) ∧ (∑ a, weight S E f a=1) ∧
    ∃ (x : ℚ) (K : labels S f → W→ℚ),
      0≤x ∧ x≤1 ∧ (∀ a,∑ w,K a w=1) ∧ (∀ a w,0≤K a w) ∧
      (∀ a w,f w≠a.val → K a w=0) ∧
      risk (weight S S f) (row S S f) K=risk (weight S E f) (row S E f) K ∧
      risk (weight S S f) (row S S f) K=
       ∑ a,min (x*(weight S S f a*tv (row S S f a) (row S E f a))) ((1-x)*(weight S E f a*tv (row S S f a) (row S E f a))) ∧
      ∀ L : labels S f → W→ℚ,
      risk (weight S S f) (row S S f) K≤max (risk (weight S S f) (row S S f) L)
        (risk (weight S E f) (row S E f) L) := by
  refine ⟨mass S S (Finset.Subset.refl _) f (hE.mono hES),mass S E hES f hE,?_⟩
  exact exact_legal_decoder (weight S S f) (weight S E f) (row S S f) (row S E f)
      (fun a w=>f w=a.val) (weight_nonneg S S f) (weight_nonneg S E f)
      (row_mass S S f) (row_mass S E f) (row_nonneg S S f) (row_nonneg S E f)
      (row_legal S S f) (row_legal S E f)
#print axioms factor
#print axioms mass
#print axioms exact_uniform_count_decoder
omit [DecidableEq A] in
theorem uniform_tv_nested (s e : Finset W)
    (he : e⊆s) (hne : e.Nonempty) :
    tv (uniform s) (uniform e)=1-(e.card:ℚ)/(s.card:ℚ) := by
  have hnp : (0:ℚ)<e.card := by exact_mod_cast hne.card_pos
  have hs : (0:ℚ)<s.card := by exact_mod_cast (hne.mono he).card_pos
  have hc : (e.card:ℚ)≤s.card := by exact_mod_cast Finset.card_le_card he
  have hmin (w : W) : min (uniform s w) (uniform e w) =
      if w∈e then 1/(s.card:ℚ) else 0 := by
    by_cases hw:w∈e
    · simp only [uniform,ite_eq_left hw,ite_eq_left (he hw)]
      exact min_eq_left ((div_le_div_iff₀ hs hnp).2 (by linarith))
    · simp only [uniform,ite_eq_right hw]
      have hn := uniform_nonneg s w
      unfold uniform at hn
      exact min_eq_right hn
  have hsum : (∑ w, min (uniform s w) (uniform e w))=(e.card:ℚ)/(s.card:ℚ) := by
    simp_rw [hmin]
    rw [←Finset.sum_filter]
    simp [div_eq_mul_inv]
  have habs (w : W) :
    |uniform s w-uniform e w|=uniform s w+uniform e w-2*min (uniform s w) (uniform e w) := by
    rcases le_total (uniform s w) (uniform e w) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),min_eq_left h]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h]
      ring
  unfold tv
  simp_rw [habs]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,uniform_mass s (hne.mono he),uniform_mass e hne,hsum]
  ring


#print axioms uniform_tv_nested
end
end UniformFibreDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open FiniteDecoder UniformFibreDecoder
noncomputable section

def physical {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) :
    Finset (Fin (n+2) → Fin 64) :=
  Finset.univ.filter (fun w => R ⊆ typePositions w 2 ∧ literalOwnedMarkTotal w=n+2+δ)

def mark (a : Fin 64) := ownedMarkCount a (state 2)

/-- The collision-free original word law, conditioned on actual literal shortfall.
This definition directly uses the protected physical owned marks, not a cap surrogate. -/
def collisionFree {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) :
    Finset (Fin (n+2) → Fin 64) :=
  (physical R δ).filter (fun w => ∀ i, mark (w i)=1 ∨ mark (w i)=2)

theorem collision_subset {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) :
    collisionFree R δ ⊆ physical R δ := Finset.filter_subset _ _

def capCount {n : ℕ} (w : Fin (n+2) → Fin 64) : ℕ := (typePositions w 2).card

theorem actual_collision_nonempty {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hδ : δ≤n+2-R.card) : (collisionFree R δ).Nonempty := by
  classical
  have hd' : δ≤(Finset.univ \ R).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    exact hδ
  obtain ⟨D,hDR,hD⟩ := Finset.exists_subset_card_eq hd'
  have hk : encoded (caps ([(2 : Fin 64)].map returnType))
      (swaps ([(2 : Fin 64)].map returnType))=2 := by decide
  have hr (w : Fin 64) : ownedMarkCount w (rawConsWord 2 [])=mark w := by
    simpa only [hk,mark] using ownedMarkCountExact w 2 []
  have hc : (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ mark w=1)).card=18 := by
    have h := DiamondLiteralMarkTable.inventory_of_exterior 2 2 [] 1
    dsimp only at h
    simp only [hr,hk] at h
    exact h
  have hd : (Finset.univ.filter (fun w : Fin 64 => returnType w=0 ∧ mark w=2)).card=4 := by
    have h := DiamondLiteralMarkTable.inventory_of_exterior 0 2 [] 2
    dsimp only at h
    simp only [hr,hk] at h
    exact h
  have hcap : ∃ a : Fin 64, returnType a=2 ∧ mark a=1 := by
    obtain ⟨a,ha⟩ : (Finset.univ.filter (fun w : Fin 64 => returnType w=2 ∧ mark w=1)).Nonempty := by
      apply Finset.card_pos.mp; rw [hc]; decide
    exact ⟨a,(Finset.mem_filter.mp ha).2⟩
  have htwo : ∃ a : Fin 64, mark a=2 := by
    obtain ⟨a,ha⟩ : (Finset.univ.filter (fun w : Fin 64 => returnType w=0 ∧ mark w=2)).Nonempty := by
      apply Finset.card_pos.mp; rw [hd]; decide
    exact ⟨a,(Finset.mem_filter.mp ha).2.2⟩
  obtain ⟨c,hct,hcm⟩ := hcap
  obtain ⟨b,hbm⟩ := htwo
  let w : Fin (n+2) → Fin 64 := fun i => if i∈D then b else c
  have hpin : R⊆typePositions w 2 := by
    intro i hi
    have hn : i∉D := fun hd=>(Finset.mem_sdiff.mp (hDR hd)).2 hi
    simp [typePositions,w,hn,hct]
  have hc2 : 2≤(typePositions w 2).card := hR.trans (Finset.card_le_card hpin)
  have hm (i : Fin (n+2)) : mark (w i)=1+(if i∈D then 1 else 0) := by
    by_cases hi : i∈D <;> simp [w,hi,hcm,hbm]
  have ht : literalOwnedMarkTotal w=n+2+δ := by
    unfold literalOwnedMarkTotal
    simp_rw [cyclic_ownedMarkCount_of_two_caps w _ hc2]
    change (∑ i,mark (w i))=n+2+δ
    simp_rw [hm]
    rw [Finset.sum_add_distrib,←Finset.sum_filter]
    simp [hD]
  refine ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpin,ht⟩,?_⟩⟩
  intro i
  by_cases hi : i∈D <;> simp [w,hi,hcm,hbm]

#print axioms actual_collision_nonempty
theorem literal_physical_count_minimax {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hδ : δ≤n+2-R.card) :
    let S := physical R δ
    let E := collisionFree R δ
    (∑ a,weight S S capCount a=1) ∧ (∑ a,weight S E capCount a=1) ∧
    ∃ (x : ℚ) (K : labels S capCount → (Fin (n+2) → Fin 64) → ℚ),
      0≤x ∧ x≤1 ∧ (∀ a,∑ w,K a w=1) ∧ (∀ a w,0≤K a w) ∧
      (∀ a w,capCount w≠a.val → K a w=0) ∧
      risk (weight S S capCount) (row S S capCount) K=risk (weight S E capCount) (row S E capCount) K ∧
      risk (weight S S capCount) (row S S capCount) K=
       ∑ a,min (x*(weight S S capCount a*tv (row S S capCount a) (row S E capCount a))) ((1-x)*(weight S E capCount a*tv (row S S capCount a) (row S E capCount a))) ∧
      ∀ L : labels S capCount → (Fin (n+2) → Fin 64) → ℚ,
      risk (weight S S capCount) (row S S capCount) K≤max (risk (weight S S capCount) (row S S capCount) L)
        (risk (weight S E capCount) (row S E capCount) L) := by
  dsimp
  exact exact_uniform_count_decoder _ _ (collision_subset R δ) capCount (actual_collision_nonempty R δ hR hδ)

#print axioms literal_physical_count_minimax

theorem literal_conditional_distance {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (a : labels (physical R δ) capCount)
    (he : (fibre (collisionFree R δ) capCount a.val).Nonempty) :
    tv (row (physical R δ) (physical R δ) capCount a)
      (row (physical R δ) (collisionFree R δ) capCount a)=
    1-((fibre (collisionFree R δ) capCount a.val).card:ℚ)/
      (fibre (physical R δ) capCount a.val).card := by
  have hs : fibre (collisionFree R δ) capCount a.val ⊆ fibre (physical R δ) capCount a.val := by
    intro w hw
    obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨collision_subset R δ hm,hl⟩
  simp only [UniformFibreDecoder.row,he,UniformFibreDecoder.source_nonempty,ite_true]
  exact uniform_tv_nested _ _ hs he

#print axioms literal_conditional_distance
end
end ActualDiamondDecoder
