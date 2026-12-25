/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPGenuineFullTurnCollar
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPGenuineFullTurnCollar
   mirror-E: none(waiver:genuine-full-turn-collar)
   anchors: []
   utility: none
   digest: Actual positive Gram collars and bounded genuine owner-star error transport. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPFullTurnFlatAlphabet
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Real hyperideal angle collars and exact finite owner-star error control. -/

open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPGenuineFullTurnCollar
open CFMPPhysicalCorner Real
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPFullTurnFlatAlphabet
noncomputable section

def widePacket (x z : ℝ) : Fin 6→ℝ := ![x,28,z,z,z,z]
def narrowPacket (x z : ℝ) : Fin 6→ℝ := ![28,28,x,z,z,z]

private def wideGap (x z : ℝ) : ℝ := 4*z^2-27*(x-1)
private def narrowGap (x z : ℝ) : ℝ := -28^2+56*z+x*z+x-z^2+z+1
private def narrowOther (x z : ℝ) : ℝ := -28^2-56*z+x*z-x-z^2-z+1

def GenuinePacket (v : Fin 6→ℝ) : Prop :=
  (∀ i,5≤v i ∧ v i≤28) ∧
  0<gramMinus (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) ∧
  ∀ i,0<slotAngle v i ∧ slotAngle v i<Real.pi

private theorem open_selected_angle (x o a b d e : ℝ)
    (hx : 1<x) (ha : 1≤a) (hb : 1≤b) (hd : 1≤d) (he : 1≤e)
    (hG : 0<gramMinus x o a b d e) :
    let q := Real.sqrt (linkQ x a b*linkQ x d e)
    let n := linP x o a b d e
    0<Real.arccos (n/q) ∧ Real.arccos (n/q)<Real.pi := by
  dsimp only
  let Q := linkQ x a b*linkQ x d e
  let N := linP x o a b d e
  have hQ : 0<Q := mul_pos (linkQ_pos x a b hx.le ha hb) (linkQ_pos x d e hx.le hd he)
  have hroot : 0<Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsq : (Real.sqrt Q)^2=Q := Real.sq_sqrt hQ.le
  have hgap := cosine_gap_eq_scaled_gram x o a b d e
  unfold gap at hgap
  have hx2 : 0<x^2-1 := by nlinarith only [hx,sq_nonneg (x-1)]
  have hp := mul_pos hx2 hG
  have hpos : 0<Q-N^2 := by dsimp [Q,N]; nlinarith only [hgap,hp]
  change 0<Real.arccos (N/Real.sqrt Q) ∧ Real.arccos (N/Real.sqrt Q)<Real.pi
  constructor
  · apply Real.arccos_pos.mpr
    apply (div_lt_one hroot).2
    by_contra! h
    have hprod : 0≤(N-Real.sqrt Q)*(N+Real.sqrt Q) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod,hsq,hpos]
  · apply Real.arccos_lt_pi.mpr
    apply (lt_div_iff₀ hroot).2
    by_contra! h
    have hprod : 0≤(-N-Real.sqrt Q)*(-N+Real.sqrt Q) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hprod,hsq,hpos]

private theorem boundary_selected_angle (x o a b d e : ℝ)
    (hx : 1≤x) (ha : 1≤a) (hb : 1≤b) (hd : 1≤d) (he : 1≤e)
    (hG : gramMinus x o a b d e=0) :
    let A := Real.arccos (linP x o a b d e /
      Real.sqrt (linkQ x a b*linkQ x d e))
    (linP x o a b d e<0 → A=Real.pi) ∧ (0<linP x o a b d e → A=0) := by
  dsimp only
  let Q := linkQ x a b*linkQ x d e
  let N := linP x o a b d e
  have hQ : 0<Q := mul_pos (linkQ_pos x a b hx ha hb) (linkQ_pos x d e hx hd he)
  have hgap := cosine_gap_eq_scaled_gram x o a b d e
  unfold gap at hgap
  have hsq : Q=N^2 := by dsimp [Q,N]; rw [hG] at hgap; nlinarith only [hgap]
  have hr : Real.sqrt Q=|N| := by rw [hsq,Real.sqrt_sq_eq_abs]
  change (N<0→Real.arccos (N/Real.sqrt Q)=Real.pi) ∧
    (0<N→Real.arccos (N/Real.sqrt Q)=0)
  constructor
  · intro hn
    rw [hr,abs_of_neg hn,div_neg,div_self hn.ne,Real.arccos_neg_one]
  · intro hn
    rw [hr,abs_of_pos hn,div_self hn.ne',Real.arccos_one]

private theorem genuine_of_gram (v : Fin 6→ℝ)
    (hv : ∀ i,5≤v i ∧ v i≤28)
    (hG : 0<gramMinus (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) :
    GenuinePacket v := by
  refine ⟨hv,hG,?_⟩
  have h1 (i : Fin 6) : 1<v i := by have h := (hv i).1; linarith
  obtain ⟨hs1,hs2,hs3,hs4,hs5⟩ :=
    gram_swap_property (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  intro i
  fin_cases i
  · exact open_selected_angle _ _ _ _ _ _ (h1 0) (h1 2).le (h1 3).le (h1 4).le (h1 5).le hG
  · exact open_selected_angle (v 1) (v 0) (v 2) (v 4) (v 3) (v 5) (h1 1) (h1 2).le (h1 4).le (h1 3).le (h1 5).le
      (by rwa [←hs1])
  · exact open_selected_angle (v 2) (v 5) (v 0) (v 3) (v 4) (v 1) (h1 2) (h1 0).le (h1 3).le (h1 4).le (h1 1).le
      (by rwa [←hs2])
  · exact open_selected_angle (v 3) (v 4) (v 0) (v 2) (v 5) (v 1) (h1 3) (h1 0).le (h1 2).le (h1 5).le (h1 1).le
      (by rwa [←hs3])
  · exact open_selected_angle (v 4) (v 3) (v 0) (v 5) (v 2) (v 1) (h1 4) (h1 0).le (h1 5).le (h1 2).le (h1 1).le
      (by rwa [←hs4])
  · exact open_selected_angle (v 5) (v 2) (v 0) (v 4) (v 3) (v 1) (h1 5) (h1 0).le (h1 4).le (h1 3).le (h1 1).le
      (by rwa [←hs5])

/-- For every preassigned raw owner value in the entire interval,
the actual wide-selected family has a flat boundary strictly inside
the parameter interval and positive Gram on its whole upper side.
The protected literal angle equals pi at that boundary. -/
theorem actual_wide_collar (x : ℝ) (hx : 5≤x) (hX : x≤28) :
    ∃ z0 : ℝ, 5<z0 ∧ z0<28 ∧
      gramMinus x 28 z0 z0 z0 z0=0 ∧
      slotAngle (widePacket x z0) 0=Real.pi ∧
      ∀ z, z0<z → z≤28 → GenuinePacket (widePacket x z) := by
  have hfac (z : ℝ) : gramMinus x 28 z z z z=(x+1)*29*wideGap x z := by
    unfold gramMinus wideGap; ring
  have hlow : wideGap x 5<0 := by unfold wideGap; nlinarith
  have hhigh : 0<wideGap x 28 := by unfold wideGap; nlinarith
  have hc : Continuous (wideGap x) := by unfold wideGap; fun_prop
  obtain ⟨z0,hz,hroot⟩ := intermediate_value_Icc (by norm_num : (5:ℝ)≤28)
    hc.continuousOn (show 0∈Set.Icc (wideGap x 5) (wideGap x 28) from ⟨hlow.le,hhigh.le⟩)
  have hz0 : 5<z0 := by
    by_contra! h
    have he : z0=5 := le_antisymm h hz.1
    rw [he] at hroot
    linarith
  have hz1 : z0<28 := by
    by_contra! h
    have he : z0=28 := le_antisymm hz.2 h
    rw [he] at hroot
    linarith
  have hG0 : gramMinus x 28 z0 z0 z0 z0=0 := by rw [hfac,hroot,mul_zero]
  have hN : linP x 28 z0 z0 z0 z0<0 := by
    have he : linP x 28 z0 z0 z0 z0=(x+1)*(2*z0^2-28*(x-1)) := by
      unfold linP; ring
    rw [he]
    apply mul_neg_of_pos_of_neg (by linarith)
    unfold wideGap at hroot
    nlinarith only [hx,hroot]
  refine ⟨z0,hz0,hz1,hG0,?_,?_⟩
  · exact (boundary_selected_angle x 28 z0 z0 z0 z0 (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) hG0).1 hN
  · intro z hz' hzmax
    apply genuine_of_gram
    · intro i
      fin_cases i <;> norm_num [widePacket] <;> (first | linarith | constructor <;> linarith)
    · change 0<gramMinus x 28 z z z z
      rw [hfac]
      have hdz : 0<(z-z0)*(z+z0) := mul_pos (sub_pos.mpr hz') (by linarith)
      have hg : 0<wideGap x z := by unfold wideGap at *; nlinarith only [hroot,hdz]
      exact mul_pos (mul_pos (by linarith) (by norm_num)) hg

/-- For every preassigned raw value, the actual narrow-selected family
also has an interior flat boundary followed by genuine Gram packets.
The distinguished third slot is exactly zero angle at the boundary. -/
theorem actual_narrow_collar (x : ℝ) (hx : 5≤x) (hX : x≤28) :
    ∃ z0 : ℝ, 5<z0 ∧ z0<28 ∧
      gramMinus 28 28 x z0 z0 z0=0 ∧
      slotAngle (narrowPacket x z0) 2=0 ∧
      ∀ z, z0<z → z≤28 → GenuinePacket (narrowPacket x z) := by
  have hfac (z : ℝ) : gramMinus 28 28 x z z z= -(narrowOther x z)*narrowGap x z := by
    unfold gramMinus narrowOther narrowGap; ring
  have hlow : narrowGap x 5<0 := by unfold narrowGap; nlinarith
  have hhigh : 0<narrowGap x 28 := by unfold narrowGap; nlinarith
  have hc : Continuous (narrowGap x) := by unfold narrowGap; fun_prop
  obtain ⟨z0,hz,hroot⟩ := intermediate_value_Icc (by norm_num : (5:ℝ)≤28)
    hc.continuousOn (show 0∈Set.Icc (narrowGap x 5) (narrowGap x 28) from ⟨hlow.le,hhigh.le⟩)
  have hz0 : 5<z0 := by
    by_contra! h
    have he : z0=5 := le_antisymm h hz.1
    rw [he] at hroot
    linarith
  have hz1 : z0<28 := by
    by_contra! h
    have he : z0=28 := le_antisymm hz.2 h
    rw [he] at hroot
    linarith
  have hG0 : gramMinus 28 28 x z0 z0 z0=0 := by rw [hfac,hroot,mul_zero]
  have hg2 : gramMinus x z0 28 z0 z0 28=0 :=
    (gram_swap_property 28 28 x z0 z0 z0).2.1.symm.trans hG0
  have hN : 0<linP x z0 28 z0 z0 28 := by
    have h1 : 0≤x*(28*28-x*z0) := by
      apply mul_nonneg (by linarith)
      have h := mul_le_mul_of_nonneg_right hX (show 0≤z0 by linarith)
      nlinarith
    unfold linP
    nlinarith only [h1,hx,hz0,mul_nonneg (show 0≤x by linarith) (sq_nonneg z0)]
  refine ⟨z0,hz0,hz1,hG0,?_,?_⟩
  · exact (boundary_selected_angle x z0 28 z0 z0 28 (by linarith)
      (by norm_num) (by linarith) (by linarith) (by norm_num) hg2).2 hN
  · intro z hz' hzmax
    apply genuine_of_gram
    · intro i
      fin_cases i <;> norm_num [narrowPacket] <;> (first | linarith | constructor <;> linarith)
    · change 0<gramMinus 28 28 x z z z
      rw [hfac]
      have h1 : narrowOther x z<0 := by
        unfold narrowOther
        have h := mul_le_mul_of_nonneg_right hX (show 0≤z by linarith)
        nlinarith only [h,hx,hz',hz0,sq_nonneg z]
      have hd : 0<(z-z0)*(56+x+1-z-z0) := mul_pos (sub_pos.mpr hz') (by linarith)
      have h2 : 0<narrowGap x z := by unfold narrowGap at *; nlinarith only [hd,hroot]
      exact mul_pos (neg_pos.mpr h1) h2



/-- The squared coefficient of the actual selected angle sine, in
raw cosh lengths. Its linear factor is the actual negative Gram
determinant, not a separate approximate angle model. -/
def sineCoeffSq (x a b d e : ℝ) : ℝ :=
  (x^2-1)/(linkQ x a b*linkQ x d e)

theorem actual_selected_sine_square (x o a b d e : ℝ)
    (hx : 1<x) (ha : 1≤a) (hb : 1≤b) (hd : 1≤d) (he : 1≤e)
    (hG : 0≤gramMinus x o a b d e) :
    Real.sin (Real.arccos (linP x o a b d e /
      Real.sqrt (linkQ x a b*linkQ x d e)))^2 =
      sineCoeffSq x a b d e*gramMinus x o a b d e := by
  let Q := linkQ x a b*linkQ x d e
  let N := linP x o a b d e
  let G := gramMinus x o a b d e
  have hQ : 0<Q := mul_pos (linkQ_pos x a b hx.le ha hb) (linkQ_pos x d e hx.le hd he)
  have hroot : 0<Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hs : (Real.sqrt Q)^2=Q := Real.sq_sqrt hQ.le
  have hgap := cosine_gap_eq_scaled_gram x o a b d e
  unfold gap at hgap
  have hG' : 0≤Q-N^2 := by
    have hp := mul_nonneg (show 0≤x^2-1 by nlinarith [sq_nonneg (x-1)]) hG
    dsimp [Q,N]
    nlinarith only [hgap,hp]
  have heq : 1-(N/Real.sqrt Q)^2=(x^2-1)/Q*G := by
    rw [div_pow,hs]
    field_simp [hQ.ne']
    have hh : Q-N^2=(x^2-1)*G := by
      dsimp [Q,N,G]
      nlinarith only [hgap]
    nlinarith only [hh]
  have hnon : 0≤1-(N/Real.sqrt Q)^2 := by
    rw [div_pow,hs]
    exact sub_nonneg.mpr ((div_le_one hQ).2 (by linarith))
  change Real.sin (Real.arccos (N/Real.sqrt Q))^2=(x^2-1)/Q*G
  rw [Real.sin_arccos,Real.sq_sqrt hnon,heq]

/-- Actual cofactor ratio formulas for the three nonselected edge
types in the narrow collar, relative to its distinguished third
slot. These are the exact rational expressions bounded by the
separate finite interval replay. -/
theorem actual_narrow_cofactor_ratios (x z : ℝ) (hx : 5≤x) (hz : 5≤z) :
    let q := linkQ 28 x z
    let b := linkQ 28 z z
    let sel := sineCoeffSq x 28 z z 28
    sineCoeffSq 28 x z z z/sel=(28^2-1)/(x^2-1)*(q/b) ∧
    sineCoeffSq z 28 x z 28/sel=(z^2-1)/(x^2-1)*(q/b) ∧
    sineCoeffSq z 28 z z 28/sel=(z^2-1)/(x^2-1)*(q/b)^2 := by
  dsimp only
  have hq : linkQ 28 x z≠0 := (linkQ_pos 28 x z (by norm_num) (by linarith) (by linarith)).ne'
  have hb : linkQ 28 z z≠0 := (linkQ_pos 28 z z (by norm_num) (by linarith) (by linarith)).ne'
  have hxx : x^2-1≠0 := (show 0<x^2-1 by nlinarith [sq_nonneg (x-1)]).ne'
  have hs1 : linkQ x 28 z=linkQ 28 x z := by unfold linkQ; ring
  have hs2 : linkQ x z 28=linkQ 28 x z := by unfold linkQ; ring
  have hs3 : linkQ z 28 x=linkQ 28 x z := by unfold linkQ; ring
  have hs4 : linkQ z z 28=linkQ 28 z z := by unfold linkQ; ring
  have hs5 : linkQ z 28 z=linkQ 28 z z := by unfold linkQ; ring
  unfold sineCoeffSq
  rw [hs1,hs2,hs3,hs4,hs5]
  refine ⟨?_,?_,?_⟩ <;> field_simp [hq,hb,hxx] <;> ring


private theorem regular_face_mono (x X z Z : ℝ)
    (hx : 0≤x) (hz : 0≤z) (hX : x≤X) (hZ : z≤Z) :
    linkQ 28 x z≤linkQ 28 X Z := by
  have hx2 : x^2≤X^2 := pow_le_pow_left₀ hx hX _
  have hz2 : z^2≤Z^2 := pow_le_pow_left₀ hz hZ _
  have hxz : x*z≤X*Z := mul_le_mul hX hZ hz (hx.trans hX)
  unfold linkQ
  nlinarith only [hx2,hz2,hxz]

/-- Rational-cell interval reduction for the actual narrow-packet
cofactor ratios. Any exact interval certificate with lower and upper
raw endpoints bounds all three nontrivial actual ratios by the
displayed rational expressions, without evaluating angles. -/
theorem actual_narrow_cofactor_interval (xl x xu zl z zu : ℝ)
    (hxl : 5≤xl) (hzl : 5≤zl) (hx : xl≤x) (hX : x≤xu)
    (hz : zl≤z) (hZ : z≤zu) :
    let Q := linkQ 28 xu zu
    let B := linkQ 28 zl zl
    let sel := sineCoeffSq x 28 z z 28
    sineCoeffSq 28 x z z z/sel≤(28^2-1)/(xl^2-1)*(Q/B) ∧
    sineCoeffSq z 28 x z 28/sel≤(zu^2-1)/(xl^2-1)*(Q/B) ∧
    sineCoeffSq z 28 z z 28/sel≤(zu^2-1)/(xl^2-1)*(Q/B)^2 := by
  dsimp only
  have hx5 : 5≤x := hxl.trans hx
  have hz5 : 5≤z := hzl.trans hz
  obtain ⟨h1,h2,h3⟩ := actual_narrow_cofactor_ratios x z hx5 hz5
  rw [h1,h2,h3]
  have hq : linkQ 28 x z≤linkQ 28 xu zu :=
    regular_face_mono x xu z zu (by linarith) (by linarith) hX hZ
  have hb : linkQ 28 zl zl≤linkQ 28 z z :=
    regular_face_mono zl z zl z (by linarith) (by linarith) hz hz
  have hq0 : 0<linkQ 28 x z :=
    linkQ_pos 28 x z (by norm_num) (by linarith) (by linarith)
  have hQ0 : 0<linkQ 28 xu zu := hq0.trans_le hq
  have hb0 : 0<linkQ 28 zl zl :=
    linkQ_pos 28 zl zl (by norm_num) (by linarith) (by linarith)
  have hB0 : 0<linkQ 28 z z := hb0.trans_le hb
  have hqB : linkQ 28 x z/linkQ 28 z z≤linkQ 28 xu zu/linkQ 28 zl zl := by
    calc
      _ ≤ linkQ 28 xu zu/linkQ 28 z z := div_le_div_of_nonneg_right hq hB0.le
      _ ≤ _ := div_le_div_of_nonneg_left hQ0.le hb0 hb
  have hxd : xl^2-1≤x^2-1 := by
    have h := pow_le_pow_left₀ (show 0≤xl by linarith) hx 2
    linarith
  have hxd0 : 0<xl^2-1 := by nlinarith [sq_nonneg (xl-1)]
  have hxd1 : 0<x^2-1 := hxd0.trans_le hxd
  have hzd : z^2-1≤zu^2-1 := by
    have h := pow_le_pow_left₀ (show 0≤z by linarith) hZ 2
    linarith
  have hzu0 : 0≤zu^2-1 := by nlinarith [sq_nonneg (zu-1)]
  have hzRatio : (z^2-1)/(x^2-1)≤(zu^2-1)/(xl^2-1) := by
    calc
      _ ≤ (zu^2-1)/(x^2-1) := div_le_div_of_nonneg_right hzd hxd1.le
      _ ≤ _ := div_le_div_of_nonneg_left hzu0 hxd0 hxd
  have hHRatio : (28^2-1:ℝ)/(x^2-1)≤(28^2-1:ℝ)/(xl^2-1) :=
    div_le_div_of_nonneg_left (by norm_num) hxd0 hxd
  have hqb0 : 0≤linkQ 28 x z/linkQ 28 z z := div_nonneg hq0.le hB0.le
  have hQb0 : 0≤linkQ 28 xu zu/linkQ 28 zl zl := div_nonneg hQ0.le hb0.le
  have hz2 : 0≤(z^2-1)/(x^2-1) := by
    apply div_nonneg _ hxd1.le
    nlinarith [sq_nonneg (z-1)]
  exact ⟨mul_le_mul hHRatio hqB hqb0 (div_nonneg (by norm_num) hxd0.le),
    mul_le_mul hzRatio hqB hqb0 (div_nonneg hzu0 hxd0.le),
    mul_le_mul hzRatio (pow_le_pow_left₀ hqb0 hqB 2)
      (sq_nonneg _) (div_nonneg hzu0 hxd0.le)⟩

/-- Angle error measured from the actual flat endpoint of its role. -/
def roleError (v : Fin 6→ℝ) (w i : Fin 6) : ℝ :=
  if wideRole w i then Real.pi-slotAngle v i else slotAngle v i

/-- The uniform genuine collar control is the geometric input derived
by the separate compact interval proof: selected positive errors are
tunable, and all other errors have the indicated amplification. -/
def GenuineCollarControl (E : ℝ) : Prop :=
  ∀ (x : ℝ), 5≤x → x≤28 → ∀ (p : Fin 6) (wide : Bool) (u : ℝ),
    0<u → u≤E →
    ∃ (v : Fin 6→ℝ) (w : Fin 6), GenuinePacket v ∧ v p=x ∧
      (wideRole w p ↔ wide=true) ∧ roleError v w p=u ∧
        ∀ i, roleError v w i≤(if wide then (6/5:ℝ) else 15/4)*u

private theorem star_error_budget (n : ℕ) (hn : 5≤n) (E D : ℝ)
    (hE : 0<E) (hD : 0<D) (hDE : D≤E) (parentWide : Bool) :
    ∃ (k : ℕ) (a b : ℝ), k≤n ∧ 0<a ∧ a≤E ∧ 0<b ∧ b≤E ∧
      (6/5:ℝ)*a≤E ∧ (15/4:ℝ)*b≤E ∧
      ((if parentWide then Real.pi-D else D)+(k:ℝ)*(Real.pi-a)+((n:ℝ)-k)*b)
        =2*Real.pi := by
  have hnR : (5:ℝ)≤n := by exact_mod_cast hn
  cases parentWide
  · let a : ℝ := (D+E/20)/2
    let b : ℝ := E/(20*((n:ℝ)-2))
    have hbden : 0<20*((n:ℝ)-2) := by linarith
    have hba : (20*((n:ℝ)-2))*b=E := by
      exact mul_div_cancel₀ _ hbden.ne'
    have hb0 : 0<b := div_pos hE hbden
    have hbE : b≤E/60 := by
      dsimp [b]
      apply (div_le_iff₀ hbden).2
      nlinarith only [mul_nonneg hE.le (show 0≤(n:ℝ)-5 by linarith)]
    refine ⟨2,a,b,by omega,by dsimp [a]; linarith,by dsimp [a]; linarith,
      hb0,by linarith,by dsimp [a]; linarith,by linarith,?_⟩
    simp only [Bool.false_eq_true,if_false,Nat.cast_ofNat]
    dsimp [a]
    nlinarith only [hba]
  · let a : ℝ := E/20
    let b : ℝ := (D+E/20)/((n:ℝ)-1)
    have hbden : 0<(n:ℝ)-1 := by linarith
    have hba : ((n:ℝ)-1)*b=D+E/20 := by
      exact mul_div_cancel₀ _ hbden.ne'
    have hb0 : 0<b := div_pos (by linarith) hbden
    have hbE : b≤21*E/80 := by
      dsimp [b]
      apply (div_le_iff₀ hbden).2
      nlinarith only [hDE,mul_nonneg hE.le (show 0≤(n:ℝ)-5 by linarith)]
    refine ⟨1,a,b,by omega,by dsimp [a]; linarith,by dsimp [a]; linarith,
      hb0,by linarith,by dsimp [a]; linarith,by linarith,?_⟩
    simp only [if_true,Nat.cast_one]
    dsimp [a]
    nlinarith only [hba]

/-- Actual literal owner extension for genuine packets. The incoming
angle is within positive error E of its assigned wide/narrow role.
The exact geometric collar supplier implies a genuine packet on every
fresh cell, preserving the actual shared raw length, all inherited
errors still in (0,E], and the complete owner's angle sum exactly 2π.
Uniform collar existence and the infinite tree recursion remain written. -/
theorem actual_genuine_owner_error_extension (i j : ℕ) (r : List ℕ)
    (hm : (i,j,r)∈CFMPMixedSplice.orbitRows)
    (E D x : ℝ) (hE : 0<E) (hD : 0<D) (hDE : D≤E) (hx : 5≤x) (hX : x≤28)
    (parentWide : Bool) (slot : Fin (2*r.length-1)→Fin 6)
    (ctrl : GenuineCollarControl E) :
    ∃ (V : Fin (2*r.length-1)→Fin 6→ℝ) (W : Fin (2*r.length-1)→Fin 6),
      (∀ t, GenuinePacket (V t) ∧ V t (slot t)=x ∧
        ∀ p, 0<roleError (V t) (W t) p ∧ roleError (V t) (W t) p≤E) ∧
      ((if parentWide then Real.pi-D else D)+∑ t,slotAngle (V t) (slot t))=
        2*Real.pi := by
  classical
  let n := 2*r.length-1
  have hn : 5≤n := by
    have h : 6≤2*r.length := of_decide_eq_true (List.all_eq_true.mp
      CFMPMixedSplice.literalAllOwnersDegreeAtLeastSix (i,j,r) hm)
    dsimp [n]
    omega
  obtain ⟨k,a,b,hk,ha0,haE,hb0,hbE,haw,hbn,hbalance⟩ :=
    star_error_budget n hn E D hE hD hDE parentWide
  have hk' : k≤(Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq hk'
  have hex (t : Fin n) :
      ∃ (v : Fin 6→ℝ) (w : Fin 6), GenuinePacket v ∧ v (slot t)=x ∧
        (∀ p, 0<roleError v w p ∧ roleError v w p≤E) ∧
        slotAngle v (slot t)=(if t∈A then Real.pi-a else b) := by
    by_cases ht : t∈A
    · obtain ⟨v,w,hg,hv,hr,he,hcap⟩ := ctrl x hx hX (slot t) true a ha0 haE
      refine ⟨v,w,hg,hv,?_,?_⟩
      · intro p
        refine ⟨?_,(hcap p).trans haw⟩
        unfold roleError
        split
        · exact sub_pos.mpr (hg.2.2 p).2
        · exact (hg.2.2 p).1
      · have hp : wideRole w (slot t) := hr.mpr rfl
        rw [roleError,if_pos hp] at he
        simp [ht]
        linarith
    · obtain ⟨v,w,hg,hv,hr,he,hcap⟩ := ctrl x hx hX (slot t) false b hb0 hbE
      refine ⟨v,w,hg,hv,?_,?_⟩
      · intro p
        refine ⟨?_,(hcap p).trans hbn⟩
        unfold roleError
        split
        · exact sub_pos.mpr (hg.2.2 p).2
        · exact (hg.2.2 p).1
      · have hp : ¬wideRole w (slot t) := fun h=>by have := hr.mp h; simp at this
        rw [roleError,if_neg hp] at he
        simpa [ht] using he
  choose V W hg hv he ha using hex
  refine ⟨V,W,fun t=>⟨hg t,hv t,he t⟩,?_⟩
  change ((if parentWide then Real.pi-D else D)+∑ t : Fin n,slotAngle (V t) (slot t))=_
  simp_rw [ha]
  rw [Finset.sum_ite]
  have hA' : Finset.univ.filter (fun t : Fin n=>t∈A)=A := by ext t; simp
  have hB' : Finset.univ.filter (fun t : Fin n=>t∉A)=Finset.univ \ A := by ext t; simp
  rw [hA',hB',Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,hA,
    Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,Fintype.card_fin,
    hA,Nat.cast_sub hk]
  nlinarith only [hbalance]

#print axioms actual_wide_collar
#print axioms actual_narrow_collar
#print axioms actual_selected_sine_square
#print axioms actual_narrow_cofactor_ratios
#print axioms actual_narrow_cofactor_interval
#print axioms actual_genuine_owner_error_extension
end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPGenuineFullTurnCollar
