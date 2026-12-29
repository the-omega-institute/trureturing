/- GID: D5/S3/Quantum/Recovery/Projection/ReciprocalFourGauge
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ReciprocalFourGauge
   mirror-E: none(waiver:exact-finite-gauge-obstruction)
   anchors: [mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Positivity]
   utility: none
   digest: Reciprocal four-contact gauge product obstruction. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace D5.S3.Quantum.Recovery.Projection.ReciprocalFourGauge

/-- Exact absolute ratio relation from the two directed row routes, one at
the floor. This is a homogeneous form of C/t=max(h_i/h_j,h_j/h_i). -/
def FloorGain (t C x y : ℝ) : Prop :=
  (x ≤ y ∧ t*y=C*x) ∨ (y ≤ x ∧ t*x=C*y)

private theorem floorGain_symm {t C x y : ℝ} (h : FloorGain t C x y) :
    FloorGain t C y x := h.elim Or.inr Or.inl

/-- Convert actual directed moment mismatch and a one-sided floor to the
homogeneous absolute gauge relation. -/
theorem floorGain_of_routes (t C x y M N : ℝ)
    (hx : 0<x) (hy : 0<y) (ht : 0<t) (hC : t≤C)
    (hm : M*x=C*y) (hn : N*y=C*x) (hf : M=t ∨ N=t) :
    FloorGain t C x y := by
  rcases hf with hM | hN
  · rw [hM] at hm
    right
    refine ⟨?_,hm⟩
    have hcy := mul_le_mul_of_nonneg_right hC hy.le
    exact le_of_mul_le_mul_left (by linarith : t*y≤t*x) ht
  · rw [hN] at hn
    left
    refine ⟨?_,hn⟩
    have hcx := mul_le_mul_of_nonneg_right hC hx.le
    exact le_of_mul_le_mul_left (by linarith : t*x≤t*y) ht

private theorem oriented_gain {t C x y : ℝ} (hxy : x<y)
    (h : FloorGain t C x y) : t*y=C*x := by
  rcases h with h | h
  · exact h.2
  · exact False.elim ((not_le_of_gt hxy) h.1)

private theorem larger_gain {t C x y : ℝ} (hx : 0<x)
    (hy : 0<y) (_ht : 0<t) (hC : 1<C)
    (ht1 : t<1) (hxy : x≤y) (h : FloorGain t C x y) :
    x<y ∧ t*y=C*x := by
  have hlt : x<y := by
    by_contra hn
    have he : x=y := le_antisymm hxy (le_of_not_gt hn)
    subst y
    have htx := mul_lt_mul_of_pos_right ht1 hx
    have hcx := mul_lt_mul_of_pos_right hC hx
    rcases h with h | h <;> linarith [h.2]
  exact ⟨hlt,oriented_gain hlt h⟩

private theorem four_gain_ordered (t ab ad bc cd a b c d : ℝ)
    (ht : 0<t) (ht1 : t<1) (ha : 0<a) (hb : 0<b) (hc : 0<c) (_hd : 0<d)
    (hab1 : 1<ab) (had1 : ad<1) (hbc1 : bc<1)
    (hab : FloorGain t ab a b) (hac : FloorGain t 1 a c)
    (hbd : FloorGain t 1 b d) (had : FloorGain t ad a d)
    (hbc : FloorGain t bc b c) (hcd : FloorGain t cd c d)
    (horder : a≤b) : ab*cd=1 := by
  have hab' := larger_gain ha hb ht hab1 ht1 horder hab
  have htba : a<t*b := by
    have hp := mul_lt_mul_of_pos_right hab1 ha
    linarith [hab'.2]
  have hca : t*c=a := by
    rcases hac with h | h
    · linarith [h.2]
    · have hcb : c<b := lt_of_le_of_lt h.1 hab'.1
      have hbc' := oriented_gain hcb (floorGain_symm hbc)
      have hp := mul_lt_mul_of_pos_right hbc1 hc
      have hta := mul_lt_mul_of_pos_right ht1 ha
      linarith [hbc',h.2]
  have hdb : d=t*b := by
    rcases hbd with h | h
    · have had' := oriented_gain (lt_of_lt_of_le hab'.1 h.1) had
      have hp := mul_lt_mul_of_pos_right had1 ha
      linarith [h.2]
    · linarith [h.2]
  have had' := oriented_gain (by linarith : a<d) had
  have htd : t*d<a := by
    have hp := mul_lt_mul_of_pos_right had1 ha
    linarith
  have hdc : d<c := lt_of_mul_lt_mul_left (by linarith : t*d<t*c) ht.le
  have hcd' := oriented_gain hdc (floorGain_symm hcd)
  have hda : d=ab*a := by linarith [hab'.2]
  have hprod : (ab*cd-1)*a=0 := by
    calc
      _ = cd*d-a := by rw [hda]; ring
      _ = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · exact False.elim (ha.ne' h)

/-- A positive adjacent contact with orthogonal paired routes forces the
product of the two opposite edge C coefficients to be one. -/
theorem four_gain_product (t ab ad bc cd a b c d : ℝ)
    (ht : 0<t) (ht1 : t<1) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hab1 : 1<ab) (had1 : ad<1) (hbc1 : bc<1)
    (hab : FloorGain t ab a b) (hac : FloorGain t 1 a c)
    (hbd : FloorGain t 1 b d) (had : FloorGain t ad a d)
    (hbc : FloorGain t bc b c) (hcd : FloorGain t cd c d) :
    ab*cd=1 := by
  rcases le_total a b with h | h
  · exact four_gain_ordered t ab ad bc cd a b c d ht ht1 ha hb hc hd
      hab1 had1 hbc1 hab hac hbd had hbc hcd h
  · exact four_gain_ordered t ab bc ad cd b a d c ht ht1 hb ha hd hc
      hab1 hbc1 had1 (floorGain_symm hab) hbd hac hbc had (floorGain_symm hcd) h

/-- Both opposite adjacent four-gauge contacts are impossible when the
positive and negative magnitudes obey the reciprocal product identity. -/
theorem reciprocal_four_gain_obstruction
    (t x y X Y ad bc AD BC a b c d A B C D : ℝ)
    (ht : 0<t) (ht1 : t<1) (hx : 0<x) (hy : 0<y) (hX : 0<X) (hY : 0<Y)
    (hrec : x*X=y*Y)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hD : 0<D)
    (had1 : ad<1) (hbc1 : bc<1) (hAD1 : AD<1) (hBC1 : BC<1)
    (hab : FloorGain t (1+x) a b) (hac : FloorGain t 1 a c)
    (hbd : FloorGain t 1 b d) (had : FloorGain t ad a d)
    (hbc : FloorGain t bc b c) (hcd : FloorGain t (1-y) c d)
    (hAB : FloorGain t (1+X) A B) (hAC : FloorGain t 1 A C)
    (hBD : FloorGain t 1 B D) (hAD : FloorGain t AD A D)
    (hBC : FloorGain t BC B C) (hCD : FloorGain t (1-Y) C D) : False := by
  have hp := four_gain_product t (1+x) ad bc (1-y) a b c d
    ht ht1 ha hb hc hd (by linarith) had1 hbc1 hab hac hbd had hbc hcd
  have hP := four_gain_product t (1+X) AD BC (1-Y) A B C D
    ht ht1 hA hB hC hD (by linarith) hAD1 hBC1 hAB hAC hBD hAD hBC hCD
  have hxy : y<x := by nlinarith only [hp,mul_pos hx hy]
  have hXY : Y<X := by nlinarith only [hP,mul_pos hX hY]
  have hprod : y*Y<x*X := lt_trans (mul_lt_mul_of_pos_left hXY hy)
    (mul_lt_mul_of_pos_right hxy hX)
  exact (ne_of_lt hprod) hrec.symm

/-- Four selected labels of a true contact. The directed route identity is
the exact product-gauge mismatch; at least one route of each distinct
pair is at the common floor. -/
structure FourContactChart (t : ℝ) where
  h : Fin 4 → ℝ
  S : Fin 4 → Fin 4 → ℝ
  M : Fin 4 → Fin 4 → ℝ
  positive : ∀ i, 0<h i
  symmetric : ∀ i j, S i j=S j i
  floor : ∀ i j, i≠j → t≤S i j
  mismatch : ∀ i j, M i j*h i=S i j*h j
  routeFloor : ∀ i j, i≠j → M i j=t ∨ M j i=t

private theorem chart_gain {t : ℝ} (q : FourContactChart t) (ht : 0<t)
    (i j : Fin 4) (hij : i≠j) :
    FloorGain t (q.S i j) (q.h i) (q.h j) := by
  apply floorGain_of_routes t (q.S i j) (q.h i) (q.h j) (q.M i j) (q.M j i)
    (q.positive i) (q.positive j) ht (q.floor i j hij) (q.mismatch i j)
  · rw [q.symmetric i j]
    exact q.mismatch j i
  · exact q.routeFloor i j hij

/-- Two opposite selected four-contact charts with actual route-floor and
mismatch data cannot coexist under reciprocal magnitudes. -/
theorem reciprocal_charts_impossible (t x y X Y : ℝ) (q r : FourContactChart t)
    (ht : 0<t) (ht1 : t<1) (hx : 0<x) (hy : 0<y) (hX : 0<X) (hY : 0<Y)
    (hrec : x*X=y*Y)
    (hab : q.S 0 1=1+x) (hac : q.S 0 2=1)
    (hbd : q.S 1 3=1) (had : q.S 0 3<1)
    (hbc : q.S 1 2<1) (hcd : q.S 2 3=1-y)
    (hAB : r.S 0 1=1+X) (hAC : r.S 0 2=1)
    (hBD : r.S 1 3=1) (hAD : r.S 0 3<1)
    (hBC : r.S 1 2<1) (hCD : r.S 2 3=1-Y) : False := by
  have g01 := chart_gain q ht 0 1 (by decide)
  have g02 := chart_gain q ht 0 2 (by decide)
  have g13 := chart_gain q ht 1 3 (by decide)
  have g03 := chart_gain q ht 0 3 (by decide)
  have g12 := chart_gain q ht 1 2 (by decide)
  have g23 := chart_gain q ht 2 3 (by decide)
  have G01 := chart_gain r ht 0 1 (by decide)
  have G02 := chart_gain r ht 0 2 (by decide)
  have G13 := chart_gain r ht 1 3 (by decide)
  have G03 := chart_gain r ht 0 3 (by decide)
  have G12 := chart_gain r ht 1 2 (by decide)
  have G23 := chart_gain r ht 2 3 (by decide)
  rw [hab] at g01
  rw [hac] at g02
  rw [hbd] at g13
  rw [hcd] at g23
  rw [hAB] at G01
  rw [hAC] at G02
  rw [hBD] at G13
  rw [hCD] at G23
  exact reciprocal_four_gain_obstruction t x y X Y (q.S 0 3) (q.S 1 2)
    (r.S 0 3) (r.S 1 2) (q.h 0) (q.h 1) (q.h 2) (q.h 3)
    (r.h 0) (r.h 1) (r.h 2) (r.h 3) ht ht1 hx hy hX hY hrec
    (q.positive 0) (q.positive 1) (q.positive 2) (q.positive 3)
    (r.positive 0) (r.positive 1) (r.positive 2) (r.positive 3)
    had hbc hAD hBC g01 g02 g13 g03 g12 g23 G01 G02 G13 G03 G12 G23

/-- Literal signed feature coefficients for the two orthobases in opposite
selected contacts. No assumptions on the branch ranks enter the internal
four-contact contradiction. Forced selection of these contacts is the
written geometric reduction. -/
theorem orthobases_charts_impossible
    (t delta cosine sine PA QA PB QB PC QC PD QD : ℝ) (q r : FourContactChart t)
    (ht : 0<t) (ht1 : t<1) (hcos : 0<cosine) (hsin : 0<sine)
    (hPA : 0<PA) (hQA : 0<QA) (hPB : 0<PB) (hQB : 0<QB)
    (hPC : 0<PC) (hQC : 0<QC) (hPD : 0<PD) (hQD : 0<QD)
    (hArec : PA*QA=delta) (hBrec : PB*QB=delta)
    (hCrec : PC*QC=delta) (hDrec : PD*QD=delta)
    (hab : q.S 0 1=1+PA*PB*cosine) (hac : q.S 0 2=1)
    (hbd : q.S 1 3=1) (had : q.S 0 3=1-PA*PD*sine)
    (hbc : q.S 1 2=1-PB*QC*sine) (hcd : q.S 2 3=1-QC*PD*cosine)
    (hAB : r.S 0 1=1+QA*QB*cosine) (hAC : r.S 0 2=1)
    (hBD : r.S 1 3=1) (hAD : r.S 0 3=1-QA*QD*sine)
    (hBC : r.S 1 2=1-QB*PC*sine) (hCD : r.S 2 3=1-PC*QD*cosine) :
    False := by
  have hrec : (PA*PB*cosine)*(QA*QB*cosine)=
      (QC*PD*cosine)*(PC*QD*cosine) := by
    calc
      _ = (PA*QA)*(PB*QB)*cosine^2 := by ring
      _ = delta*delta*cosine^2 := by rw [hArec,hBrec]
      _ = (PC*QC)*(PD*QD)*cosine^2 := by rw [hCrec,hDrec]
      _ = _ := by ring
  exact reciprocal_charts_impossible t (PA*PB*cosine) (QC*PD*cosine)
    (QA*QB*cosine) (PC*QD*cosine) q r ht ht1
    (by positivity) (by positivity) (by positivity) (by positivity) hrec
    hab hac hbd (by rw [had]; linarith only [mul_pos (mul_pos hPA hPD) hsin]) (by rw [hbc]; linarith only [mul_pos (mul_pos hPB hQC) hsin]) hcd
    hAB hAC hBD (by rw [hAD]; linarith only [mul_pos (mul_pos hQA hQD) hsin]) (by rw [hBC]; linarith only [mul_pos (mul_pos hQB hPC) hsin]) hCD

end D5.S3.Quantum.Recovery.Projection.ReciprocalFourGauge
