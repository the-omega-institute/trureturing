/- GID: D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle
   mirror-E: none(waiver:finite-ordered-route-identities)
   anchors: []
   utility: none
   digest: Exact ordered true co-contact triangle product and sign restrictions. -/
import D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle

open D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder


private theorem priced_ordered_product
    {t A B C U V W a b c : ℝ} (ht : 0<t)
    (qAB : PricedContact t A U V a b)
    (qBC : PricedContact t B V W b c)
    (qAC : PricedContact t C U W a c)
    (hUV : V≤U) (hVW : W≤V) : t*C=A*B := by
  have hab := price_gauge_order qAB ht hUV
  have hbc := price_gauge_order qBC ht hVW
  have hac := price_gauge_order qAC ht (le_trans hVW hUV)
  have he : (t*C)*a=(A*B)*a := calc
    _ = t*(t*c) := by rw [hac]; ring
    _ = B*(t*b) := by rw [hbc]; ring
    _ = _ := by rw [hab]; ring
  exact mul_right_cancel₀ qAB.hpos.ne' he

private def reversePriced {t C W V h j : ℝ} (q : PricedContact t C W V h j) :
    PricedContact t C V W j h where
  b := q.b
  L := q.L
  bpos := q.bpos
  Wpos := q.Vpos
  Vpos := q.Wpos
  hpos := q.jpos
  jpos := q.hpos
  floor := q.floor
  contact := by
    rcases q.contact with ⟨he,hg⟩ | ha | hb
    · exact Or.inl ⟨he,hg.symm⟩
    · exact Or.inr (Or.inr ha)
    · exact Or.inr (Or.inl hb)

/-- The actual literal routes on an ordered co-contact triangle yield
the exact outer symmetric coefficient product. -/
theorem ordered_route_product
    {t A B C U V W a b c : ℝ} (ht : 0<t)
    (qAB : LiteralPricedPair t A U V a b)
    (qBC : LiteralPricedPair t B V W b c)
    (qAC : LiteralPricedPair t C U W a c)
    (hUV : V≤U) (hVW : W≤V) : t*C=A*B := by
  exact priced_ordered_product ht (pricedContact_of_literal qAB ht)
    (pricedContact_of_literal qBC ht) (pricedContact_of_literal qAC ht) hUV hVW

/-- The actual ordered co-contact triangle has a dominating outer
coefficient, and two nonnegative inner dots force a positive outer dot. -/
theorem ordered_route_constraints
    {t A B C U V W a b c : ℝ} (ht : 0<t) (ht1 : t<1)
    (qAB : LiteralPricedPair t A U V a b)
    (qBC : LiteralPricedPair t B V W b c)
    (qAC : LiteralPricedPair t C U W a c)
    (hUV : V≤U) (hVW : W≤V) :
    A≤C ∧ B≤C ∧ (1≤A → 1≤B → 1<C) := by
  have he := ordered_route_product ht qAB qBC qAC hUV hVW
  have hA := lt_of_lt_of_le ht qAB.Cfloor
  have hB := lt_of_lt_of_le ht qBC.Cfloor
  have hAc : t*A≤t*C := calc
    _ ≤ B*A := mul_le_mul_of_nonneg_right qBC.Cfloor hA.le
    _ = _ := by rw [mul_comm B A,← he]
  have hBc : t*B≤t*C := calc
    _ ≤ A*B := mul_le_mul_of_nonneg_right qAB.Cfloor hB.le
    _ = _ := he.symm
  refine ⟨le_of_mul_le_mul_left hAc ht,le_of_mul_le_mul_left hBc ht,?_⟩
  intro ha hb
  have hp : 1≤A*B := by
    simpa using (mul_le_mul ha hb zero_le_one hA.le)
  by_contra hn
  have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hn) ht.le
  linarith [he]

/-- In a contact between two copies of one signed feature, any third
label has equal cross coefficients to the copies. Its price is strictly
between those of the copies and its coefficient satisfies the midpoint
identity. -/
theorem duplicate_cross_middle
    {t D X U V W a b c : ℝ} (ht : 0<t) (hD : t<D)
    (qAB : LiteralPricedPair t D U V a b)
    (qAC : LiteralPricedPair t X U W a c)
    (qBC : LiteralPricedPair t X V W b c)
    (hUV : V≤U) : V<W ∧ W<U ∧ t*D=X^2 ∧ t*c=X*a := by
  have qab := pricedContact_of_literal qAB ht
  have qac := pricedContact_of_literal qAC ht
  have qbc := pricedContact_of_literal qBC ht
  have hX : 0<X := lt_of_lt_of_le ht qAC.Cfloor
  have hwU : W<U := by
    by_contra hh
    have h := priced_ordered_product ht (reversePriced qac) qab (reversePriced qbc)
      (le_of_not_gt hh) hUV
    have he : t*X=D*X := by simpa [mul_comm] using h
    exact (ne_of_lt hD) (mul_right_cancel₀ hX.ne' he)
  have hVw : V<W := by
    by_contra hh
    have h := priced_ordered_product ht qab qbc qac hUV (le_of_not_gt hh)
    exact (ne_of_lt hD) (mul_right_cancel₀ hX.ne' h)
  have hp := priced_ordered_product ht qac (reversePriced qbc) qab hwU.le hVw.le
  exact ⟨hVw,hwU,(by simpa [pow_two] using hp),price_gauge_order qac ht hwU.le⟩

/-- Two co-supported labels with identical positive gauges have symmetric
coefficient exactly at the common floor, regardless of their prices. -/
theorem equal_gauge_floor
    {t C U V h : ℝ} (ht : 0<t)
    (q : LiteralPricedPair t C U V h h) : C=t := by
  have qp := pricedContact_of_literal q ht
  have he : t*h=C*h := by
    rcases le_total V U with hh | hh
    · exact price_gauge_order qp ht hh
    · exact price_gauge_order (reversePriced qp) ht hh
  exact (mul_right_cancel₀ q.hpos.ne' he).symm

/-- Any two other labels in an actual contact containing the duplicate
pair have the same cross coefficient and gauge. Their mutual coefficient
is exactly at the floor. -/
theorem duplicate_other_pair_floor
    {t D X Y Z U V W R a b c d : ℝ}
    (ht : 0<t) (hD : t<D)
    (qAB : LiteralPricedPair t D U V a b)
    (qAC : LiteralPricedPair t X U W a c)
    (qBC : LiteralPricedPair t X V W b c)
    (qAD : LiteralPricedPair t Y U R a d)
    (qBD : LiteralPricedPair t Y V R b d)
    (qCD : LiteralPricedPair t Z W R c d)
    (hUV : V≤U) : X=Y ∧ c=d ∧ Z=t := by
  have hc := duplicate_cross_middle ht hD qAB qAC qBC hUV
  have hd := duplicate_cross_middle ht hD qAB qAD qBD hUV
  have hX := lt_of_lt_of_le ht qAC.Cfloor
  have hY := lt_of_lt_of_le ht qAD.Cfloor
  have hp : (X-Y)*(X+Y)=0 := by nlinarith only [hc.2.2.1,hd.2.2.1]
  have hXY : X=Y := by
    rcases mul_eq_zero.mp hp with he | he
    · exact sub_eq_zero.mp he
    · exact False.elim ((ne_of_gt (add_pos hX hY)) he)
  have he : t*c=t*d := by rw [hc.2.2.2,hd.2.2.2,hXY]
  have hcd := mul_left_cancel₀ ht.ne' he
  refine ⟨hXY,hcd,?_⟩
  subst d
  exact equal_gauge_floor ht qCD

end D5.S3.Quantum.Recovery.Projection.OrderedGaugeTriangle
