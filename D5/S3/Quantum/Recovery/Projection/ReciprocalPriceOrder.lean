/- GID: D5/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ReciprocalPriceOrder
   mirror-E: none(waiver:finite-price-order-contradiction)
   anchors: [mathlib/module/Mathlib.Data.Finset.Max, mathlib/module/Mathlib.Basic.Real.Basic, mathlib/module/Mathlib.Tactic.Linarith, mathlib/module/Mathlib.Tactic.Ring, mathlib/module/Mathlib.Tactic.Positivity]
   utility: none
   digest: Actual route price order and finite signed-class obstruction. -/
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder

/-- Selected co-contact with directed cleared moment bounds. The common
positive coefficient b is k*n_i*n_j in the actual row. -/
structure PricedContact (t C W V h j : ℝ) where
  b : ℝ
  L : ℝ
  bpos : 0<b
  Wpos : 0<W
  Vpos : 0<V
  hpos : 0<h
  jpos : 0<j
  floor : t≤C
  contact : (C=t ∧ h=j) ∨
    (t<C ∧ t*L=C*b*V ∧ C*L≤t*b*W ∧ t*j=C*h) ∨
    (t<C ∧ t*L=C*b*W ∧ C*L≤t*b*V ∧ t*h=C*j)

private theorem active_price_strict (t C b L W V : ℝ)
    (ht : 0<t) (hC : t<C) (hb : 0<b) (hV : 0<V)
    (hsat : t*L=C*b*V) (hcap : C*L≤t*b*W) : V<W := by
  have hp : b*(C^2*V)≤b*(t^2*W) := calc
    _ = C*(C*b*V) := by ring
    _ = t*(C*L) := by rw [← hsat]; ring
    _ ≤ t*(t*b*W) := mul_le_mul_of_nonneg_left hcap ht.le
    _ = _ := by ring
  have hh := le_of_mul_le_mul_left hp hb
  have hc2 : t^2<C^2 := by nlinarith only [ht,hC,mul_pos (sub_pos.mpr hC) (add_pos (lt_trans ht hC) ht)]
  have hstrict : t^2*V<t^2*W :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hc2 hV) hh
  exact lt_of_mul_lt_mul_left hstrict (sq_nonneg _)

/-- Actual one-sided route saturation and reverse cap yield strict price
order, with equality of gauges at the common floor. -/
theorem price_gauge_order {t C W V h j : ℝ} (q : PricedContact t C W V h j)
    (ht : 0<t) (hW : V≤W) : t*j=C*h := by
  rcases q.contact with ⟨rfl,he⟩ | ⟨_,_,_,he⟩ | ⟨hC,hsat,hcap,_⟩
  · rw [he]
  · exact he
  · exact False.elim ((not_lt_of_ge hW)
      (active_price_strict t C q.b q.L V W ht hC q.bpos q.Wpos hsat hcap))

private theorem upper_price_interval {t C W V h j : ℝ}
    (q : PricedContact t C W V h j) (ht : 0<t) (hW : V≤W) (hC : C≤1) :
    h≤j ∧ t*j≤h := by
  have he := price_gauge_order q ht hW
  have hl := mul_le_mul_of_nonneg_right q.floor q.hpos.le
  have hu := mul_le_mul_of_nonneg_right hC q.hpos.le
  exact ⟨le_of_mul_le_mul_left (by linarith : t*h≤t*j) ht, by linarith⟩

/-- The actual co-contact cannot have an upper-price common label whose
two dot coefficients are at most one while the mutual coefficient exceeds
one. All price comparisons allow ties. -/
theorem upper_price_contact_impossible
    {t A B C W U V h u v : ℝ}
    (qa : PricedContact t A W U h u)
    (qb : PricedContact t B W V h v)
    (qc : PricedContact t C U V u v)
    (ht : 0<t) (ht1 : t<1) (hU : U≤W) (hV : V≤W)
    (hA : A≤1) (hB : B≤1) (hC : 1<C) : False := by
  have ha := upper_price_interval qa ht hU hA
  have hb := upper_price_interval qb ht hV hB
  rcases qc.contact with ⟨he,_⟩ | ⟨_,_,_,he⟩ | ⟨_,_,_,he⟩
  · linarith
  · have hp := mul_lt_mul_of_pos_right hC qc.hpos
    linarith [ha.1,hb.2]
  · have hp := mul_lt_mul_of_pos_right hC qc.jpos
    linarith [hb.1,ha.2]



private def swapContact {t C W V h j : ℝ} (q : PricedContact t C W V h j) :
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

private theorem lower_price_contact_impossible
    {t A B C W U V h u v : ℝ}
    (qa : PricedContact t A W U h u)
    (qb : PricedContact t B W V h v)
    (qc : PricedContact t C U V u v)
    (ht : 0<t) (ht1 : t<1) (hU : W≤U) (hV : W≤V)
    (hA : A≤1) (hB : B≤1) (hC : 1<C) : False := by
  have ha := upper_price_interval (swapContact qa) ht hU hA
  have hb := upper_price_interval (swapContact qb) ht hV hB
  rcases qc.contact with ⟨he,_⟩ | ⟨_,_,_,he⟩ | ⟨_,_,_,he⟩
  · linarith
  · have hp := mul_lt_mul_of_pos_right hC qc.hpos
    have hl := mul_le_mul_of_nonneg_left hb.1 ht.le
    linarith [ha.2]
  · have hp := mul_lt_mul_of_pos_right hC qc.jpos
    have hl := mul_le_mul_of_nonneg_left ha.1 ht.le
    linarith [hb.2]

/-- The common nonpositive-dot label must have price strictly between
those of the co-supported positive-dot pair. -/
theorem contact_price_strict_between
    {t A B C W U V h u v : ℝ}
    (qa : PricedContact t A W U h u)
    (qb : PricedContact t B W V h v)
    (qc : PricedContact t C U V u v)
    (ht : 0<t) (ht1 : t<1)
    (hA : A≤1) (hB : B≤1) (hC : 1<C) :
    (U<W ∧ W<V) ∨ (V<W ∧ W<U) := by
  have hh : ¬(U≤W ∧ V≤W) := fun h =>
    upper_price_contact_impossible qa qb qc ht ht1 h.1 h.2 hA hB hC
  have hl : ¬(W≤U ∧ W≤V) := fun h =>
    lower_price_contact_impossible qa qb qc ht ht1 h.1 h.2 hA hB hC
  rcases le_total U W with h | h
  · have hV : W<V := lt_of_not_ge (fun hv => hh ⟨h,hv⟩)
    have hU : U<W := lt_of_not_ge (fun hu => hl ⟨hu,hV.le⟩)
    exact Or.inl ⟨hU,hV⟩
  · have hV : V<W := lt_of_not_ge (fun hv => hl ⟨h,hv⟩)
    have hU : W<U := lt_of_not_ge (fun hu => hh ⟨hu,hV.le⟩)
    exact Or.inr ⟨hV,hU⟩

/-- Literal two directed routes and cleared actual cap data. Prices are
the branch-normalized dual prices, i.e. piI=nI*W, piJ=nJ*V. -/
structure LiteralPricedPair (t C W V h j : ℝ) where
  nI : ℝ
  nJ : ℝ
  k : ℝ
  piI : ℝ
  piJ : ℝ
  L : ℝ
  M : ℝ
  N : ℝ
  niPos : 0<nI
  njPos : 0<nJ
  kPos : 0<k
  Wpos : 0<W
  Vpos : 0<V
  hpos : 0<h
  jpos : 0<j
  priceI : piI=nI*W
  priceJ : piJ=nJ*V
  Cfloor : t≤C
  Mfloor : t≤M
  Nfloor : t≤N
  symmetricProduct : M*N=C^2
  oneFloor : M=t ∨ N=t
  mismatchM : M*h=C*j
  mismatchN : N*j=C*h
  capM : C*L≤M*k*nI*piJ
  capN : C*L≤N*k*nJ*piI
  saturateM : t<M → C*L=M*k*nI*piJ
  saturateN : t<N → C*L=N*k*nJ*piI

/-- Actual literal pair routes reduce to the homogeneous price chart. -/
def pricedContact_of_literal {t C W V h j : ℝ}
    (q : LiteralPricedPair t C W V h j) (ht : 0<t) :
    PricedContact t C W V h j where
  b := q.k*q.nI*q.nJ
  L := q.L
  bpos := mul_pos (mul_pos q.kPos q.niPos) q.njPos
  Wpos := q.Wpos
  Vpos := q.Vpos
  hpos := q.hpos
  jpos := q.jpos
  floor := q.Cfloor
  contact := by
    have hCp : 0<C := lt_of_lt_of_le ht q.Cfloor
    rcases eq_or_lt_of_le q.Cfloor with he | hc
    · left
      have hM : q.M=t := by
        rcases q.oneFloor with hm | hn
        · exact hm
        · have hp := q.symmetricProduct
          rw [hn] at hp
          have hsq : C^2=t^2 := congrArg (fun x : ℝ => x^2) he.symm
          have hEq : q.M*t=t*t := by nlinarith only [hp,hsq]
          exact mul_right_cancel₀ ht.ne' hEq
      have hh := q.mismatchM
      rw [hM,← he] at hh
      exact ⟨he.symm, (mul_left_cancel₀ ht.ne' hh)⟩
    · rcases q.oneFloor with hm | hn
      · right
        right
        have hN : t<q.N := by
          have hp := q.symmetricProduct
          rw [hm] at hp
          have hsq : t^2<C^2 := by nlinarith only [mul_pos (sub_pos.mpr hc) (add_pos hCp ht)]
          by_contra hn
          have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hn) ht.le
          nlinarith only [hp,hsq,hle]
        have hsat := q.saturateN hN
        rw [q.priceI] at hsat
        have hp := q.symmetricProduct
        rw [hm] at hp
        have hsat' : t*q.L=C*(q.k*q.nI*q.nJ)*W := by
          apply mul_left_cancel₀ hCp.ne'
          calc
            _ = t*(C*q.L) := by ring
            _ = (t*q.N)*(q.k*q.nJ*(q.nI*W)) := by rw [hsat]; ring
            _ = _ := by rw [hp]; ring
        have hcap := q.capM
        rw [hm,q.priceJ] at hcap
        have hcap' : C*q.L≤t*(q.k*q.nI*q.nJ)*V := by
          calc
            _ ≤ t*q.k*q.nI*(q.nJ*V) := hcap
            _ = _ := by ring
        have hmis := q.mismatchM
        rw [hm] at hmis
        exact ⟨hc,hsat',hcap',hmis⟩
      · right
        left
        have hM : t<q.M := by
          have hp := q.symmetricProduct
          rw [hn] at hp
          have hsq : t^2<C^2 := by nlinarith only [mul_pos (sub_pos.mpr hc) (add_pos hCp ht)]
          by_contra hm
          have hle := mul_le_mul_of_nonneg_right (le_of_not_gt hm) ht.le
          nlinarith only [hp,hsq,hle]
        have hsat := q.saturateM hM
        rw [q.priceJ] at hsat
        have hp := q.symmetricProduct
        rw [hn] at hp
        have hsat' : t*q.L=C*(q.k*q.nI*q.nJ)*V := by
          apply mul_left_cancel₀ hCp.ne'
          calc
            _ = t*(C*q.L) := by ring
            _ = (q.M*t)*(q.k*q.nI*(q.nJ*V)) := by rw [hsat]; ring
            _ = _ := by rw [hp]; ring
        have hcap := q.capN
        rw [hn,q.priceI] at hcap
        have hcap' : C*q.L≤t*(q.k*q.nI*q.nJ)*W := by
          calc
            _ ≤ t*q.k*q.nJ*(q.nI*W) := hcap
            _ = _ := by ring
        have hmis := q.mismatchN
        rw [hn] at hmis
        exact ⟨hc,hsat',hcap',hmis⟩

/-- A geometric forced triple, retaining actual price, gauge and directed
moment data. The signed angle argument supplying such triples is written
mathematics. -/
structure ForcedPriceTriple (t W U V : ℝ) where
  A : ℝ
  B : ℝ
  C : ℝ
  h : ℝ
  u : ℝ
  v : ℝ
  qa : LiteralPricedPair t A W U h u
  qb : LiteralPricedPair t B W V h v
  qc : LiteralPricedPair t C U V u v
  hA : A≤1
  hB : B≤1
  hC : 1<C

/-- A finite class assignment with the forced-triple property is
impossible: the class with maximal attained minimum price contradicts an
actual forced triple involving minima of its two prescribed classes. -/
theorem finite_class_price_obstruction {I S : Type*} [Fintype I] [Fintype S] [Nonempty S]
    (t : ℝ) (W : I → ℝ) (classOf : I → S)
    (ht : 0<t) (ht1 : t<1)
    (occupied : ∀ s, ∃ i, classOf i=s)
    (forced : ∀ s, ∃ U V : S, ∀ u v : I,
      classOf u=U → classOf v=V →
      ∃ a : I, classOf a=s ∧ Nonempty (ForcedPriceTriple t (W a) (W u) (W v))) :
    False := by
  classical
  have hmin : ∀ s : S, ∃ i : I, classOf i=s ∧
      ∀ j : I, classOf j=s → W i≤W j := by
    intro s
    let f := Finset.univ.filter (fun i => classOf i=s)
    have hne : f.Nonempty := by
      obtain ⟨i,hi⟩ := occupied s
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    obtain ⟨i,hi,hWi⟩ := Finset.exists_min_image f W hne
    refine ⟨i,(Finset.mem_filter.mp hi).2,?_⟩
    intro j hj
    exact hWi j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  choose pick hp hm using hmin
  obtain ⟨s,_,hs⟩ := Finset.exists_max_image (Finset.univ : Finset S)
    (fun s => W (pick s)) Finset.univ_nonempty
  obtain ⟨U,V,hf⟩ := forced s
  obtain ⟨a,ha,⟨q⟩⟩ := hf (pick U) (pick V) (hp U) (hp V)
  have hua : W (pick U)≤W a := le_trans (hs U (Finset.mem_univ _)) (hm s a ha)
  have hva : W (pick V)≤W a := le_trans (hs V (Finset.mem_univ _)) (hm s a ha)
  have hbetween := contact_price_strict_between (pricedContact_of_literal q.qa ht)
    (pricedContact_of_literal q.qb ht) (pricedContact_of_literal q.qc ht)
    ht ht1 q.hA q.hB q.hC
  rcases hbetween with h | h
  · exact (not_lt_of_ge hva) h.2
  · exact (not_lt_of_ge hua) h.2

end D5.S3.Quantum.Recovery.Projection.ReciprocalPriceOrder
