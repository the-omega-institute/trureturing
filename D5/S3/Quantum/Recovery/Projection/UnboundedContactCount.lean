/- GID: D5/S3/Quantum/Recovery/Projection/UnboundedContactCount
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/UnboundedContactCount
   mirror-E: none(waiver:ordered-incidence-contact-count)
   anchors: []
   utility: none
   digest: Actual ordered incidence full gate, tight support at most two, and exact pair-cover lower. -/
import D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual
import Mathlib.Tactic
open scoped BigOperators
open IncidenceRecoveryCone
open D5.S3.Quantum.Recovery.Projection.PPTIncidenceDual
namespace D5.S3.Quantum.Recovery.Projection.UnboundedContactCount
noncomputable section
set_option autoImplicit false
variable {I : Type*} [Fintype I] [LinearOrder I]

def orderedM (t : ℝ) (i j : I) : ℝ := if i < j then 1/t else if j < i then t else 1
def orderedB (t : ℝ) (i j : I) : ℝ := orderedM t i j-t

def pairDefect (t : ℝ) (x y : I → ℝ) (i j : I) : ℝ :=
  if i < j then (y i*x j-t*y j*x i)^2/t
  else if j < i then (y j*x i-t*y i*x j)^2/t else 0

omit [Fintype I] in
theorem pair_identity (t : ℝ) (ht : t≠0) (x y : I → ℝ) (i j : I) :
  pairDefect t x y i j = orderedM t i j*(y i)^2*(x j)^2+
    orderedM t j i*(y j)^2*(x i)^2-2*(x i*y i)*(x j*y j) := by
  rcases lt_trichotomy i j with h|h|h
  · have hn : ¬ j < i := not_lt_of_ge h.le
    simp [pairDefect,orderedM,h,hn]
    field_simp
    ring
  · subst j
    simp [pairDefect,orderedM]
    ring
  · have hn : ¬ i < j := not_lt_of_ge h.le
    simp [pairDefect,orderedM,h,hn]
    field_simp
    ring

theorem ordered_quartic_identity (t : ℝ) (ht : t≠0) (x y : I → ℝ) :
  rowQuartic t (orderedB t) x y=(1/2:ℝ)*(∑ i,∑ j,pairDefect t x y i j) := by
  have hm (i j : I) : t+orderedB t i j=orderedM t i j := by unfold orderedB; ring
  rw [←shifted_product_energy]
  simp_rw [hm, pair_identity t ht,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  unfold momentEnergy prodN prodL
  have hswap : (∑ i,∑ j,orderedM t j i*(y j)^2*(x i)^2)=
      ∑ i,∑ j,orderedM t i j*(y i)^2*(x j)^2 := Finset.sum_comm
  rw [hswap]
  simp_rw [mul_assoc,←Finset.mul_sum]
  ring

omit [Fintype I] in
theorem pair_nonnegative (t : ℝ) (ht : 0<t) (x y : I → ℝ) (i j : I) :
    0≤pairDefect t x y i j := by
  unfold pairDefect
  split
  · exact div_nonneg (sq_nonneg _) ht.le
  · split
    · exact div_nonneg (sq_nonneg _) ht.le
    · norm_num

theorem ordered_actual_gate (t : ℝ) (ht : 0<t) :
    ∀ p q : I → ℝ,prob p → prob q → rowProbability t (orderedB t) p q := by
  apply (quartic_all_iff_probability _ _).1
  intro x y
  rw [ordered_quartic_identity t ht.ne']
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _=>pair_nonnegative t ht x y i j)

theorem tight_pair (t : ℝ) (ht : 0<t) (x y : I → ℝ)
    (hzero : rowQuartic t (orderedB t) x y=0) {i j : I} (hij : i < j) :
    y i*x j=t*y j*x i := by
  rw [ordered_quartic_identity t ht.ne'] at hzero
  have hz : (∑ i,∑ j,pairDefect t x y i j)=0 := by linarith
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _=>pair_nonnegative t ht x y i j)).1 hz i
      (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _=>pair_nonnegative t ht x y i j)).1 hi j (Finset.mem_univ j)
  simp [pairDefect,hij,ht.ne'] at hj
  exact sub_eq_zero.mp hj

theorem no_tight_triple (t : ℝ) (ht : 0<t) (ht1 : t < 1) (x y : I → ℝ)
    (hzero : rowQuartic t (orderedB t) x y=0)
    {i j k : I} (hij : i < j) (hjk : j < k)
    (hxi : 0<x i) (hxj : 0<x j) (hxk : 0<x k)
    (_hyi : 0<y i) (_hyj : 0<y j) (hyk : 0<y k) : False := by
  have a := tight_pair t ht x y hzero hij
  have b := tight_pair t ht x y hzero hjk
  have c := tight_pair t ht x y hzero (hij.trans hjk)
  have ha : y i/x i=t*(y j/x j) := by
    field_simp [hxi.ne',hxj.ne']
    linarith
  have hb : y j/x j=t*(y k/x k) := by
    field_simp [hxj.ne',hxk.ne']
    linarith
  have hc : y i/x i=t*(y k/x k) := by
    field_simp [hxi.ne',hxk.ne']
    linarith
  rw [ha,hb] at hc
  have hp : 0<y k/x k := div_pos hyk hxk
  nlinarith [mul_pos ht (mul_pos (sub_pos.mpr ht1) hp)]

def contactSupport (x y : I → ℝ) : Finset I :=
  Finset.univ.filter fun i=>0<x i ∧ 0<y i

theorem tight_support_card (t : ℝ) (ht : 0<t) (ht1 : t < 1) (x y : I → ℝ)
    (hzero : rowQuartic t (orderedB t) x y=0) : (contactSupport x y).card≤2 := by
  classical
  by_cases hn : (contactSupport x y).Nonempty
  · let i := (contactSupport x y).min' hn
    let k := (contactSupport x y).max' hn
    have hi : i∈contactSupport x y := Finset.min'_mem _ _
    have hk : k∈contactSupport x y := Finset.max'_mem _ _
    have hsub : contactSupport x y⊆{i,k} := by
      intro j hj
      have hij : i≤j := Finset.min'_le _ _ hj
      have hjk : j≤k := Finset.le_max' _ _ hj
      by_cases hji : j=i
      · simp [hji]
      by_cases hjk' : j=k
      · simp [hjk']
      have h1 : i < j := lt_of_le_of_ne hij (Ne.symm hji)
      have h2 : j < k := lt_of_le_of_ne hjk hjk'
      have ai : 0<x i ∧ 0<y i := (Finset.mem_filter.mp hi).2
      have aj : 0<x j ∧ 0<y j := (Finset.mem_filter.mp hj).2
      have ak : 0<x k ∧ 0<y k := (Finset.mem_filter.mp hk).2
      exact False.elim (no_tight_triple t ht ht1 x y hzero h1 h2 ai.1 aj.1 ak.1 ai.2 aj.2 ak.2)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

theorem pair_cover_lower {A : Type*} [Fintype A] (S : A → Finset I)
    (hs : ∀ a,(S a).card≤2)
    (hcover : ∀ i j : I,i≠j → ∃ a,i∈S a ∧ j∈S a) :
    (Fintype.card I).choose 2≤Fintype.card A := by
  classical
  have hsub : (Finset.univ : Finset I).powersetCard 2 ⊆ (Finset.univ : Finset A).image S := by
    intro u hu
    have hc : u.card=2 := (Finset.mem_powersetCard.mp hu).2
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
    obtain ⟨a,hi,hj⟩ := hcover i j hij
    have hh : ({i,j}:Finset I)⊆S a := by simp [Finset.insert_subset_iff,hi,hj]
    have he : ({i,j}:Finset I)=S a := Finset.eq_of_subset_of_card_le hh (by simpa [hij] using hs a)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ a,he.symm⟩
  calc
    (Fintype.card I).choose 2 = ((Finset.univ : Finset I).powersetCard 2).card := by simp
    _ ≤ ((Finset.univ : Finset A).image S).card := Finset.card_le_card hsub
    _ ≤ Fintype.card A := by simpa using Finset.card_image_le (s := (Finset.univ : Finset A)) (f := S)

theorem tight_cover_lower {A : Type*} [Fintype A] (t : ℝ) (ht : 0<t) (ht1 : t < 1)
    (x y : A → I → ℝ) (hz : ∀ a,rowQuartic t (orderedB t) (x a) (y a)=0)
    (hcover : ∀ i j : I,i≠j → ∃ a,0<x a i ∧ 0<y a i ∧ 0<x a j ∧ 0<y a j) :
    (Fintype.card I).choose 2≤Fintype.card A := by
  apply pair_cover_lower (fun a=>contactSupport (x a) (y a))
  · intro a; exact tight_support_card t ht ht1 _ _ (hz a)
  · intro i j hij
    obtain ⟨a,hxi,hyi,hxj,hyj⟩ := hcover i j hij
    exact ⟨a,by simp [contactSupport,hxi,hyi],by simp [contactSupport,hxj,hyj]⟩
theorem tight_common_support (t : ℝ) (ht : 0<t) (x y : I → ℝ)
    (hx : ∀ i,0≤x i) (hy : ∀ i,0≤y i)
    (hxpos : ∃ i,0<x i) (hypos : ∃ i,0<y i)
    (hzero : rowQuartic t (orderedB t) x y=0) :
    ∀ i, 0<x i ↔ 0<y i := by
  intro i
  constructor
  · intro hxi
    by_contra hn
    have hyi : y i=0 := le_antisymm (le_of_not_gt hn) (hy i)
    obtain ⟨j,hj⟩ := hypos
    rcases lt_trichotomy i j with h|h|h
    · have he := tight_pair t ht x y hzero h
      rw [hyi,zero_mul] at he
      exact (mul_pos (mul_pos ht hj) hxi).ne' he.symm
    · subst j
      linarith
    · have he := tight_pair t ht x y hzero h
      rw [hyi,mul_zero,zero_mul] at he
      exact (mul_pos hj hxi).ne' he
  · intro hyi
    by_contra hn
    have hxi : x i=0 := le_antisymm (le_of_not_gt hn) (hx i)
    obtain ⟨j,hj⟩ := hxpos
    rcases lt_trichotomy i j with h|h|h
    · have he := tight_pair t ht x y hzero h
      rw [hxi,mul_zero] at he
      exact (mul_pos hyi hj).ne' he
    · subst j
      linarith
    · have he := tight_pair t ht x y hzero h
      rw [hxi,mul_zero] at he
      exact (mul_pos (mul_pos ht hyi) hj).ne' he.symm

theorem positive_moment_pair_cover {A : Type*} [Fintype A] (t : ℝ) (ht : 0<t)
    (x y : A → I → ℝ)
    (hx : ∀ a i,0≤x a i) (hy : ∀ a i,0≤y a i)
    (hxp : ∀ a,∃ i,0<x a i) (hyp : ∀ a,∃ i,0<y a i)
    (hz : ∀ a,rowQuartic t (orderedB t) (x a) (y a)=0)
    {i j : I} (hsum : 0<∑ a,prodN (x a) (y a) i j) :
    ∃ a,0<x a i ∧ 0<y a i ∧ 0<x a j ∧ 0<y a j := by
  have ha : ∃ a,0<prodN (x a) (y a) i j := by
    by_contra hh
    push Not at hh
    exact (not_le_of_gt hsum) (Finset.sum_nonpos fun a _=>hh a)
  obtain ⟨a,ha⟩ := ha
  unfold prodN at ha
  have hyi : 0<y a i := by
    by_contra hh
    have h0 : y a i=0 := le_antisymm (le_of_not_gt hh) (hy a i)
    rw [h0] at ha
    norm_num at ha
  have hxj : 0<x a j := by
    by_contra hh
    have h0 : x a j=0 := le_antisymm (le_of_not_gt hh) (hx a j)
    rw [h0] at ha
    norm_num at ha
  have he := tight_common_support t ht (x a) (y a) (hx a) (hy a) (hxp a) (hyp a) (hz a)
  exact ⟨a,(he i).2 hyi,hyi,hxj,(he j).1 hxj⟩


theorem positive_price_pair_cover {A : Type*} [Fintype A] (t : ℝ) (ht : 0<t)
    (x y : A → I → ℝ) (π n : I → ℝ) (hn : ∀ i,0<n i)
    (hx : ∀ a i,0≤x a i) (hy : ∀ a i,0≤y a i)
    (hxp : ∀ a,∃ i,0<x a i) (hyp : ∀ a,∃ i,0<y a i)
    (hz : ∀ a,rowQuartic t (orderedB t) (x a) (y a)=0)
    (hprice : ∀ i j,i < j → (∑ a,prodN (x a) (y a) i j)=π j*n i)
    {i j : I} (hij : i < j) (hp : 0<π j) :
    ∃ a,0<x a i ∧ 0<y a i ∧ 0<x a j ∧ 0<y a j := by
  have hsum : 0<∑ a,prodN (x a) (y a) i j := by
    rw [hprice i j hij]
    exact mul_pos hp (hn i)
  exact positive_moment_pair_cover t ht x y hx hy hxp hyp hz hsum

omit [Fintype I] [LinearOrder I] in
theorem priced_pair_forces_price {A : Type*} [Fintype A] (x y : A → I → ℝ)
    (π n : I → ℝ) (hn : ∀ i,0<n i)
    (hdiag : ∀ i,(∑ a,prodN (x a) (y a) i i)≤π i*n i)
    {i : I} (hc : ∃ a,0<x a i ∧ 0<y a i) : 0<π i := by
  obtain ⟨a,hx,hy⟩ := hc
  have hv : 0<prodN (x a) (y a) i i := by unfold prodN; positivity
  have hnon : ∀ b∈(Finset.univ : Finset A),0≤prodN (x b) (y b) i i := by
    intro b _; unfold prodN; positivity
  have hle : prodN (x a) (y a) i i≤∑ a,prodN (x a) (y a) i i :=
    Finset.single_le_sum hnon (Finset.mem_univ a)
  have hp : 0<π i*n i := hv.trans_le (hle.trans (hdiag i))
  exact pos_of_mul_pos_left hp (hn i).le

omit [Fintype I] in
theorem opposite_price_propagation (π : I → ℝ) (hseed : ∃ i,0<π i)
    (hforward : ∀ i j,i < j → 0<π j → 0<π i)
    (hreverse : ∀ i j,i < j → 0<π i → 0<π j) : ∀ i,0<π i := by
  obtain ⟨j,hj⟩ := hseed
  intro i
  rcases lt_trichotomy i j with h|h|h
  · exact hforward i j h hj
  · simpa [h] using hj
  · exact hreverse j i h hj

theorem all_positive_price_contact_lower {A : Type*} [Fintype A] (t : ℝ)
    (ht : 0<t) (ht1 : t < 1)
    (x y : A → I → ℝ) (π n : I → ℝ) (hn : ∀ i,0<n i)
    (hx : ∀ a i,0≤x a i) (hy : ∀ a i,0≤y a i)
    (hxp : ∀ a,∃ i,0<x a i) (hyp : ∀ a,∃ i,0<y a i)
    (hz : ∀ a,rowQuartic t (orderedB t) (x a) (y a)=0)
    (hprice : ∀ i j,i < j → (∑ a,prodN (x a) (y a) i j)=π j*n i)
    (hπ : ∀ i,0<π i) : (Fintype.card I).choose 2≤Fintype.card A := by
  apply tight_cover_lower t ht ht1 x y hz
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact positive_price_pair_cover t ht x y π n hn hx hy hxp hyp hz hprice h (hπ j)
  · obtain ⟨a,hxj,hyj,hxi,hyi⟩ :=
      positive_price_pair_cover t ht x y π n hn hx hy hxp hyp hz hprice h (hπ i)
    exact ⟨a,hxi,hyi,hxj,hyj⟩

theorem reversed_order_identity (t : ℝ) (x y : I → ℝ) :
    rowQuartic t (fun i j=>orderedB t j i) x y =
      rowQuartic t (orderedB t) y x := by
  unfold rowQuartic
  have hswap : (∑ l,∑ i,orderedB t i l*(x i)^2*(y l)^2)=
      ∑ l,∑ i,orderedB t l i*(x l)^2*(y i)^2 := Finset.sum_comm
  rw [hswap]
  simp_rw [mul_comm (x _) (y _)]
  have h : (∑ l,∑ i,orderedB t l i*x l^2*y i^2)=
      ∑ l,∑ i,orderedB t l i*y i^2*x l^2 := by
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring

/-- The second row is expressed in reversed amplitude orientation, so its
upper product moment carries the price of its first (physical destination)
index, while its own moment remains unchanged. -/
theorem opposite_rows_contact_lower {A B : Type*} [Fintype A] [Fintype B]
    (t : ℝ) (ht : 0<t) (ht1 : t < 1)
    (xA yA : A → I → ℝ) (xB yB : B → I → ℝ) (π nA nB : I → ℝ)
    (hnA : ∀ i,0<nA i) (hnB : ∀ i,0<nB i)
    (hxA : ∀ a i,0≤xA a i) (hyA : ∀ a i,0≤yA a i)
    (hxB : ∀ a i,0≤xB a i) (hyB : ∀ a i,0≤yB a i)
    (hxpA : ∀ a,∃ i,0<xA a i) (hypA : ∀ a,∃ i,0<yA a i)
    (hxpB : ∀ a,∃ i,0<xB a i) (hypB : ∀ a,∃ i,0<yB a i)
    (hzA : ∀ a,rowQuartic t (orderedB t) (xA a) (yA a)=0)
    (hzB : ∀ a,rowQuartic t (orderedB t) (xB a) (yB a)=0)
    (hpriceA : ∀ i j,i < j→(∑ a,prodN (xA a) (yA a) i j)=π j*nA i)
    (hpriceB : ∀ i j,i < j→(∑ a,prodN (xB a) (yB a) i j)=π i*nB j)
    (hdiagA : ∀ i,(∑ a,prodN (xA a) (yA a) i i)≤π i*nA i)
    (hdiagB : ∀ i,(∑ a,prodN (xB a) (yB a) i i)≤π i*nB i)
    (hseed : ∃ i,0<π i) :
    (∀ i,0<π i) ∧ (Fintype.card I).choose 2≤Fintype.card A ∧
      (Fintype.card I).choose 2≤Fintype.card B := by
  have hf : ∀ i j,i < j→0<π j→0<π i := by
    intro i j hij hp
    obtain ⟨a,hxi,hyi,hxj,hyj⟩ := positive_price_pair_cover t ht xA yA π nA hnA
      hxA hyA hxpA hypA hzA hpriceA hij hp
    exact priced_pair_forces_price xA yA π nA hnA hdiagA ⟨a,hxi,hyi⟩
  have hr : ∀ i j,i < j→0<π i→0<π j := by
    intro i j hij hp
    have hsum : 0<∑ a,prodN (xB a) (yB a) i j := by
      rw [hpriceB i j hij]
      exact mul_pos hp (hnB j)
    obtain ⟨a,hxi,hyi,hxj,hyj⟩ := positive_moment_pair_cover t ht xB yB hxB hyB hxpB hypB hzB hsum
    exact priced_pair_forces_price xB yB π nB hnB hdiagB ⟨a,hxj,hyj⟩
  have hπ := opposite_price_propagation π hseed hf hr
  refine ⟨hπ,all_positive_price_contact_lower t ht ht1 xA yA π nA hnA hxA hyA hxpA hypA hzA hpriceA hπ,?_⟩
  apply tight_cover_lower t ht ht1 xB yB hzB
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · have hsum : 0<∑ a,prodN (xB a) (yB a) i j := by
      rw [hpriceB i j h]
      exact mul_pos (hπ i) (hnB j)
    exact positive_moment_pair_cover t ht xB yB hxB hyB hxpB hypB hzB hsum
  · have hsum : 0<∑ a,prodN (xB a) (yB a) j i := by
      rw [hpriceB j i h]
      exact mul_pos (hπ j) (hnB i)
    obtain ⟨a,hxj,hyj,hxi,hyi⟩ := positive_moment_pair_cover t ht xB yB hxB hyB hxpB hypB hzB hsum
    exact ⟨a,hxi,hyi,hxj,hyj⟩

end
end D5.S3.Quantum.Recovery.Projection.UnboundedContactCount

#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.pair_identity
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.ordered_quartic_identity
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.pair_nonnegative
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.ordered_actual_gate
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.tight_pair
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.no_tight_triple
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.tight_support_card
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.pair_cover_lower
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.tight_cover_lower
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.tight_common_support
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.positive_moment_pair_cover
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.positive_price_pair_cover
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.priced_pair_forces_price
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.opposite_price_propagation
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.all_positive_price_contact_lower
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.reversed_order_identity
#print axioms D5.S3.Quantum.Recovery.Projection.UnboundedContactCount.opposite_rows_contact_lower
