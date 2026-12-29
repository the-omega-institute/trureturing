/- GID: D5/S3/Quantum/Recovery/Projection/ReciprocalSideTail
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/ReciprocalSideTail
   mirror-E: none(waiver:reciprocal-side-tail-obstruction)
   anchors: []
   utility: none
   digest: Reciprocal side leading masses, geometric tail comparability and literal singleton sector cycle. -/
import D5.S3.Quantum.Recovery.Projection.CollapsingSectorMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
namespace D5.S3.Quantum.Recovery.Projection.ReciprocalSideTail
open scoped BigOperators
open D5.S3.Quantum.Recovery.Projection.CollapsingSectorMoments

private theorem geometric_tail_bound (g : ℕ → ℝ) (L : ℕ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hg : ∀ i, 0≤g i)
    (hstep : ∀ i<L, g (i+1)≤r*g i) :
    (∑ i ∈ Finset.range (L+1), g i)≤g 0/(1-r) := by
  have hsum : (∑ i ∈ Finset.range L, g (i+1))≤r*(∑ i ∈ Finset.range L, g i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi=>hstep i (Finset.mem_range.mp hi)
  have hmon : (∑ i ∈ Finset.range L, g i)≤∑ i ∈ Finset.range (L+1), g i := by
    rw [Finset.sum_range_succ]
    linarith only [hg L]
  have hmul := mul_le_mul_of_nonneg_left hmon hr
  have hident := Finset.sum_range_succ' g L
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  nlinarith only [hsum,hmul,hident]

private theorem subset_tail_bounds (g : ℕ → ℝ) (L : ℕ) (J : Finset ℕ) (r : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hg : ∀ i, 0≤g i)
    (hstep : ∀ i<L, g (i+1)≤r*g i)
    (hJ : J⊆Finset.range (L+1)) (h0 : 0∈J) :
    g 0≤∑ i∈J,g i ∧ (∑ i∈J,g i)≤g 0/(1-r) := by
  refine ⟨Finset.single_le_sum (fun i _=>hg i) h0,?_⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hJ (fun i _ _=>hg i))
    (geometric_tail_bound g L r hr hr1 hg hstep)

/-- Opposite side-axis totals obey the reciprocal magnitude balance.
If each sign's first label on that axis starts a contracting finite
tail, its two leading masses differ by at most rho/(1-r), even with
arbitrary intervening other-axis labels and same-ray copies. -/
theorem reciprocal_axis_leads_comparable
    (g h : ℕ→ℝ) (Lg Lh : ℕ) (Jg Jh : Finset ℕ)
    (r rho P Q : ℝ)
    (hr : 0≤r) (hr1 : r<1) (hP : 0<P) (hQ : 0<Q)
    (hPQ : Q≤rho*P) (hQP : P≤rho*Q)
    (hg : ∀ i, 0≤g i) (hh : ∀ i, 0≤h i)
    (hstepg : ∀ i<Lg, g (i+1)≤r*g i)
    (hsteph : ∀ i<Lh, h (i+1)≤r*h i)
    (hJg : Jg⊆Finset.range (Lg+1)) (hJh : Jh⊆Finset.range (Lh+1))
    (h0g : 0∈Jg) (h0h : 0∈Jh)
    (hbal : P*(∑ i∈Jg,g i)=Q*(∑ i∈Jh,h i)) :
    g 0≤(rho/(1-r))*h 0 ∧ h 0≤(rho/(1-r))*g 0 := by
  have hρ : 0<rho := by
    by_contra hn
    have hc := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hP.le
    linarith only [hPQ,hQ,hc]
  obtain ⟨hg0,hgb⟩ := subset_tail_bounds g Lg Jg r hr hr1 hg hstepg hJg h0g
  obtain ⟨hh0,hhb⟩ := subset_tail_bounds h Lh Jh r hr hr1 hh hsteph hJh h0h
  have hgs : 0≤∑ i∈Jg,g i := Finset.sum_nonneg fun i _=>hg i
  have hhs : 0≤∑ i∈Jh,h i := Finset.sum_nonneg fun i _=>hh i
  have h1 : (∑ i∈Jg,g i)≤rho*(∑ i∈Jh,h i) := by
    apply le_of_mul_le_mul_left _ hP
    calc
      _ = Q*(∑ i∈Jh,h i) := hbal
      _ ≤ (rho*P)*(∑ i∈Jh,h i) := mul_le_mul_of_nonneg_right hPQ hhs
      _ = _ := by ring
  have h2 : (∑ i∈Jh,h i)≤rho*(∑ i∈Jg,g i) := by
    apply le_of_mul_le_mul_left _ hQ
    calc
      _ = P*(∑ i∈Jg,g i) := hbal.symm
      _ ≤ (rho*Q)*(∑ i∈Jg,g i) := mul_le_mul_of_nonneg_right hQP hgs
      _ = _ := by ring
  constructor
  · calc
      _ ≤ _ := hg0
      _ ≤ _ := h1
      _ ≤ rho*(h 0/(1-r)) := mul_le_mul_of_nonneg_left hhb hρ.le
      _ = _ := by ring
  · calc
      _ ≤ _ := hh0
      _ ≤ _ := h2
      _ ≤ rho*(g 0/(1-r)) := mul_le_mul_of_nonneg_left hgb hρ.le
      _ = _ := by ring

/-- Reciprocal-comparable positive leaders cannot reverse their order
across the two sign lists when both lists contract more strongly than
the squared reciprocal comparison factor. -/
theorem reciprocal_lead_order_not_reversed (r K a b A B : ℝ)
    (hr : 0≤r) (hK : 0<K) (ha : 0<a)
    (hKa : a≤K*A) (hKb : B≤K*b)
    (horder : b≤r*a) (hreverse : A≤r*B)
    (hstrong : r^2*K^2<1) : False := by
  have h1 : a≤K*r*B := calc
    _ ≤ K*A := hKa
    _ ≤ K*(r*B) := mul_le_mul_of_nonneg_left hreverse hK.le
    _ = _ := by ring
  have h2 : B≤K*r*a := calc
    _ ≤ K*b := hKb
    _ ≤ K*(r*a) := mul_le_mul_of_nonneg_left horder hK.le
    _ = _ := by ring
  have hn : 0≤K*r := mul_nonneg hK.le hr
  have h3 : a≤(K*r)^2*a := calc
    _ ≤ K*r*B := h1
    _ ≤ K*r*(K*r*a) := mul_le_mul_of_nonneg_left h2 hn
    _ = _ := by ring
  have hlt : (K*r)^2*a<a := by
    have he : (K*r)^2<1 := by
      calc
        _=r^2*K^2 := by ring
        _<1 := hstrong
    simpa using mul_lt_mul_of_pos_right he ha
  exact (not_lt_of_ge h3) hlt

/-- Actual singleton-target sector of a selected endpoint pair. All
three routes refer to the same finite law and global price and branch
data. It is used only after the true selected-atom support and sector
bound have been supplied by geometry. -/
structure SingletonSector {I Ω : Type*} [Fintype Ω]
    (t k r cmax : ℝ) (n pi : I→ℝ) (C : I→I→ℝ) (z : Ω→I→ℝ)
    (a b i : I) where
  qa : LawMomentRoute t k n pi z a b (C a b)
  qi : LawMomentRoute t k n pi z i b (C i b)
  qj : LawMomentRoute t k n pi z a i (C a i)
  hC : t<C a b
  hCi : t<C i b
  hCj : t<C a i
  hW : pi b/n b≤pi a/n a
  hWi : pi b/n b≤pi i/n i
  hWj : pi i/n i≤pi a/n a
  hAB : 1≤C a b
  hIB : C i b≤cmax
  hAI : C a i≤cmax
  hna : 0<n a
  hpb : 0<pi b
  hni : 0≤n i
  hpi : 0≤pi i
  hbound : ∀ o,0<z o a*z o b → z o a+z o b≤r*z o i

private theorem singleton_weights {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    {t k r cmax : ℝ} {n pi : I→ℝ} {C : I→I→ℝ} {z : Ω→I→ℝ}
    {a b i : I} (q : SingletonSector t k r cmax n pi C z a b i)
    (ht : 0<t) (hk : 0<k) (hr : 0≤r) (hz : ∀ o j,0≤z o j) :
    n a≤(r*cmax)*n i ∧ pi b≤(r*cmax)*pi i := by
  have he := literal_sector_budget t k r n pi C z a b ({i}:Finset I) (fun _=>i)
    q.qa (fun j hj=>by obtain rfl:=Finset.mem_singleton.mp hj; exact q.qi)
    (fun j hj=>by obtain rfl:=Finset.mem_singleton.mp hj; exact q.qj)
    ht hk q.hna q.hpb hr q.hC q.hW
    (fun j hj=>by obtain rfl:=Finset.mem_singleton.mp hj; exact ⟨q.hCi,q.hCj⟩)
    (fun j hj=>by obtain rfl:=Finset.mem_singleton.mp hj; exact ⟨q.hWi,q.hWj⟩)
    hz (fun o ho=>⟨Finset.mem_singleton.mpr rfl,q.hbound o ho⟩)
  simp only [Finset.sum_singleton] at he
  constructor
  · calc
      _ = n a*1 := by ring
      _ ≤ n a*C a b := mul_le_mul_of_nonneg_left q.hAB q.hna.le
      _ ≤ r*(n i*C i b) := he.1
      _ ≤ r*(n i*cmax) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q.hIB q.hni) hr
      _ = _ := by ring
  · calc
      _ = pi b*1 := by ring
      _ ≤ pi b*C a b := mul_le_mul_of_nonneg_left q.hAB q.hpb.le
      _ ≤ r*(pi i*C a i) := he.2
      _ ≤ r*(pi i*cmax) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q.hAI q.hpi) hr
      _ = _ := by ring

private theorem contraction_cycle (κ K a b c d : ℝ)
    (hκ : 0≤κ) (hK : 0≤K) (ha : 0<a)
    (h1 : a≤κ*b) (h2 : b≤K*c) (h3 : c≤κ*d) (h4 : d≤a)
    (hstrong : κ^2*K<1) : False := by
  have hh : a≤(κ^2*K)*a := calc
    _ ≤ κ*b := h1
    _ ≤ κ*(K*c) := mul_le_mul_of_nonneg_left h2 hκ
    _ ≤ κ*(K*(κ*d)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hK) hκ
    _ = (κ^2*K)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg κ) hK)
  have hl : (κ^2*K)*a<a := by simpa using mul_lt_mul_of_pos_right hstrong ha
  exact (not_lt_of_ge hh) hl

/-- Actual above-zero branch cycle. Two literal singleton sectors imply
the two contracting branch inequalities, and the leading-axis
comparison and earlier-tail dominance close the contradiction. -/
private theorem literal_branch_side_cycle_impossible {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    {t k r cmax K : ℝ} {n pi : I→ℝ} {C : I→I→ℝ} {z : Ω→I→ℝ}
    {a b e f prev h : I}
    (q1 : SingletonSector t k r cmax n pi C z a b e)
    (q2 : SingletonSector t k r cmax n pi C z f prev h)
    (ht : 0<t) (hk : 0<k) (hr : 0≤r) (hcmax : 0≤cmax) (hK : 0≤K)
    (hz : ∀ o j,0≤z o j)
    (hlead : n e≤K*n f) (htail : n h≤n a)
    (hstrong : (r*cmax)^2*K<1) : False := by
  exact contraction_cycle (r*cmax) K (n a) (n e) (n f) (n h)
    (mul_nonneg hr hcmax) hK q1.hna (singleton_weights q1 ht hk hr hz).1
    hlead (singleton_weights q2 ht hk hr hz).1 htail hstrong

/-- Actual below-zero price cycle, in descending normalized price order.
The later endpoint in each chosen pair now contributes its raw price. -/
private theorem literal_price_side_cycle_impossible {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    {t k r cmax K : ℝ} {n pi : I→ℝ} {C : I→I→ℝ} {z : Ω→I→ℝ}
    {a b e f prev h : I}
    (q1 : SingletonSector t k r cmax n pi C z b a e)
    (q2 : SingletonSector t k r cmax n pi C z prev f h)
    (ht : 0<t) (hk : 0<k) (hr : 0≤r) (hcmax : 0≤cmax) (hK : 0≤K)
    (hz : ∀ o j,0≤z o j)
    (hlead : pi e≤K*pi f) (htail : pi h≤pi a)
    (hstrong : (r*cmax)^2*K<1) : False := by
  exact contraction_cycle (r*cmax) K (pi a) (pi e) (pi f) (pi h)
    (mul_nonneg hr hcmax) hK q1.hpb (singleton_weights q1 ht hk hr hz).2
    hlead (singleton_weights q2 ht hk hr hz).2 htail hstrong

private theorem side_small_constants (κ rho : ℝ) (hκ : 0≤κ)
    (hκ1 : κ≤(1/32:ℝ)) (hρ : 0≤rho) (hρ2 : rho≤2) :
    κ^2<1 ∧ κ^2*(rho/(1-κ^2))<1 := by
  have hκ2 : κ^2≤(1/1024:ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hκ1) (add_nonneg hκ (by norm_num : 0≤(1/32:ℝ)))]
  have h1 : κ^2<1 := by linarith only [hκ2]
  have hK0 : 0≤rho/(1-κ^2) := div_nonneg hρ (sub_nonneg.mpr h1.le)
  have hK : rho/(1-κ^2)<3 := (div_lt_iff₀ (sub_pos.mpr h1)).mpr (by linarith only [hρ2,hκ2])
  have hle := mul_le_mul hκ2 hK.le hK0 (by norm_num : 0≤(1/1024:ℝ))
  exact ⟨h1,by linarith only [hle]⟩

/-- Actual branch-side cycle with balanced reciprocal finite tails.
No leading-mass comparison is postulated: it is derived from the exact
side-axis balance and finite tail contraction, then consumed by the two
literal singleton-sector moment inequalities at the explicit constant. -/
theorem literal_branch_side_balanced_tail_impossible {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    {t k r cmax rho P Q : ℝ} {n pi : I→ℝ} {C : I→I→ℝ} {z : Ω→I→ℝ}
    {a b e f prev h : I}
    (q1 : SingletonSector t k r cmax n pi C z a b e)
    (q2 : SingletonSector t k r cmax n pi C z f prev h)
    (ht : 0<t) (hk : 0<k) (hr : 0≤r) (hcmax : 0≤cmax)
    (hκ : r*cmax≤(1/32:ℝ)) (hρ : 0≤rho) (hρ2 : rho≤2)
    (hz : ∀ o j,0≤z o j) (htail : n h≤n a)
    (g u : ℕ→ℝ) (Lg Lu : ℕ) (Jg Ju : Finset ℕ)
    (hP : 0<P) (hQ : 0<Q) (hPQ : Q≤rho*P) (hQP : P≤rho*Q)
    (hg : ∀ i,0≤g i) (hu : ∀ i,0≤u i)
    (hstepg : ∀ i<Lg, g (i+1)≤(r*cmax)^2*g i)
    (hstepu : ∀ i<Lu, u (i+1)≤(r*cmax)^2*u i)
    (hJg : Jg⊆Finset.range (Lg+1)) (hJu : Ju⊆Finset.range (Lu+1))
    (h0g : 0∈Jg) (h0u : 0∈Ju)
    (hbal : P*(∑ i∈Jg,g i)=Q*(∑ i∈Ju,u i))
    (hge : g 0=n e) (huf : u 0=n f) : False := by
  obtain ⟨hsmall,hstrong⟩ := side_small_constants (r*cmax) rho (mul_nonneg hr hcmax) hκ hρ hρ2
  obtain ⟨hlead,_⟩ := reciprocal_axis_leads_comparable g u Lg Lu Jg Ju ((r*cmax)^2) rho P Q
    (sq_nonneg _) hsmall hP hQ hPQ hQP hg hu hstepg hstepu hJg hJu h0g h0u hbal
  rw [hge,huf] at hlead
  exact literal_branch_side_cycle_impossible q1 q2 ht hk hr hcmax
    (div_nonneg hρ (sub_nonneg.mpr hsmall.le)) hz hlead htail hstrong

/-- Actual raw-price-side cycle with balanced reciprocal finite tails,
using the later (lower normalized-price) endpoint in the two literal
singleton sectors. The leading mass factor is derived, not assumed. -/
theorem literal_price_side_balanced_tail_impossible {I Ω : Type*} [Fintype Ω] [DecidableEq I]
    {t k r cmax rho P Q : ℝ} {n pi : I→ℝ} {C : I→I→ℝ} {z : Ω→I→ℝ}
    {a b e f prev h : I}
    (q1 : SingletonSector t k r cmax n pi C z b a e)
    (q2 : SingletonSector t k r cmax n pi C z prev f h)
    (ht : 0<t) (hk : 0<k) (hr : 0≤r) (hcmax : 0≤cmax)
    (hκ : r*cmax≤(1/32:ℝ)) (hρ : 0≤rho) (hρ2 : rho≤2)
    (hz : ∀ o j,0≤z o j) (htail : pi h≤pi a)
    (g u : ℕ→ℝ) (Lg Lu : ℕ) (Jg Ju : Finset ℕ)
    (hP : 0<P) (hQ : 0<Q) (hPQ : Q≤rho*P) (hQP : P≤rho*Q)
    (hg : ∀ i,0≤g i) (hu : ∀ i,0≤u i)
    (hstepg : ∀ i<Lg, g (i+1)≤(r*cmax)^2*g i)
    (hstepu : ∀ i<Lu, u (i+1)≤(r*cmax)^2*u i)
    (hJg : Jg⊆Finset.range (Lg+1)) (hJu : Ju⊆Finset.range (Lu+1))
    (h0g : 0∈Jg) (h0u : 0∈Ju)
    (hbal : P*(∑ i∈Jg,g i)=Q*(∑ i∈Ju,u i))
    (hge : g 0=pi e) (huf : u 0=pi f) : False := by
  obtain ⟨hsmall,hstrong⟩ := side_small_constants (r*cmax) rho (mul_nonneg hr hcmax) hκ hρ hρ2
  obtain ⟨hlead,_⟩ := reciprocal_axis_leads_comparable g u Lg Lu Jg Ju ((r*cmax)^2) rho P Q
    (sq_nonneg _) hsmall hP hQ hPQ hQP hg hu hstepg hstepu hJg hJu h0g h0u hbal
  rw [hge,huf] at hlead
  exact literal_price_side_cycle_impossible q1 q2 ht hk hr hcmax
    (div_nonneg hρ (sub_nonneg.mpr hsmall.le)) hz hlead htail hstrong

end D5.S3.Quantum.Recovery.Projection.ReciprocalSideTail
