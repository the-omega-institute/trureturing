/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/PhysicalMarkCountShift
   mirror-E: none(waiver:literal-fixed-excess-mark-shifts)
   anchors: []
   utility: none
   digest: Exact physical fixed-excess count transport and the zero-mark probability correction. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalMarkCountShift
open ActualDiamondDecoder Polynomial
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
noncomputable section

/-- One count class of the protected physical inventory polynomial.
Arguments count marks of excess five, two, one and zero respectively. -/
def countMass (s c b a z : ℕ) : ℚ :=
  multinomial3 s c b a * (8:ℚ)^c * 16^b * 8^a * 14^z

private theorem multinomial_factorial (s c b a z : ℕ) (hs : c+b+a+z=s) :
    multinomial3 s c b a =
      (s.factorial:ℚ)/((c.factorial:ℚ)*(b.factorial:ℚ)*(a.factorial:ℚ)*(z.factorial:ℚ)) := by
  have hc : c≤s := by omega
  have hb : b≤s-c := by omega
  have ha : a≤s-c-b := by omega
  have h1 : (s.choose c:ℚ)*c.factorial*(s-c).factorial=s.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hc
  have h2 : ((s-c).choose b:ℚ)*b.factorial*(s-c-b).factorial=(s-c).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb
  have h3 : ((s-c-b).choose a:ℚ)*a.factorial*z.factorial=(s-c-b).factorial := by
    rw [show z=s-c-b-a by omega]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha
  apply (eq_div_iff (by positivity : (c.factorial:ℚ)*b.factorial*a.factorial*z.factorial≠0)).2
  unfold multinomial3
  calc
    _ = (s.choose c:ℚ)*c.factorial*
        (((s-c).choose b:ℚ)*b.factorial*
          (((s-c-b).choose a:ℚ)*a.factorial*z.factorial)) := by ring
    _ = _ := by rw [h3,h2,h1]

private theorem countMass_factorial (s c b a z : ℕ) (hs : c+b+a+z=s) :
    countMass s c b a z=
      (s.factorial:ℚ)*(8:ℚ)^c*16^b*8^a*14^z/
        ((c.factorial:ℚ)*(b.factorial:ℚ)*(a.factorial:ℚ)*(z.factorial:ℚ)) := by
  unfold countMass
  rw [multinomial_factorial s c b a z hs]
  ring

/-- Replacing two excess-one marks by one excess-two and one zero mark
transports the exact physical count weight. The denominator is the
number of zero marks in the destination class. -/
private theorem double_count_shift (s c b a z : ℕ) (hs : c+b+(a+2)+z=s) :
    (b+1:ℚ)*countMass s c (b+1) a (z+1)=
      (7/2:ℚ)*(a+2)*(a+1)*countMass s c b (a+2) z/(z+1) := by
  rw [countMass_factorial s c (b+1) a (z+1) (by omega),
    countMass_factorial s c b (a+2) z hs]
  simp only [show a+2=(a+1)+1 by omega, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp <;> ring

/-- The corresponding exact transport for one excess-five mark and
four zero marks. -/
private theorem quintuple_count_shift (s c b a z : ℕ) (hs : c+b+(a+5)+z=s) :
    (c+1:ℚ)*countMass s (c+1) b a (z+4)=
      ((7/4:ℚ)^4)*(a+5)*(a+4)*(a+3)*(a+2)*(a+1)*
        countMass s c b (a+5) z/((z+1)*(z+2)*(z+3)*(z+4)) := by
  rw [countMass_factorial s (c+1) b a (z+4) (by omega),
    countMass_factorial s c b (a+5) z hs]
  simp only [show a+5=(a+4)+1 by omega,show a+4=(a+3)+1 by omega,
    show a+3=(a+2)+1 by omega,show a+2=(a+1)+1 by omega,
    show z+4=(z+3)+1 by omega,show z+3=(z+2)+1 by omega,
    show z+2=(z+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp <;> ring

/-- The actual feasible collision inventory of fixed total excess.
A pair records the number of excess-five and excess-two marks. -/
def hist (δ : ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.range (δ+1)) ×ˢ (Finset.range (δ+1))).filter
    (fun p=>5*p.1+2*p.2≤δ)

def ones (δ : ℕ) (p : ℕ×ℕ) : ℕ := δ-5*p.1-2*p.2
def zeros (s δ : ℕ) (p : ℕ×ℕ) : ℕ := s-p.1-p.2-ones δ p
def histMass (s δ : ℕ) (p : ℕ×ℕ) : ℚ :=
  countMass s p.1 p.2 (ones δ p) (zeros s δ p)

private theorem mem_hist (δ : ℕ) (p : ℕ×ℕ) :
    p∈hist δ ↔ 5*p.1+2*p.2≤δ := by
  unfold hist
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

private theorem hist_balance (s δ : ℕ) (hd : δ≤s) (p : ℕ×ℕ) (hp : p∈hist δ) :
    p.1+p.2+ones δ p+zeros s δ p=s ∧ 5*p.1+2*p.2+ones δ p=δ := by
  have h:= (mem_hist δ p).mp hp
  dsimp [ones,zeros]
  omega

private theorem hist_normalization (s δ : ℕ) (hd : δ≤s) :
    (∑ p∈hist δ,histMass s δ p)=(totalCoeff s δ:ℚ) := by
  classical
  unfold hist
  rw [Finset.sum_filter,Finset.sum_product]
  unfold totalCoeff
  rw [physical_inventory_fixed_domain s δ hd]
  push_cast
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h5 : 5*c≤δ
  · rw [if_pos h5,Finset.mul_sum]
    have hsub : Finset.range (δ-5*c+1)⊆Finset.range (δ+1) :=
      Finset.range_subset_range.mpr (by omega)
    calc
      _ = ∑ b∈Finset.range (δ-5*c+1),
          if 5*c+2*b≤δ then histMass s δ (c,b) else 0 := by
        symm
        apply Finset.sum_subset hsub
        intro b _ hb
        have hn : ¬5*c+2*b≤δ := by simp only [Finset.mem_range,not_lt] at hb; omega
        simp [hn]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b hb
        by_cases h2 : 2*b≤δ-5*c
        · have hh : 5*c+2*b≤δ := by omega
          simp only [h2,hh,if_true,histMass,countMass,ones,zeros,multinomial3,Prod.fst,Prod.snd]
          ring
        · have hh : ¬5*c+2*b≤δ := by omega
          simp [h2,hh]
  · rw [if_neg h5]
    apply Finset.sum_eq_zero
    intro b _
    have hh : ¬5*c+2*b≤δ := by omega
    simp [hh]

/-- A normalized moment of the actual fixed-excess physical histogram,
not an independent-site surrogate distribution. -/
def histMoment (s δ : ℕ) (f : ℕ×ℕ → ℚ) : ℚ :=
  (∑ p∈hist δ,histMass s δ p*f p)/(totalCoeff s δ:ℚ)

private theorem histMass_double_transport (s δ : ℕ) (hd : δ≤s)
    (p : ℕ×ℕ) (hp : p∈hist δ) (ha : 2≤ones δ p) :
    histMass s δ (p.1,p.2+1)*(p.2+1:ℚ)=
      (7/2:ℚ)*histMass s δ p*(ones δ p:ℚ)*((ones δ p:ℚ)-1)/
        ((zeros s δ p:ℚ)+1) := by
  have h:=hist_balance s δ hd p hp
  have hq : (p.1,p.2+1)∈hist δ := by
    apply (mem_hist δ _).mpr
    simp only
    omega
  have hones : ones δ (p.1,p.2+1)=ones δ p-2 := by
    unfold ones
    simp only
    omega
  have hzero : zeros s δ (p.1,p.2+1)=zeros s δ p+1 := by
    have h' := hist_balance s δ hd _ hq
    simp only [Prod.fst,Prod.snd] at h'
    omega
  unfold histMass
  rw [hones,hzero]
  have hs : p.1+p.2+(ones δ p-2+2)+zeros s δ p=s := by omega
  have hh := double_count_shift s p.1 p.2 (ones δ p-2) (zeros s δ p) hs
  rw [Nat.sub_add_cancel ha] at hh
  push_cast [ha] at hh
  linear_combination hh

private theorem histMass_quintuple_transport (s δ : ℕ) (hd : δ≤s)
    (p : ℕ×ℕ) (hp : p∈hist δ) (ha : 5≤ones δ p) :
    histMass s δ (p.1+1,p.2)*(p.1+1:ℚ)=
      ((7/4:ℚ)^4)*histMass s δ p*(ones δ p:ℚ)*((ones δ p:ℚ)-1)*
        ((ones δ p:ℚ)-2)*((ones δ p:ℚ)-3)*((ones δ p:ℚ)-4)/
        (((zeros s δ p:ℚ)+1)*((zeros s δ p:ℚ)+2)*
         ((zeros s δ p:ℚ)+3)*((zeros s δ p:ℚ)+4)) := by
  have h:=hist_balance s δ hd p hp
  have hq : (p.1+1,p.2)∈hist δ := by
    apply (mem_hist δ _).mpr
    simp only
    omega
  have hones : ones δ (p.1+1,p.2)=ones δ p-5 := by
    unfold ones
    simp only
    omega
  have hzero : zeros s δ (p.1+1,p.2)=zeros s δ p+4 := by
    have h' := hist_balance s δ hd _ hq
    simp only [Prod.fst,Prod.snd] at h'
    omega
  unfold histMass
  rw [hones,hzero]
  have hs : p.1+p.2+(ones δ p-5+5)+zeros s δ p=s := by omega
  have hh := quintuple_count_shift s p.1 p.2 (ones δ p-5) (zeros s δ p) hs
  rw [Nat.sub_add_cancel ha] at hh
  push_cast [ha] at hh
  linear_combination hh

/-- Summed exact double-mark transport on the physical histogram.
All counts with fewer than two one-marks have vanishing falling product. -/
theorem actual_double_mark_moment (s δ : ℕ) (hd : δ≤s) :
    histMoment s δ (fun p=>(p.2:ℚ)) =
      (7/2:ℚ)*histMoment s δ (fun p=>(ones δ p:ℚ)*((ones δ p:ℚ)-1)/
        ((zeros s δ p:ℚ)+1)) := by
  classical
  let A := (hist δ).filter (fun p=>2≤ones δ p)
  let B := (hist δ).filter (fun p=>0<p.2)
  have hs : (∑ p∈A,(7/2:ℚ)*histMass s δ p*(ones δ p:ℚ)*((ones δ p:ℚ)-1)/
      ((zeros s δ p:ℚ)+1)) = ∑ p∈B,histMass s δ p*(p.2:ℚ) := by
    apply Finset.sum_bij (fun p _=>(p.1,p.2+1))
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      constructor
      · apply (mem_hist δ _).mpr
        have hh := (mem_hist δ p).mp h.1
        simp only [ones] at h
        simp only
        omega
      · simp
    · intro p hp q hq h
      have hh := Prod.mk.inj h
      exact Prod.ext hh.1 (by omega : p.2=q.2)
    · intro q hq
      have h:=Finset.mem_filter.mp hq
      have hh := (mem_hist δ q).mp h.1
      refine ⟨(q.1,q.2-1),Finset.mem_filter.mpr ⟨(mem_hist δ _).mpr (by simp only; omega),?_⟩,?_⟩
      · simp only [ones]
        omega
      · exact Prod.ext rfl (Nat.sub_add_cancel (by omega))
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      simpa using (histMass_double_transport s δ hd p h.1 h.2).symm
  have hA : (∑ p∈A,(7/2:ℚ)*histMass s δ p*(ones δ p:ℚ)*((ones δ p:ℚ)-1)/
      ((zeros s δ p:ℚ)+1)) = ∑ p∈hist δ,(7/2:ℚ)*histMass s δ p*(ones δ p:ℚ)*((ones δ p:ℚ)-1)/
      ((zeros s δ p:ℚ)+1) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : ones δ p=0 ∨ ones δ p=1 := by
      have hh : ¬2≤ones δ p := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    rcases h with h|h <;> simp [h]
  have hB : (∑ p∈B,histMass s δ p*(p.2:ℚ)) = ∑ p∈hist δ,histMass s δ p*(p.2:ℚ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : p.2=0 := by
      have hh : ¬0<p.2 := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    simp [h]
  rw [hA,hB] at hs
  unfold histMoment
  rw [←hs]
  -- Pull only the fixed scalar through the finite moment sum.
  have hh : (∑ p∈hist δ,(7/2:ℚ)*histMass s δ p*(ones δ p:ℚ)*((ones δ p:ℚ)-1)/
      ((zeros s δ p:ℚ)+1)) =
      (7/2:ℚ)*∑ p∈hist δ,histMass s δ p*((ones δ p:ℚ)*((ones δ p:ℚ)-1)/
        ((zeros s δ p:ℚ)+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hh]
  ring

/-- Exact quintuple-mark moment under the actual finite physical weights. -/
theorem actual_quintuple_mark_moment (s δ : ℕ) (hd : δ≤s) :
    histMoment s δ (fun p=>(p.1:ℚ)) =
      ((7/4:ℚ)^4)*histMoment s δ (fun p=>(ones δ p:ℚ)*((ones δ p:ℚ)-1)*
        ((ones δ p:ℚ)-2)*((ones δ p:ℚ)-3)*((ones δ p:ℚ)-4)/
        (((zeros s δ p:ℚ)+1)*((zeros s δ p:ℚ)+2)*
         ((zeros s δ p:ℚ)+3)*((zeros s δ p:ℚ)+4))) := by
  classical
  let A := (hist δ).filter (fun p=>5≤ones δ p)
  let B := (hist δ).filter (fun p=>0<p.1)
  let g : ℕ×ℕ→ℚ := fun p=>(ones δ p:ℚ)*((ones δ p:ℚ)-1)*
        ((ones δ p:ℚ)-2)*((ones δ p:ℚ)-3)*((ones δ p:ℚ)-4)/
        (((zeros s δ p:ℚ)+1)*((zeros s δ p:ℚ)+2)*
         ((zeros s δ p:ℚ)+3)*((zeros s δ p:ℚ)+4))
  have hs : (∑ p∈A,((7/4:ℚ)^4)*histMass s δ p*g p) =
      ∑ p∈B,histMass s δ p*(p.1:ℚ) := by
    apply Finset.sum_bij (fun p _=>(p.1+1,p.2))
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      apply Finset.mem_filter.mpr
      constructor
      · apply (mem_hist δ _).mpr
        have hh := (mem_hist δ p).mp h.1
        simp only [ones] at h
        simp only
        omega
      · simp
    · intro p hp q hq h
      have hh := Prod.mk.inj h
      exact Prod.ext (by omega : p.1=q.1) hh.2
    · intro q hq
      have h:=Finset.mem_filter.mp hq
      have hh := (mem_hist δ q).mp h.1
      refine ⟨(q.1-1,q.2),Finset.mem_filter.mpr ⟨(mem_hist δ _).mpr (by simp only; omega),?_⟩,?_⟩
      · simp only [ones]
        omega
      · exact Prod.ext (Nat.sub_add_cancel (by omega)) rfl
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      dsimp [g]
      have hh := histMass_quintuple_transport s δ hd p h.1 h.2
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hh]
      ring
  have hA : (∑ p∈A,((7/4:ℚ)^4)*histMass s δ p*g p) =
      ∑ p∈hist δ,((7/4:ℚ)^4)*histMass s δ p*g p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : ones δ p=0 ∨ ones δ p=1 ∨ ones δ p=2 ∨ ones δ p=3 ∨ ones δ p=4 := by
      have hh : ¬5≤ones δ p := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    rcases h with h|h|h|h|h <;> simp [g,h]
  have hB : (∑ p∈B,histMass s δ p*(p.1:ℚ)) = ∑ p∈hist δ,histMass s δ p*(p.1:ℚ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : p.1=0 := by
      have hh : ¬0<p.1 := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    simp [h]
  rw [hA,hB] at hs
  change histMoment s δ (fun p=>(p.1:ℚ)) = ((7/4:ℚ)^4)*histMoment s δ g
  unfold histMoment
  rw [←hs]
  have hh : (∑ p∈hist δ,((7/4:ℚ)^4)*histMass s δ p*g p) =
      ((7/4:ℚ)^4)*∑ p∈hist δ,histMass s δ p*g p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hh]
  ring

private theorem zero_weight_step (s δ : ℕ) (hd : δ≤s) (p : ℕ×ℕ) (hp : p∈hist δ) :
    histMass (s+1) δ p*(zeros (s+1) δ p:ℚ)=
      (14:ℚ)*(s+1)*histMass s δ p := by
  have h:=hist_balance s δ hd p hp
  have hzero : zeros (s+1) δ p=zeros s δ p+1 := by
    unfold zeros
    omega
  have h1 := multinomial3_step s p.1 p.2 (ones δ p) (by omega : p.1+p.2+ones δ p≤s)
  have hz : (zeros s δ p:ℚ)+1=(s+1:ℚ)-p.1-p.2-ones δ p := by
    have hh : (p.1:ℚ)+p.2+ones δ p+zeros s δ p=s := by exact_mod_cast h.1
    linarith
  unfold histMass countMass
  rw [hzero,pow_succ,Nat.cast_add,Nat.cast_one,hz]
  calc
    _ = (multinomial3 (s+1) p.1 p.2 (ones δ p)*((s+1:ℚ)-p.1-p.2-ones δ p))*
       (8:ℚ)^p.1*16^p.2*8^(ones δ p)*14^(zeros s δ p)*14 := by ring
    _ = _ := by rw [←h1]; ring

/-- Exact physical zero-mark probability correction. A distinguished
through site is missed with probability 14 Z_s/Z_(s+1), and the actual
histogram excess balance resolves its deviation from the naive
collision-free expression into the excess-two and excess-five moments. -/
private theorem missing_ratio_count_correction (s δ : ℕ) (hd : δ≤s)
    (hZ : 0<totalCoeff (s+1) δ) :
    (s+1:ℚ)*(14*(totalCoeff s δ:ℚ)/(totalCoeff (s+1) δ:ℚ)) =
      (s+1:ℚ)-δ+histMoment (s+1) δ (fun p=>(p.2:ℚ))+
        4*histMoment (s+1) δ (fun p=>(p.1:ℚ)) := by
  have hz : (∑ p∈hist δ,histMass (s+1) δ p*(zeros (s+1) δ p:ℚ)) =
      (14:ℚ)*(s+1)*totalCoeff s δ := by
    calc
      _ = ∑ p∈hist δ,(14:ℚ)*(s+1)*histMass s δ p := by
        apply Finset.sum_congr rfl
        intro p hp
        exact zero_weight_step s δ hd p hp
      _ = _ := by rw [←Finset.mul_sum,hist_normalization s δ hd]
  have hbal : (∑ p∈hist δ,histMass (s+1) δ p*(zeros (s+1) δ p:ℚ)) =
      ((s+1:ℚ)-δ)*totalCoeff (s+1) δ +
      (∑ p∈hist δ,histMass (s+1) δ p*(p.2:ℚ))+
      4*(∑ p∈hist δ,histMass (s+1) δ p*(p.1:ℚ)) := by
    rw [←hist_normalization (s+1) δ (by omega),Finset.mul_sum,Finset.mul_sum,
      ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have h:=hist_balance (s+1) δ (by omega) p hp
    have h1 : (p.1:ℚ)+p.2+ones δ p+zeros (s+1) δ p=s+1 := by exact_mod_cast h.1
    have h2 : 5*(p.1:ℚ)+2*p.2+ones δ p=δ := by exact_mod_cast h.2
    have h3 : (zeros (s+1) δ p:ℚ)=s+1-δ+p.2+4*p.1 := by linarith
    rw [h3]
    ring
  rw [hz] at hbal
  unfold histMoment
  have hn : (totalCoeff (s+1) δ:ℚ)≠0 := by exact_mod_cast hZ.ne'
  field_simp [hn]
  linear_combination hbal

/-- The exact missing-site correction expressed solely through physical
one-mark and zero-mark falling-factorial moments. This consumes both
transport identities, so the collision correction does not assume
independent Bernoulli thinning. -/
theorem actual_missing_ratio_correction (s δ : ℕ) (hd : δ≤s)
    (hZ : 0<totalCoeff (s+1) δ) :
    (s+1:ℚ)*(14*(totalCoeff s δ:ℚ)/(totalCoeff (s+1) δ:ℚ)) =
      (s+1:ℚ)-δ+
      (7/2:ℚ)*histMoment (s+1) δ (fun p=>(ones δ p:ℚ)*((ones δ p:ℚ)-1)/
        ((zeros (s+1) δ p:ℚ)+1))+
      4*(((7/4:ℚ)^4)*histMoment (s+1) δ
        (fun p=>(ones δ p:ℚ)*((ones δ p:ℚ)-1)*
          ((ones δ p:ℚ)-2)*((ones δ p:ℚ)-3)*((ones δ p:ℚ)-4)/
          (((zeros (s+1) δ p:ℚ)+1)*((zeros (s+1) δ p:ℚ)+2)*
           ((zeros (s+1) δ p:ℚ)+3)*((zeros (s+1) δ p:ℚ)+4)))) := by
  rw [←actual_double_mark_moment (s+1) δ (by omega),
    ←actual_quintuple_mark_moment (s+1) δ (by omega)]
  exact missing_ratio_count_correction s δ hd hZ

#print axioms actual_double_mark_moment
#print axioms actual_quintuple_mark_moment
#print axioms actual_missing_ratio_correction
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalMarkCountShift
