/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/ReversePhysicalMarkShift
   mirror-E: none(waiver:literal-near-maximal-excess-count-shift)
   anchors: []
   utility: none
   digest: Exact reversed physical count transport under high fixed excess. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalMarkCountShift
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.ReversePhysicalMarkShift
open ActualDiamondDecoder
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
open D5.S3.Combinatorics.FacialRandomEmbeddings.PhysicalMarkCountShift
noncomputable section

/-- The original excess-five count is the reverse deficit-zero count.
The original excess-two, one, zero become reverse deficits three,
four and five. This is the actual inventory with both feasibility
constraints retained, even when the excess exceeds the carrier size. -/
def reverseHist (s δ : ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.range (s+1)) ×ˢ (Finset.range (s+1))).filter
    (fun p=>5*p.1+2*p.2≤δ ∧ p.1+p.2+ones δ p≤s)

private theorem mem_reverseHist (s δ : ℕ) (p : ℕ×ℕ) :
    p∈reverseHist s δ ↔ 5*p.1+2*p.2≤δ ∧ p.1+p.2+ones δ p≤s := by
  unfold reverseHist
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

private theorem reverse_balance (s δ : ℕ) (p : ℕ×ℕ) (hp : p∈reverseHist s δ) :
    p.1+p.2+ones δ p+zeros s δ p=s ∧ 5*p.1+2*p.2+ones δ p=δ := by
  have h:=(mem_reverseHist s δ p).mp hp
  dsimp [ones,zeros] at h ⊢
  omega

private theorem zeroDeficit_large (s δ : ℕ) (hp : 3≤s) (hδ : 4*s≤δ)
    (p : ℕ×ℕ) (hm : p∈reverseHist s δ) : 2≤p.1 := by
  have h:=reverse_balance s δ p hm
  omega

private theorem reverse_normalization (s δ : ℕ) :
    (∑ p∈reverseHist s δ,histMass s δ p)=(totalCoeff s δ:ℚ) := by
  classical
  unfold reverseHist
  rw [Finset.sum_filter,Finset.sum_product]
  unfold totalCoeff
  rw [physical_inventory_expansion]
  push_cast
  apply Finset.sum_congr rfl
  intro c hc
  have hcs : c≤s := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hc
  by_cases h5 : 5*c≤δ
  · rw [if_pos h5,Finset.mul_sum]
    have hsub : Finset.range (s-c+1)⊆Finset.range (s+1) :=
      Finset.range_subset_range.mpr (by omega)
    calc
      _ = ∑ b∈Finset.range (s-c+1),
          if 5*c+2*b≤δ ∧ c+b+ones δ (c,b)≤s then histMass s δ (c,b) else 0 := by
        symm
        apply Finset.sum_subset hsub
        intro b _ hb
        simp only [Finset.mem_range,not_lt] at hb
        have hn : ¬(5*c+2*b≤δ ∧ c+b+ones δ (c,b)≤s) := by omega
        simp [hn]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro b hb
        have hbs : b≤s-c := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hb
        by_cases h2 : 2*b≤δ-5*c
        · have hh : 5*c+2*b≤δ := by omega
          by_cases hfeas : c+b+ones δ (c,b)≤s
          · have hfeas' : c+b+(δ-c*5-b*2)≤s := by
              simpa [ones,Nat.mul_comm] using hfeas
            simp only [h2,hh,true_and,if_true,histMass,countMass,ones,zeros,multinomial3]
            have hfeas'' : c+b+(δ-5*c-2*b)≤s := by simpa [ones] using hfeas
            rw [if_pos hfeas'']
            ring
          · have hzero : (s-c-b).choose (δ-5*c-2*b)=0 := by
              apply Nat.choose_eq_zero_of_lt
              simp only [ones,Prod.fst,Prod.snd] at hfeas
              omega
            simp [hh,h2,hfeas,hzero]
        · have hh : ¬5*c+2*b≤δ := by omega
          simp [hh,h2]
  · rw [if_neg h5]
    apply Finset.sum_eq_zero
    intro b _
    have hh : ¬5*c+2*b≤δ := by omega
    simp [hh]

/-- Normalized moments of the same physical histogram, on the full
feasible high-excess domain rather than the sparse original-excess
domain of PhysicalMarkCountShift. -/
def reverseMoment (s δ : ℕ) (f : ℕ×ℕ → ℚ) : ℚ :=
  (∑ p∈reverseHist s δ,histMass s δ p*f p)/(totalCoeff s δ:ℚ)

private theorem reverse_three_to_five (s c b a z : ℕ) (hs : c+(b+5)+a+z=s) :
    (z+3:ℚ)*(z+2)*(z+1)*countMass s (c+2) b a (z+3)=
      (343/2048:ℚ)*(b+5)*(b+4)*(b+3)*(b+2)*(b+1)*
        countMass s c (b+5) a z/((c+1)*(c+2)) := by
  rw [countMass_factorial s (c+2) b a (z+3) (by omega),
    countMass_factorial s c (b+5) a z hs]
  simp only [show c+2=(c+1)+1 by omega,show z+3=(z+2)+1 by omega,
    show z+2=(z+1)+1 by omega,show b+5=(b+4)+1 by omega,
    show b+4=(b+3)+1 by omega,show b+3=(b+2)+1 by omega,
    show b+2=(b+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp <;> ring

private theorem reverse_three_to_four (s c b a z : ℕ) (hs : c+(b+4)+a+z=s) :
    (a+3:ℚ)*(a+2)*(a+1)*countMass s (c+1) b (a+3) z=
      (1/16:ℚ)*(b+4)*(b+3)*(b+2)*(b+1)*countMass s c (b+4) a z/(c+1) := by
  rw [countMass_factorial s c (b+4) a z hs,
    countMass_factorial s (c+1) b (a+3) z (by omega)]
  simp only [show a+3=(a+2)+1 by omega,show a+2=(a+1)+1 by omega,
    show b+4=(b+3)+1 by omega,show b+3=(b+2)+1 by omega,
    show b+2=(b+1)+1 by omega,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp <;> ring

private theorem reverse_four_to_three_five (s c b a z : ℕ) (hs : c+b+(a+2)+z=s) :
    (b+1:ℚ)*(z+1)*countMass s c (b+1) a (z+1)=
      (7/2:ℚ)*(a+2)*(a+1)*countMass s c b (a+2) z := by
  have h:=double_count_shift s c b a z hs
  have hn : (z+1:ℚ)≠0 := by positivity
  calc
    _ = ((b+1:ℚ)*countMass s c (b+1) a (z+1))*(z+1) := by ring
    _ = _ := by rw [h]; field_simp [hn]

private def shiftFive (p : ℕ×ℕ) : ℕ×ℕ := (p.1+2,p.2-5)
private def shiftFour (p : ℕ×ℕ) : ℕ×ℕ := (p.1+1,p.2-4)
private def shiftMixed (p : ℕ×ℕ) : ℕ×ℕ := (p.1,p.2+1)

private theorem shiftFive_spec (s δ : ℕ) (p : ℕ×ℕ)
    (hp : p∈reverseHist s δ) (hb : 5≤p.2) :
    shiftFive p∈reverseHist s δ ∧ ones δ (shiftFive p)=ones δ p ∧
      zeros s δ (shiftFive p)=zeros s δ p+3 := by
  have h:=(mem_reverseHist s δ p).mp hp
  have ha : ones δ (shiftFive p)=ones δ p := by
    simp only [ones,shiftFive,Prod.fst,Prod.snd] at h ⊢
    omega
  refine ⟨(mem_reverseHist s δ _).mpr ?_,ha,?_⟩
  · rw [ha]
    simp only [shiftFive,Prod.fst,Prod.snd]
    omega
  · unfold zeros
    rw [ha]
    simp only [shiftFive,Prod.fst,Prod.snd]
    omega

private theorem shiftFour_spec (s δ : ℕ) (p : ℕ×ℕ)
    (hp : p∈reverseHist s δ) (hb : 4≤p.2) :
    shiftFour p∈reverseHist s δ ∧ ones δ (shiftFour p)=ones δ p+3 ∧
      zeros s δ (shiftFour p)=zeros s δ p := by
  have h:=(mem_reverseHist s δ p).mp hp
  have ha : ones δ (shiftFour p)=ones δ p+3 := by
    simp only [ones,shiftFour,Prod.fst,Prod.snd] at h ⊢
    omega
  refine ⟨(mem_reverseHist s δ _).mpr ?_,ha,?_⟩
  · rw [ha]
    simp only [shiftFour,Prod.fst,Prod.snd]
    omega
  · unfold zeros
    rw [ha]
    simp only [shiftFour,Prod.fst,Prod.snd]
    omega

private theorem shiftMixed_spec (s δ : ℕ) (p : ℕ×ℕ)
    (hp : p∈reverseHist s δ) (ha : 2≤ones δ p) :
    shiftMixed p∈reverseHist s δ ∧ ones δ (shiftMixed p)=ones δ p-2 ∧
      zeros s δ (shiftMixed p)=zeros s δ p+1 := by
  have h:=(mem_reverseHist s δ p).mp hp
  have hh : ones δ (shiftMixed p)=ones δ p-2 := by
    simp only [ones,shiftMixed,Prod.fst,Prod.snd] at h ⊢
    omega
  refine ⟨(mem_reverseHist s δ _).mpr ?_,hh,?_⟩
  · rw [hh]
    simp only [shiftMixed,Prod.fst,Prod.snd]
    constructor
    · have ha' : 2≤δ-5*p.1-2*p.2 := ha
      omega
    · omega
  · unfold zeros
    rw [hh]
    simp only [shiftMixed,Prod.fst,Prod.snd]
    omega

private theorem shiftFive_mass (s δ : ℕ) (p : ℕ×ℕ)
    (hp : p∈reverseHist s δ) (hb : 5≤p.2) :
    histMass s δ (shiftFive p)*(zeros s δ (shiftFive p):ℚ)*
      ((zeros s δ (shiftFive p):ℚ)-1)*((zeros s δ (shiftFive p):ℚ)-2)=
      (343/2048:ℚ)*histMass s δ p*(p.2:ℚ)*((p.2:ℚ)-1)*
        ((p.2:ℚ)-2)*((p.2:ℚ)-3)*((p.2:ℚ)-4)/
        (((p.1:ℚ)+1)*((p.1:ℚ)+2)) := by
  have h:=reverse_balance s δ p hp
  have hh:=shiftFive_spec s δ p hp hb
  have H:=reverse_three_to_five s p.1 (p.2-5) (ones δ p) (zeros s δ p) (by omega)
  rw [Nat.sub_add_cancel hb] at H
  push_cast [hb] at H
  unfold histMass
  rw [hh.2.1,hh.2.2]
  simp only [shiftFive,Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_ofNat]
  linear_combination H

private theorem shiftFour_mass (s δ : ℕ) (p : ℕ×ℕ)
    (hp : p∈reverseHist s δ) (hb : 4≤p.2) :
    histMass s δ (shiftFour p)*(ones δ (shiftFour p):ℚ)*
      ((ones δ (shiftFour p):ℚ)-1)*((ones δ (shiftFour p):ℚ)-2)=
      (1/16:ℚ)*histMass s δ p*(p.2:ℚ)*((p.2:ℚ)-1)*
        ((p.2:ℚ)-2)*((p.2:ℚ)-3)/((p.1:ℚ)+1) := by
  have h:=reverse_balance s δ p hp
  have hh:=shiftFour_spec s δ p hp hb
  have H:=reverse_three_to_four s p.1 (p.2-4) (ones δ p) (zeros s δ p) (by omega)
  rw [Nat.sub_add_cancel hb] at H
  push_cast [hb] at H
  unfold histMass
  rw [hh.2.1,hh.2.2]
  simp only [shiftFour,Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_ofNat]
  linear_combination H

private theorem shiftMixed_mass (s δ : ℕ) (p : ℕ×ℕ)
    (hp : p∈reverseHist s δ) (ha : 2≤ones δ p) :
    histMass s δ (shiftMixed p)*((shiftMixed p).2:ℚ)*(zeros s δ (shiftMixed p):ℚ)=
      (7/2:ℚ)*histMass s δ p*(ones δ p:ℚ)*((ones δ p:ℚ)-1) := by
  have h:=reverse_balance s δ p hp
  have hh:=shiftMixed_spec s δ p hp ha
  have H:=reverse_four_to_three_five s p.1 p.2 (ones δ p-2) (zeros s δ p) (by omega)
  rw [Nat.sub_add_cancel ha] at H
  push_cast [ha] at H
  unfold histMass
  rw [hh.2.1,hh.2.2]
  simp only [shiftMixed,Prod.fst,Prod.snd,Nat.cast_add,Nat.cast_one]
  linear_combination H

/-- Normalize the actual reverse histogram. This is a genuine
higher-excess inventory (including the near-maximal boundary), not
the low-excess normalized histogram. -/
theorem actual_reverse_hist_normalized (s δ : ℕ) (hZ : 0<totalCoeff s δ) :
    reverseMoment s δ (fun _=>1)=1 := by
  unfold reverseMoment
  simp only [mul_one,reverse_normalization]
  exact div_self (by exact_mod_cast hZ.ne')

private theorem five_moment_sum (s δ : ℕ) (hs : 3≤s) (hδ : 4*s≤δ) :
    (∑ p∈reverseHist s δ,histMass s δ p*(zeros s δ p:ℚ)*
      ((zeros s δ p:ℚ)-1)*((zeros s δ p:ℚ)-2)) =
    (343/2048:ℚ)*∑ p∈reverseHist s δ,histMass s δ p*
      ((p.2:ℚ)*((p.2:ℚ)-1)*((p.2:ℚ)-2)*((p.2:ℚ)-3)*((p.2:ℚ)-4)/
        (((p.1:ℚ)+1)*((p.1:ℚ)+2))) := by
  classical
  let A := (reverseHist s δ).filter (fun p=>5≤p.2)
  let B := (reverseHist s δ).filter (fun p=>3≤zeros s δ p)
  let f : ℕ×ℕ→ℚ := fun p=>(343/2048:ℚ)*histMass s δ p*(p.2:ℚ)*
      ((p.2:ℚ)-1)*((p.2:ℚ)-2)*((p.2:ℚ)-3)*((p.2:ℚ)-4)/(((p.1:ℚ)+1)*((p.1:ℚ)+2))
  let g : ℕ×ℕ→ℚ := fun p=>histMass s δ p*(zeros s δ p:ℚ)*
      ((zeros s δ p:ℚ)-1)*((zeros s δ p:ℚ)-2)
  have hsum : (∑ p∈A,f p)=∑ p∈B,g p := by
    apply Finset.sum_bij (fun p _=>shiftFive p)
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      have hq:=shiftFive_spec s δ p h.1 h.2
      exact Finset.mem_filter.mpr ⟨hq.1,by omega⟩
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hh := Prod.mk.inj he
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      have h:=Finset.mem_filter.mp hq
      have h0:=zeroDeficit_large s δ hs hδ q h.1
      have hh:=(mem_reverseHist s δ q).mp h.1
      let p : ℕ×ℕ := (q.1-2,q.2+5)
      have ha : ones δ p=ones δ q := by
        simp only [p,ones,Prod.fst,Prod.snd] at hh ⊢
        omega
      have hp : p∈reverseHist s δ := by
        apply (mem_reverseHist s δ p).mpr
        rw [ha]
        have hz := h.2
        simp only [zeros] at hz
        dsimp [p]
        omega
      exact ⟨p,Finset.mem_filter.mpr ⟨hp,by simp [p]⟩,by
        apply Prod.ext <;> dsimp [shiftFive,p] <;> omega⟩
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      exact (shiftFive_mass s δ p h.1 h.2).symm
  have hA : (∑ p∈A,f p)=∑ p∈reverseHist s δ,f p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : p.2=0 ∨ p.2=1 ∨ p.2=2 ∨ p.2=3 ∨ p.2=4 := by
      have hh : ¬5≤p.2 := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    rcases h with h|h|h|h|h <;> simp [f,h]
  have hB : (∑ p∈B,g p)=∑ p∈reverseHist s δ,g p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : zeros s δ p=0 ∨ zeros s δ p=1 ∨ zeros s δ p=2 := by
      have hh : ¬3≤zeros s δ p := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    rcases h with h|h|h <;> simp [g,h]
  rw [hA,hB] at hsum
  change (∑ p∈reverseHist s δ,g p)=_
  rw [←hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp [f]
  ring

/-- On the actual high-excess carrier, the third falling moment of
missing (deficit-five) marks is an exact deficit-three exchange moment.
This is the finite source for the boundary conditioning estimate. -/
theorem actual_reverse_missing_third_moment (s δ : ℕ) (hs : 3≤s) (hδ : 4*s≤δ) :
    reverseMoment s δ (fun p=>(zeros s δ p:ℚ)*((zeros s δ p:ℚ)-1)*((zeros s δ p:ℚ)-2))=
      (343/2048:ℚ)*reverseMoment s δ (fun p=>(p.2:ℚ)*((p.2:ℚ)-1)*
        ((p.2:ℚ)-2)*((p.2:ℚ)-3)*((p.2:ℚ)-4)/
        (((p.1:ℚ)+1)*((p.1:ℚ)+2))) := by
  unfold reverseMoment
  have hh:=five_moment_sum s δ hs hδ
  -- Associate the mass with the falling product before replacing its sum.
  have he : (∑ p∈reverseHist s δ,histMass s δ p*
      ((zeros s δ p:ℚ)*((zeros s δ p:ℚ)-1)*((zeros s δ p:ℚ)-2))) =
        ∑ p∈reverseHist s δ,histMass s δ p*(zeros s δ p:ℚ)*
          ((zeros s δ p:ℚ)-1)*((zeros s δ p:ℚ)-2) := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he,hh]
  ring

private theorem four_moment_sum (s δ : ℕ) (hs : 3≤s) (hδ : 4*s≤δ) :
    (∑ p∈reverseHist s δ,histMass s δ p*(ones δ p:ℚ)*
      ((ones δ p:ℚ)-1)*((ones δ p:ℚ)-2)) =
    (1/16:ℚ)*∑ p∈reverseHist s δ,histMass s δ p*
      ((p.2:ℚ)*((p.2:ℚ)-1)*((p.2:ℚ)-2)*((p.2:ℚ)-3)/((p.1:ℚ)+1)) := by
  classical
  let A := (reverseHist s δ).filter (fun p=>4≤p.2)
  let B := (reverseHist s δ).filter (fun p=>3≤ones δ p)
  let f : ℕ×ℕ→ℚ := fun p=>(1/16:ℚ)*histMass s δ p*(p.2:ℚ)*
      ((p.2:ℚ)-1)*((p.2:ℚ)-2)*((p.2:ℚ)-3)/((p.1:ℚ)+1)
  let g : ℕ×ℕ→ℚ := fun p=>histMass s δ p*(ones δ p:ℚ)*
      ((ones δ p:ℚ)-1)*((ones δ p:ℚ)-2)
  have hsum : (∑ p∈A,f p)=∑ p∈B,g p := by
    apply Finset.sum_bij (fun p _=>shiftFour p)
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      have hq:=shiftFour_spec s δ p h.1 h.2
      exact Finset.mem_filter.mpr ⟨hq.1,by omega⟩
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hh := Prod.mk.inj he
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      have h:=Finset.mem_filter.mp hq
      have h0:=zeroDeficit_large s δ hs hδ q h.1
      have hh:=(mem_reverseHist s δ q).mp h.1
      let p : ℕ×ℕ := (q.1-1,q.2+4)
      have ha : ones δ p=ones δ q-3 := by
        have hn:=h.2
        simp only [p,ones,Prod.fst,Prod.snd] at hh hn ⊢
        omega
      have hp : p∈reverseHist s δ := by
        apply (mem_reverseHist s δ p).mpr
        have hn:=h.2
        rw [ha]
        dsimp [p]
        simp only [ones] at hn
        omega
      exact ⟨p,Finset.mem_filter.mpr ⟨hp,by simp [p]⟩,by
        apply Prod.ext <;> dsimp [shiftFour,p] <;> omega⟩
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      exact (shiftFour_mass s δ p h.1 h.2).symm
  have hA : (∑ p∈A,f p)=∑ p∈reverseHist s δ,f p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : p.2=0 ∨ p.2=1 ∨ p.2=2 ∨ p.2=3 := by
      have hh : ¬4≤p.2 := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    rcases h with h|h|h|h <;> simp [f,h]
  have hB : (∑ p∈B,g p)=∑ p∈reverseHist s δ,g p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : ones δ p=0 ∨ ones δ p=1 ∨ ones δ p=2 := by
      have hh : ¬3≤ones δ p := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    rcases h with h|h|h <;> simp [g,h]
  rw [hA,hB] at hsum
  change (∑ p∈reverseHist s δ,g p)=_
  rw [←hsum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  dsimp [f]
  ring

/-- Reverse deficit-four third factorial moment, obtained by exchanging
four deficit-three marks for three deficit-four marks and one zero. -/
theorem actual_reverse_four_third_moment (s δ : ℕ) (hs : 3≤s) (hδ : 4*s≤δ) :
    reverseMoment s δ (fun p=>(ones δ p:ℚ)*((ones δ p:ℚ)-1)*((ones δ p:ℚ)-2))=
      (1/16:ℚ)*reverseMoment s δ (fun p=>(p.2:ℚ)*((p.2:ℚ)-1)*
        ((p.2:ℚ)-2)*((p.2:ℚ)-3)/((p.1:ℚ)+1)) := by
  unfold reverseMoment
  have hh:=four_moment_sum s δ hs hδ
  have he : (∑ p∈reverseHist s δ,histMass s δ p*
      ((ones δ p:ℚ)*((ones δ p:ℚ)-1)*((ones δ p:ℚ)-2))) =
        ∑ p∈reverseHist s δ,histMass s δ p*(ones δ p:ℚ)*
          ((ones δ p:ℚ)-1)*((ones δ p:ℚ)-2) := by
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [he,hh]
  ring

/-- The same physical conditional count weights have the exact mixed
deficit-three/deficit-five moment equal to 7/2 times the second
falling moment of deficit-four. No sparsity assumption is required
for this exchange, only membership in the actual histogram. -/
theorem actual_reverse_mixed_moment (s δ : ℕ) :
    reverseMoment s δ (fun p=>(p.2:ℚ)*(zeros s δ p:ℚ))=
      (7/2:ℚ)*reverseMoment s δ (fun p=>(ones δ p:ℚ)*((ones δ p:ℚ)-1)) := by
  classical
  let A := (reverseHist s δ).filter (fun p=>2≤ones δ p)
  let B := (reverseHist s δ).filter (fun p=>0<p.2 ∧ 0<zeros s δ p)
  let f : ℕ×ℕ→ℚ := fun p=>(7/2:ℚ)*histMass s δ p*(ones δ p:ℚ)*((ones δ p:ℚ)-1)
  let g : ℕ×ℕ→ℚ := fun p=>histMass s δ p*(p.2:ℚ)*(zeros s δ p:ℚ)
  have hsum : (∑ p∈A,f p)=∑ p∈B,g p := by
    apply Finset.sum_bij (fun p _=>shiftMixed p)
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      have hq:=shiftMixed_spec s δ p h.1 h.2
      exact Finset.mem_filter.mpr ⟨hq.1,⟨by simp [shiftMixed],by rw [hq.2.2]; omega⟩⟩
    · intro p hp q hq he
      have hh := Prod.mk.inj he
      exact Prod.ext (by omega) (by omega)
    · intro q hq
      have h:=Finset.mem_filter.mp hq
      have hh:=(mem_reverseHist s δ q).mp h.1
      let p : ℕ×ℕ := (q.1,q.2-1)
      have hb:=h.2.1
      have hz:=h.2.2
      have ha : ones δ p=ones δ q+2 := by
        simp only [p,ones,Prod.fst,Prod.snd] at hh ⊢
        omega
      have hp : p∈reverseHist s δ := by
        apply (mem_reverseHist s δ p).mpr
        rw [ha]
        simp only [zeros] at hz
        dsimp [p]
        omega
      exact ⟨p,Finset.mem_filter.mpr ⟨hp,by rw [ha]; omega⟩,by
        apply Prod.ext <;> dsimp [shiftMixed,p] <;> omega⟩
    · intro p hp
      have h:=Finset.mem_filter.mp hp
      exact (shiftMixed_mass s δ p h.1 h.2).symm
  have hA : (∑ p∈A,f p)=∑ p∈reverseHist s δ,f p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : ones δ p=0 ∨ ones δ p=1 := by
      have hh : ¬2≤ones δ p := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    rcases h with h|h <;> simp [f,h]
  have hB : (∑ p∈B,g p)=∑ p∈reverseHist s δ,g p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hn
    have h : p.2=0 ∨ zeros s δ p=0 := by
      have hh : ¬(0<p.2 ∧ 0<zeros s δ p) := fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)
      omega
    rcases h with h|h <;> simp [g,h]
  rw [hA,hB] at hsum
  unfold reverseMoment
  have he : (∑ p∈reverseHist s δ,histMass s δ p*((p.2:ℚ)*(zeros s δ p:ℚ))) =
      ∑ p∈reverseHist s δ,g p := by
    apply Finset.sum_congr rfl
    intro p _
    dsimp [g]
    ring
  rw [he,←hsum]
  have hh : (∑ p∈reverseHist s δ,f p) =
    (7/2:ℚ)*∑ p∈reverseHist s δ,histMass s δ p*((ones δ p:ℚ)*((ones δ p:ℚ)-1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    dsimp [f]
    ring
  rw [hh]
  ring

private theorem reverse_moment_upper (s δ : ℕ) (hZ : 0<totalCoeff s δ)
    (f : ℕ×ℕ→ℚ) (C : ℚ) (hf : ∀ p∈reverseHist s δ,f p≤C) :
    reverseMoment s δ f≤C := by
  have hz : (0:ℚ)<totalCoeff s δ := by exact_mod_cast hZ
  have hh : reverseMoment s δ f≤C*reverseMoment s δ (fun _=>1) := by
    calc
      _ ≤ (∑ p∈reverseHist s δ,histMass s δ p*C)/(totalCoeff s δ:ℚ) := by
        unfold reverseMoment
        apply (div_le_div_iff_of_pos_right hz).2
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left (hf p hp)
        unfold histMass countMass multinomial3
        positivity
      _ = _ := by
        unfold reverseMoment
        rw [←Finset.sum_mul]
        simp only [mul_one]
        ring
  simpa [actual_reverse_hist_normalized s δ hZ] using hh

/-- Scalar finite estimate of the missing third factorial moment on
the high-excess physical carrier. The geometric count constraint
bounds each deficit-three falling product and the exact normalization
turns the pointwise inequality into the stated probability moment. -/
theorem actual_reverse_missing_third_bound (s δ : ℕ) (hs : 3≤s)
    (hδ : 4*s≤δ) (hδ' : δ≤5*s) (hZ : 0<totalCoeff s δ) :
    reverseMoment s δ (fun p=>(zeros s δ p:ℚ)*((zeros s δ p:ℚ)-1)*((zeros s δ p:ℚ)-2))≤
      (343/2048:ℚ)*(((5*s-δ:ℕ):ℚ)/3)^5/(((s:ℚ)/2)^2) := by
  rw [actual_reverse_missing_third_moment s δ hs hδ]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply reverse_moment_upper s δ hZ
  intro p hp
  have hb := reverse_balance s δ p hp
  have hc : (s:ℚ)/2≤p.1 := by
    have h : s≤p.1*2 := by omega
    exact (div_le_iff₀ (by norm_num : (0:ℚ)<2)).2 (by exact_mod_cast h)
  have hD : 3*(p.2:ℚ)≤((5*s-δ:ℕ):ℚ) := by
    have h : 3*p.2≤5*s-δ := by omega
    exact_mod_cast h
  have hB : (p.2:ℚ)≤((5*s-δ:ℕ):ℚ)/3 := by
    apply (le_div_iff₀ (by norm_num : (0:ℚ)<3)).2
    linarith
  have hN : (0:ℚ)≤((5*s-δ:ℕ):ℚ)/3 := by positivity
  have hsR : (0:ℚ)<s := by exact_mod_cast (by omega : 0<s)
  have hP : 0<((s:ℚ)/2)^2 := by positivity
  have hQ : ((s:ℚ)/2)^2≤((p.1:ℚ)+1)*((p.1:ℚ)+2) := by
    rw [pow_two]
    exact mul_le_mul (by linarith : (s:ℚ)/2≤p.1+1) (by linarith : (s:ℚ)/2≤p.1+2)
      (by positivity) (by positivity)
  have hnum : (p.2:ℚ)*((p.2:ℚ)-1)*((p.2:ℚ)-2)*((p.2:ℚ)-3)*((p.2:ℚ)-4)≤
      (((5*s-δ:ℕ):ℚ)/3)^5 := by
    by_cases h : 5≤p.2
    · have hp5 : (5:ℚ)≤p.2 := by exact_mod_cast h
      rw [pow_succ,pow_succ,pow_succ,pow_succ,pow_one]
      gcongr <;> linarith
    · have hh : p.2=0 ∨ p.2=1 ∨ p.2=2 ∨ p.2=3 ∨ p.2=4 := by omega
      rcases hh with h|h|h|h|h <;> simp [h] <;> positivity
  calc
    _ ≤ (((5*s-δ:ℕ):ℚ)/3)^5/(((p.1:ℚ)+1)*((p.1:ℚ)+2)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hP hQ

#print axioms actual_reverse_hist_normalized
#print axioms actual_reverse_missing_third_moment
#print axioms actual_reverse_four_third_moment
#print axioms actual_reverse_mixed_moment
#print axioms actual_reverse_missing_third_bound
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.ReversePhysicalMarkShift
