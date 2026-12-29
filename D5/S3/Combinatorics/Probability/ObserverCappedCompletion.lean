/- GID: D5/S3/Combinatorics/Probability/ObserverCappedCompletion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ObserverCappedCompletion
   mirror-E: none(waiver:finite-observer-denumerant-universality)
   anchors: []
   utility: none
   digest: Exact arbitrary capped denumerant fibres and complement of independent transfer mass. -/
import D5.S3.Combinatorics.Probability.ObserverDenumerantCompletion

set_option autoImplicit false

namespace D5.S3.Combinatorics.Probability.ObserverCappedCompletion

open Finset
open D5.S3.Combinatorics.Probability.AnchoredFacetMarginal
open D5.S3.Combinatorics.Probability.GroupProductMarginal
open D5.S3.Combinatorics.Probability.BothOrderGroupMarginal
open D5.S3.Combinatorics.Probability.TwistedOrderCompletion
open D5.S3.Combinatorics.Probability.DegreeTwoOrderHoles
open D5.S3.Combinatorics.Probability.RepeatedRowOrderHoles
open D5.S3.Combinatorics.Probability.SingletonRowOrderHoles
open D5.S3.Combinatorics.Probability.WeightedRowOrderCompletion
open D5.S3.Combinatorics.Probability.ShearObserverGroup

open D5.S3.Combinatorics.Probability.ObserverDenumerantCompletion

noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {ι : Type*} [Fintype ι]

theorem cappedOrbit_cap (h : G) (u : ι → G) (C : ι → ℤ) (z : ι → ℤ)
    (hd : FamilyDisjoint h u) (hz : ∀ i,0≤z i ∧ z i≤C i) :
    ∀ y,0≤orbitFamilyPotential h u z y ∧
      orbitFamilyPotential h u z y≤orbitFamilyPotential h u C y := by
  classical
  intro y
  by_cases he : ∃ i,y∈orbitSupport h h (u i)
  · obtain ⟨i,hi⟩ := he
    rw [orbitFamily_at h u z hd i y hi]
    rw [orbitFamily_at h u C hd i y hi]
    exact hz i
  · have hh (i : ι) : y∉orbitSupport h h (u i) := fun hi => he ⟨i,hi⟩
    rw [orbitFamily_outside h u z y hh]
    rw [orbitFamily_outside h u C y hh]
    simp

theorem cappedOrbit_reconstruct (h : G) (u : ι → G) (C : ι → ℤ)
    (hd : FamilyDisjoint h u) (q : G → ℤ)
    (hcap : ∀ y,0≤q y ∧ q y≤orbitFamilyPotential h u C y)
    (hl : ∀ y,q (h*y)=q y) (hr : ∀ y,q (y*h)=q y) :
    q=orbitFamilyPotential h u (fun i => q (u i)) := by
  classical
  funext y
  by_cases he : ∃ i,y∈orbitSupport h h (u i)
  · obtain ⟨i,hi⟩ := he
    rw [orbitFamily_at h u (fun i => q (u i)) hd i y hi]
    exact int_shift_orbit_constant h q hl hr (u i) y ((mem_orbitSupport _ _ _ _).mp hi)
  · have hh (i : ι) : y∉orbitSupport h h (u i) := fun hi => he ⟨i,hi⟩
    rw [orbitFamily_outside h u (fun i => q (u i)) y hh]
    have hc := hcap y
    rw [orbitFamily_outside h u C y hh] at hc
    omega

def CappedDenumerant (d : ι → ℕ) (C : ι → ℤ) (t : ℤ) :=
  {z : ι → ℤ // (∀ i, 0 ≤ z i ∧ z i ≤ C i) ∧ ∑ i : ι, (d i : ℤ)*z i = t}

def CappedCompletion (h : G) (u : ι → G) (n : ℕ) (C : ι → ℤ) (t : ℤ) :=
  {w : G × G → ℤ // (∀ p,0≤w p) ∧ ActualReads w
    (weightedInput 1 h (orbitFamilyPotential h u C) ((n:ℤ)*t))
    (orbitFamilyPotential h u C) (orbitFamilyPotential h u C) (orbitFamilyPotential h u C)}

def cappedDenumerantEquiv (h : G) (u : ι → G) (d : ι → ℕ) (n : ℕ) (C : ι → ℤ) (t : ℤ)
    (hne : h≠1) (hn : 0<n) (hdis : FamilyDisjoint h u) (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    CappedDenumerant d C t ≃ CappedCompletion h u n C t where
  toFun z := by
    let b := orbitFamilyPotential h u C
    let q := orbitFamilyPotential h u z.val
    have hmass : mass q=(n:ℤ)*t := by
      unfold q
      rw [orbitFamily_mass]
      simp_rw [hc,Nat.cast_mul]
      have he : (∑ i : ι,(n:ℤ)*(d i:ℤ)*z.val i)=(n:ℤ)*∑ i : ι,(d i:ℤ)*z.val i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [he,z.property.2]
    have hcap := cappedOrbit_cap h u C z.val hdis z.property.1
    have hw := (baseline_word_equations_iff h b q).mpr ⟨orbitFamily_left h u z.val,orbitFamily_right h u z.val⟩
    refine ⟨weightedIntLaw 1 h b q,weighted_intLaw_nonnegative 1 h b q hcap,?_⟩
    have hh := weighted_baseline_reads h b q hw
    rwa [hmass] at hh
  invFun w := by
    let b := orbitFamilyPotential h u C
    let q : G → ℤ := fun y => w.val (h,y)
    let z : ι → ℤ := fun i => q (u i)
    have hh := positive_baseline_decompose h b ((n:ℤ)*t) hne w.val w.property.1 w.property.2
    change (∀ y,0≤q y ∧ q y≤b y) ∧ mass q=(n:ℤ)*t ∧
      IntWordEquations 1 h b b b q ∧ w.val=weightedIntLaw 1 h b q at hh
    have hinv := (baseline_word_equations_iff h b q).mp hh.2.2.1
    have he : q=orbitFamilyPotential h u z :=
      cappedOrbit_reconstruct h u C hdis q hh.1 hinv.1 hinv.2
    have hsum := hh.2.1
    rw [he,orbitFamily_mass] at hsum
    simp_rw [hc,Nat.cast_mul] at hsum
    have heq : (∑ i : ι,(n:ℤ)*(d i:ℤ)*z i)=(n:ℤ)*∑ i : ι,(d i:ℤ)*z i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [heq] at hsum
    refine ⟨z,fun i => ?_,?_⟩
    · have hi := hh.1 (u i)
      change 0≤z i ∧ z i≤b (u i) at hi
      rw [show b (u i)=C i from orbitFamily_at_anchor h u C hdis i] at hi
      exact hi
    · have hn' : (n:ℤ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
      apply mul_left_cancel₀ hn'
      exact hsum
  left_inv z := by
    apply Subtype.ext
    funext i
    change weightedIntLaw 1 h (orbitFamilyPotential h u C) (orbitFamilyPotential h u z.val) (h,u i)=z.val i
    rw [weighted_rotor_row h hne,orbitFamily_at_anchor h u z.val hdis i]
  right_inv w := by
    apply Subtype.ext
    let b := orbitFamilyPotential h u C
    let q : G → ℤ := fun y => w.val (h,y)
    let z : ι → ℤ := fun i => q (u i)
    have hh := positive_baseline_decompose h b ((n:ℤ)*t) hne w.val w.property.1 w.property.2
    change (∀ y,0≤q y ∧ q y≤b y) ∧ mass q=(n:ℤ)*t ∧
      IntWordEquations 1 h b b b q ∧ w.val=weightedIntLaw 1 h b q at hh
    have hinv := (baseline_word_equations_iff h b q).mp hh.2.2.1
    have he : q=orbitFamilyPotential h u z :=
      cappedOrbit_reconstruct h u C hdis q hh.1 hinv.1 hinv.2
    change weightedIntLaw 1 h b (orbitFamilyPotential h u z)=w.val
    rw [←he,←hh.2.2.2]

def cappedDenumerantComplement (d : ι → ℕ) (C : ι → ℤ) (t : ℤ) :
    CappedDenumerant d C t ≃
      CappedDenumerant d C ((∑ i : ι,(d i:ℤ)*C i)-t) where
  toFun z := ⟨fun i => C i-z.val i,fun i => by
      change 0 ≤ C i-z.val i ∧ C i-z.val i ≤ C i
      have hi := z.property.1 i
      omega,by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,z.property.2]⟩
  invFun z := ⟨fun i => C i-z.val i,fun i => by
      change 0 ≤ C i-z.val i ∧ C i-z.val i ≤ C i
      have hi := z.property.1 i
      omega,by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,z.property.2]
    ring⟩
  left_inv z := by apply Subtype.ext; funext i; ring
  right_inv z := by apply Subtype.ext; funext i; ring

theorem capped_shear_signed {N : ℕ} [NeZero N] (b : Shear N → ℤ) (t : ℤ) :
    SignedFeasible (weightedInput 1 (rotor : Shear N) b ((N:ℤ)*t)) b b b := by
  have hw : IntWordEquations 1 (rotor : Shear N) b b b (fun _ => 0) :=
    (baseline_word_equations_iff _ _ _).mpr ⟨fun _ => rfl,fun _ => rfl⟩
  apply (weighted_signed_iff _ _ _ _ _ _ _ hw).mpr
  have hm : mass (fun _ : Shear N => (0:ℤ))=0 := by simp [mass]
  have hz := orderOf_smul_twistedU (rotor : Shear N)
  rw [rotor_order] at hz
  rw [hm,sub_zero,mul_comm,mul_smul,hz,smul_zero]

theorem capped_real_interval (h : G) (b : G → ℤ) (r : ℤ)
    (hne : h≠1) (hb : ∀ y,0≤b y) (hl : ∀ y,b (h*y)=b y) (hr : ∀ y,b (y*h)=b y) :
    RealFeasible (weightedInput 1 h b r) b b b ↔ 0≤r ∧ r≤mass b := by
  rw [weighted_real_iff _ _ _ _ _ _ hne]
  have hm : ((mass b:ℤ):ℝ)=∑ y:G,(b y:ℝ) := by unfold mass; push_cast; rfl
  constructor
  · rintro ⟨f,hcap,hs,_⟩
    have h0 : 0≤(r:ℝ) := hs ▸ Finset.sum_nonneg (fun y _ => (hcap y).1)
    have h1 : (r:ℝ)≤(mass b:ℝ) := by rw [←hs,hm]; exact Finset.sum_le_sum (fun y _ => (hcap y).2)
    exact ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
  · rintro ⟨h0,h1⟩
    by_cases hzero : mass b=0
    · have hr0 : r=0 := by omega
      refine ⟨fun _ => 0,fun y => ⟨le_rfl,by change (0:ℝ)≤(b y:ℝ); exact_mod_cast hb y⟩,?_,?_⟩
      · simp [hr0]
      · unfold RealWordEquations
        simp
    · have hm0 : 0≤mass b := Finset.sum_nonneg (fun y _ => hb y)
      have hmp : (0:ℝ)<(mass b:ℝ) := by exact_mod_cast lt_of_le_of_ne hm0 (Ne.symm hzero)
      let s : ℝ := (r:ℝ)/(mass b:ℝ)
      have hs0 : 0≤s := div_nonneg (by exact_mod_cast h0) hmp.le
      have hs1 : s≤1 := (div_le_one hmp).mpr (by exact_mod_cast h1)
      refine ⟨fun y => s*(b y:ℝ),fun y => ?_,?_,?_⟩
      · have hb0 : (0:ℝ)≤(b y:ℝ) := by exact_mod_cast hb y
        exact ⟨mul_nonneg hs0 hb0, by simpa using mul_le_mul_of_nonneg_right hs1 hb0⟩
      · rw [←Finset.mul_sum,←hm]
        unfold s
        field_simp
      · unfold RealWordEquations
        simp only [one_mul,mul_one,inv_one,sub_self]
        exact ⟨fun y => by rw [hl y]; simp,fun y => by rw [hr y]; simp⟩

theorem universal_shear_capped (d : ι → ℕ) (hd : ∀ i,0<d i) :
    ∃ (N : ℕ) (nz : NeZero N), 1<N ∧
      letI := nz
      ∃ u : ι → Shear N, ∀ (C : ι → ℤ) (t : ℤ),
        Nonempty (CappedDenumerant d C t ≃ CappedCompletion rotor u N C t) := by
  obtain ⟨N,hN,he⟩ := exists_denominator_scale d hd
  let nz : NeZero N := ⟨by omega⟩
  obtain ⟨u,hc,hdis⟩ := exists_denomination_family d hd (fun i => (he i).1) (fun i => (he i).2)
  exact ⟨N,nz,hN,u,fun C t => ⟨cappedDenumerantEquiv rotor u d N C t (rotor_ne_one hN) (by omega) hdis hc⟩⟩

theorem cappedOrbit_mass (h : G) (u : ι → G) (d : ι → ℕ) (n : ℕ)
    (C : ι → ℤ) (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    mass (orbitFamilyPotential h u C)=(n:ℤ)*∑ i : ι,(d i:ℤ)*C i := by
  rw [orbitFamily_mass,Finset.mul_sum]
  simp_rw [hc,Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_capped_real_iff (h : G) (u : ι → G) (d : ι → ℕ) (n : ℕ)
    (C : ι → ℤ) (t : ℤ) (hne : h≠1) (hn : 0<n) (hC : ∀ i,0≤C i)
    (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    RealFeasible (weightedInput 1 h (orbitFamilyPotential h u C) ((n:ℤ)*t))
      (orbitFamilyPotential h u C) (orbitFamilyPotential h u C) (orbitFamilyPotential h u C) ↔
      0≤t ∧ t≤∑ i : ι,(d i:ℤ)*C i := by
  have hb : ∀ y,0≤orbitFamilyPotential h u C y := by
    intro y
    unfold orbitFamilyPotential
    apply Finset.sum_nonneg
    intro i _
    split <;> simp [hC i]
  rw [capped_real_interval h _ _ hne hb (orbitFamily_left h u C) (orbitFamily_right h u C),
    cappedOrbit_mass h u d n C hc]
  have hn' : (0:ℤ)<n := by exact_mod_cast hn
  rw [mul_nonneg_iff_of_pos_left hn',mul_le_mul_iff_of_pos_left hn']

def actual_capped_complement (h : G) (u : ι → G) (d : ι → ℕ) (n : ℕ)
    (C : ι → ℤ) (t : ℤ) (hne : h≠1) (hn : 0<n)
    (hd : FamilyDisjoint h u) (hc : ∀ i,(orbitSupport h h (u i)).card=n*d i) :
    CappedCompletion h u n C t ≃
    CappedCompletion h u n C ((∑ i : ι,(d i:ℤ)*C i)-t) :=
  (cappedDenumerantEquiv h u d n C t hne hn hd hc).symm.trans
    ((cappedDenumerantComplement d C t).trans
      (cappedDenumerantEquiv h u d n C _ hne hn hd hc))

theorem universal_shear_capped_full (d : ι → ℕ) (hd : ∀ i,0<d i) :
    ∃ (N : ℕ) (nz : NeZero N), 1<N ∧
      letI := nz
      ∃ u : ι → Shear N, ∀ (C : ι → ℤ) (t : ℤ),
        let b := orbitFamilyPotential rotor u C
        SignedFeasible (weightedInput 1 (rotor : Shear N) b ((N:ℤ)*t)) b b b ∧
        ((∀ i,0≤C i) →
          (RealFeasible (weightedInput 1 (rotor : Shear N) b ((N:ℤ)*t)) b b b ↔
            0≤t ∧ t≤∑ i : ι,(d i:ℤ)*C i)) ∧
        Nonempty (CappedDenumerant d C t ≃ CappedCompletion rotor u N C t) := by
  obtain ⟨N,hN,he⟩ := exists_denominator_scale d hd
  let nz : NeZero N := ⟨by omega⟩
  obtain ⟨u,hc,hdis⟩ := exists_denomination_family d hd (fun i => (he i).1) (fun i => (he i).2)
  refine ⟨N,nz,hN,u,fun C t => ?_⟩
  exact ⟨capped_shear_signed _ t,
    fun hC => actual_capped_real_iff rotor u d N C t (rotor_ne_one hN) (by omega) hC hc,
    ⟨cappedDenumerantEquiv rotor u d N C t (rotor_ne_one hN) (by omega) hdis hc⟩⟩

end
end D5.S3.Combinatorics.Probability.ObserverCappedCompletion
