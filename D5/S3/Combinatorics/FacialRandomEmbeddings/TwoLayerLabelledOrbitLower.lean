/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower
   mirror-E: none(waiver:literal-arbitrary-row-conditional-pair-hit)
   anchors: []
   utility: none
   digest: Arbitrary full labelled Markov rows obey exact conditional latent invention bound. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.TwoLayerMarkovRisk

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.TwoLayerLabelledOrbitLower
open EqualExcessBudgetDecision TwoLayerMarkovRisk
noncomputable section
set_option autoImplicit false

variable {α : Type*} [Fintype α] [DecidableEq α]

def containingLatents (i : α) (s : ℕ) : Finset (Finset α) :=
  (Finset.univ.powersetCard s).filter fun S => i∈S

def pairHit (K : Finset α→Finset α→ℝ) (i : α) (S : Finset α) : ℝ :=
  ∑ V ∈ S.powersetCard 2, K {i} V

private theorem containing_count (i : α) (s : ℕ) (hs : 1≤s) :
    (containingLatents i s).card=(Fintype.card α-1).choose (s-1) := by
  have he : containingLatents i s=
      (Finset.univ.powersetCard s).filter fun S => ({i}:Finset α)⊆S := by
    ext S
    simp [containingLatents,Finset.singleton_subset_iff]
  rw [he,Finset.card_filter_powersetCard_subset {i} Finset.univ s
    (Finset.subset_univ _) (by simpa using hs)]
  simp

private theorem pair_superset_count (i : α) (s : ℕ) (hs : 2≤s)
    (V : Finset α) (hV : V.card=2) :
    ((containingLatents i s).filter fun S => V⊆S).card≤
      (Fintype.card α-2).choose (s-2) := by
  have hj : ∃ j∈V,j≠i := by
    by_contra! h
    have hc : V⊆({i}:Finset α) := by
      intro j hj
      exact Finset.mem_singleton.mpr (h j hj)
    have hn := Finset.card_le_card hc
    simp [hV] at hn
  obtain ⟨j,hj,hji⟩ := hj
  let T : Finset α := {i,j}
  have hc : T.card=2 := by simp [T,hji,Ne.symm hji]
  have hsub :
      ((containingLatents i s).filter fun S=>V⊆S)⊆
      (Finset.univ.powersetCard s).filter fun S=>T⊆S := by
    intro S hS
    have hh := Finset.mem_filter.mp hS
    have hi := Finset.mem_filter.mp hh.1
    refine Finset.mem_filter.mpr ⟨hi.1,?_⟩
    simp [T,Finset.insert_subset_iff,hi.2,hh.2 hj]
  calc
    _ ≤ ((Finset.univ.powersetCard s).filter fun S=>T⊆S).card :=
      Finset.card_le_card hsub
    _ = _ := by
      rw [Finset.card_filter_powersetCard_subset T Finset.univ s
        (Finset.subset_univ _) (by omega),hc,Finset.card_univ]

private theorem pair_mass_budget (K : Finset α→Finset α→ℝ)
    (hK : garbling K) (i : α) :
    (∑ V ∈ Finset.univ.powersetCard 2, K {i} V) ≤ 1-K {i} {i} := by
  classical
  let P : Finset (Finset α) := Finset.univ.powersetCard 2
  have hi : ({i}:Finset α)∉P := by simp [P]
  have hsum : (∑ V ∈ insert {i} P,K {i} V)≤1 := by
    rw [←hK.2 {i}]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun V _ _=>hK.1 {i} V)
  rw [Finset.sum_insert hi] at hsum
  change (∑ V∈P,K {i} V)≤1-K {i} {i}
  linarith only [hsum]

/-- The row is an arbitrary full-labelled stochastic row, not
equivariant and not constrained to containment. Conditional on a true
input singleton i and uniform latent size s containing i, the total
probability that a pair invention has both labels true is bounded by
the without-replacement hit fraction times the entire departure
budget. Every nonincident pair is included in the same bound. -/
theorem actual_arbitrary_singleton_pair_hit
    (K : Finset α→Finset α→ℝ) (hK : garbling K)
    (i : α) (s : ℕ) (hs : 2≤s) (hsN : s≤Fintype.card α)
    (ε : ℝ) (hε : 1-K {i} {i}≤ε) :
    (∑ S ∈ containingLatents i s,pairHit K i S)≤
      ((containingLatents i s).card:ℝ) * ε *
        ((s:ℝ)-1)/((Fintype.card α:ℝ)-1) := by
  classical
  let P : Finset (Finset α) := Finset.univ.powersetCard 2
  let L := containingLatents i s
  have hinner (S : Finset α) :
      pairHit K i S=∑ V∈P,if V⊆S then K {i} V else 0 := by
    have he : P.filter (fun V=>V⊆S)=S.powersetCard 2 := by
      ext V
      simp [P,Finset.mem_powersetCard,and_comm]
    rw [pairHit,←he,Finset.sum_filter]
  have hrewrite :
      (∑ S∈L,pairHit K i S)=
        ∑ V∈P,(((L.filter fun S=>V⊆S).card:ℝ)*K {i} V) := by
    simp_rw [hinner]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro V _
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  let n : ℕ := Fintype.card α
  have hN : 2≤n := hs.trans hsN
  have hratio :
      ((n-2).choose (s-2):ℝ)=
       ((n-1).choose (s-1):ℝ)*((s:ℝ)-1)/((n:ℝ)-1) := by
    have hmul := Nat.choose_mul (n:=n-1) (k:=s-1) (s:=1) (by omega)
    rw [Nat.choose_one_right,Nat.choose_one_right] at hmul
    have hn : n-1-1=n-2 := by omega
    have hz : s-1-1=s-2 := by omega
    rw [hn,hz] at hmul
    have hr : ((n-1).choose (s-1):ℝ)*((s:ℝ)-1)=
        ((n:ℝ)-1)*((n-2).choose (s-2):ℝ) := by
      have hcast := congrArg (fun q : ℕ => (q:ℝ)) hmul
      simp only [Nat.cast_mul,Nat.cast_sub (show 1≤s by omega),
        Nat.cast_sub (show 1≤n by omega),Nat.cast_one] at hcast
      exact hcast
    have hn0 : 0<(n:ℝ)-1 := by
      have hh : (2:ℝ)≤n := by exact_mod_cast hN
      linarith
    apply (eq_div_iff hn0.ne').2
    linarith only [hr, mul_comm (((n-2).choose (s-2):ℝ)) ((n:ℝ)-1)]
  change (∑ S∈L,pairHit K i S)≤(L.card:ℝ)*ε*
      ((s:ℝ)-1)/((n:ℝ)-1)
  rw [hrewrite]
  calc
    _ ≤ ∑ V∈P,(((n-2).choose (s-2):ℝ)*K {i} V) := by
      apply Finset.sum_le_sum
      intro V hV
      have hc := (Finset.mem_powersetCard.mp hV).2
      have hh := pair_superset_count i s hs V hc
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (hK.1 {i} V)
    _ = ((n-2).choose (s-2):ℝ)*∑ V∈P,K {i} V := by rw [Finset.mul_sum]
    _ ≤ ((n-2).choose (s-2):ℝ)*ε :=
      mul_le_mul_of_nonneg_left ((pair_mass_budget K hK i).trans hε) (by positivity)
    _ = _ := by
      have hL : L.card=(n-1).choose (s-1) := containing_count i s (by omega)
      rw [hratio,hL]
      ring



private theorem actual_true_pair_event_upper (B : ℝ) (hB : 0<B)
    (K : Finset α→Finset α→ℝ) (hK : garbling K) (S : Latent α) :
    (∑ V∈S.val.powersetCard 2,∑ U : Finset α,layerKernel B S U*K U V)≤
      pairWeight B ((S.val.card:ℝ)-1)+
      (1-pairWeight B ((S.val.card:ℝ)-1))/(S.val.card:ℝ)*
        (∑ i∈S.val,pairHit K i S.val) := by
  classical
  let s : ℝ := S.val.card
  let c : ℝ := B/(s*(s-1+B))
  have hs : 0<s := by
    change (0:ℝ)<S.val.card
    exact_mod_cast Finset.card_pos.mpr S.property
  have hs1 : 1≤s := by
    change (1:ℝ)≤S.val.card
    exact_mod_cast Finset.card_pos.mpr S.property
  have hd : 0<s-1+B := by linarith
  have cnonneg : 0≤c := by dsimp [c]; positivity
  have hc : c=(1-pairWeight B (s-1))/s := by
    unfold c pairWeight
    field_simp [hs.ne',hd.ne'] <;> ring
  let P := S.val.powersetCard 2
  let H : Finset α→ℝ := fun U=>∑ V∈P,K U V
  have hH : ∀ U, H U≤1 := by
    intro U
    rw [←hK.2 U]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun V _ _=>hK.1 U V)
  have hsplit :
      (∑ V∈P,∑ U : Finset α,layerKernel B S U*K U V)=
      ∑ U : Finset α,layerKernel B S U*H U := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro U _
    exact (Finset.mul_sum _ _ _).symm
  have hpoint (U : Finset α) :
      layerKernel B S U*H U≤
      (if U⊆S.val ∧ U.card=1 then c*H U else 0)+
      (if U⊆S.val ∧ U.card=2 then layerKernel B S U else 0) := by
    by_cases hU : U⊆S.val
    · by_cases h1 : U.card=1
      · have h2 : U.card≠2 := by omega
        simp [layerKernel,hU,h1,h2,c,s]
      · by_cases h2 : U.card=2
        · have hnon : 0≤layerKernel B S U := by
            simp [layerKernel,hU,h1,h2]
            change 0≤2/(s*(s-1+B))
            positivity
          simp only [hU,true_and,h1,h2,if_false,if_true,zero_add]
          simpa using mul_le_mul_of_nonneg_left (hH U) hnon
        · simp [layerKernel,hU,h1,h2]
    · simp [layerKernel,hU]
  have hfilter (k : ℕ) :
      Finset.univ.filter (fun U : Finset α=>U⊆S.val ∧ U.card=k)=
        S.val.powersetCard k := by
    ext U
    simp [Finset.mem_powersetCard]
  have hsingle :
      (∑ U : Finset α,if U⊆S.val ∧ U.card=1 then c*H U else 0)=
      c*(∑ i∈S.val,pairHit K i S.val) := by
    rw [←Finset.sum_filter,hfilter,Finset.powersetCard_one,Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.mul_sum]
    rfl
  have hpair :
      (∑ U : Finset α,if U⊆S.val ∧ U.card=2 then layerKernel B S U else 0)=
        pairWeight B (s-1) := by
    rw [←Finset.sum_filter,hfilter]
    exact (layer_mass_and_physical_specialization B hB S).1.2
  change (∑ V∈P,∑ U : Finset α,layerKernel B S U*K U V)≤
      pairWeight B (s-1)+(1-pairWeight B (s-1))/s*(∑ i∈S.val,pairHit K i S.val)
  rw [hsplit,←hc]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun U _=>hpoint U)
  rw [Finset.sum_add_distrib,hsingle,hpair] at hh
  linarith only [hh]

/-- A literal true-pair event at every latent S bounds the mean of
actual input-singleton rows; summing over all latent sets derives the
forward risk lower with no equivariance or containment premise. -/
theorem actual_full_label_forward_lower (A B : ℝ) (hA : 0<A) (hAB : A<B)
    (K : Finset α→Finset α→ℝ) (hK : garbling K)
    (s : ℕ) (hs : 2≤s) (hsN : s≤Fintype.card α)
    (ε : ℝ) (hε : 0≤ε) (hrow : ∀ i : α,1-K {i} {i}≤ε)
    (hE : ∀ S : Latent α,S.val.card=s→
      pairWeight A ((s:ℝ)-1)-ε≤
        ∑ V∈S.val.powersetCard 2,∑ U : Finset α,layerKernel B S U*K U V) :
    forwardGap A B ((Fintype.card α:ℝ)-1) ((s:ℝ)-1)≤ε := by
  classical
  let n : ℕ := Fintype.card α
  let C := (Finset.univ : Finset α).powersetCard s
  let w := pairWeight A ((s:ℝ)-1)
  let z := pairWeight B ((s:ℝ)-1)
  let f : ℝ := ((s:ℝ)-1)/((n:ℝ)-1)
  have hn : 2≤n := hs.trans hsN
  have hnr : (2:ℝ)≤n := by exact_mod_cast hn
  have hsr : (2:ℝ)≤s := by exact_mod_cast hs
  have hsnr : (s:ℝ)≤n := by exact_mod_cast hsN
  have hs0 : (0:ℝ)<s := by linarith
  have hn0 : 0<(n:ℝ)-1 := by linarith
  have hz : z≤1 := by
    dsimp [z,pairWeight]
    have hd : 0<(s:ℝ)-1+B := by linarith
    exact (div_le_one hd).2 (by linarith)
  have hC : C.card=n.choose s := by simp [C,n]
  have hC0 : 0<(C.card:ℝ) := by rw [hC]; exact_mod_cast Nat.choose_pos hsN
  have htotal :
      (∑ S∈C,∑ i∈S,pairHit K i S)=
      ∑ i : α,∑ S∈containingLatents i s,pairHit K i S := by
    have hi (S : Finset α) :
        (∑ i∈S,pairHit K i S)=∑ i : α,if i∈S then pairHit K i S else 0 := by
      have he : Finset.univ.filter (fun i=>i∈S)=S := by ext i; simp
      rw [←Finset.sum_filter,he]
    simp_rw [hi]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [←Finset.sum_filter]
    rfl
  have hchoose : (n:ℝ)*((n-1).choose (s-1):ℝ)=(C.card:ℝ)*(s:ℝ) := by
    rw [hC]
    have h := Nat.choose_mul (n:=n) (k:=s) (s:=1) (by omega)
    rw [Nat.choose_one_right,Nat.choose_one_right] at h
    exact_mod_cast h.symm
  have hbound :
      (∑ S∈C,∑ i∈S,pairHit K i S)≤(C.card:ℝ)*s*ε*f := by
    rw [htotal]
    calc
      _ ≤ ∑ i : α,(((containingLatents i s).card:ℝ)*ε*
          ((s:ℝ)-1)/((n:ℝ)-1)) := by
        apply Finset.sum_le_sum
        intro i _
        exact actual_arbitrary_singleton_pair_hit K hK i s hs hsN ε (hrow i)
      _ = _ := by
        simp_rw [containing_count _ s (by omega)]
        rw [Finset.sum_const,nsmul_eq_mul]
        simp only [Finset.card_univ]
        change (n:ℝ)*(((n-1).choose (s-1):ℝ)*ε*((s:ℝ)-1)/((n:ℝ)-1)) =
          (C.card:ℝ)*s*ε*f
        rw [←hchoose]
        dsimp [f]
        ring
  have hE' (S : Finset α) (hS : S∈C) :
      w-ε≤z+(1-z)/(s:ℝ)*(∑ i∈S,pairHit K i S) := by
    have hc := (Finset.mem_powersetCard.mp hS).2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let T : Latent α := ⟨S,hne⟩
    have hh := (hE T hc).trans (actual_true_pair_event_upper B
      (lt_trans hA hAB) K hK T)
    simpa [T,hc,w,z] using hh
  have hsum := Finset.sum_le_sum (s:=C) (fun S hS=>hE' S hS)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hbound (div_nonneg (sub_nonneg.mpr hz) hs0.le)
  have he : (1-z)/(s:ℝ)*((C.card:ℝ)*s*ε*f)=
      (C.card:ℝ)*((1-z)*ε*f) := by field_simp [hs0.ne'] <;> ring
  rw [he] at hmul
  have hpair : (C.card:ℝ)*(w-ε)≤(C.card:ℝ)*(z+(1-z)*ε*f) := by
    linarith only [hsum,hmul]
  have hlast : w-ε≤z+(1-z)*ε*f := by
    apply (mul_le_mul_iff_right₀ hC0).1
    simpa only [mul_comm (C.card:ℝ)] using hpair
  obtain ⟨hh,_,_⟩ := two_layer_event_certificates A B ((n:ℝ)-1) ((s:ℝ)-1)
    ε hA hAB (by linarith) (by linarith) (by linarith) hε
  apply hh.mpr
  change w-ε≤z+(1-z)*ε*f
  exact hlast


/-- Exact double counting of all latent subsets of prescribed size
and all true observations of a prescribed smaller size. -/
private theorem sum_all_latent_class (s k : ℕ) (hk : k≤s)
    (H : Finset α→ℝ) :
    (∑ S∈(Finset.univ : Finset α).powersetCard s,∑ U∈S.powersetCard k,H U)=
      ((Fintype.card α-k).choose (s-k):ℝ)*
        ∑ U∈(Finset.univ : Finset α).powersetCard k,H U := by
  classical
  let P := (Finset.univ : Finset α).powersetCard k
  let C := (Finset.univ : Finset α).powersetCard s
  have he (S : Finset α) : P.filter (fun U=>U⊆S)=S.powersetCard k := by
    ext U
    simp [P,Finset.mem_powersetCard,and_comm]
  change (∑ S∈C,∑ U∈S.powersetCard k,H U)=_
  simp_rw [←he,Finset.sum_filter]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have hu := Finset.mem_powersetCard.mp hU
  dsimp [C]
  rw [Finset.card_filter_powersetCard_subset U Finset.univ s hu.1
    (by rw [hu.2]; exact hk),Finset.card_univ,hu.2]
  simp [Finset.subset_univ]

private def globalClassMean (k : ℕ) (H : Finset α→ℝ) : ℝ :=
  (∑ U∈(Finset.univ : Finset α).powersetCard k,H U)/
    ((Fintype.card α).choose k:ℝ)

/-- Uniform latent averaging preserves the global uniform mean of
each actual size class; the mixture weights are the parameterized
physical class masses. This holds for arbitrary real row observable. -/
private theorem actual_layer_averaged_observable
    (A : ℝ) (hA : 0<A) (s : ℕ) (hs : 2≤s) (hsN : s≤Fintype.card α)
    (H : Finset α→ℝ) :
    (∑ S∈(Finset.univ : Finset α).powersetCard s,
      ∑ U∈S.powersetCard 1,A/((s:ℝ)*(s-1+A))*H U)+
      (∑ S∈(Finset.univ : Finset α).powersetCard s,
      ∑ U∈S.powersetCard 2,2/((s:ℝ)*(s-1+A))*H U)=
    ((Fintype.card α).choose s:ℝ)*
      ((1-pairWeight A ((s:ℝ)-1))*globalClassMean 1 H+
      pairWeight A ((s:ℝ)-1)*globalClassMean 2 H) := by
  classical
  let n : ℕ := Fintype.card α
  have hn : 2≤n := hs.trans hsN
  have hs0 : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have hsr : (2:ℝ)≤s := by exact_mod_cast hs
  have hd : 0<(s:ℝ)-1+A := by linarith
  have h1 : 0<(n.choose 1:ℝ) := by exact_mod_cast Nat.choose_pos (show 1≤n by omega)
  have h2 : 0<(n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [sum_all_latent_class s 1 (by omega),sum_all_latent_class s 2 hs]
  simp_rw [←Finset.mul_sum]
  unfold globalClassMean pairWeight
  have hchoose1 : (n.choose s:ℝ)*(s:ℝ)=
      (n.choose 1:ℝ)*((n-1).choose (s-1):ℝ) := by
    rw [Nat.choose_one_right]
    have h := Nat.choose_mul (n:=n) (k:=s) (s:=1) (by omega)
    simp only [Nat.choose_one_right] at h
    exact_mod_cast h
  have hchoose2 : (n.choose s:ℝ)*(s.choose 2:ℝ)=
      (n.choose 2:ℝ)*((n-2).choose (s-2):ℝ) := by
    exact_mod_cast Nat.choose_mul (n:=n) (k:=s) (s:=2) hs
  rw [Nat.cast_choose_two] at hchoose2
  have hc1 : ((n-1).choose (s-1):ℝ)*(A/((s:ℝ)*(s-1+A)))=
      (n.choose s:ℝ)*(1-((s:ℝ)-1)/((s:ℝ)-1+A))/(n.choose 1:ℝ) := by
    field_simp [hs0.ne',hd.ne',h1.ne'] <;> linear_combination -A*hchoose1
  have hc2 : ((n-2).choose (s-2):ℝ)*(2/((s:ℝ)*(s-1+A)))=
      (n.choose s:ℝ)*(((s:ℝ)-1)/((s:ℝ)-1+A))/(n.choose 2:ℝ) := by
    field_simp [hs0.ne',hd.ne',h2.ne'] <;> linear_combination -2*hchoose2
  rw [←mul_assoc,hc1,←mul_assoc,hc2]
  ring


private theorem layer_sum_by_class (A : ℝ) (S : Latent α) (H : Finset α→ℝ) :
    (∑ U : Finset α,layerKernel A S U*H U)=
      (∑ U∈S.val.powersetCard 1,A/((S.val.card:ℝ)*(S.val.card-1+A))*H U)+
      (∑ U∈S.val.powersetCard 2,2/((S.val.card:ℝ)*(S.val.card-1+A))*H U) := by
  classical
  have he (U : Finset α) : layerKernel A S U*H U=
      (if U⊆S.val ∧ U.card=1 then A/((S.val.card:ℝ)*(S.val.card-1+A))*H U else 0)+
      (if U⊆S.val ∧ U.card=2 then 2/((S.val.card:ℝ)*(S.val.card-1+A))*H U else 0) := by
    by_cases hU : U⊆S.val
    · by_cases h1 : U.card=1
      · have h2 : U.card≠2 := by omega
        simp [layerKernel,hU,h1,h2]
      · by_cases h2 : U.card=2 <;> simp [layerKernel,hU,h1,h2]
    · simp [layerKernel,hU]
  simp_rw [he]
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
  have hf (k : ℕ) : Finset.univ.filter (fun U : Finset α=>U⊆S.val∧U.card=k)=
      S.val.powersetCard k := by ext U; simp [Finset.mem_powersetCard]
  rw [hf,hf]

private def totalRowClass (K : Finset α→Finset α→ℝ) (k : ℕ) (U : Finset α) : ℝ :=
  ∑ V∈(Finset.univ : Finset α).powersetCard k,K U V

private theorem total_row_classes_budget (K : Finset α→Finset α→ℝ)
    (hK : garbling K) (U : Finset α) :
    totalRowClass K 1 U+totalRowClass K 2 U≤1 := by
  let P := (Finset.univ : Finset α).powersetCard 1
  let Q := (Finset.univ : Finset α).powersetCard 2
  have hd : Disjoint P Q := by
    refine Finset.disjoint_left.mpr ?_
    intro V hp hq
    have h1 := (Finset.mem_powersetCard.mp hp).2
    have h2 := (Finset.mem_powersetCard.mp hq).2
    omega
  change (∑ V∈P,K U V)+(∑ V∈Q,K U V)≤1
  rw [←Finset.sum_union hd,←hK.2 U]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun V _ _=>hK.1 U V)

private theorem global_mean_budget (K : Finset α→Finset α→ℝ)
    (hK : garbling K) (k : ℕ) (hk : k≤Fintype.card α) :
    globalClassMean k (totalRowClass K 1)+globalClassMean k (totalRowClass K 2)≤1 := by
  let P := (Finset.univ : Finset α).powersetCard k
  have hd : 0<((Fintype.card α).choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hh : (∑ U∈P,(totalRowClass K 1 U+totalRowClass K 2 U))≤∑ _U∈P,(1:ℝ) :=
    Finset.sum_le_sum (fun U _=>total_row_classes_budget K hK U)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    Finset.card_powersetCard,Finset.card_univ] at hh
  unfold globalClassMean
  rw [←add_div]
  exact (div_le_one hd).2 hh

private theorem averaged_true_event (A : ℝ) (hA : 0<A)
    (K : Finset α→Finset α→ℝ) (hK : garbling K)
    (s k : ℕ) (hs : 2≤s) (hsN : s≤Fintype.card α) (q ε : ℝ)
    (hE : ∀ S : Latent α,S.val.card=s→q-ε≤
      ∑ V∈S.val.powersetCard k,∑ U : Finset α,layerKernel A S U*K U V) :
    q-ε≤(1-pairWeight A ((s:ℝ)-1))*globalClassMean 1 (totalRowClass K k)+
      pairWeight A ((s:ℝ)-1)*globalClassMean 2 (totalRowClass K k) := by
  classical
  let C := (Finset.univ : Finset α).powersetCard s
  let H := totalRowClass K k
  let n := Fintype.card α
  have hB (S : Finset α) (hS : S∈C) :
      q-ε≤(∑ U∈S.powersetCard 1,A/((s:ℝ)*(s-1+A))*H U)+
          (∑ U∈S.powersetCard 2,2/((s:ℝ)*(s-1+A))*H U) := by
    have hc := (Finset.mem_powersetCard.mp hS).2
    let T : Latent α := ⟨S,Finset.card_pos.mp (by omega)⟩
    have h := hE T hc
    have hupper :
        (∑ V∈S.powersetCard k,∑ U : Finset α,layerKernel A T U*K U V)≤
        ∑ U : Finset α,layerKernel A T U*H U := by
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U _
      have hnon : 0≤layerKernel A T U := by
        have hs0 : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
        have hs1 : (1:ℝ)≤s := by exact_mod_cast (show 1≤s by omega)
        unfold layerKernel
        split_ifs <;> simp [T,hc] <;> positivity
      apply mul_le_mul_of_nonneg_left _ hnon
      unfold H totalRowClass
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.powersetCard_mono (Finset.subset_univ _))
        (fun V _ _=>hK.1 U V)
    have hh := h.trans hupper
    rw [layer_sum_by_class] at hh
    simpa [T,hc] using hh
  have hh := Finset.sum_le_sum (s:=C) (fun S hS=>hB S hS)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at hh
  have hC : C.card=n.choose s := by simp [C,n]
  have hd : 0<(n.choose s:ℝ) := by exact_mod_cast Nat.choose_pos hsN
  rw [hC,actual_layer_averaged_observable A hA s hs hsN H] at hh
  apply (mul_le_mul_iff_right₀ hd).1
  change (n.choose s:ℝ)*(q-ε) ≤ (n.choose s:ℝ)*
    ((1-pairWeight A ((s:ℝ)-1))*globalClassMean 1 (totalRowClass K k)+
      pairWeight A ((s:ℝ)-1)*globalClassMean 2 (totalRowClass K k)) at hh
  simpa only [mul_comm (n.choose s:ℝ)] using hh

/-- Reverse arbitrary-label lower from actual true-singleton events
and the full-latent true-pair event. Global means retain all row mass
and cancel the possible singleton-to-pair routes; no kernel symmetry. -/
theorem actual_full_label_reverse_lower (A B : ℝ) (hA : 0<A) (hAB : A<B)
    (K : Finset α→Finset α→ℝ) (hK : garbling K)
    (s : ℕ) (hs : 2≤s) (hsN : s≤Fintype.card α) (ε : ℝ) (hε : 0≤ε)
    (hE : ∀ S : Latent α,S.val.card=s→
      1-pairWeight B ((s:ℝ)-1)-ε≤
        ∑ V∈S.val.powersetCard 1,∑ U : Finset α,layerKernel A S U*K U V)
    (hFull : ∀ S : Latent α,S.val.card=Fintype.card α→
      pairWeight B ((Fintype.card α:ℝ)-1)-ε≤
        ∑ V∈S.val.powersetCard 2,∑ U : Finset α,layerKernel A S U*K U V) :
    reverseGap A B ((Fintype.card α:ℝ)-1) ((s:ℝ)-1)≤ε := by
  let n : ℕ := Fintype.card α
  let M : ℝ := (n:ℝ)-1
  let x : ℝ := (s:ℝ)-1
  let p := globalClassMean 1 (totalRowClass K 2)
  let t := globalClassMean 2 (totalRowClass K 1)
  have hn : 2≤n := hs.trans hsN
  have hnr : (2:ℝ)≤n := by exact_mod_cast hn
  have hsr : (2:ℝ)≤s := by exact_mod_cast hs
  have hsnr : (s:ℝ)≤n := by exact_mod_cast hsN
  have hM : 1≤M := by dsimp [M]; linarith
  have hx : 1≤x := by dsimp [x]; linarith
  have hxM : x≤M := by dsimp [x,M]; linarith
  have hB := lt_trans hA hAB
  have hx0 : 0<x := by linarith
  have hM0 : 0<M := by linarith
  have hwa : 0<pairWeight A x := by unfold pairWeight; positivity
  have hwM : 0<pairWeight A M := by unfold pairWeight; positivity
  have hwa1 : pairWeight A x≤1 := by
    unfold pairWeight
    exact (div_le_one (by positivity)).2 (by linarith)
  have hwM1 : pairWeight A M≤1 := by
    unfold pairWeight
    exact (div_le_one (by positivity)).2 (by linarith)
  have hp0 : 0≤p := by
    unfold p globalClassMean
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro U _
    unfold totalRowClass
    exact Finset.sum_nonneg (fun V _=>hK.1 U V)
  have hb1 := global_mean_budget K hK 1 (by omega)
  have hb2 := global_mean_budget K hK 2 hn
  have h1 := averaged_true_event A hA K hK s 1 hs hsN
    (1-pairWeight B x) ε hE
  have h2 := averaged_true_event A hA K hK n 2 hn (by rfl)
    (pairWeight B M) ε hFull
  change 1-pairWeight B x-ε≤
    (1-pairWeight A x)*globalClassMean 1 (totalRowClass K 1)+
      pairWeight A x*t at h1
  change pairWeight B M-ε≤
    (1-pairWeight A M)*p+
      pairWeight A M*globalClassMean 2 (totalRowClass K 2) at h2
  have b1 : globalClassMean 1 (totalRowClass K 1)≤1-p := by
    dsimp [p]; linarith only [hb1]
  have b2 : globalClassMean 2 (totalRowClass K 2)≤1-t := by
    dsimp [t]; linarith only [hb2]
  have h1' : 1-pairWeight B x-ε≤
      (1-pairWeight A x)*(1-p)+pairWeight A x*t :=
    h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left b1 (sub_nonneg.mpr hwa1)) _)
  have h2' : pairWeight B M-ε≤
      (1-pairWeight A M)*p+pairWeight A M*(1-t) :=
    h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left b2 hwM.le) _)
  have he1 : (1-pairWeight A x)/pairWeight A x=A/x := by
    unfold pairWeight
    field_simp [hx0.ne',show x+A≠0 by positivity] <;> ring
  have he2 : (1-pairWeight A M)/pairWeight A M=A/M := by
    unfold pairWeight
    field_simp [hM0.ne',show M+A≠0 by positivity] <;> ring
  have he3 (u : ℝ) (hu : 0<u) :
      pairWeight B u/pairWeight A u=pairRetention A B u := by
    unfold pairWeight pairRetention
    field_simp [hu.ne',show u+A≠0 by positivity,show u+B≠0 by positivity] <;> ring
  have ht : 1-pairRetention A B x+p*(A/x)-ε/pairWeight A x≤t := by
    rw [←he3 x hx0,←he1]
    apply (mul_le_mul_iff_right₀ hwa).1
    field_simp [hwa.ne'] <;> nlinarith only [h1']
  have ht' : t≤1-pairRetention A B M+p*(A/M)+ε/pairWeight A M := by
    rw [←he3 M hM0,←he2]
    apply (mul_le_mul_iff_right₀ hwM).1
    field_simp [hwM.ne'] <;> nlinarith only [h2']
  have hpmono : p*(A/M)≤p*(A/x) :=
    mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hM0 hx0).2
      (mul_le_mul_of_nonneg_left hxM hA.le)) hp0
  have hlast : pairRetention A B M-ε/pairWeight A M≤
      pairRetention A B x+ε/pairWeight A x := by
    linarith only [ht,ht',hpmono]
  exact (two_layer_event_certificates A B M x ε hA hAB hM hx hxM hε).2.2.mpr hlast


def forwardRoute (e : ℝ) (U V : Finset α) : ℝ :=
  if U.card=1 then (if V=U then 1-e else 0)+
    (if U⊆V ∧ V.card=2 then e/((Fintype.card α:ℝ)-1) else 0)
  else if V=U then 1 else 0

def reverseRoute (r : ℝ) (U V : Finset α) : ℝ :=
  if U.card=2 then (if V=U then r else 0)+
    (if V⊆U ∧ V.card=1 then (1-r)/2 else 0)
  else if V=U then 1 else 0

private theorem containing_pair_count (U S : Finset α) (hU : U.card=1)
    (hUS : U⊆S) :
    ((S.powersetCard 2).filter fun V=>U⊆V).card=S.card-1 := by
  rw [Finset.card_filter_powersetCard_subset U S 2 hUS (by omega),hU,
    show 2-1=1 by decide,Nat.choose_one_right]

/-- The actual optimal-route candidates are stochastic on the FULL
subset alphabet, including otherwise unobservable input rows. Every
forward invented pair contains its input singleton and every reverse
discarded pair yields one of its constituent labels. -/
theorem actual_two_layer_route_budget (e r : ℝ)
    (hN : 2≤Fintype.card α) (he0 : 0≤e) (he1 : e≤1) (hr0 : 0≤r) (hr1 : r≤1) :
    garbling (forwardRoute e : Finset α→Finset α→ℝ) ∧
      garbling (reverseRoute r : Finset α→Finset α→ℝ) := by
  classical
  have hNr : (2:ℝ)≤Fintype.card α := by exact_mod_cast hN
  have hn0 : 0<(Fintype.card α:ℝ)-1 := by linarith
  constructor
  · constructor
    · intro U V
      unfold forwardRoute
      split_ifs <;> positivity
    · intro U
      by_cases hU : U.card=1
      · have hf :
            Finset.univ.filter (fun V : Finset α=>U⊆V ∧ V.card=2)=
              ((Finset.univ : Finset α).powersetCard 2).filter (fun V=>U⊆V) := by
          ext V
          simp [Finset.mem_powersetCard,and_comm]
        have hc := containing_pair_count U Finset.univ hU (Finset.subset_univ _)
        rw [Finset.card_univ] at hc
        have hsum :
            (∑ V : Finset α,if U⊆V ∧ V.card=2 then
              e/((Fintype.card α:ℝ)-1) else 0)=e := by
          rw [←Finset.sum_filter,hf,Finset.sum_const,nsmul_eq_mul,hc,
            Nat.cast_sub (by omega),Nat.cast_one]
          field_simp [hn0.ne']
        simp only [forwardRoute,hU,if_true,Finset.sum_add_distrib]
        rw [hsum]
        simp
      · simp [forwardRoute,hU]
  · constructor
    · intro U V
      unfold reverseRoute
      split_ifs <;> positivity
    · intro U
      by_cases hU : U.card=2
      · have hf : Finset.univ.filter (fun V : Finset α=>V⊆U ∧ V.card=1)=
            U.powersetCard 1 := by
          ext V
          simp [Finset.mem_powersetCard]
        have hsum : (∑ V : Finset α,if V⊆U ∧ V.card=1 then (1-r)/2 else 0)=1-r := by
          rw [←Finset.sum_filter,hf,Finset.sum_const,nsmul_eq_mul,
            Finset.card_powersetCard,hU,Nat.choose_one_right]
          norm_num <;> ring
        simp only [reverseRoute,hU,if_true,Finset.sum_add_distrib]
        rw [hsum]
        simp
      · simp [reverseRoute,hU]

/-- Exact true pair route hit for a singleton and any latent containing it.
For true pair inputs the two routes simply retain them with their stated
probabilities. These are actual finite row sums, not independent-draw
approximations. -/
theorem actual_two_layer_pair_route_hits (e r : ℝ)
    (hN : 2≤Fintype.card α) (U S : Finset α) (hUS : U⊆S) :
    (U.card=1 →
       (∑ V∈S.powersetCard 2,forwardRoute e U V)=
         e*((S.card:ℝ)-1)/((Fintype.card α:ℝ)-1) ∧
       (∑ V∈S.powersetCard 2,reverseRoute r U V)=0) ∧
    (U.card=2 →
       (∑ V∈S.powersetCard 2,forwardRoute e U V)=1 ∧
       (∑ V∈S.powersetCard 2,reverseRoute r U V)=r) := by
  classical
  have hNr : (2:ℝ)≤Fintype.card α := by exact_mod_cast hN
  have hn0 : 0<(Fintype.card α:ℝ)-1 := by linarith
  constructor
  · intro hu
    have hU0 : U∉S.powersetCard 2 := by simp [Finset.mem_powersetCard,hu]
    have hu2 : U.card≠2 := by omega
    have hc := containing_pair_count U S hu hUS
    have hs1 : 1≤S.card := by have hh:=Finset.card_le_card hUS; omega
    constructor
    · simp only [forwardRoute,hu,if_true,Finset.sum_add_distrib]
      have hz : (∑ V∈S.powersetCard 2,if V=U then 1-e else 0)=0 := by
        apply Finset.sum_eq_zero
        intro V hv
        have hn : V≠U := fun he=>hU0 (he ▸ hv)
        simp [hn]
      rw [hz,zero_add]
      have he : (∑ V∈S.powersetCard 2,if U⊆V ∧ V.card=2 then
          e/((Fintype.card α:ℝ)-1) else 0)=
          ∑ V∈S.powersetCard 2,if U⊆V then e/((Fintype.card α:ℝ)-1) else 0 := by
        apply Finset.sum_congr rfl
        intro V hV
        simp [(Finset.mem_powersetCard.mp hV).2]
      rw [he,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hc,
        Nat.cast_sub hs1,Nat.cast_one]
      ring
    · simp only [reverseRoute,hu2,if_false]
      simp [hU0]
  · intro hu
    have hU1 : U.card≠1 := by omega
    have hU : U∈S.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hUS,hu⟩
    constructor
    · simp [forwardRoute,hU1,hU]
    · simp only [reverseRoute,hu,if_true,Finset.sum_add_distrib]
      have hz : (∑ V∈S.powersetCard 2,if V⊆U ∧ V.card=1 then (1-r)/2 else 0)=0 := by
        apply Finset.sum_eq_zero
        intro V hv
        simp [(Finset.mem_powersetCard.mp hv).2]
      rw [hz,add_zero]
      simp [hU]


private theorem pair_event_from_class_rows (A : ℝ) (hA : 0<A) (S : Latent α)
    (K : Finset α→Finset α→ℝ) (b1 b2 : ℝ)
    (h1 : ∀ U∈S.val.powersetCard 1,(∑ V∈S.val.powersetCard 2,K U V)=b1)
    (h2 : ∀ U∈S.val.powersetCard 2,(∑ V∈S.val.powersetCard 2,K U V)=b2) :
    (∑ V∈S.val.powersetCard 2,∑ U : Finset α,layerKernel A S U*K U V)=
      (1-pairWeight A ((S.val.card:ℝ)-1))*b1+
      pairWeight A ((S.val.card:ℝ)-1)*b2 := by
  let s : ℝ := S.val.card
  have hs : 0<s := by
    change (0:ℝ)<S.val.card
    exact_mod_cast Finset.card_pos.mpr S.property
  have hs1 : 1≤s := by
    change (1:ℝ)≤S.val.card
    exact_mod_cast Finset.card_pos.mpr S.property
  have hd : 0<s-1+A := by linarith
  have hw : A/(s-1+A)=1-pairWeight A (s-1) := by
    unfold pairWeight
    field_simp [hd.ne'] <;> ring
  obtain ⟨⟨hm1,hm2⟩,_⟩ := layer_mass_and_physical_specialization A hA S
  rw [show (S.val.card:ℝ)-1+A=s-1+A by rfl,hw] at hm1
  let H : Finset α→ℝ := fun U=>∑ V∈S.val.powersetCard 2,K U V
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum]
  change (∑ U : Finset α,layerKernel A S U*H U)=_
  rw [layer_sum_by_class]
  have hh1 :
      (∑ U∈S.val.powersetCard 1,A/(s*(s-1+A))*H U)=layerMass A S 1*b1 := by
    unfold layerMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U hU
    have hu := Finset.mem_powersetCard.mp hU
    rw [show H U=b1 from h1 U hU]
    simp [layerKernel,hu.1,hu.2,s]
  have hh2 :
      (∑ U∈S.val.powersetCard 2,2/(s*(s-1+A))*H U)=layerMass A S 2*b2 := by
    unfold layerMass
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro U hU
    have hu := Finset.mem_powersetCard.mp hU
    rw [show H U=b2 from h2 U hU]
    simp [layerKernel,hu.1,hu.2,s]
  change (∑ U∈S.val.powersetCard 1,A/(s*(s-1+A))*H U)+
      (∑ U∈S.val.powersetCard 2,2/(s*(s-1+A))*H U)=_
  rw [hh1,hh2,hm1,hm2]

/-- Exact true-pair mass of both actual stochastic labelled routes
on every feasible latent, including singleton. Their mass changes
are precisely the earlier parametric scalar event quantities. -/
theorem actual_two_layer_pair_event_routes (A e r : ℝ) (hA : 0<A)
    (hN : 2≤Fintype.card α) (S : Latent α) :
    (∑ V∈S.val.powersetCard 2,∑ U : Finset α,
        layerKernel A S U*forwardRoute e U V)=
      (1-pairWeight A ((S.val.card:ℝ)-1))*
        (e*((S.val.card:ℝ)-1)/((Fintype.card α:ℝ)-1))+
      pairWeight A ((S.val.card:ℝ)-1) ∧
    (∑ V∈S.val.powersetCard 2,∑ U : Finset α,
        layerKernel A S U*reverseRoute r U V)=
      pairWeight A ((S.val.card:ℝ)-1)*r := by
  constructor
  · have hh := pair_event_from_class_rows A hA S (forwardRoute e)
      (e*((S.val.card:ℝ)-1)/((Fintype.card α:ℝ)-1)) 1
      (fun U hU=>
        ((actual_two_layer_pair_route_hits e r hN U S.val
          (Finset.mem_powersetCard.mp hU).1).1
            (Finset.mem_powersetCard.mp hU).2).1)
      (fun U hU=>
        ((actual_two_layer_pair_route_hits e r hN U S.val
          (Finset.mem_powersetCard.mp hU).1).2
            (Finset.mem_powersetCard.mp hU).2).1)
    simpa using hh
  · have hh := pair_event_from_class_rows A hA S (reverseRoute r)
      0 r
      (fun U hU=>
        ((actual_two_layer_pair_route_hits e r hN U S.val
          (Finset.mem_powersetCard.mp hU).1).1
            (Finset.mem_powersetCard.mp hU).2).2)
      (fun U hU=>
        ((actual_two_layer_pair_route_hits e r hN U S.val
          (Finset.mem_powersetCard.mp hU).1).2
            (Finset.mem_powersetCard.mp hU).2).2)
    simpa using hh

#print axioms actual_two_layer_pair_event_routes
#print axioms actual_two_layer_pair_route_hits
#print axioms actual_two_layer_route_budget
#print axioms actual_full_label_reverse_lower
#print axioms actual_full_label_forward_lower
#print axioms actual_arbitrary_singleton_pair_hit
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.TwoLayerLabelledOrbitLower
