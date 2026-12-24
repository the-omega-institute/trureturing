/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralExchangeableExperiments
   mirror-E: none(waiver:literal-signed-word-exchangeable-experiments)
   anchors: []
   utility: none
   digest: The same cap-count stochastic inverse recovers every permutation invariant restriction of the original signed-word law. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDecoderRefinement
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapExcessPolynomial

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
noncomputable section

/-- Symmetric restrictions can be arbitrary Boolean events of the actual
ordered words, not just the collision-free cutoff. -/
def symmetricEvent {n : ℕ} (P : (Fin (n+2) → Fin 64) → Prop) : Prop :=
  ∀ (w : Fin (n+2) → Fin 64) (σ : Equiv.Perm (Fin (n+2))),
    P w → P (fun i => w (σ.symm i))

theorem restriction_mask_transport {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A) (hRB : R⊆B)
    (P : (Fin (n+2)→Fin 64)→Prop) [DecidablePred P] (hP : symmetricEvent P)
    (σ : Equiv.Perm (Fin (n+2))) (hσ : A.map σ.toEmbedding=B)
    {w : Fin (n+2)→Fin 64} (hw : w∈fibre ((physical R δ).filter P) capMask A) :
    (fun i=>w (σ.symm i)) ∈ fibre ((physical R δ).filter P) capMask B := by
  obtain ⟨hw,hA⟩ := Finset.mem_filter.mp hw
  obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hw
  have ht := mask_transport R A B δ hR hRA hRB σ hσ (Finset.mem_filter.mpr ⟨hp,hA⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hP w σ hp'⟩,
    (Finset.mem_filter.mp ht).2⟩

/-- Actual restricted word cardinalities are invariant, regardless of how
many different symmetric statistics enter the restriction. -/
theorem restriction_mask_card_invariant {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A) (hRB : R⊆B) (hc : A.card=B.card)
    (P : (Fin (n+2)→Fin 64)→Prop) [DecidablePred P] (hP : symmetricEvent P) :
    (fibre ((physical R δ).filter P) capMask A).card =
      (fibre ((physical R δ).filter P) capMask B).card := by
  classical
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq A B hc
  have hini : B.map σ.symm.toEmbedding=A := by
    rw [←hσ,Finset.map_map]
    simp
  apply Finset.card_bij' (fun w _ i=>w (σ.symm i)) (fun w _ i=>w (σ i))
  · intro w hw; funext i; simp
  · intro w hw; funext i; simp
  · intro w hw; exact restriction_mask_transport R A B δ hR hRA hRB P hP σ hσ hw
  · intro w hw; exact restriction_mask_transport R B A δ hR hRB hRA P hP σ.symm hini hw

#print axioms restriction_mask_card_invariant

/-- One fixed, state-independent Markov kernel simultaneously recovers
the original cap-mask distribution under every nonempty symmetric
restriction of the physical signed-word law. The kernel depends on the
unrestricted carrier only, not on the event or its probability. -/
theorem literal_universal_symmetric_kernel {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) :
    let S := physical R δ
    ∃ H : labels S (Finset.card∘capMask)→labels S capMask→ℚ,
      (∀ b a,0≤H b a) ∧ (∀ b,∑ a,H b a=1) ∧
      (∀ b a,a.val.card≠b.val→H b a=0) ∧
      (∀ (P : (Fin (n+2)→Fin 64)→Prop) (d : DecidablePred P)
        (_hP : symmetricEvent P) (_hne : (@Finset.filter _ P d S).Nonempty) (a : labels S capMask),
        (∑ b, weight S (@Finset.filter _ P d S) (Finset.card∘capMask) b*H b a)=
          weight S (@Finset.filter _ P d S) capMask a) := by
  dsimp only
  classical
  let S := physical R δ
  refine ⟨refinementKernel S capMask Finset.card,
    refinementKernel_nonneg S capMask Finset.card,
    refinementKernel_mass S capMask Finset.card,?_,?_⟩
  · intro b a h
    have heq : labelMap S capMask Finset.card a≠b := fun h' => h (congrArg Subtype.val h')
    simp [refinementKernel,heq]
  · intro P d hP hne a
    let E := @Finset.filter _ P d S
    have he : E⊆S := Finset.filter_subset _ _
    have hconst (a a' : labels S capMask)
        (ha : labelMap S capMask Finset.card a=labelMap S capMask Finset.card a') :
        acceptance S E capMask a=acceptance S E capMask a' := by
      have hc : a.val.card=a'.val.card := congrArg Subtype.val ha
      have hpin (b : labels S capMask) : R⊆b.val := by
        obtain ⟨w,hw,hb⟩ := Finset.mem_image.mp b.property
        rw [←hb]
        exact (Finset.mem_filter.mp hw).2.1
      have hS := (mask_card_invariant R a.val a'.val δ hR (hpin a) (hpin a') hc).1
      have hE := @restriction_mask_card_invariant n R a.val a'.val δ hR
        (hpin a) (hpin a') hc P d hP
      unfold acceptance
      change ((fibre E capMask a.val).card:ℚ)/(fibre S capMask a.val).card =
        ((fibre E capMask a'.val).card:ℚ)/(fibre S capMask a'.val).card
      rw [hS,show (fibre E capMask a.val).card=(fibre E capMask a'.val).card from hE]
    exact (refinementKernel_common S E he capMask Finset.card hne hconst a).2

#print axioms literal_universal_symmetric_kernel

/-- Exact count-class conditional mask law is uniform on compatible
observed masks. This realizes the universal inverse without needing any
knowledge of the hidden symmetric event. -/
theorem literal_kernel_uniform {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card)
    (b : labels (physical R δ) (Finset.card∘capMask))
    (a : labels (physical R δ) capMask) :
    let S := physical R δ
    refinementKernel S capMask Finset.card b a =
      if labelMap S capMask Finset.card a=b then
        1/((Finset.univ.filter (fun c : labels S capMask =>
          labelMap S capMask Finset.card c=b)).card:ℚ) else 0 := by
  dsimp only
  classical
  let S := physical R δ
  let T := Finset.univ.filter (fun c : labels S capMask =>
    labelMap S capMask Finset.card c=b)
  by_cases ha : labelMap S capMask Finset.card a=b
  · have ht (c : labels S capMask) (hc : c∈T) :
        weight S S capMask c=weight S S capMask a := by
      have he : labelMap S capMask Finset.card c=labelMap S capMask Finset.card a :=
        ((Finset.mem_filter.mp hc).2).trans ha.symm
      have hcard : c.val.card=a.val.card := congrArg Subtype.val he
      have hpin (u : labels S capMask) : R⊆u.val := by
        obtain ⟨w,hw,hu⟩ := Finset.mem_image.mp u.property
        rw [←hu]
        exact (Finset.mem_filter.mp hw).2.1
      have h := (mask_card_invariant R c.val a.val δ hR (hpin c) (hpin a) hcard).1
      unfold weight
      rw [h]
    have hm : weight S S (Finset.card∘capMask) b=(T.card:ℚ)*weight S S capMask a := by
      rw [←weight_coarsen S S (Finset.Subset.refl _) capMask Finset.card b]
      change (∑ c∈T,weight S S capMask c)=_
      rw [Finset.sum_congr rfl ht]
      simp
    have hpos := weight_positive S capMask a
    have hT : 0<(T.card:ℚ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    rw [refinementKernel,ite_eq_left ha,ite_eq_left ha,hm]
    change weight S S capMask a / ((T.card:ℚ)*weight S S capMask a)=1/T.card
    field_simp
  · rw [refinementKernel,ite_eq_right ha,ite_eq_right ha]

#print axioms literal_kernel_uniform
end
end ActualDiamondDecoder

namespace FiniteBlackwellDecision
open scoped BigOperators
variable {A B U : Type*} [Fintype A] [Fintype B] [Fintype U]

/-- A common stochastic inverse preserves all finite decision laws and
therefore every payoff, not just one minimax objective. -/
def liftDecision (H : B→A→ℚ) (K : A→U→ℚ) (b : B) (u : U) : ℚ :=
  ∑ a,H b a*K a u

omit [Fintype B] [Fintype U] in
theorem liftDecision_nonneg (H : B→A→ℚ) (K : A→U→ℚ)
    (hH : ∀ b a,0≤H b a) (hK : ∀ a u,0≤K a u) :
    ∀ b u,0≤liftDecision H K b u := by
  intro b u
  exact Finset.sum_nonneg fun a _=>mul_nonneg (hH b a) (hK a u)

omit [Fintype B] in
theorem liftDecision_mass (H : B→A→ℚ) (K : A→U→ℚ)
    (hH : ∀ b,∑ a,H b a=1) (hK : ∀ a,∑ u,K a u=1) :
    ∀ b,∑ u,liftDecision H K b u=1 := by
  intro b
  unfold liftDecision
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,hK,mul_one]
  exact hH b

omit [Fintype U] in
theorem liftDecision_law (p : A→ℚ) (q : B→ℚ) (H : B→A→ℚ) (K : A→U→ℚ)
    (h : ∀ a,(∑ b,q b*H b a)=p a) (u : U) :
    (∑ b,q b*liftDecision H K b u)=∑ a,p a*K a u := by
  unfold liftDecision
  simp_rw [Finset.mul_sum,←mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,h]

theorem liftDecision_payoff (p : A→ℚ) (q : B→ℚ)
    (H : B→A→ℚ) (K : A→U→ℚ) (v : U→ℚ)
    (h : ∀ a,(∑ b,q b*H b a)=p a) :
    (∑ u,v u*(∑ b,q b*liftDecision H K b u))=
      ∑ u,v u*(∑ a,p a*K a u) := by
  simp_rw [liftDecision_law p q H K h]

#print axioms liftDecision_mass
#print axioms liftDecision_law
#print axioms liftDecision_payoff
end FiniteBlackwellDecision

namespace ActualDiamondDecoder
open scoped BigOperators
open UniformFibreDecoder FiniteBlackwellDecision
noncomputable section

/-- Every finite decision rule observing the full cap mask can be
implemented from count alone, using a single kernel independent of
which symmetric event was conditioned on. This equality holds
simultaneously for all nonempty symmetric restrictions and all
payoff functions, including multi-hypothesis decision problems. -/
theorem literal_count_sufficient_all_decisions {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) {U : Type*} [Fintype U] :
    let S := physical R δ
    ∀ K : labels S capMask→U→ℚ, (∀ a u,0≤K a u) → (∀ a,∑ u,K a u=1) →
      ∃ L : labels S (Finset.card∘capMask)→U→ℚ,
        (∀ b u,0≤L b u) ∧ (∀ b,∑ u,L b u=1) ∧
        (∀ (P : (Fin (n+2)→Fin 64)→Prop) (d : DecidablePred P)
          (_hP : symmetricEvent P) (_hne : (@Finset.filter _ P d S).Nonempty) (v : U→ℚ),
           (∑ u,v u*(∑ b,weight S (@Finset.filter _ P d S) (Finset.card∘capMask) b*L b u)) =
            ∑ u,v u*(∑ a,weight S (@Finset.filter _ P d S) capMask a*K a u)) := by
  dsimp only
  intro K hKn hKm
  obtain ⟨H,hHn,hHm,_,hH⟩ := literal_universal_symmetric_kernel R δ hR
  refine ⟨liftDecision H K,liftDecision_nonneg H K hHn hKn,
    liftDecision_mass H K hHm hKm,?_⟩
  intro P d hP hne v
  exact liftDecision_payoff _ _ H K v (hH P d hP hne)

#print axioms literal_count_sufficient_all_decisions
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open UniformFibreDecoder
noncomputable section

/-- The reverse simulation is the literal deterministic cardinality map.
It works even without exchangeability; together with the universal
symmetric kernel this proves Blackwell equivalence for the entire family. -/
theorem literal_mask_simulates_count_decisions {n : ℕ}
    (R : Finset (Fin (n+2))) (δ : ℕ) {U : Type*} [Fintype U] :
    let S := physical R δ
    ∀ K : labels S (Finset.card∘capMask)→U→ℚ,
      (∀ b u,0≤K b u) → (∀ b,∑ u,K b u=1) →
      ∃ L : labels S capMask→U→ℚ,
        (∀ a u,0≤L a u) ∧ (∀ a,∑ u,L a u=1) ∧
        (∀ E : Finset (Fin (n+2)→Fin 64), E⊆S → ∀ v : U→ℚ,
          (∑ u,v u*(∑ a,weight S E capMask a*L a u)) =
            ∑ u,v u*(∑ b,weight S E (Finset.card∘capMask) b*K b u)) := by
  dsimp only
  classical
  let S := physical R δ
  intro K hKn hKm
  let L := fun (a : labels S capMask) u=>K (labelMap S capMask Finset.card a) u
  refine ⟨L,fun a u=>hKn _ _,fun a=>hKm _,?_⟩
  intro E hES v
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  unfold L
  have h (a : labels S capMask) :
      weight S E capMask a*K (labelMap S capMask Finset.card a) u =
        ∑ b : labels S (Finset.card∘capMask),
          if labelMap S capMask Finset.card a=b then weight S E capMask a*K b u else 0 := by
    rw [Finset.sum_eq_single (labelMap S capMask Finset.card a)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  calc
    (∑ a,weight S E capMask a*K (labelMap S capMask Finset.card a) u) =
        ∑ a,∑ b : labels S (Finset.card∘capMask),
          if labelMap S capMask Finset.card a=b then weight S E capMask a*K b u else 0 :=
      Finset.sum_congr rfl fun a _=>h a
    _ = ∑ b : labels S (Finset.card∘capMask), ∑ a,
          if labelMap S capMask Finset.card a=b then weight S E capMask a*K b u else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [←Finset.sum_filter,←Finset.sum_mul,weight_coarsen S E hES capMask Finset.card b]

#print axioms literal_mask_simulates_count_decisions
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open UniformFibreDecoder
noncomputable section

/-- Universal exact inverse as a closed binomial expression: all
information about local flag multiplicities and the hidden symmetric
condition cancels. -/
theorem literal_kernel_binomial {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card)
    (b : labels (physical R δ) (Finset.card∘capMask))
    (a : labels (physical R δ) capMask) :
    let S := physical R δ
    refinementKernel S capMask Finset.card b a =
      if labelMap S capMask Finset.card a=b then
        1/((n+2-R.card).choose (b.val-R.card):ℚ) else 0 := by
  dsimp only
  classical
  let S := physical R δ
  by_cases ha : labelMap S capMask Finset.card a=b
  · have hc : a.val.card=b.val := congrArg Subtype.val ha
    have hpin : R⊆a.val := by
      obtain ⟨w,hw,hwa⟩ := Finset.mem_image.mp a.property
      rw [←hwa]
      exact (Finset.mem_filter.mp hw).2.1
    have hbr : R.card≤b.val := hc ▸ Finset.card_le_card hpin
    have hj : R.card+(b.val-R.card)=b.val := by omega
    have hA := exact_mask_coeff R a.val δ false hR hpin
    have hB := cap_count_polynomial R δ (b.val-R.card) false hR
    change (fibre S capMask a.val).card=
      18^a.val.card*((noncapPoly false)^(n+2-a.val.card)).coeff δ at hA
    change (fibre S (Finset.card∘capMask) (R.card+(b.val-R.card))).card=
      (n+2-R.card).choose (b.val-R.card)*18^(R.card+(b.val-R.card))*
        ((noncapPoly false)^(n+2-R.card-(b.val-R.card))).coeff δ at hB
    rw [hc] at hA
    rw [hj,show n+2-R.card-(b.val-R.card)=n+2-b.val from by omega] at hB
    have hprod : (fibre S (Finset.card∘capMask) b.val).card=
        (n+2-R.card).choose (b.val-R.card)*(fibre S capMask a.val).card := by
      rw [hB,hA]; ring
    have hpos : (0:ℚ)<(fibre S capMask a.val).card := by
      exact_mod_cast (source_nonempty S capMask a).card_pos
    have hC : (0:ℚ)<(n+2-R.card).choose (b.val-R.card) := by
      have hbound : b.val≤n+2 := by
        rw [←hc]
        simpa using Finset.card_le_univ a.val
      exact_mod_cast Nat.choose_pos (by omega : b.val-R.card≤n+2-R.card)
    have hS : (0:ℚ)<S.card := by
      exact_mod_cast ((source_nonempty S capMask a).mono (Finset.filter_subset _ _)).card_pos
    rw [refinementKernel,ite_eq_left ha,ite_eq_left ha]
    unfold weight
    rw [hprod]
    push_cast
    field_simp
    change ((fibre S capMask a.val).card:ℚ)*S.card/S.card=(fibre S capMask a.val).card
    exact mul_div_cancel_right₀ _ hS.ne'
  · rw [refinementKernel,ite_eq_right ha,ite_eq_right ha]

#print axioms literal_kernel_binomial
end
end ActualDiamondDecoder
