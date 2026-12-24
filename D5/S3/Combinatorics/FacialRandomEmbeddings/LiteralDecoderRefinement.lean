/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralDecoderRefinement
   mirror-E: none(waiver:finite-uniform-conditional-refinement)
   anchors: []
   utility: none
   digest: Concave acceptance envelope and data-processing law for exact finite minimax reconstruction. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCollisionCountGain
import Mathlib.Logic.Equiv.Fintype

namespace ConditionalRefinement
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder
noncomputable section

def envelope (α x r : ℚ) : ℚ := min (x*(1-r)) (((1-x)/α)*(r*(1-r)))

variable {I : Type*}

/-- The complete finite Jensen inequality needs only the exact second
moment variance identity. The minimum of the linear and quadratic
branches retains concavity. -/
theorem envelope_jensen (s : Finset I) (p r : I→ℚ) (P R α x : ℚ)
    (hp : ∀ i∈s,0≤p i) (_hP : 0≤P) (hα : 0<α) (_hx0 : 0≤x) (hx1 : x≤1)
    (hm : ∑ i∈s,p i=P) (hr : ∑ i∈s,p i*r i=P*R) :
    (∑ i∈s,p i*envelope α x (r i))≤P*envelope α x R := by
  have hlinear : (∑ i∈s,p i*(1-r i))=P*(1-R) := by
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,hm,hr]
  have hvar : 0≤∑ i∈s,p i*(r i-R)^2 :=
    Finset.sum_nonneg fun i hi=>mul_nonneg (hp i hi) (sq_nonneg _)
  have heq : (∑ i∈s,p i*(r i-R)^2)=∑ i∈s,p i*r i^2-2*R*(∑ i∈s,p i*r i)+R^2*(∑ i∈s,p i) := by
    calc
      _ = ∑ i∈s,(p i*r i^2-2*R*(p i*r i)+R^2*p i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  rw [heq,hm,hr] at hvar
  have hquad : (∑ i∈s,p i*(r i*(1-r i)))≤P*(R*(1-R)) := by
    have he : (∑ i∈s,p i*(r i*(1-r i)))=(∑ i∈s,p i*r i)-(∑ i∈s,p i*r i^2) := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he,hr]
    linarith only [hvar]
  have hcoef : 0≤(1-x)/α := div_nonneg (sub_nonneg.mpr hx1) hα.le
  have h1 : (∑ i∈s,p i*envelope α x (r i))≤P*(x*(1-R)) := by
    calc
      _ ≤ ∑ i∈s,x*(p i*(1-r i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := mul_le_mul_of_nonneg_left (min_le_left (x*(1-r i)) (((1-x)/α)*(r i*(1-r i)))) (hp i hi)
        unfold envelope
        convert h using 1; ring
      _ = _ := by rw [←Finset.mul_sum,hlinear]; ring
  have h2 : (∑ i∈s,p i*envelope α x (r i))≤P*(((1-x)/α)*(R*(1-R))) := by
    calc
      _ ≤ ∑ i∈s,((1-x)/α)*(p i*(r i*(1-r i))) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := mul_le_mul_of_nonneg_left (min_le_right (x*(1-r i)) (((1-x)/α)*(r i*(1-r i)))) (hp i hi)
        unfold envelope
        convert h using 1; ring
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        convert mul_le_mul_of_nonneg_left hquad hcoef using 1; ring
  unfold envelope
  rcases le_total (x*(1-R)) (((1-x)/α)*(R*(1-R))) with h|h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; exact h2

#print axioms envelope_jensen
end
end ConditionalRefinement

namespace UniformFibreDecoder
open scoped BigOperators
open FiniteDecoder ConditionalRefinement
variable {W A B : Type*} [Fintype W] [DecidableEq W] [DecidableEq A] [DecidableEq B]
noncomputable section

def acceptance (S E : Finset W) (f : W→A) (a : labels S f) : ℚ :=
  (fibre E f a.val).card/(fibre S f a.val).card

def prior (S E : Finset W) : ℚ := (E.card:ℚ)/S.card

omit [Fintype W] [DecidableEq W] in
theorem weight_positive (S : Finset W) (f : W→A) (a : labels S f) :
    0<weight S S f a := by
  unfold weight
  exact div_pos (by exact_mod_cast (source_nonempty S f a).card_pos)
    (by exact_mod_cast (source_nonempty S f a).card_pos.trans_le (Finset.card_le_card (Finset.filter_subset _ _)))

omit [Fintype W] [DecidableEq W] in
theorem prior_positive (S E : Finset W) (he : E⊆S) (hne : E.Nonempty) :
    0<prior S E := by
  unfold prior
  exact div_pos (by exact_mod_cast hne.card_pos) (by exact_mod_cast (hne.mono he).card_pos)

omit [Fintype W] [DecidableEq W] in
theorem acceptance_unit (S E : Finset W) (he : E⊆S) (f : W→A) (a : labels S f) :
    0≤acceptance S E f a ∧ acceptance S E f a≤1 := by
  unfold acceptance
  have hs : (0:ℚ)<(fibre S f a.val).card := by exact_mod_cast (source_nonempty S f a).card_pos
  have hsub : fibre E f a.val⊆fibre S f a.val := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨he (Finset.mem_filter.mp hw).1,(Finset.mem_filter.mp hw).2⟩
  exact ⟨by positivity,(div_le_one₀ hs).2 (by exact_mod_cast Finset.card_le_card hsub)⟩

omit [Fintype W] [DecidableEq W] in
theorem acceptance_weight (S E : Finset W) (he : E⊆S) (f : W→A) (hne : E.Nonempty)
    (a : labels S f) :
    weight S S f a*acceptance S E f a=prior S E*weight S E f a := by
  unfold weight acceptance prior
  have hs : (0:ℚ)<(fibre S f a.val).card := by exact_mod_cast (source_nonempty S f a).card_pos
  have hS : (0:ℚ)<S.card := by exact_mod_cast (hne.mono he).card_pos
  have hE : (0:ℚ)<E.card := by exact_mod_cast hne.card_pos
  field_simp

/-- Express the exact dual at one fibre as the acceptance envelope. This
also holds on empty event fibres without illicit division by zero. -/
theorem dual_acceptance (S E : Finset W) (he : E⊆S) (f : W→A) (hne : E.Nonempty)
    (a : labels S f) (x : ℚ) (hx0 : 0≤x) (_hx1 : x≤1) :
    min (x*(weight S S f a*tv (row S S f a) (row S E f a)))
      ((1-x)*(weight S E f a*tv (row S S f a) (row S E f a)))=
    weight S S f a*envelope (prior S E) x (acceptance S E f a) := by
  let p := weight S S f a
  let q := weight S E f a
  let r := acceptance S E f a
  let α := prior S E
  have hp : 0<p := weight_positive S f a
  have hα : 0<α := prior_positive S E he hne
  have haw : p*r=α*q := acceptance_weight S E he f hne a
  have hru : 0≤r ∧ r≤1 := acceptance_unit S E he f a
  have htv : tv (row S S f a) (row S E f a)=if q=0 then 0 else 1-α*q/p :=
    acceptance_defect S E he f hne a
  change min (x*(p*tv (row S S f a) (row S E f a))) ((1-x)*(q*tv (row S S f a) (row S E f a)))=p*envelope α x r
  rw [htv]
  by_cases hq:q=0
  · have hr : r=0 := by rw [hq,mul_zero] at haw; exact (mul_eq_zero.mp haw).resolve_left hp.ne'
    rw [ite_eq_left hq,hq,hr]
    simp [envelope,hx0]
  · have hr : α*q/p=r := (div_eq_iff hp.ne').2 (by linarith only [haw, mul_comm r p])
    have hq' : q=p*r/α := (eq_div_iff hα.ne').2 (by linarith only [haw,mul_comm q α])
    rw [ite_eq_right hq,hr,hq']
    unfold envelope
    have h1 : x*(p*(1-r))=p*(x*(1-r)) := by ring
    have h2 : (1-x)*(p*r/α*(1-r))=p*(((1-x)/α)*(r*(1-r))) := by ring
    rw [h1,h2]
    exact (mul_min_of_nonneg _ _ hp.le).symm

def labelMap (S : Finset W) (f : W→A) (g : A→B) (a : labels S f) :
    labels S (g∘f) := ⟨g a.val,by
  obtain ⟨w,hw,hf⟩ := Finset.mem_image.mp a.property
  exact Finset.mem_image.mpr ⟨w,hw,congrArg g hf⟩⟩

theorem weight_sum_words (S H : Finset W) (f : W→A) (a : labels S f) :
    weight S H f a=∑ w,if f w=a.val then uniform H w else 0 := by
  simp_rw [←factor S H f a,←Finset.mul_sum,row_mass,mul_one]

theorem weight_coarsen (S H : Finset W) (hHS : H⊆S) (f : W→A) (g : A→B)
    (b : labels S (g∘f)) :
    (∑ a ∈ Finset.univ.filter (fun a=>labelMap S f g a=b), weight S H f a)=
    weight S H (g∘f) b := by
  classical
  simp_rw [weight_sum_words]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : w∈H
  · let a : labels S f := ⟨f w,Finset.mem_image.mpr ⟨w,hHS hw,rfl⟩⟩
    have ha (j : labels S f) : f w=j.val ↔ j=a := by
      constructor
      · intro h; apply Subtype.ext; exact h.symm
      · intro h; rw [h]
    simp_rw [ha]
    by_cases h : g (f w)=b.val
    · have hb : labelMap S f g a=b := Subtype.ext h
      rw [Finset.sum_eq_single a]
      · simp [h,Function.comp_def]
      · intro j _ hj; simp [hj]
      · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩))
    · have hb : labelMap S f g a≠b := fun he=>h (congrArg Subtype.val he)
      rw [Finset.sum_eq_zero]
      · simp [h,Function.comp_def]
      · intro j hj
        have hne : j≠a := by
          intro he; subst j; exact hb (Finset.mem_filter.mp hj).2
        simp [hne]
  · simp [uniform,hw]

#print axioms dual_acceptance
#print axioms weight_coarsen
end
end UniformFibreDecoder

namespace UniformFibreDecoder
open scoped BigOperators
open FiniteDecoder ConditionalRefinement
variable {W A B : Type*} [Fintype W] [DecidableEq W] [DecidableEq A] [DecidableEq B]
noncomputable section

def dualScore (S E : Finset W) (f : W→A) (x : ℚ) :=
  ∑ a : labels S f,min (x*(weight S S f a*tv (row S S f a) (row S E f a)))
    ((1-x)*(weight S E f a*tv (row S S f a) (row S E f a)))

theorem envelope_score (S E : Finset W) (he : E⊆S) (f : W→A) (hne : E.Nonempty)
    (x : ℚ) (hx0 : 0≤x) (hx1 : x≤1) :
    dualScore S E f x=∑ a : labels S f,weight S S f a*envelope (prior S E) x (acceptance S E f a) := by
  unfold dualScore
  apply Finset.sum_congr rfl
  intro a _
  exact dual_acceptance S E he f hne a x hx0 hx1

/-- Exact dual data processing for nested uniform conditional laws:
refinement decreases the dual score for every prior pivot. -/
theorem refinement_dual_le (S E : Finset W) (he : E⊆S) (f : W→A) (g : A→B)
    (hne : E.Nonempty) (x : ℚ) (hx0 : 0≤x) (hx1 : x≤1) :
    dualScore S E f x ≤ dualScore S E (g∘f) x := by
  classical
  rw [envelope_score S E he f hne x hx0 hx1,envelope_score S E he (g∘f) hne x hx0 hx1]
  let p := weight S S f
  let P := weight S S (g∘f)
  let r := acceptance S E f
  let R := acceptance S E (g∘f)
  let α := prior S E
  let m := labelMap S f g
  change (∑ a,p a*envelope α x (r a))≤∑ b,P b*envelope α x (R b)
  rw [←Finset.sum_fiberwise Finset.univ m (fun a=>p a*envelope α x (r a))]
  apply Finset.sum_le_sum
  intro b _
  have hm : (∑ a∈Finset.univ.filter (fun a=>m a=b),p a)=P b :=
    weight_coarsen S S (Finset.Subset.refl _) f g b
  have hr : (∑ a∈Finset.univ.filter (fun a=>m a=b),p a*r a)=P b*R b := by
    simp_rw [show ∀ a,p a*r a=α*weight S E f a from acceptance_weight S E he f hne]
    rw [←Finset.mul_sum]
    change α*(∑ a∈Finset.univ.filter (fun a=>labelMap S f g a=b),weight S E f a)=_
    rw [weight_coarsen S E he f g b]
    exact (acceptance_weight S E he (g∘f) hne b).symm
  exact envelope_jensen _ p r (P b) (R b) α x
    (fun a _=>(weight_positive S f a).le) (weight_positive S (g∘f) b).le
      (prior_positive S E he hne) hx0 hx1 hm hr

/-- The exact attainable minimax error is monotone under deterministic
refinement. Both decoders preserve their respective observed labels. -/
theorem refinement_exact_minimax_le (S E : Finset W) (he : E⊆S) (f : W→A) (g : A→B)
    (hne : E.Nonempty) :
    ∃ (K : labels S f→W→ℚ) (L : labels S (g∘f)→W→ℚ),
      (∀ a,∑ w,K a w=1) ∧ (∀ a w,0≤K a w) ∧
      (∀ a w,f w≠a.val→K a w=0) ∧
      (∀ b,∑ w,L b w=1) ∧ (∀ b w,0≤L b w) ∧
      (∀ b w,(g∘f) w≠b.val→L b w=0) ∧
      risk (weight S S f) (row S S f) K = risk (weight S E f) (row S E f) K ∧
      risk (weight S S (g∘f)) (row S S (g∘f)) L = risk (weight S E (g∘f)) (row S E (g∘f)) L ∧
      (∀ K' : labels S f→W→ℚ,
         risk (weight S S f) (row S S f) K ≤ max (risk (weight S S f) (row S S f) K') (risk (weight S E f) (row S E f) K')) ∧
      (∀ L' : labels S (g∘f)→W→ℚ,
         risk (weight S S (g∘f)) (row S S (g∘f)) L ≤ max (risk (weight S S (g∘f)) (row S S (g∘f)) L') (risk (weight S E (g∘f)) (row S E (g∘f)) L')) ∧
      risk (weight S S f) (row S S f) K ≤ risk (weight S S (g∘f)) (row S S (g∘f)) L := by
  obtain ⟨_,_,x,K,hx0,hx1,hm,hn,hs,heq,hdual,hmin⟩ :=
    exact_uniform_count_decoder S E he f hne
  obtain ⟨_,_,y,L,_,_,hLm,hLn,hLs,hLeq,_,hLmin⟩ :=
    exact_uniform_count_decoder S E he (g∘f) hne
  refine ⟨K,L,hm,hn,hs,hLm,hLn,hLs,heq,hLeq,hmin,hLmin,?_⟩
  have h := refinement_dual_le S E he f g hne x hx0 hx1
  have hl := weighted_lower (weight S S (g∘f)) (weight S E (g∘f))
    (row S S (g∘f)) (row S E (g∘f)) L x
    (weight_nonneg S S (g∘f)) (weight_nonneg S E (g∘f)) hx0 hx1
  change dualScore S E (g∘f) x ≤ _ at hl
  rw [←hLeq] at hl
  change risk (weight S S f) (row S S f) K=dualScore S E f x at hdual
  rw [hdual]
  apply h.trans
  linarith only [hl]

#print axioms refinement_dual_le
#print axioms refinement_exact_minimax_le
end
end UniformFibreDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open FiniteDecoder UniformFibreDecoder
noncomputable section

def capMask {n : ℕ} (w : Fin (n+2)→Fin 64) := typePositions w 2

theorem mask_perm {n : ℕ} (w : Fin (n+2)→Fin 64) (σ : Equiv.Perm (Fin (n+2))) :
    capMask (fun i=>w (σ.symm i))=(capMask w).map σ.toEmbedding := by
  ext i
  constructor
  · intro hi
    refine Finset.mem_map.mpr ⟨σ.symm i,?_ ,σ.apply_symm_apply i⟩
    simpa [capMask,typePositions] using hi
  · intro hi
    obtain ⟨j,hj,he⟩ := Finset.mem_map.mp hi
    change σ j=i at he
    subst i
    simpa [capMask,typePositions] using hj

theorem mark_perm_sum {n : ℕ} (w : Fin (n+2)→Fin 64) (σ : Equiv.Perm (Fin (n+2))) :
    (∑ i,mark (w (σ.symm i)))=∑ i,mark (w i) :=
  σ.symm.sum_comp (fun i=>mark (w i))

theorem mask_transport {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (_hRA : R⊆A) (hRB : R⊆B)
    (σ : Equiv.Perm (Fin (n+2))) (hσ : A.map σ.toEmbedding=B)
    {w : Fin (n+2)→Fin 64} (hw : w∈fibre (physical R δ) capMask A) :
    (fun i=>w (σ.symm i))∈fibre (physical R δ) capMask B := by
  obtain ⟨hw,hA⟩ := Finset.mem_filter.mp hw
  have hph := (Finset.mem_filter.mp hw).2
  let w' : Fin (n+2)→Fin 64 := fun i=>w (σ.symm i)
  have hB : capMask w'=B := by rw [show capMask w'=(capMask w).map σ.toEmbedding from mask_perm w σ,hA,hσ]
  have hA2 : 2≤(typePositions w 2).card := hR.trans (Finset.card_le_card hph.1)
  have hpin : R⊆typePositions w' 2 := by change R⊆capMask w'; rw [hB]; exact hRB
  have hB2 : 2≤(typePositions w' 2).card := hR.trans (Finset.card_le_card hpin)
  have htotal : literalOwnedMarkTotal w'=literalOwnedMarkTotal w := by
    unfold literalOwnedMarkTotal
    simp_rw [cyclic_ownedMarkCount_of_two_caps w' _ hB2,cyclic_ownedMarkCount_of_two_caps w _ hA2]
    exact mark_perm_sum w σ
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpin,htotal.trans hph.2⟩,hB⟩

theorem collision_mask_transport {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A) (hRB : R⊆B)
    (σ : Equiv.Perm (Fin (n+2))) (hσ : A.map σ.toEmbedding=B)
    {w : Fin (n+2)→Fin 64} (hw : w∈fibre (collisionFree R δ) capMask A) :
    (fun i=>w (σ.symm i))∈fibre (collisionFree R δ) capMask B := by
  obtain ⟨hw,hA⟩ := Finset.mem_filter.mp hw
  obtain ⟨hp,hm⟩ := Finset.mem_filter.mp hw
  have ht := mask_transport R A B δ hR hRA hRB σ hσ (Finset.mem_filter.mpr ⟨hp,hA⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,fun i=>hm (σ.symm i)⟩,(Finset.mem_filter.mp ht).2⟩

/-- All physical and collision-free word fibres with the same cap
count have identical cardinalities. No independent flag hypothesis. -/
theorem mask_card_invariant {n : ℕ} (R A B : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hRA : R⊆A) (hRB : R⊆B) (hc : A.card=B.card) :
    (fibre (physical R δ) capMask A).card=(fibre (physical R δ) capMask B).card ∧
    (fibre (collisionFree R δ) capMask A).card=(fibre (collisionFree R δ) capMask B).card := by
  classical
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq A B hc
  have hini : B.map σ.symm.toEmbedding=A := by
    rw [←hσ,Finset.map_map]
    simp
  constructor
  · apply Finset.card_bij' (fun w _ i=>w (σ.symm i)) (fun w _ i=>w (σ i))
    · intro w hw; funext i; simp
    · intro w hw; funext i; simp
    · intro w hw; exact mask_transport R A B δ hR hRA hRB σ hσ hw
    · intro w hw; exact mask_transport R B A δ hR hRB hRA σ.symm hini hw
  · apply Finset.card_bij' (fun w _ i=>w (σ.symm i)) (fun w _ i=>w (σ i))
    · intro w hw; funext i; simp
    · intro w hw; funext i; simp
    · intro w hw; exact collision_mask_transport R A B δ hR hRA hRB σ hσ hw
    · intro w hw; exact collision_mask_transport R B A δ hR hRB hRA σ.symm hini hw

#print axioms mask_card_invariant
end
end ActualDiamondDecoder

namespace UniformFibreDecoder
open scoped BigOperators
open FiniteDecoder ConditionalRefinement
variable {W A B : Type*} [Fintype W] [DecidableEq W] [DecidableEq A] [DecidableEq B]
noncomputable section

omit [Fintype W] [DecidableEq W] in
theorem labelMap_surjective (S : Finset W) (f : W→A) (g : A→B) :
    Function.Surjective (labelMap S f g) := by
  intro b
  obtain ⟨w,hw,hb⟩ := Finset.mem_image.mp b.property
  exact ⟨⟨f w,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩,Subtype.ext hb⟩

/-- A refinement that does not alter the conditional acceptance rates
cannot improve the minimax frontier: every dual pivot gives equality. -/
theorem refinement_dual_eq (S E : Finset W) (he : E⊆S) (f : W→A) (g : A→B)
    (hne : E.Nonempty) (x : ℚ) (hx0 : 0≤x) (hx1 : x≤1)
    (hconst : ∀ a a' : labels S f,labelMap S f g a=labelMap S f g a' →
      acceptance S E f a=acceptance S E f a') :
    dualScore S E f x=dualScore S E (g∘f) x := by
  classical
  rw [envelope_score S E he f hne x hx0 hx1,envelope_score S E he (g∘f) hne x hx0 hx1]
  let p := weight S S f
  let P := weight S S (g∘f)
  let r := acceptance S E f
  let R := acceptance S E (g∘f)
  let α := prior S E
  let m := labelMap S f g
  change (∑ a,p a*envelope α x (r a))=∑ b,P b*envelope α x (R b)
  rw [←Finset.sum_fiberwise Finset.univ m (fun a=>p a*envelope α x (r a))]
  apply Finset.sum_congr rfl
  intro b _
  obtain ⟨a0,ha0⟩ := labelMap_surjective S f g b
  let T := Finset.univ.filter (fun a=>m a=b)
  have hm : (∑ a∈T,p a)=P b := weight_coarsen S S (Finset.Subset.refl _) f g b
  have hr : (∑ a∈T,p a*r a)=P b*R b := by
    simp_rw [show ∀ a,p a*r a=α*weight S E f a from acceptance_weight S E he f hne]
    rw [←Finset.mul_sum]
    change α*(∑ a∈Finset.univ.filter (fun a=>labelMap S f g a=b),weight S E f a)=_
    rw [weight_coarsen S E he f g b]
    exact (acceptance_weight S E he (g∘f) hne b).symm
  have hsame (a : labels S f) (ha : a∈T) : r a=r a0 :=
    hconst a a0 ((Finset.mem_filter.mp ha).2.trans ha0.symm)
  have hsum : (∑ a∈T,p a*r a)=P b*r a0 := by
    rw [←hm,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha=>by rw [hsame a ha]
  have hb : r a0=R b := mul_left_cancel₀ (weight_positive S (g∘f) b).ne' (hsum.symm.trans hr)
  change (∑ a∈T,p a*envelope α x (r a))=_
  rw [←hm,Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha=>by rw [hsame a ha,hb]

#print axioms refinement_dual_eq
end
end UniformFibreDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder
noncomputable section

/-- Cap count is a sufficient statistic of the complete cap mask for
the original signed-word minimax reconstruction. Every dual pivot agrees. -/
theorem literal_mask_count_dual_eq {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hδ : δ≤n+2-R.card) (x : ℚ) (hx0 : 0≤x) (hx1 : x≤1) :
    dualScore (physical R δ) (collisionFree R δ) capMask x =
      dualScore (physical R δ) (collisionFree R δ) capCount x := by
  let S := physical R δ
  let E := collisionFree R δ
  change dualScore S E capMask x=dualScore S E (Finset.card∘capMask) x
  apply refinement_dual_eq S E (collision_subset R δ) capMask Finset.card (actual_collision_nonempty R δ hR hδ) x hx0 hx1
  intro a a' ha
  have hc : a.val.card=a'.val.card := congrArg Subtype.val ha
  have hpin (b : labels S capMask) : R⊆b.val := by
    obtain ⟨w,hw,hb⟩ := Finset.mem_image.mp b.property
    rw [←hb]
    exact (Finset.mem_filter.mp hw).2.1
  have hh := mask_card_invariant R a.val a'.val δ hR (hpin a) (hpin a') hc
  unfold acceptance
  rw [hh.1,hh.2]

#print axioms literal_mask_count_dual_eq
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder
noncomputable section

/-- Both actual observations attain the same optimal error, despite one
encoding every cap location and one retaining only their number. -/
theorem literal_mask_count_minimax_eq {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hδ : δ≤n+2-R.card) :
    let S := physical R δ
    let E := collisionFree R δ
    ∃ (K : labels S capMask → (Fin (n+2)→Fin 64)→ℚ)
      (L : labels S capCount → (Fin (n+2)→Fin 64)→ℚ),
      (∀ a,∑ w,K a w=1) ∧ (∀ a w,0≤K a w) ∧
      (∀ a w,capMask w≠a.val→K a w=0) ∧
      (∀ a,∑ w,L a w=1) ∧ (∀ a w,0≤L a w) ∧
      (∀ a w,capCount w≠a.val→L a w=0) ∧
      risk (weight S S capMask) (row S S capMask) K = risk (weight S E capMask) (row S E capMask) K ∧
      risk (weight S S capCount) (row S S capCount) L = risk (weight S E capCount) (row S E capCount) L ∧
      (∀ K',risk (weight S S capMask) (row S S capMask) K≤max (risk (weight S S capMask) (row S S capMask) K') (risk (weight S E capMask) (row S E capMask) K')) ∧
      (∀ L',risk (weight S S capCount) (row S S capCount) L≤max (risk (weight S S capCount) (row S S capCount) L') (risk (weight S E capCount) (row S E capCount) L')) ∧
      risk (weight S S capMask) (row S S capMask) K = risk (weight S S capCount) (row S S capCount) L := by
  dsimp only
  let S := physical R δ
  let E := collisionFree R δ
  have hne := actual_collision_nonempty R δ hR hδ
  have he := collision_subset R δ
  obtain ⟨_,_,x,K,hx0,hx1,hm,hn,hs,heq,hdual,hmin⟩ :=
    exact_uniform_count_decoder S E he capMask hne
  obtain ⟨_,_,y,L,hy0,hy1,hLm,hLn,hLs,hLeq,hLdual,hLmin⟩ :=
    exact_uniform_count_decoder S E he capCount hne
  refine ⟨K,L,hm,hn,hs,hLm,hLn,hLs,heq,hLeq,hmin,hLmin,?_⟩
  change risk (weight S S capMask) (row S S capMask) K=dualScore S E capMask x at hdual
  change risk (weight S S capCount) (row S S capCount) L=dualScore S E capCount y at hLdual
  have hx := literal_mask_count_dual_eq R δ hR hδ x hx0 hx1
  have hy := literal_mask_count_dual_eq R δ hR hδ y hy0 hy1
  have h1 := weighted_lower (weight S S capCount) (weight S E capCount)
    (row S S capCount) (row S E capCount) L x
    (weight_nonneg S S capCount) (weight_nonneg S E capCount) hx0 hx1
  have h2 := weighted_lower (weight S S capMask) (weight S E capMask)
    (row S S capMask) (row S E capMask) K y
    (weight_nonneg S S capMask) (weight_nonneg S E capMask) hy0 hy1
  change dualScore S E capCount x≤_ at h1
  change dualScore S E capMask y≤_ at h2
  rw [←hLeq,←hx,←hdual] at h1
  rw [←heq,hy,←hLdual] at h2
  exact le_antisymm (by linarith only [h1]) (by linarith only [h2])

#print axioms literal_mask_count_minimax_eq
end
end ActualDiamondDecoder

namespace UniformFibreDecoder
open scoped BigOperators
variable {W A B : Type*} [Fintype W] [DecidableEq W] [DecidableEq A] [DecidableEq B]
noncomputable section

theorem acceptance_eq_coarse (S E : Finset W) (he : E⊆S) (f : W→A) (g : A→B)
    (hne : E.Nonempty)
    (hconst : ∀ a a' : labels S f,labelMap S f g a=labelMap S f g a' →
      acceptance S E f a=acceptance S E f a')
    (a0 : labels S f) :
    acceptance S E f a0=acceptance S E (g∘f) (labelMap S f g a0) := by
  classical
  let p := weight S S f
  let P := weight S S (g∘f)
  let r := acceptance S E f
  let R := acceptance S E (g∘f)
  let α := prior S E
  let m := labelMap S f g
  let b := m a0
  let T := Finset.univ.filter (fun a=>m a=b)
  have hm : (∑ a∈T,p a)=P b := weight_coarsen S S (Finset.Subset.refl _) f g b
  have hr : (∑ a∈T,p a*r a)=P b*R b := by
    simp_rw [show ∀ a,p a*r a=α*weight S E f a from acceptance_weight S E he f hne]
    rw [←Finset.mul_sum]
    change α*(∑ a∈Finset.univ.filter (fun a=>labelMap S f g a=b),weight S E f a)=_
    rw [weight_coarsen S E he f g b]
    exact (acceptance_weight S E he (g∘f) hne b).symm
  have hsame (a : labels S f) (ha : a∈T) : r a=r a0 :=
    hconst a a0 (Finset.mem_filter.mp ha).2
  have hsum : (∑ a∈T,p a*r a)=P b*r a0 := by
    rw [←hm,Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha=>by rw [hsame a ha]
  exact mul_left_cancel₀ (weight_positive S (g∘f) b).ne' (hsum.symm.trans hr)

def refinementKernel (S : Finset W) (f : W→A) (g : A→B)
    (b : labels S (g∘f)) (a : labels S f) : ℚ :=
  if labelMap S f g a=b then weight S S f a/weight S S (g∘f) b else 0

omit [Fintype W] [DecidableEq W] in
theorem refinementKernel_nonneg (S : Finset W) (f : W→A) (g : A→B)
    (b : labels S (g∘f)) (a : labels S f) :
    0≤refinementKernel S f g b a := by
  unfold refinementKernel
  split
  · exact div_nonneg (weight_positive S f a).le (weight_positive S (g∘f) b).le
  · exact le_rfl

theorem refinementKernel_mass (S : Finset W) (f : W→A) (g : A→B)
    (b : labels S (g∘f)) :
    ∑ a, refinementKernel S f g b a=1 := by
  classical
  unfold refinementKernel
  rw [←Finset.sum_filter,←Finset.sum_div,weight_coarsen S S (Finset.Subset.refl _) f g b]
  exact div_self (weight_positive S (g∘f) b).ne'

/-- A stochastic inverse of deterministic coarsening preserves both
observed experiments exactly whenever the acceptance rate is sufficient. -/
theorem refinementKernel_common (S E : Finset W) (he : E⊆S) (f : W→A) (g : A→B)
    (hne : E.Nonempty)
    (hconst : ∀ a a' : labels S f,labelMap S f g a=labelMap S f g a' →
      acceptance S E f a=acceptance S E f a')
    (a : labels S f) :
    (∑ b,weight S S (g∘f) b*refinementKernel S f g b a)=weight S S f a ∧
    (∑ b,weight S E (g∘f) b*refinementKernel S f g b a)=weight S E f a := by
  classical
  let b := labelMap S f g a
  let p := weight S S f a
  let P := weight S S (g∘f) b
  let q := weight S E f a
  let Q := weight S E (g∘f) b
  let r := acceptance S E f a
  let α := prior S E
  have hP : 0<P := weight_positive S (g∘f) b
  have hα : 0<α := prior_positive S E he hne
  have hr : r=acceptance S E (g∘f) b := acceptance_eq_coarse S E he f g hne hconst a
  have ha : p*r=α*q := acceptance_weight S E he f hne a
  have hb : P*r=α*Q := by
    rw [hr]
    exact acceptance_weight S E he (g∘f) hne b
  constructor
  · rw [Finset.sum_eq_single b]
    · simp only [refinementKernel,b,ite_true]
      change P*(p/P)=p
      field_simp
    · intro j _ hj
      have hj' : labelMap S f g a≠j := Ne.symm hj
      simp [refinementKernel,hj']
    · simp
  · rw [Finset.sum_eq_single b]
    · simp only [refinementKernel,b,ite_true]
      change Q*(p/P)=q
      have hq : Q*p=q*P := by
        apply mul_left_cancel₀ hα.ne'
        linear_combination -p*hb+P*ha
      rw [←mul_div_assoc,hq]
      field_simp
    · intro j _ hj
      have hj' : labelMap S f g a≠j := Ne.symm hj
      simp [refinementKernel,hj']
    · simp

#print axioms refinementKernel_common
end
end UniformFibreDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder
noncomputable section

/-- Exact common stochastic recovery of the full cap-mask experiment from
the cap-count experiment, for both physical and collision-free word laws.
The reverse kernel is deterministic cardinality. -/
theorem literal_mask_count_blackwell {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ)
    (hR : 2≤R.card) (hδ : δ≤n+2-R.card) :
    let S := physical R δ
    let E := collisionFree R δ
    ∃ H : labels S (Finset.card∘capMask)→labels S capMask→ℚ,
      (∀ b a,0≤H b a) ∧ (∀ b,∑ a,H b a=1) ∧
      (∀ b a,a.val.card≠b.val→H b a=0) ∧
      (∀ a,(∑ b,weight S S (Finset.card∘capMask) b*H b a)=weight S S capMask a) ∧
      (∀ a,(∑ b,weight S E (Finset.card∘capMask) b*H b a)=weight S E capMask a) ∧
      (∀ b,(∑ a∈Finset.univ.filter (fun a : labels S capMask=>a.val.card=b.val),weight S S capMask a)=weight S S (Finset.card∘capMask) b) ∧
      (∀ b,(∑ a∈Finset.univ.filter (fun a : labels S capMask=>a.val.card=b.val),weight S E capMask a)=weight S E (Finset.card∘capMask) b) := by
  dsimp only
  classical
  let S := physical R δ
  let E := collisionFree R δ
  have he := collision_subset R δ
  have hn := actual_collision_nonempty R δ hR hδ
  have hconst (a a' : labels S capMask)
      (ha : labelMap S capMask Finset.card a=labelMap S capMask Finset.card a') :
      acceptance S E capMask a=acceptance S E capMask a' := by
    have hc : a.val.card=a'.val.card := congrArg Subtype.val ha
    have hpin (b : labels S capMask) : R⊆b.val := by
      obtain ⟨w,hw,hb⟩ := Finset.mem_image.mp b.property
      rw [←hb]
      exact (Finset.mem_filter.mp hw).2.1
    have hh := mask_card_invariant R a.val a'.val δ hR (hpin a) (hpin a') hc
    unfold acceptance
    rw [hh.1,hh.2]
  refine ⟨refinementKernel S capMask Finset.card,
    refinementKernel_nonneg S capMask Finset.card,
    refinementKernel_mass S capMask Finset.card,?_,?_,?_,?_,?_⟩
  · intro b a h
    have heq : labelMap S capMask Finset.card a≠b := fun h' => h (congrArg Subtype.val h')
    simp [refinementKernel,heq]
  · intro a; exact (refinementKernel_common S E he capMask Finset.card hn hconst a).1
  · intro a; exact (refinementKernel_common S E he capMask Finset.card hn hconst a).2
  · intro b
    have ht : Finset.univ.filter (fun a : labels S capMask=>a.val.card=b.val)=
      Finset.univ.filter (fun a=>labelMap S capMask Finset.card a=b) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
    rw [ht]
    exact weight_coarsen S S (Finset.Subset.refl _) capMask Finset.card b
  · intro b
    have ht : Finset.univ.filter (fun a : labels S capMask=>a.val.card=b.val)=
      Finset.univ.filter (fun a=>labelMap S capMask Finset.card a=b) := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
    rw [ht]
    exact weight_coarsen S E he capMask Finset.card b

#print axioms literal_mask_count_blackwell
end
end ActualDiamondDecoder
