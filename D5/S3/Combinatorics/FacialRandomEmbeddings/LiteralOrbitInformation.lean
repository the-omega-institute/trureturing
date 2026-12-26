/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralOrbitInformation
   mirror-E: none(waiver:literal-word-orbit-information)
   anchors: []
   utility: none
   digest: Sharp finite orbit recovery bound and an actual eighteen-class obstruction under cap-mask and cap-count projection. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralExchangeableExperiments
import Mathlib.Data.Sym.Card
import Mathlib.Data.List.FinRange

namespace FiniteOrbitInformation
open scoped BigOperators
variable {W A : Type*} [Fintype W] [DecidableEq A]

/-- Any common distribution on words has small mass on at least one of
N disjoint hypotheses, even if a decoder may output words outside their union. -/
theorem disjoint_hypothesis_bound (T : Finset A) (f : W → A) (p : W → ℚ)
    (hT : T.Nonempty) (hp : ∀ w, 0 ≤ p w) (hm : ∑ w,p w=1) :
    ∃ a∈T, (∑ w ∈ Finset.univ.filter (fun w => f w=a), p w) ≤ 1/(T.card:ℚ) := by
  classical
  have hpos : (0:ℚ)<T.card := by exact_mod_cast hT.card_pos
  have hsum : (∑ a∈T, ∑ w ∈ Finset.univ.filter (fun w=>f w=a),p w) ≤ 1 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    conv_rhs => rw [←hm]
    apply Finset.sum_le_sum
    intro w _
    by_cases h : f w∈T
    · rw [Finset.sum_eq_single (f w)]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · exact fun hn=>False.elim (hn h)
    · have hs : (∑ a∈T, if f w=a then p w else 0)=0 := by
        apply Finset.sum_eq_zero
        intro a ha
        simp [show f w≠a from fun e=>h (e.symm ▸ ha)]
      rw [hs]
      exact hp w
  by_contra hn
  push Not at hn
  have hlt : (∑ _a∈T, (1:ℚ)/T.card)<∑ a∈T, ∑ w ∈ Finset.univ.filter (fun w=>f w=a),p w := by
    exact Finset.sum_lt_sum_of_nonempty hT (fun a ha=>hn a ha)
  have hc : (∑ _a∈T, (1:ℚ)/T.card)=1 := by simp [hpos.ne']
  linarith

#print axioms disjoint_hypothesis_bound

/-- A fixed observation of N distinct states has exact worst-case error
1-1/N for class recognition; an equal mixture of class labels attains it. -/
theorem sharp_constant_experiment (T : Finset A) (hT : T.Nonempty)
    [Fintype A] :
    (∀ p : A→ℚ, (∀ a,0≤p a) → (∑ a,p a=1) →
      ∃ a∈T, 1-1/(T.card:ℚ)≤1-p a) ∧
    (∃ p : A→ℚ, (∀ a,0≤p a) ∧ (∑ a,p a=1) ∧
      ∀ a∈T, 1-p a=1-1/(T.card:ℚ)) := by
  classical
  constructor
  · intro p hn hm
    obtain ⟨a,ha,h⟩ := disjoint_hypothesis_bound T id p hT hn hm
    have hf : Finset.univ.filter (fun w : A=>id w=a)={a} := by ext w; simp
    rw [hf,Finset.sum_singleton] at h
    exact ⟨a,ha,by linarith⟩
  · refine ⟨UniformFibreDecoder.uniform T,
      UniformFibreDecoder.uniform_nonneg T,
      UniformFibreDecoder.uniform_mass T hT,?_⟩
    intro a ha
    simp [UniformFibreDecoder.uniform,ha]

#print axioms sharp_constant_experiment
end FiniteOrbitInformation

namespace ActualDiamondDecoder
open scoped BigOperators
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open UniformFibreDecoder
noncomputable section

/-- The original native inventory contains eighteen distinct cap flags
each contributing an actual single mark. -/
def oneMarkCaps : Finset (Fin 64) := by
  classical
  exact Finset.univ.filter (fun a=>returnType a=2 ∧ mark a=1)

theorem oneMarkCaps_card : oneMarkCaps.card=18 := by
  classical
  have hk : encoded (caps ([(2 : Fin 64)].map returnType))
      (swaps ([(2 : Fin 64)].map returnType))=2 := by decide
  have hr (w : Fin 64) : ownedMarkCount w (rawConsWord 2 [])=mark w := by
    simpa only [hk,mark] using ownedMarkCountExact w 2 []
  have h := DiamondLiteralMarkTable.inventory_of_exterior 2 2 [] 1
  dsimp only at h
  simp only [hr,hk] at h
  exact h

/-- For every length and every pin set, each constant native cap word
belongs to the same zero-excess physical ensemble and has the same mask. -/
theorem literal_constant_caps {n : ℕ} (R : Finset (Fin (n+2))) (a : Fin 64)
    (ha : a∈oneMarkCaps) :
    (fun _ : Fin (n+2)=>a)∈physical R 0 ∧
      capMask (fun _ : Fin (n+2)=>a)=Finset.univ := by
  classical
  have hac : returnType a=2 ∧ mark a=1 := (Finset.mem_filter.mp ha).2
  let w : Fin (n+2)→Fin 64 := fun _=>a
  have hc : typePositions w 2=Finset.univ := by ext i; simp [typePositions,w,hac.1]
  have hc2 : 2≤(typePositions w 2).card := by rw [hc]; simp
  have ht : literalOwnedMarkTotal w=n+2 := by
    unfold literalOwnedMarkTotal
    simp_rw [cyclic_ownedMarkCount_of_two_caps w _ hc2]
    change (∑ i, mark (w i))=n+2
    simp [w,hac.2]
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hc]; exact Finset.subset_univ _,by simpa using ht⟩
  · exact hc

theorem literal_constant_event_symmetric {n : ℕ} (a : Fin 64) :
    symmetricEvent (fun w : Fin (n+2)→Fin 64=>∀ i,w i=a) := by
  intro w σ h i
  exact h (σ.symm i)

/-- Eighteen different permutation-invariant singleton events have
identical observed cap-mask and count values. A common word decoder must
misclassify at least 17/18 under one of them, regardless of length. -/
theorem literal_constant_word_obstruction {n : ℕ}
    (R : Finset (Fin (n+2))) (p : (Fin (n+2)→Fin 64)→ℚ)
    (hp : ∀ w,0≤p w) (hm : ∑ w,p w=1) :
    ∃ a∈oneMarkCaps,
      (fun _ : Fin (n+2)=>a)∈physical R 0 ∧
      capMask (fun _ : Fin (n+2)=>a)=Finset.univ ∧
      17/18≤1-p (fun _ : Fin (n+2)=>a) := by
  classical
  have hn : oneMarkCaps.Nonempty := by apply Finset.card_pos.mp; rw [oneMarkCaps_card]; decide
  obtain ⟨a,ha,h⟩ := FiniteOrbitInformation.disjoint_hypothesis_bound oneMarkCaps
    (fun w : Fin (n+2)→Fin 64=>w 0) p hn hp hm
  rw [oneMarkCaps_card] at h
  have hmem : (fun _ : Fin (n+2)=>a)∈Finset.univ.filter
      (fun w : Fin (n+2)→Fin 64=>w 0=a) := by simp
  have hl : p (fun _ : Fin (n+2)=>a) ≤
      ∑ w∈Finset.univ.filter (fun w : Fin (n+2)→Fin 64=>w 0=a),p w :=
    Finset.single_le_sum (fun w _=>hp w) hmem
  obtain ⟨hw,hmask⟩ := literal_constant_caps R a ha
  exact ⟨a,ha,hw,hmask,by linarith⟩

#print axioms oneMarkCaps_card
#print axioms literal_constant_caps
#print axioms literal_constant_event_symmetric
#print axioms literal_constant_word_obstruction
end
end ActualDiamondDecoder

namespace FiniteOrbitInformation
open scoped BigOperators
open FiniteDecoder
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Error against a literal singleton law is exactly one minus the
decoder probability assigned to that word (not just a bound). -/
theorem tv_singleton (w₀ : W) (p : W→ℚ)
    (hp : ∀ w,0≤p w) (hm : ∑ w,p w=1) :
    tv (UniformFibreDecoder.uniform {w₀}) p = 1-p w₀ := by
  classical
  have hle : p w₀≤1 := by
    rw [←hm]
    exact Finset.single_le_sum (fun w _=>hp w) (Finset.mem_univ _)
  have hs (w : W) : |UniformFibreDecoder.uniform {w₀} w-p w|=
      if w=w₀ then 1-p w₀ else p w := by
    by_cases h : w=w₀
    · subst w; simp [UniformFibreDecoder.uniform,abs_of_nonneg (sub_nonneg.mpr hle)]
    · simp [UniformFibreDecoder.uniform,h,abs_of_nonneg (hp w)]
  unfold tv
  simp_rw [hs]
  have he : (∑ w∈Finset.univ.erase w₀,p w)+p w₀=1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _),hm]
  have hsplit : (∑ w, if w=w₀ then 1-p w₀ else p w)=
      (∑ w∈Finset.univ.erase w₀,p w)+(1-p w₀) := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ w₀)]
    congr 1
    · apply Finset.sum_congr rfl
      intro w hw
      simp [(Finset.mem_erase.mp hw).1]
    · simp
  rw [hsplit]
  linarith

#print axioms tv_singleton
end FiniteOrbitInformation

namespace ActualDiamondDecoder
open scoped BigOperators
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open UniformFibreDecoder FiniteDecoder
noncomputable section

/-- Every actual word built from the eighteen native flags, not just
constant words, is legal at zero excess and has full cap mask. -/
theorem literal_all_one_mark_words {n : ℕ} (R : Finset (Fin (n+2)))
    (w : Fin (n+2)→Fin 64) (hw : ∀ i,w i∈oneMarkCaps) :
    w∈physical R 0 ∧ capMask w=Finset.univ := by
  classical
  have ha (i : Fin (n+2)) : returnType (w i)=2 ∧ mark (w i)=1 :=
    (Finset.mem_filter.mp (hw i)).2
  have hc : typePositions w 2=Finset.univ := by ext i; simp [typePositions,(ha i).1]
  have hc2 : 2≤(typePositions w 2).card := by rw [hc]; simp
  have ht : literalOwnedMarkTotal w=n+2 := by
    unfold literalOwnedMarkTotal
    simp_rw [cyclic_ownedMarkCount_of_two_caps w _ hc2]
    change (∑ i,mark (w i))=n+2
    simp [(ha _).2]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hc]; exact Finset.subset_univ _,by simpa using ht⟩,hc⟩

/-- The symmetric constant restriction is exactly the singleton physical law. -/
theorem literal_constant_event_eq {n : ℕ} (R : Finset (Fin (n+2))) (a : Fin 64)
    (ha : a∈oneMarkCaps) :
    (physical R 0).filter (fun w : Fin (n+2)→Fin 64=>∀ i,w i=a)
      ={fun _ : Fin (n+2)=>a} := by
  classical
  ext w
  simp only [Finset.mem_filter,Finset.mem_singleton]
  constructor
  · exact fun h=>funext h.2
  · intro h
    subst w
    exact ⟨(literal_constant_caps R a ha).1,fun _=>rfl⟩

/-- Raw signed-word reconstruction cannot be Blackwell equivalent to
cap-mask reconstruction over all symmetric restrictions. This is an
actual TV lower bound for the original physical conditional laws. -/
theorem literal_symmetric_raw_tv_obstruction {n : ℕ} (R : Finset (Fin (n+2)))
    (p : (Fin (n+2)→Fin 64)→ℚ) (hp : ∀ w,0≤p w) (hm : ∑ w,p w=1) :
    ∃ a∈oneMarkCaps,
      (fun _ : Fin (n+2)=>a)∈physical R 0 ∧
      capMask (fun _ : Fin (n+2)=>a)=Finset.univ ∧
      17/18≤tv (uniform ((physical R 0).filter
        (fun w : Fin (n+2)→Fin 64=>∀ i,w i=a))) p := by
  obtain ⟨a,ha,hw,hmask,h⟩ := literal_constant_word_obstruction R p hp hm
  refine ⟨a,ha,hw,hmask,?_⟩
  rw [literal_constant_event_eq R a ha,FiniteOrbitInformation.tv_singleton _ p hp hm]
  exact h

#print axioms literal_all_one_mark_words
#print axioms literal_constant_event_eq
#print axioms literal_symmetric_raw_tv_obstruction
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open scoped BigOperators
noncomputable section

/-- All eighteen cap tags have exactly the one marked dart, not merely
an eighteen-element subfamily of a bigger alphabet. -/
theorem oneMarkCaps_eq_returnType :
    oneMarkCaps=(Finset.univ.filter (fun a : Fin 64=>returnType a=2)) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩
  · rw [oneMarkCaps_card]
    have h : (Finset.univ.filter (fun a : Fin 64=>returnType a=2)).card=18 := by decide
    rw [h]

/-- When the pin set is the full site set, the original physical zero
excess law is exactly the full eighteen-letter product word space. -/
theorem literal_full_pin_product {n : ℕ} :
    physical (Finset.univ : Finset (Fin (n+2))) 0 =
      Finset.univ.filter (fun w : Fin (n+2)→Fin 64=>∀ i,w i∈oneMarkCaps) := by
  classical
  ext w
  constructor
  · intro hw
    have hh := (Finset.mem_filter.mp hw).2.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro i
    have hi := hh (Finset.mem_univ i)
    rw [oneMarkCaps_eq_returnType]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro hw
    exact (literal_all_one_mark_words Finset.univ w (Finset.mem_filter.mp hw).2).1

#print axioms oneMarkCaps_eq_returnType
#print axioms literal_full_pin_product
end
end ActualDiamondDecoder

namespace FiniteOrbitInformation
open scoped BigOperators
open UniformFibreDecoder
noncomputable section

variable {W A : Type*} [Fintype W] [DecidableEq W] [DecidableEq A]

/-- Exact common inverse for every restriction that is a union of
observable fibres. No hypothesis of independence or equal fibre sizes. -/
theorem saturated_family_common_inverse (S : Finset W) (f : W→A) :
    let K := row S S f
    (∀ a w,0≤K a w) ∧ (∀ a,∑ w,K a w=1) ∧
      (∀ E : Finset W, E⊆S →
        (∀ x∈S,∀ y∈E,f x=f y→x∈E) →
        ∀ w,(∑ a,weight S E f a*K a w)=uniform E w) := by
  classical
  dsimp only
  refine ⟨row_nonneg S S f,row_mass S S f,?_⟩
  intro E hES hsat w
  have hr (a : labels S f) : row S E f a=row S S f a := by
    by_cases hne : (fibre E f a.val).Nonempty
    · obtain ⟨y,hy⟩ := hne
      obtain ⟨hyE,hyf⟩ := Finset.mem_filter.mp hy
      have heq : fibre E f a.val=fibre S f a.val := by
        ext x
        constructor
        · intro h
          obtain ⟨hx,hxf⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hES hx,hxf⟩
        · intro h
          obtain ⟨hx,hxf⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hsat x hx y hyE (hxf.trans hyf.symm),hxf⟩
      simp [row,heq]
    · simp [row,hne,source_nonempty S f a]
  simp_rw [←hr,factor]
  exact label_sum S E hES f w

#print axioms saturated_family_common_inverse
end
end FiniteOrbitInformation

namespace ActualDiamondDecoder
open scoped BigOperators
open UniformFibreDecoder FiniteOrbitInformation
noncomputable section

/-- Histogram is the maximal invariant of the permutation action on
literal ordered words, via equivalences of every individual tag fibre. -/
def rawHistogram {n : ℕ} (w : Fin (n+2)→Fin 64) : Fin 64→ℕ :=
  fun a => (Finset.univ.filter (fun i=>w i=a)).card

theorem rawHistogram_permutation_complete {n : ℕ} (w v : Fin (n+2)→Fin 64)
    (h : rawHistogram w=rawHistogram v) :
    ∃ σ : Equiv.Perm (Fin (n+2)), v=fun i=>w (σ.symm i) := by
  classical
  have hc (a : Fin 64) :
      Fintype.card {i // w i=a}=Fintype.card {i // v i=a} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact congrFun h a
  let e (a : Fin 64) : {i // w i=a} ≃ {i // v i=a} :=
    Fintype.equivOfCardEq (hc a)
  let σ := Equiv.ofFiberEquiv e
  refine ⟨σ,?_⟩
  funext i
  have hh := Equiv.ofFiberEquiv_map e (σ.symm i)
  change v (σ (σ.symm i))=w (σ.symm i) at hh
  simpa only [Equiv.apply_symm_apply] using hh

/-- Equal histograms need not mean equal ordered words, yet the
histogram restores each complete ordered-word law for all nonempty
symmetric restrictions using the SAME uniform fibre kernel. -/
theorem literal_histogram_sufficient_raw {n : ℕ}
    (R : Finset (Fin (n+2))) (δ : ℕ) :
    let S := physical R δ
    ∃ K : labels S rawHistogram→(Fin (n+2)→Fin 64)→ℚ,
      (∀ a w,0≤K a w) ∧ (∀ a,∑ w,K a w=1) ∧
      (∀ (P : (Fin (n+2)→Fin 64)→Prop) (d : DecidablePred P)
        (_hP : symmetricEvent P) (_hne : (@Finset.filter _ P d S).Nonempty) w,
        (∑ a, weight S (@Finset.filter _ P d S) rawHistogram a*K a w)
          = uniform (@Finset.filter _ P d S) w) := by
  classical
  dsimp only
  let S := physical R δ
  obtain ⟨hn,hm,hrec⟩ := saturated_family_common_inverse S rawHistogram
  refine ⟨row S S rawHistogram,hn,hm,?_⟩
  intro P d hP _ w
  apply hrec _ (Finset.filter_subset _ _)
  intro x hx y hy hxy
  obtain ⟨hyS,hyP⟩ := Finset.mem_filter.mp hy
  obtain ⟨σ,hσ⟩ := rawHistogram_permutation_complete y x hxy.symm
  exact Finset.mem_filter.mpr ⟨hx,hσ ▸ hP y σ hyP⟩

#print axioms rawHistogram_permutation_complete
#print axioms literal_histogram_sufficient_raw
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators

/-- Histogram is precisely, not merely a refinement of, the orbit
quotient of the full ordered word under site permutations. -/
theorem rawHistogram_permutation_invariant {n : ℕ}
    (w : Fin (n+2)→Fin 64) (σ : Equiv.Perm (Fin (n+2))) :
    rawHistogram (fun i=>w (σ.symm i))=rawHistogram w := by
  funext a
  unfold rawHistogram
  apply Finset.card_bij' (fun i _=>σ.symm i) (fun i _=>σ i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp hi).2⟩
  · intro i _; simp
  · intro i _; simp

theorem rawHistogram_iff_orbit {n : ℕ} (w v : Fin (n+2)→Fin 64) :
    rawHistogram w=rawHistogram v ↔
      ∃ σ : Equiv.Perm (Fin (n+2)),v=fun i=>w (σ.symm i) := by
  constructor
  · exact rawHistogram_permutation_complete w v
  · rintro ⟨σ,rfl⟩
    exact (rawHistogram_permutation_invariant w σ).symm

#print axioms rawHistogram_permutation_invariant
#print axioms rawHistogram_iff_orbit
end ActualDiamondDecoder

namespace FiniteOrbitInformation
open scoped BigOperators
variable {A : Type*}

/-- The finite multiset observation of a word. -/
def wordSym {N : ℕ} (w : Fin N→A) : Sym A N :=
  ⟨(List.ofFn w : Multiset A),by simp⟩

theorem wordSym_surjective {N : ℕ} : Function.Surjective (wordSym : (Fin N→A)→Sym A N) := by
  intro s
  obtain ⟨m,hm⟩ := s
  obtain ⟨l,hl⟩ := Quotient.exists_rep m
  change (l : Multiset A)=m at hl
  subst m
  change l.length=N at hm
  subst N
  refine ⟨l.get,?_⟩
  apply Sym.ext
  change (List.ofFn l.get : Multiset A)=(l : Multiset A)
  rw [List.ofFn_get]

theorem wordSym_permutation {N : ℕ} (w : Fin N→A) (σ : Equiv.Perm (Fin N)) :
    wordSym (fun i=>w (σ.symm i))=wordSym w := by
  apply Sym.ext
  exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ.symm w)

#print axioms wordSym_surjective
#print axioms wordSym_permutation
end FiniteOrbitInformation

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteOrbitInformation
noncomputable section

abbrev NativeCapFlag := {a : Fin 64 // a∈oneMarkCaps}

theorem nativeCapFlag_card : Fintype.card NativeCapFlag=18 := by
  classical
  rw [Fintype.card_coe,oneMarkCaps_card]

/-- Exact stars-and-bars size of the unordered physical cap-word data
at full pins and zero excess, using the literal native alphabet. -/
theorem literal_native_cap_orbit_count (n : ℕ) :
    Fintype.card (Sym NativeCapFlag (n+2))=Nat.choose (n+19) (n+2) := by
  classical
  rw [Sym.card_sym_eq_choose,nativeCapFlag_card]
  congr 1
  omega

/-- Every one of those class labels has a legal original physical
word representative with exactly the same full-mask observation. -/
theorem literal_native_cap_orbit_realized {n : ℕ} (R : Finset (Fin (n+2)))
    (s : Sym NativeCapFlag (n+2)) :
    ∃ w : Fin (n+2)→NativeCapFlag, wordSym w=s ∧
      (fun i=>(w i).val)∈physical R 0 ∧
      capMask (fun i=>(w i).val)=Finset.univ := by
  obtain ⟨w,hw⟩ := wordSym_surjective s
  exact ⟨w,hw,literal_all_one_mark_words R _ (fun i=>(w i).property)⟩

/-- Sharp class recognition loss for the common mask observation of
the full-pin symmetric family. The class alphabet has exponentially
many ordered words but only the exact stars-and-bars number of labels. -/
theorem literal_native_cap_class_minimax (n : ℕ) :
    (∀ p : Sym NativeCapFlag (n+2)→ℚ, (∀ a,0≤p a) → (∑ a,p a=1) →
      ∃ a,1-1/(Nat.choose (n+19) (n+2):ℚ)≤1-p a) ∧
    (∃ p : Sym NativeCapFlag (n+2)→ℚ, (∀ a,0≤p a) ∧
      (∑ a,p a=1) ∧ ∀ a,1-p a=1-1/(Nat.choose (n+19) (n+2):ℚ)) := by
  classical
  let T : Finset (Sym NativeCapFlag (n+2)) := Finset.univ
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    change 0<Fintype.card (Sym NativeCapFlag (n+2))
    rw [literal_native_cap_orbit_count]
    exact Nat.choose_pos (by omega)
  have hcard : T.card=Nat.choose (n+19) (n+2) := literal_native_cap_orbit_count n
  constructor
  · intro p hp hm
    obtain ⟨a,_,ha⟩ := (sharp_constant_experiment T hT).1 p hp hm
    exact ⟨a,by rw [hcard] at ha; exact ha⟩
  · obtain ⟨p,hp,hm,h⟩ := (sharp_constant_experiment T hT).2
    refine ⟨p,hp,hm,?_⟩
    intro a
    have he := h a (Finset.mem_univ a)
    rw [hcard] at he
    exact he

#print axioms nativeCapFlag_card
#print axioms literal_native_cap_orbit_count
#print axioms literal_native_cap_orbit_realized
#print axioms literal_native_cap_class_minimax
end
end ActualDiamondDecoder

namespace FiniteOrbitInformation
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A normalized law supported in an event has TV distance from an
arbitrary normalized law at least the latter's mass outside the event. -/
theorem tv_supported_event_lower (E : Finset W) (q p : W→ℚ)
    (hq : ∑ w,q w=1) (hp : ∑ w,p w=1) (hE : ∀ w∉E,q w=0) :
    1-(∑ w∈E,p w)≤tv q p := by
  classical
  have he (w : W) : q w+p w-(if w∈E then 2*p w else 0) ≤ |q w-p w| := by
    by_cases hw : w∈E
    · rw [ite_eq_left hw,show q w+p w-2*p w=q w-p w by ring]
      exact le_abs_self _
    · rw [ite_eq_right hw,hE w hw]
      simpa using neg_le_abs (-p w)
  have h := Finset.sum_le_sum (fun w (_ : w∈Finset.univ)=>he w)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hq,hp,←Finset.sum_filter,←Finset.mul_sum] at h
  unfold tv
  -- The filter of the entire domain is exactly E.
  have heq : Finset.univ.filter (fun w : W=>w∈E)=E := by ext w; simp
  rw [heq] at h
  linarith

#print axioms tv_supported_event_lower

variable {A : Type*} [Fintype A] [DecidableEq A]
noncomputable section

/-- An actual finite partition of a word space has a worst-case
total-variation error at least one minus the reciprocal number of its
nonempty classes whenever the observed statistic cannot distinguish them. -/
theorem unknown_fibre_tv_lower (f : W→A) (hf : Function.Surjective f)
    (hA : Nonempty A) (p : W→ℚ) (hp : ∀ w,0≤p w) (hm : ∑ w,p w=1) :
    ∃ a : A, 1-1/(Fintype.card A:ℚ) ≤ tv (uniform (fibre Finset.univ f a)) p := by
  classical
  let T : Finset A := Finset.univ
  have hT : T.Nonempty := Finset.univ_nonempty
  obtain ⟨a,_,ha⟩ := disjoint_hypothesis_bound T f p hT hp hm
  have hne : (fibre Finset.univ f a).Nonempty := by
    obtain ⟨w,hw⟩ := hf a
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
  have h := tv_supported_event_lower (fibre Finset.univ f a)
    (uniform (fibre Finset.univ f a)) p (uniform_mass _ hne) hm
    (fun w hw=>by simp [uniform,hw])
  have h' : (∑ w∈fibre Finset.univ f a,p w)≤1/(Fintype.card A:ℚ) := by
    exact ha
  exact ⟨a,by linarith⟩

#print axioms unknown_fibre_tv_lower
end
end FiniteOrbitInformation

namespace FiniteOrbitInformation
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder
variable {W : Type*} [Fintype W] [DecidableEq W]

theorem tv_supported_event_exact (E : Finset W) (q p : W→ℚ)
    (hq : ∑ w,q w=1) (hp : ∑ w,p w=1) (hE : ∀ w∉E,q w=0)
    (hn : ∀ w,0≤p w) (hdom : ∀ w∈E,p w≤q w) :
    tv q p=1-(∑ w∈E,p w) := by
  classical
  have he (w : W) : |q w-p w|=q w+p w-(if w∈E then 2*p w else 0) := by
    by_cases hw : w∈E
    · rw [ite_eq_left hw,abs_of_nonneg (sub_nonneg.mpr (hdom w hw))]
      ring
    · rw [ite_eq_right hw,hE w hw,abs_of_nonpos (by linarith [hn w])]
      ring
  have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun w _=>he w)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,hq,hp,←Finset.sum_filter,←Finset.mul_sum] at h
  have heq : Finset.univ.filter (fun w : W=>w∈E)=E := by ext w; simp
  rw [heq] at h
  unfold tv
  linarith

#print axioms tv_supported_event_exact

variable {A : Type*} [Fintype A] [DecidableEq A]
noncomputable section

/-- Equal class weights and uniform conditional word laws attain the
lower bound even when individual fibre sizes differ. -/
theorem unknown_fibre_tv_attains (f : W→A) (hf : Function.Surjective f)
    (hA : Nonempty A) :
    ∃ p : W→ℚ, (∀ w,0≤p w) ∧ (∑ w,p w=1) ∧
      ∀ a : A,tv (uniform (fibre Finset.univ f a)) p=1-1/(Fintype.card A:ℚ) := by
  classical
  let k : ℚ := Fintype.card A
  have hpos : 0<k := by
    change 0<(Fintype.card A:ℚ)
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card A)
  have hk : 1≤k := by
    change 1≤(Fintype.card A:ℚ)
    have hp : 0<Fintype.card A := Fintype.card_pos
    exact_mod_cast (show 1≤Fintype.card A from by omega)
  let q (a : A) := uniform (fibre Finset.univ f a)
  have hne (a : A) : (fibre Finset.univ f a).Nonempty := by
    obtain ⟨w,hw⟩ := hf a
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
  have hq (a : A) : ∑ w,q a w=1 := uniform_mass _ (hne a)
  have hqn (a : A) (w : W) : 0≤q a w := uniform_nonneg _ _
  have ho (a : A) (w : W) (h : f w≠a) : q a w=0 := by simp [q,fibre,uniform,h]
  let p (w : W) : ℚ := (∑ a,q a w)/k
  have hpn (w : W) : 0≤p w := div_nonneg (Finset.sum_nonneg (fun a _=>hqn a w)) hpos.le
  have hpm : ∑ w,p w=1 := by
    unfold p
    rw [←Finset.sum_div,Finset.sum_comm]
    simp_rw [hq]
    simp [k,hpos.ne']
  have hlocal (w : W) : p w=q (f w) w/k := by
    unfold p
    congr 1
    rw [Finset.sum_eq_single (f w)]
    · intro a _ ha
      exact ho a w (Ne.symm ha)
    · simp
  refine ⟨p,hpn,hpm,?_⟩
  intro a
  let E := fibre Finset.univ f a
  have hlocal' (w : W) (hw : w∈E) : p w=q a w/k := by
    rw [hlocal,(Finset.mem_filter.mp hw).2]
  have hdom (w : W) (hw : w∈E) : p w≤q a w := by
    rw [hlocal']
    · exact div_le_self (hqn a w) hk
    · exact hw
  have hnot (w : W) (hw : w∉E) : q a w=0 := by simp [q,E,uniform,hw]
  have hm : (∑ w∈E,p w)=1/k := by
    calc
      _ = ∑ w∈E,q a w/k := Finset.sum_congr rfl hlocal'
      _ = (∑ w∈E,q a w)/k := (Finset.sum_div _ _ _).symm
      _ = 1/k := by
        rw [Finset.sum_subset (Finset.subset_univ _) (fun w _ hw=>hnot w hw),hq]
  exact (tv_supported_event_exact E (q a) p (hq a) hpm hnot hpn hdom).trans (by rw [hm])

#print axioms unknown_fibre_tv_attains

end
end FiniteOrbitInformation

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteOrbitInformation UniformFibreDecoder FiniteDecoder
noncomputable section

/-- Sharp actual word minimax over each unordered native-cap class.
Each word value maps to a legal full-cap physical word at zero excess;
the full mask and count are constant, but class-specific laws differ. -/
theorem literal_native_cap_word_minimax (n : ℕ) :
    let f := (wordSym : (Fin (n+2)→NativeCapFlag)→Sym NativeCapFlag (n+2))
    let K : ℚ := Nat.choose (n+19) (n+2)
    (∀ p : (Fin (n+2)→NativeCapFlag)→ℚ, (∀ w,0≤p w) → (∑ w,p w=1) →
      ∃ a,1-1/K≤tv (uniform (fibre Finset.univ f a)) p) ∧
    (∃ p : (Fin (n+2)→NativeCapFlag)→ℚ, (∀ w,0≤p w) ∧ (∑ w,p w=1) ∧
      ∀ a,tv (uniform (fibre Finset.univ f a)) p=1-1/K) := by
  classical
  dsimp only
  have hn : Nonempty (Sym NativeCapFlag (n+2)) := by
    apply Fintype.card_pos_iff.mp
    rw [literal_native_cap_orbit_count]
    exact Nat.choose_pos (by omega)
  constructor
  · intro p hp hm
    obtain ⟨a,ha⟩ := unknown_fibre_tv_lower wordSym wordSym_surjective hn p hp hm
    rw [literal_native_cap_orbit_count] at ha
    exact ⟨a,ha⟩
  · obtain ⟨p,hp,hm,h⟩ := unknown_fibre_tv_attains
      (wordSym : (Fin (n+2)→NativeCapFlag)→Sym NativeCapFlag (n+2)) wordSym_surjective hn
    refine ⟨p,hp,hm,?_⟩
    intro a
    have hh := h a
    rw [literal_native_cap_orbit_count] at hh
    exact hh

#print axioms literal_native_cap_word_minimax
end
end ActualDiamondDecoder

namespace FiniteOrbitInformation
open scoped BigOperators
open FiniteDecoder UniformFibreDecoder

variable {A W : Type*} [Fintype W] [Fintype A]

/-- Convexity of total variation in the hidden law, with an arbitrary
finite mixture, exactly in the rational probability model. -/
theorem tv_finite_mixture_le (α : A→ℚ) (q : A→W→ℚ) (p : W→ℚ)
    (hn : ∀ a,0≤α a) (hm : ∑ a,α a=1) :
    tv (fun w=>∑ a,α a*q a w) p≤∑ a,α a*tv (q a) p := by
  classical
  have he (w : W) : (∑ a,α a*q a w)-p w=∑ a,α a*(q a w-p w) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hm,one_mul]
  have h (w : W) : |(∑ a,α a*q a w)-p w|≤∑ a,α a*|q a w-p w| := by
    rw [he]
    calc
      _ ≤ ∑ a,|α a*(q a w-p w)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul,abs_of_nonneg (hn _)]
  have hh := Finset.sum_le_sum (fun w (_ : w∈Finset.univ)=>h w)
  rw [Finset.sum_comm] at hh
  simp_rw [←Finset.mul_sum] at hh
  unfold tv
  simp_rw [←mul_div_assoc]
  rw [←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ)≤2)
  exact hh

#print axioms tv_finite_mixture_le

variable [DecidableEq A] [DecidableEq W]
noncomputable section

/-- The same equal-class decoder works for every saturated nonempty
restriction of the carrier, not just a single class. -/
theorem unknown_fibre_tv_all_saturated (f : W→A) (hf : Function.Surjective f)
    (hA : Nonempty A) :
    ∃ p : W→ℚ, (∀ w,0≤p w) ∧ (∑ w,p w=1) ∧
      (∀ a : A,tv (uniform (fibre Finset.univ f a)) p=1-1/(Fintype.card A:ℚ)) ∧
      ∀ E : Finset W, E.Nonempty →
        (∀ x∈(Finset.univ : Finset W),∀ y∈E,f x=f y→x∈E) →
          tv (uniform E) p≤1-1/(Fintype.card A:ℚ) := by
  classical
  obtain ⟨p,hp,hm,h⟩ := unknown_fibre_tv_attains f hf hA
  refine ⟨p,hp,hm,h,?_⟩
  intro E hE hsat
  obtain ⟨_,_,hrec⟩ := saturated_family_common_inverse (Finset.univ : Finset W) f
  have hr : uniform E=fun w=>∑ a : labels Finset.univ f,
      weight Finset.univ E f a*row Finset.univ Finset.univ f a w := by
    funext w
    exact (hrec E (Finset.subset_univ _) hsat w).symm
  have hh (a : labels Finset.univ f) :
      tv (row Finset.univ Finset.univ f a) p=1-1/(Fintype.card A:ℚ) := by
    simp only [row,source_nonempty Finset.univ f a,ite_true]
    exact h a.val
  rw [hr]
  calc
    _ ≤ ∑ a : labels Finset.univ f,weight Finset.univ E f a*
        tv (row Finset.univ Finset.univ f a) p :=
      tv_finite_mixture_le _ _ _ (weight_nonneg _ _ _) (mass _ _ (Finset.subset_univ _) _ hE)
    _ = _ := by
      simp_rw [hh,←Finset.sum_mul,mass _ _ (Finset.subset_univ _) _ hE,one_mul]

#print axioms unknown_fibre_tv_all_saturated

end
end FiniteOrbitInformation

namespace FiniteOrbitInformation
variable {A : Type*} [DecidableEq A]

theorem wordSym_iff_permutation {N : ℕ} (w v : Fin N→A) :
    wordSym w=wordSym v ↔ ∃ σ : Equiv.Perm (Fin N),v=fun i=>w (σ.symm i) := by
  constructor
  · intro h
    classical
    have hp : List.Perm (List.ofFn w) (List.ofFn v) :=
      Multiset.coe_eq_coe.mp (congrArg (fun s : Sym A N=>(s : Multiset A)) h)
    have hc (f : Fin N→A) (a : A) :
        (List.ofFn f).count a=Fintype.card {i // f i=a} := by
      rw [Fintype.card_subtype,List.ofFn_eq_map,List.count_eq_countP,List.countP_map]
      have hall : (List.finRange N).toFinset=Finset.univ := by ext i; simp
      have hc := (List.nodup_finRange N).card_eq_countP (P := fun i : Fin N=>f i=a)
      rw [hall] at hc
      simpa only [Function.comp_def,Bool.beq_eq_decide_eq] using hc.symm
    have hcard (a : A) : Fintype.card {i // w i=a}=Fintype.card {i // v i=a} := by
      rw [←hc,←hc]
      exact hp.count_eq a
    let e (a : A) : {i // w i=a} ≃ {i // v i=a} := Fintype.equivOfCardEq (hcard a)
    let σ := Equiv.ofFiberEquiv e
    refine ⟨σ,?_⟩
    funext i
    have hh := Equiv.ofFiberEquiv_map e (σ.symm i)
    change v (σ (σ.symm i))=w (σ.symm i) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  · rintro ⟨σ,rfl⟩
    exact (wordSym_permutation w σ).symm

#print axioms wordSym_iff_permutation
end FiniteOrbitInformation

namespace ActualDiamondDecoder
open scoped BigOperators
open FiniteOrbitInformation UniformFibreDecoder FiniteDecoder
noncomputable section

def nativeCapSymmetric {n : ℕ} (E : Finset (Fin (n+2)→NativeCapFlag)) : Prop :=
  ∀ w∈E,∀ σ : Equiv.Perm (Fin (n+2)),(fun i=>w (σ.symm i))∈E

/-- Exact raw-word minimax for the ENTIRE family of nonempty symmetric
restrictions of the fully pinned, zero-excess native cap word space,
whose physical identity was established above. Error is
one minus the reciprocal stars-and-bars orbit count. -/
theorem literal_native_cap_symmetric_minimax (n : ℕ) :
    let K : ℚ := Nat.choose (n+19) (n+2)
    (∀ p : (Fin (n+2)→NativeCapFlag)→ℚ, (∀ w,0≤p w) → (∑ w,p w=1) →
      ∃ E : Finset (Fin (n+2)→NativeCapFlag), E.Nonempty ∧
        nativeCapSymmetric E ∧ 1-1/K≤tv (uniform E) p) ∧
    (∃ p : (Fin (n+2)→NativeCapFlag)→ℚ, (∀ w,0≤p w) ∧ (∑ w,p w=1) ∧
      ∀ E : Finset (Fin (n+2)→NativeCapFlag), E.Nonempty →
        nativeCapSymmetric E → tv (uniform E) p≤1-1/K) := by
  classical
  dsimp only
  let f := (wordSym : (Fin (n+2)→NativeCapFlag)→Sym NativeCapFlag (n+2))
  have hf : Function.Surjective f := wordSym_surjective
  have hn : Nonempty (Sym NativeCapFlag (n+2)) := by
    apply Fintype.card_pos_iff.mp
    rw [literal_native_cap_orbit_count]
    exact Nat.choose_pos (by omega)
  constructor
  · intro p hp hm
    obtain ⟨a,ha⟩ := unknown_fibre_tv_lower f hf hn p hp hm
    let E := fibre Finset.univ f a
    obtain ⟨w,hw⟩ := hf a
    refine ⟨E,⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩,?_,?_⟩
    · intro v hv σ
      have h := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(wordSym_permutation v σ).trans h⟩
    · rw [literal_native_cap_orbit_count] at ha
      exact ha
  · obtain ⟨p,hp,hm,_,h⟩ := unknown_fibre_tv_all_saturated f hf hn
    refine ⟨p,hp,hm,?_⟩
    intro E hE hs
    have hsat (x : Fin (n+2)→NativeCapFlag) (_hx : x∈Finset.univ)
        (y : Fin (n+2)→NativeCapFlag) (hy : y∈E) (he : f x=f y) : x∈E := by
      obtain ⟨σ,hσ⟩ := (wordSym_iff_permutation y x).mp he.symm
      rw [hσ]
      exact hs y hy σ
    have hh := h E hE hsat
    rw [literal_native_cap_orbit_count] at hh
    exact hh

#print axioms literal_native_cap_symmetric_minimax
end
end ActualDiamondDecoder
