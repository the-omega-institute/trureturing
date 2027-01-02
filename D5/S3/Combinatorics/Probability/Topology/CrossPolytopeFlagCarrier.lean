/- GID: D5/S3/Combinatorics/Probability/Topology/CrossPolytopeFlagCarrier
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CrossPolytopeFlagCarrier
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual cross-polytope boundary flag carrier and signed-word reconstruction. -/
import D5.S3.Combinatorics.Probability.Topology.CrossPolytopeParityColoring
import D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
import Mathlib.Tactic

open scoped BigOperators
open Equiv Equiv.Perm Finset
namespace D5.S3.Combinatorics.Probability.Topology.CrossPolytopeFlagCarrier
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeParityColoring
open D5.S3.Combinatorics.Probability.Topology.CrossPolytopeSignedWord
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
noncomputable section
set_option autoImplicit false
variable {d : ℕ}

def crossComplex (d : ℕ) : Finset (Finset (SignedVertex d)) :=
  univ.powerset.filter fun s=>Set.InjOn Prod.fst (↑s : Set (SignedVertex d))

abbrev CX (d : ℕ) := ColoredFace (n:=d) (crossComplex d)
abbrev CC (d : ℕ) := Cell (CX d)
abbrev CR (d : ℕ) := faceInclusion (n:=d) (crossComplex d)

theorem initial_card (k : ℕ) (hk : k≤d) : (posInitial (N:=d) k).card=k := by
  let e : Fin k ↪ Fin d := ⟨fun i=>⟨i.val,lt_of_lt_of_le i.isLt hk⟩,
    fun _ _ h=>Fin.ext (congrArg (fun j : Fin d=>j.val) h)⟩
  have he : posInitial (N:=d) k=Finset.univ.map e := by
    ext i
    simp only [posInitial,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hi; exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨j,hj⟩
      exact (congrArg Fin.val hj) ▸ j.isLt
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem vertex_inj (w : SignedWord d) : Function.Injective (vertex w) :=
  fun _ _ h=>w.1.injective (congrArg Prod.fst h)

theorem prefix_card (w : SignedWord d) (k : ℕ) (hk : k≤d) :
    (signedPrefix w k).card=k := by
  rw [signedPrefix,Finset.card_image_of_injective _ (vertex_inj w)]
  exact initial_card k hk

theorem mem_prefix (w : SignedWord d) (i : Fin d) (k : ℕ) :
    vertex w i∈signedPrefix w k ↔ i.val<k := by
  simp only [signedPrefix,posInitial,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,hj,he⟩=>(vertex_inj w he) ▸ hj,fun h=>⟨i,h,rfl⟩⟩

theorem prefix_mono (w : SignedWord d) : Monotone (signedPrefix w) := by
  intro a b hab i hi
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
  exact (mem_prefix w j b).2 (lt_of_lt_of_le ((mem_prefix w j a).1 (Finset.mem_image.mpr ⟨j,hj,rfl⟩)) hab)

theorem prefix_zero (w : SignedWord d) : signedPrefix w 0=∅ := by simp [signedPrefix,posInitial]

theorem prefix_face_spec (w : SignedWord d) (i : Fin d) :
    signedPrefix w (i.val+1) ∈ crossComplex d ∧ (signedPrefix w (i.val+1)).card=i.val+1 := by
  refine ⟨?_,prefix_card w _ (by omega)⟩
  simp only [crossComplex,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
  intro a ha b hb he
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hb
  exact congrArg (vertex w) (w.1.injective he)

/-- Full physical flag of a permutation in the actual original face carrier. -/
def wordCell (p : SignedWord d) : CC d :=
  fun i=>⟨signedPrefix p (i.val+1),prefix_face_spec p i⟩

theorem wordCell_chain (p : SignedWord d) : Chain (CR d) (wordCell p) := by
  intro i j hij
  exact prefix_mono p (Nat.add_le_add_right (le_of_lt hij) 1)

def level (x : CC d) (k : ℕ) : Finset (SignedVertex d) :=
  if h : 0<k ∧ k≤d then (x ⟨k-1,by omega⟩).val else ∅

theorem level_zero (x : CC d) : level x 0=∅ := by simp [level]

theorem level_internal (x : CC d) (i : Fin d) : level x (i.val+1)=(x i).val := by
  unfold level
  rw [dite_eq_left (show 0 < i.val+1 ∧ i.val+1≤d by omega)]
  congr 2

theorem level_card (x : CC d) (k : ℕ) (hk : k≤d) : (level x k).card=k := by
  by_cases h:k=0
  · simp [h,level_zero]
  · have he:0<k ∧ k≤d := ⟨by omega,hk⟩
    rw [level,dite_eq_left he]
    have hh: (x ⟨k-1,by omega⟩).val.card=k-1+1 := (x ⟨k-1,by omega⟩).property.2
    omega

theorem level_mono (x : CC d) (hx : Chain (CR d) x) {a b : ℕ} (hab : a≤b) (hb:b≤d) :
    level x a⊆level x b := by
  by_cases ha:a=0
  · simp [ha,level_zero]
  · by_cases he:a=b
    · subst b; rfl
    · unfold level
      rw [dite_eq_left (show 0<a ∧ a≤d by omega),dite_eq_left (show 0<b ∧ b≤d by omega)]
      exact hx ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ (by exact_mod_cast (show a-1<b-1 by omega))

theorem level_coordinate_inj (x : CC d) (k : ℕ) :
    Set.InjOn Prod.fst (↑(level x k) : Set (SignedVertex d)) := by
  unfold level
  split_ifs with h
  · have hp := (x ⟨k-1,by omega⟩).property.1
    simpa [crossComplex] using hp
  · simp

theorem step_difference_single (x : CC d) (hx : Chain (CR d) x) (i : Fin d) :
    (level x (i.val+1) \ level x i.val).card=1 := by
  rw [Finset.card_sdiff_of_subset (level_mono x hx (by omega) (by omega)),
    level_card x _ (by omega),level_card x _ (by omega)]
  omega

def newVertex (x : CC d) (hx : Chain (CR d) x) (i : Fin d) : SignedVertex d :=
  Classical.choose (Finset.card_eq_one.mp (step_difference_single x hx i))

theorem newVertex_singleton (x : CC d) (hx : Chain (CR d) x) (i : Fin d) :
    level x (i.val+1) \ level x i.val={newVertex x hx i} :=
  Classical.choose_spec (Finset.card_eq_one.mp (step_difference_single x hx i))

theorem newVertex_mem (x : CC d) (hx : Chain (CR d) x) (i : Fin d) :
    newVertex x hx i∈level x (i.val+1) ∧ newVertex x hx i∉level x i.val := by
  have he : newVertex x hx i∈level x (i.val+1) \ level x i.val := by
    rw [newVertex_singleton x hx i]; simp
  exact Finset.mem_sdiff.mp he

theorem newVertex_injective (x : CC d) (hx : Chain (CR d) x) :
    Function.Injective (newVertex x hx) := by
  intro i j h
  by_contra he
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have hm : newVertex x hx i∈level x j.val :=
      level_mono x hx (by omega) (by omega) (newVertex_mem x hx i).1
    exact (newVertex_mem x hx j).2 (h ▸ hm)
  · have hm : newVertex x hx j∈level x i.val :=
      level_mono x hx (by omega) (by omega) (newVertex_mem x hx j).1
    exact (newVertex_mem x hx i).2 (h.symm ▸ hm)

theorem newCoordinate_injective (x : CC d) (hx : Chain (CR d) x) :
    Function.Injective (fun i=>(newVertex x hx i).1) := by
  intro i j h
  apply newVertex_injective x hx
  apply level_coordinate_inj x d
  · exact level_mono x hx (by omega) (le_refl _) (newVertex_mem x hx i).1
  · exact level_mono x hx (by omega) (le_refl _) (newVertex_mem x hx j).1
  · exact h

def chainWord (x : CC d) (hx : Chain (CR d) x) : SignedWord d :=
  (Equiv.ofBijective _ ⟨newCoordinate_injective x hx,
    Finite.surjective_of_injective (newCoordinate_injective x hx)⟩,
    fun i=>(newVertex x hx i).2)

theorem chainWord_vertex (x : CC d) (hx : Chain (CR d) x) (i : Fin d) :
    vertex (chainWord x hx) i=newVertex x hx i := by
  change ((newVertex x hx i).1,(newVertex x hx i).2)=newVertex x hx i
  exact Prod.mk.eta

theorem chainWord_prefix (x : CC d) (hx : Chain (CR d) x) (k : ℕ) (hk : k≤d) :
    signedPrefix (chainWord x hx) k=level x k := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hy
    have hi' : i.val<k := by simpa [posInitial] using hi
    rw [chainWord_vertex]
    exact level_mono x hx (by omega) hk (newVertex_mem x hx i).1
  · rw [prefix_card _ _ hk,level_card _ _ hk]

theorem wordCell_chainWord (x : CC d) (hx : Chain (CR d) x) :
    wordCell (chainWord x hx)=x := by
  funext i
  apply Subtype.ext
  change signedPrefix (chainWord x hx) (i.val+1)=(x i).val
  rw [chainWord_prefix _ _ _ (by omega),level_internal]

theorem level_wordCell (w : SignedWord d) (k : ℕ) (hk : k≤d) :
    level (wordCell w) k=signedPrefix w k := by
  by_cases h0:k=0
  · simp [h0,level_zero,prefix_zero]
  · rw [level,dite_eq_left (show 0<k ∧ k≤d by omega)]
    change signedPrefix w (k-1+1)=signedPrefix w k
    congr 1
    omega

theorem chainWord_wordCell (w : SignedWord d) :
    chainWord (wordCell w) (wordCell_chain w)=w := by
  have he (i:Fin d) : vertex (chainWord (wordCell w) (wordCell_chain w)) i=vertex w i := by
    have hp : vertex w i∈level (wordCell w) (i.val+1) \ level (wordCell w) i.val := by
      rw [level_wordCell _ _ (by omega),level_wordCell _ _ (by omega),Finset.mem_sdiff,
        mem_prefix,mem_prefix]
      omega
    rw [newVertex_singleton (wordCell w) (wordCell_chain w) i,Finset.mem_singleton] at hp
    rw [chainWord_vertex]
    exact hp.symm
  apply Prod.ext
  · ext i; exact congrArg Fin.val (congrArg Prod.fst (he i))
  · funext i; exact congrArg Prod.snd (he i)

def flagEquiv (d : ℕ) : SignedWord d ≃ TopCell (CR d) where
  toFun w:=⟨wordCell w,wordCell_chain w⟩
  invFun x:=chainWord x.val x.property
  left_inv := chainWord_wordCell
  right_inv x:=Subtype.ext (wordCell_chainWord x.val x.property)

theorem wordCell_injective : Function.Injective (wordCell (d:=d)) := by
  intro p q h
  exact (flagEquiv d).injective (Subtype.ext h)

theorem actual_shared_iff (p q : SignedWord d) : Shares (wordCell p) (wordCell q) ↔
    ∃ k : ℕ,0<k ∧ k≤d ∧ signedPrefix p k=signedPrefix q k := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.val+1,by omega,by omega,congrArg Subtype.val h⟩
  · rintro ⟨k,hk,hk',h⟩
    refine ⟨⟨k-1,by omega⟩,Subtype.ext ?_⟩
    change signedPrefix p (k-1+1)=signedPrefix q (k-1+1)
    rw [show k-1+1=k by omega]
    exact h

theorem signed_word_ext (p q : SignedWord d) (h : ∀ i,vertex p i=vertex q i) : p=q := by
  apply Prod.ext
  · ext i; exact congrArg Fin.val (congrArg Prod.fst (h i))
  · funext i; exact congrArg Prod.snd (h i)

theorem prefix_difference_singleton (w : SignedWord d) (i : Fin d) :
    signedPrefix w (i.val+1) \ signedPrefix w i.val={vertex w i} := by
  ext y
  constructor
  · intro h
    obtain ⟨ha,hb⟩:=Finset.mem_sdiff.mp h
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp ha
    have ht':t.val < i.val+1 := by simpa [posInitial] using ht
    have hb':¬t.val < i.val := fun h=>hb ((mem_prefix w t _).2 h)
    rw [Finset.mem_singleton]
    exact congrArg (vertex w) (Fin.ext (by omega))
  · intro h
    rw [Finset.mem_singleton] at h
    subst y
    rw [Finset.mem_sdiff,mem_prefix,mem_prefix]
    omega

theorem delete_prefix_away (p q : SignedWord d) (j : Fin d)
    (hd : delete j (wordCell p)=delete j (wordCell q)) (k : ℕ)
    (hk : k≤d) (hne : k≠j.val+1) : signedPrefix p k=signedPrefix q k := by
  by_cases h0:k=0
  · simp [h0,prefix_zero]
  · let i : Fin d := ⟨k-1,by omega⟩
    have hi : i≠j := fun h=>hne (by have he := congrArg Fin.val h; dsimp [i] at he; omega)
    have he:=congrFun hd ⟨i,hi⟩
    have hv:=congrArg Subtype.val he
    change signedPrefix p (k-1+1)=signedPrefix q (k-1+1) at hv
    rwa [show k-1+1=k by omega] at hv

theorem delete_agrees_outside (p q : SignedWord d) (j : Fin d)
    (hd : delete j (wordCell p)=delete j (wordCell q)) (i : Fin d)
    (hu : i.val≠j.val) (hv : i.val≠j.val+1) : vertex q i=vertex p i := by
  have he : {vertex p i}=({vertex q i} : Finset (SignedVertex d)) := by
    rw [←prefix_difference_singleton p i,←prefix_difference_singleton q i,
      delete_prefix_away p q j hd _ (by omega) hv,
      delete_prefix_away p q j hd _ (by omega) (by omega)]
  exact (Finset.singleton_inj.mp he).symm

def mate (w : SignedWord d) (j : Fin d) : SignedWord d :=
  if h:j.val+1<d then reindex w (Equiv.swap j ⟨j.val+1,h⟩) else flipAt w j

theorem mate_orientation (w : SignedWord d) (j : Fin d) :
    orientation (mate w j)= -orientation w := by
  unfold mate
  split_ifs with h
  · rw [reindex_orientation,sign_swap (show j≠(⟨j.val+1,h⟩:Fin d) by
      intro he; have hh:=congrArg Fin.val he; simp at hh)]
    simp
  · exact flip_orientation w j

theorem mate_different (w : SignedWord d) (j : Fin d) : mate w j≠w := by
  intro h
  have he:=mate_orientation w j
  rw [h] at he
  exact SimplexParityFlagColoring.units_ne_neg _ he

theorem adjacent_prefix_away (w : SignedWord d) (j : Fin d) (h:j.val+1<d) (k : ℕ)
    (hk:k≠j.val+1) :
    signedPrefix (reindex w (Equiv.swap j ⟨j.val+1,h⟩)) k=signedPrefix w k := by
  have hs (i : Fin d) : (Equiv.swap j ⟨j.val+1,h⟩ i).val<k ↔ i.val<k := by
    by_cases hi:i=j
    · rw [hi,Equiv.swap_apply_left]; dsimp; omega
    · by_cases hi':i=(⟨j.val+1,h⟩:Fin d)
      · rw [hi',Equiv.swap_apply_right]; dsimp; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hi hi']
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hy
    rw [reindex_vertex]
    exact (mem_prefix w _ _).2 ((hs i).2 (by simpa [posInitial] using hi))
  · intro hy
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hy
    let t:=Equiv.swap j ⟨j.val+1,h⟩ i
    have ht : Equiv.swap j ⟨j.val+1,h⟩ t=i := by simp [t]
    apply Finset.mem_image.mpr
    refine ⟨t,?_,?_⟩
    · simp only [posInitial,Finset.mem_filter,Finset.mem_univ,true_and]
      apply (hs t).1
      rw [ht]
      simpa [posInitial] using hi
    · rw [reindex_vertex,ht]

theorem top_prefix_away (w : SignedWord d) (j : Fin d) (h:¬j.val+1<d) (k : ℕ)
    (hk:k≤d) (hne:k≠j.val+1) : signedPrefix (flipAt w j) k=signedPrefix w k := by
  unfold signedPrefix
  apply Finset.image_congr
  intro i hi
  have hlt:i.val<k := by simpa [posInitial] using hi
  exact flip_away_vertex w j i (by intro he; have hh:=congrArg Fin.val he; omega)

theorem mate_delete_eq (w : SignedWord d) (j : Fin d) :
    delete j (wordCell (mate w j))=delete j (wordCell w) := by
  funext i
  apply Subtype.ext
  change signedPrefix (mate w j) (i.val.val+1)=signedPrefix w (i.val.val+1)
  have hne:i.val.val+1≠j.val+1 := fun he=>i.property (Fin.ext (by omega))
  unfold mate
  split_ifs with h
  · exact adjacent_prefix_away w j h _ hne
  · exact top_prefix_away w j h _ (by omega) hne

theorem delete_row_two (p q : SignedWord d) (j : Fin d) :
    delete j (wordCell q)=delete j (wordCell p) ↔ q=p ∨ q=mate p j := by
  constructor
  · intro hd
    by_cases hj:j.val+1<d
    · let u:=j
      let v : Fin d:=⟨j.val+1,hj⟩
      have huv:u≠v := by intro he; have hh:=congrArg Fin.val he; dsimp [u,v] at hh; omega
      have hfix (i:Fin d) (hi:i≠u) (hi':i≠v) : vertex q i=vertex p i :=
        delete_agrees_outside p q j hd.symm i (fun he=>hi (Fin.ext he)) (fun he=>hi' (Fin.ext he))
      have hfull:=delete_prefix_away p q j hd.symm d (le_refl _) (by omega)
      have hpair (i:Fin d) (hi:i=u ∨ i=v) : vertex q i=vertex p u ∨ vertex q i=vertex p v := by
        have hm : vertex q i∈signedPrefix q d := (mem_prefix q i _).2 i.isLt
        rw [←hfull] at hm
        obtain ⟨t,ht,he⟩:=Finset.mem_image.mp hm
        by_cases hu:t=u
        · left; exact (hu ▸ he).symm
        · by_cases hv:t=v
          · right; exact (hv ▸ he).symm
          · have hh:=vertex_inj q ((hfix t hu hv).trans he)
            rcases hi with hi|hi
            · exact (hu (hh.trans hi)).elim
            · exact (hv (hh.trans hi)).elim
      have hu:=hpair u (Or.inl rfl)
      have hv:=hpair v (Or.inr rfl)
      rcases hu with hu|hu
      · have hv' : vertex q v=vertex p v := by
          rcases hv with hv|hv
          · exact (huv (vertex_inj q (hu.trans hv.symm))).elim
          · exact hv
        left; apply signed_word_ext
        intro i
        by_cases hi:i=u
        · rwa [hi]
        · by_cases hi':i=v
          · rwa [hi']
          · exact hfix i hi hi'
      · have hv' : vertex q v=vertex p u := by
          rcases hv with hv|hv
          · exact hv
          · exact (huv (vertex_inj q (hu.trans hv.symm))).elim
        right; rw [mate,dite_eq_left hj]; apply signed_word_ext
        intro i
        change vertex q i=vertex (reindex p (Equiv.swap u v)) i
        rw [reindex_vertex]
        by_cases hi:i=u
        · rw [hi,Equiv.swap_apply_left]; exact hu
        · by_cases hi':i=v
          · rw [hi',Equiv.swap_apply_right]; exact hv'
          · rw [Equiv.swap_apply_of_ne_of_ne hi hi']; exact hfix i hi hi'
    · have hfix (i:Fin d) (hi:i≠j) : vertex q i=vertex p i :=
        delete_agrees_outside p q j hd.symm i (fun he=>hi (Fin.ext he)) (by omega)
      have he : q.1 j=p.1 j := by
        let t:=p.1.symm (q.1 j)
        have ht:p.1 t=q.1 j := p.1.apply_symm_apply _
        by_cases h:t=j
        · exact (h ▸ ht).symm
        · have hh:=congrArg Prod.fst (hfix t h)
          exact (h (q.1.injective (hh.trans ht))).elim
      by_cases hs:q.2 j=p.2 j
      · left; apply signed_word_ext
        intro i
        by_cases hi:i=j
        · subst i; exact Prod.ext he hs
        · exact hfix i hi
      · right; rw [mate,dite_eq_right hj]; apply signed_word_ext
        intro i
        by_cases hi:i=j
        · subst i; rw [flip_at_vertex]
          apply Prod.ext he
          cases hq:q.2 j <;> cases hp:p.2 j <;> simp_all [vertex,flipVertex]
        · rw [flip_away_vertex _ _ _ hi]; exact hfix i hi
  · rintro (rfl|rfl)
    · rfl
    · exact mate_delete_eq p j

def partialLower (j : Fin d) (y : Facet (CX d) j) : Finset (SignedVertex d) :=
  if h : 0<j.val then (y ⟨⟨j.val-1,by omega⟩,by intro he; have hh:=congrArg Fin.val he; change j.val-1=j.val at hh; omega⟩).val
  else ∅

/-- Following actual face, or all vertices at the upper boundary. -/
def partialUpper (j : Fin d) (y : Facet (CX d) j) : Finset (SignedVertex d) :=
  if h : j.val+1<d then (y ⟨⟨j.val+1,h⟩,by intro he; have hh:=congrArg Fin.val he; change j.val+1=j.val at hh; omega⟩).val
  else ∅

theorem partialLower_card (j : Fin d) (y : Facet (CX d) j) :
    (partialLower j y).card=j.val := by
  unfold partialLower
  split_ifs with h
  · have hh := (y ⟨⟨j.val-1,by omega⟩,by intro he; have hh:=congrArg Fin.val he; change j.val-1=j.val at hh; omega⟩).property.2
    change _=j.val-1+1 at hh
    exact hh.trans (by omega)
  · simp
    omega

theorem partialUpper_card (j : Fin d) (y : Facet (CX d) j) (hj:j.val+1<d) :
    (partialUpper j y).card=j.val+2 := by
  rw [partialUpper,dite_eq_left hj]
  exact (y ⟨⟨j.val+1,hj⟩,by intro he; have hh:=congrArg Fin.val he; change j.val+1=j.val at hh; omega⟩).property.2

theorem partialLower_subset (j : Fin d) (y : Facet (CX d) j)
    (hy : FacetChain (CR d) j y) (hj:j.val+1<d) : partialLower j y⊆partialUpper j y := by
  rw [partialUpper,dite_eq_left hj]
  unfold partialLower
  split_ifs with hl
  · exact hy _ _ (by change j.val-1<j.val+1; omega)
  · exact Finset.empty_subset _

theorem partial_below (j : Fin d) (y : Facet (CX d) j)
    (hy : FacetChain (CR d) j y) (i : Fin d) (hi : i < j) :
    (y ⟨i,hi.ne⟩).val ⊆ partialLower j y := by
  have hj : 0<j.val := by omega
  rw [partialLower,dite_eq_left hj]
  let k : Fin d := ⟨j.val-1,by omega⟩
  have hk : k≠j := by intro h; have hh:=congrArg Fin.val h; dsimp [k] at hh; omega
  have hik : i≤k := by change i.val≤j.val-1; omega
  change (y ⟨i,hi.ne⟩).val⊆(y ⟨k,hk⟩).val
  rcases hik.eq_or_lt with he|hlt
  · rw [show (⟨i,hi.ne⟩ : {i : Fin d // i≠j})=⟨k,hk⟩ from Subtype.ext he]
  · exact hy ⟨i,hi.ne⟩ ⟨k,hk⟩ hlt

theorem partial_above (j : Fin d) (y : Facet (CX d) j)
    (hy : FacetChain (CR d) j y) (i : Fin d) (hi : j < i) :
    partialUpper j y⊆(y ⟨i,hi.ne.symm⟩).val := by
  have hj : j.val+1<d := by omega
  rw [partialUpper,dite_eq_left hj]
  let k : Fin d := ⟨j.val+1,hj⟩
  have hk : k≠j := by intro h; have hh:=congrArg Fin.val h; dsimp [k] at hh; omega
  have hik : k ≤ i := by change j.val + 1 ≤ i.val; omega
  change (y ⟨k,hk⟩).val⊆(y ⟨i,hi.ne.symm⟩).val
  rcases hik.eq_or_lt with he|hlt
  · rw [show (⟨k,hk⟩ : {i : Fin d // i≠j})=⟨i,hi.ne.symm⟩ from Subtype.ext he]
  · exact hy ⟨k,hk⟩ ⟨i,hi.ne.symm⟩ hlt

theorem partialLower_inj (j : Fin d) (y : Facet (CX d) j) :
    Set.InjOn Prod.fst (↑(partialLower j y) : Set (SignedVertex d)) := by
  unfold partialLower
  split_ifs with h
  · have hp: _ ∈ crossComplex d := (y ⟨⟨j.val-1,by omega⟩,by
        intro he; have hh:=congrArg Fin.val he; change j.val-1=j.val at hh; omega⟩).property.1
    simpa [crossComplex] using hp
  · simp

theorem partialUpper_inj (j : Fin d) (y : Facet (CX d) j) :
    Set.InjOn Prod.fst (↑(partialUpper j y) : Set (SignedVertex d)) := by
  unfold partialUpper
  split_ifs with h
  · have hp: _ ∈ crossComplex d := (y ⟨⟨j.val+1,h⟩,by
        intro he; have hh:=congrArg Fin.val he; change j.val+1=j.val at hh; omega⟩).property.1
    simpa [crossComplex] using hp
  · simp

theorem partial_face_extension (j : Fin d) (y : Facet (CX d) j)
    (hy : FacetChain (CR d) j y) :
    ∃ S : Finset (SignedVertex d), S.card=j.val+1 ∧ S∈crossComplex d ∧
      partialLower j y⊆S ∧ (∀ i:Fin d, ∀ hi : j < i,S⊆(y ⟨i,hi.ne.symm⟩).val) := by
  by_cases hj:j.val+1<d
  · have hs:=partialLower_subset j y hy hj
    have hc : (partialUpper j y \ partialLower j y).card=2 := by
      rw [Finset.card_sdiff_of_subset hs,partialUpper_card _ _ hj,partialLower_card]
      omega
    obtain ⟨a,ha⟩:=Finset.card_pos.mp (show 0<(partialUpper j y \ partialLower j y).card by omega)
    have ham:=Finset.mem_sdiff.mp ha
    let S:=insert a (partialLower j y)
    have hS:S.card=j.val+1 := by dsimp [S]; rw [Finset.card_insert_of_notMem ham.2,partialLower_card]
    have hu:S⊆partialUpper j y := Finset.insert_subset ham.1 hs
    refine ⟨S,hS,?_,Finset.subset_insert _ _,fun i hi=>hu.trans (partial_above j y hy i hi)⟩
    simp only [crossComplex,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    exact (partialUpper_inj j y).mono (fun _ h=>hu h)
  · have hcard:(partialLower j y).card=j.val:=partialLower_card _ _
    let C:Finset (Fin d):=(partialLower j y).image Prod.fst
    have hc:C.card=j.val := by unfold C; rw [Finset.card_image_of_injOn (partialLower_inj j y),hcard]
    have he:C≠univ := by intro he; rw [he,Finset.card_univ,Fintype.card_fin] at hc; omega
    have hm:∃ a:Fin d,a∉C := by
      by_contra! h; exact he (Finset.eq_univ_of_forall h)
    obtain ⟨a,ha⟩:=hm
    let v:SignedVertex d:=(a,false)
    have hv:v∉partialLower j y := fun h=>ha (Finset.mem_image.mpr ⟨v,h,rfl⟩)
    let S:=insert v (partialLower j y)
    have hS:S.card=j.val+1 := by dsimp [S]; rw [Finset.card_insert_of_notMem hv,hcard]
    refine ⟨S,hS,?_,Finset.subset_insert _ _,fun i hi=>False.elim (by omega)⟩
    simp only [crossComplex,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    intro x hx z hz hxz
    change x∈S at hx
    change z∈S at hz
    rcases Finset.mem_insert.mp hx with rfl|hx
    · rcases Finset.mem_insert.mp hz with rfl|hz
      · rfl
      · exact (ha (Finset.mem_image.mpr ⟨z,hz,hxz.symm⟩)).elim
    · rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (ha (Finset.mem_image.mpr ⟨x,hx,hxz⟩)).elim
      · exact partialLower_inj j y hx hz hxz

theorem valid_partial_completion (j : Fin d) (y : Facet (CX d) j)
    (hy : FacetChain (CR d) j y) : ∃ w:SignedWord d,delete j (wordCell w)=y := by
  obtain ⟨S,hS,hmem,hSl,hSu⟩:=partial_face_extension j y hy
  let F:CX d j:=⟨S,hmem,hS⟩
  let x:=insertCoord j y F
  have hx:Chain (CR d) x := by
    intro i k hik
    by_cases hi:i=j
    · subst i
      have hk:k≠j:=hik.ne.symm
      change (insertCoord j y F j).val⊆(insertCoord j y F k).val
      rw [insert_coord_at,insert_coord_away _ _ _ _ hk]
      exact hSu k hik
    · by_cases hk:k=j
      · subst k
        change (insertCoord j y F i).val⊆(insertCoord j y F j).val
        rw [insert_coord_at,insert_coord_away _ _ _ _ hi]
        exact (partial_below j y hy i hik).trans hSl
      · change (insertCoord j y F i).val⊆(insertCoord j y F k).val
        rw [insert_coord_away _ _ _ _ hi,insert_coord_away _ _ _ _ hk]
        exact hy ⟨i,hi⟩ ⟨k,hk⟩ hik
  refine ⟨chainWord x hx,?_⟩
  rw [wordCell_chainWord x hx]
  exact delete_insert_coord j y F

def identityWord (d:ℕ) : SignedWord d := (1,fun _=>false)

theorem identity_orientation (d:ℕ) : orientation (identityWord d)=1 := by
  simp [identityWord,orientation,signUnit]

def orientationValue {Q : Type*} (T : Matrix Q Q ℂ) (f:SignedWord d→Matrix Q Q ℂ)
    (w:SignedWord d) : Matrix Q Q ℂ := if orientation w=1 then f w else T-f w

theorem orientation_value_mate {Q:Type*} (T : Matrix Q Q ℂ) (f:SignedWord d→Matrix Q Q ℂ)
    (h:∀ w j,f w+f (mate w j)=T) (w:SignedWord d) (j:Fin d) :
    orientationValue T f (mate w j)=orientationValue T f w := by
  unfold orientationValue
  rw [mate_orientation]
  have he:f (mate w j)=T-f w := eq_sub_of_add_eq' (h w j)
  rcases Int.units_eq_one_or (orientation w) with h1|h1 <;> simp [h1,he]

theorem orientation_value_reindex {n:ℕ} {Q:Type*} (T:Matrix Q Q ℂ)
    (f:SignedWord (n+1)→Matrix Q Q ℂ) (h:∀ w j,f w+f (mate w j)=T)
    (w:SignedWord (n+1)) (p:Perm (Fin (n+1))) :
    orientationValue T f (reindex w p)=orientationValue T f w := by
  let P:Perm (Fin (n+1))→Prop:=fun r=>∀ w,orientationValue T f (reindex w r)=orientationValue T f w
  have hgen:∀ r∈Set.range (fun i:Fin n=>swap i.castSucc i.succ),P r := by
    rintro r ⟨j,rfl⟩ w
    have hm:mate w j.castSucc=reindex w (swap j.castSucc j.succ) := by
      rw [mate,dite_eq_left (show (j.castSucc).val+1<n+1 by have hj:=j.isLt; simp)]
      congr 2
    rw [←hm]
    exact orientation_value_mate T f h _ _
  have hall:∀ r:Perm (Fin (n+1)),P r := by
    intro r
    have hr:r∈Submonoid.closure (Set.range (fun i:Fin n=>swap i.castSucc i.succ)) := by
      rw [mclosure_swap_castSucc_succ]; trivial
    induction hr using Submonoid.closure_induction with
    | mem r hr => exact hgen r hr
    | one => intro w; have he:reindex w 1=w := by apply signed_word_ext; intro i; rw [reindex_vertex]; rfl
             rw [he]
    | mul r s _ _ hr hs =>
      intro w
      rw [←reindex_reindex,hs,hr]
  exact hall p w

theorem flip_reindex (w:SignedWord d) (p:Perm (Fin d)) (j:Fin d) :
    flipAt (reindex w p) j=reindex (flipAt w (p j)) p := by
  apply signed_word_ext
  intro i
  by_cases hi:i=j
  · subst i; rw [flip_at_vertex,reindex_vertex,reindex_vertex,flip_at_vertex]
  · rw [flip_away_vertex _ _ _ hi,reindex_vertex,reindex_vertex,
      flip_away_vertex _ _ _ (fun he=>hi (p.injective he))]

theorem orientation_value_flip {n:ℕ} {Q:Type*} (T:Matrix Q Q ℂ)
    (f:SignedWord (n+1)→Matrix Q Q ℂ) (h:∀ w j,f w+f (mate w j)=T)
    (w:SignedWord (n+1)) (i:Fin (n+1)) :
    orientationValue T f (flipAt w i)=orientationValue T f w := by
  let j:=Fin.last n
  let p:Perm (Fin (n+1)):=swap j i
  have hp:p j=i := Equiv.swap_apply_left _ _
  have hm:mate (reindex w p) j=flipAt (reindex w p) j := by
    rw [mate,dite_eq_right (by simp [j])]
  have he:=orientation_value_mate T f h (reindex w p) j
  rw [hm,flip_reindex,hp,orientation_value_reindex T f h,orientation_value_reindex T f h] at he
  exact he

def phaseWord (p:Perm (Fin d)) (S:Finset (Fin d)) : SignedWord d := (p,fun i=>decide (i∈S))

theorem phase_insert (p:Perm (Fin d)) (S:Finset (Fin d)) (i:Fin d) (hi:i∉S) :
    phaseWord p (insert i S)=flipAt (phaseWord p S) i := by
  apply signed_word_ext
  intro j
  by_cases hj:j=i
  · subst j; simp [phaseWord,flipAt,vertex,hi]
  · simp [phaseWord,flipAt,vertex,hj]

theorem orientation_value_phase {n:ℕ} {Q:Type*} (T:Matrix Q Q ℂ)
    (f:SignedWord (n+1)→Matrix Q Q ℂ) (h:∀ w j,f w+f (mate w j)=T)
    (p:Perm (Fin (n+1))) (S:Finset (Fin (n+1))) :
    orientationValue T f (phaseWord p S)=orientationValue T f (identityWord (n+1)) := by
  induction S using Finset.induction_on with
  | empty =>
    have he:phaseWord p ∅=reindex (identityWord (n+1)) p := by
      apply signed_word_ext; intro i; simp [phaseWord,reindex,identityWord,vertex]
    rw [he,orientation_value_reindex T f h]
  | insert i S hi ih =>
    rw [phase_insert _ _ _ hi,orientation_value_flip T f h,ih]

theorem signed_propagation {n:ℕ} {Q:Type*} (T:Matrix Q Q ℂ)
    (f:SignedWord (n+1)→Matrix Q Q ℂ) (h:∀ w j,f w+f (mate w j)=T) (w:SignedWord (n+1)) :
    f w=if orientation w=1 then f (identityWord (n+1)) else T-f (identityWord (n+1)) := by
  let S:Finset (Fin (n+1)):=univ.filter fun i=>w.2 i
  have hw:phaseWord w.1 S=w := by
    apply signed_word_ext
    intro i
    cases hsi:w.2 i <;> simp [phaseWord,S,vertex,hsi]
  have he:=orientation_value_phase T f h w.1 S
  rw [hw,orientationValue,orientationValue,identity_orientation,ite_eq_left rfl] at he
  by_cases ho:orientation w=1
  · simpa [ho] using he
  · simp [ho] at he ⊢
    rw [←he,sub_sub_cancel]

theorem actual_orientation_coloring {n:ℕ} (hn:2≤n) (e:ℤˣ) :
    ∃ c:{w:SignedWord (n+1)//orientation w=e}→Fin (2^(n-1)*n.factorial),
      ∀ w v,w≠v→Shares (wordCell w.val) (wordCell v.val)→c w≠c v := by
  obtain ⟨c,hc⟩:=all_prefix_coloring n hn e
  refine ⟨c,?_⟩
  intro w v hne hs he
  obtain ⟨k,hk,hk',hh⟩:=(actual_shared_iff _ _).1 hs
  exact hc w v hne he k hk hk' hh

theorem actual_first_clique_card {n:ℕ} (hn:2≤n) (e:ℤˣ) :
    Fintype.card (CanonicalSign n e)=2^(n-1)*n.factorial := canonical_sign_card n (by omega) e

theorem actual_first_clique_shared {n:ℕ} (e f:ℤˣ) (p:CanonicalSign n e) (q:CanonicalSign n f) :
    Shares (wordCell p.val.val) (wordCell q.val.val) := by
  apply (actual_shared_iff _ _).2
  refine ⟨1,by omega,by omega,?_⟩
  have hp: signedPrefix p.val.val 1={(0,false)} := by
    ext v
    simp only [signedPrefix,posInitial,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h:i=0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [h]
      exact p.val.property
    · intro h; exact ⟨0,by simp,h ▸ p.val.property⟩
  have hq: signedPrefix q.val.val 1={(0,false)} := by
    ext v
    simp only [signedPrefix,posInitial,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h:i=0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [h]
      exact q.val.property
    · intro h; exact ⟨0,by simp,h ▸ q.val.property⟩
  rw [hp,hq]

end
end D5.S3.Combinatorics.Probability.Topology.CrossPolytopeFlagCarrier
