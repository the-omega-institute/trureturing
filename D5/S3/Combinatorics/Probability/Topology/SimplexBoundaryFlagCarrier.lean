/- GID: D5/S3/Combinatorics/Probability/Topology/SimplexBoundaryFlagCarrier
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/SimplexBoundaryFlagCarrier
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual simplex boundary face chain carrier identified with all permutations, complementary row pairs and orientation propagation. -/
import D5.S3.Combinatorics.Probability.Topology.SimplexParityFlagColoring
import D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
import Mathlib.Tactic

open scoped BigOperators
open Equiv Equiv.Perm Finset
namespace D5.S3.Combinatorics.Probability.Topology.SimplexBoundaryFlagCarrier
open D5.S3.Combinatorics.Probability.Topology.SimplexParityFlagColoring
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
noncomputable section
set_option autoImplicit false
variable {n : ℕ}

def simplexBoundary (n : ℕ) : Finset (Finset (Fin (n+2))) :=
  univ.powerset.filter fun s=>s.card<n+2

abbrev SX (n : ℕ) := ColoredFace (n:=n+1) (simplexBoundary n)
abbrev SC (n : ℕ) := Cell (SX n)
abbrev SR (n : ℕ) := faceInclusion (n:=n+1) (simplexBoundary n)

theorem initial_card (k : ℕ) (hk : k≤n+2) : (initial (n:=n) k).card=k := by
  let e : Fin k ↪ Fin (n+2) := ⟨fun i=>⟨i.val,lt_of_lt_of_le i.isLt hk⟩,
    fun _ _ h=>Fin.ext (congrArg (fun j : Fin (n+2)=>j.val) h)⟩
  have he : initial (n:=n) k=Finset.univ.map e := by
    ext i
    simp only [initial,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨j,hj⟩
      exact (congrArg Fin.val hj) ▸ j.isLt
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem prefix_card (p : Perm (Fin (n+2))) (k : ℕ) (hk : k≤n+2) :
    (permPrefix p k).card=k := by
  rw [permPrefix,Finset.card_image_of_injective _ p.injective,initial_card k hk]

theorem mem_prefix (p : Perm (Fin (n+2))) (i : Fin (n+2)) (k : ℕ) :
    p i∈permPrefix p k ↔ i.val<k := by
  simp only [permPrefix,initial,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨j,hj,he⟩=>(p.injective he) ▸ hj,fun h=>⟨i,h,rfl⟩⟩

theorem prefix_mono (p : Perm (Fin (n+2))) : Monotone (permPrefix p) := by
  intro a b hab i hi
  have h : p (p.symm i) ∈ permPrefix p a := by simpa using hi
  have h' := (mem_prefix p (p.symm i) a).1 h
  have hh := (mem_prefix p (p.symm i) b).2 (lt_of_lt_of_le h' hab)
  simpa using hh

theorem prefix_zero (p : Perm (Fin (n+2))) : permPrefix p 0=∅ := by
  simp [permPrefix,initial]

theorem prefix_full (p : Perm (Fin (n+2))) : permPrefix p (n+2)=univ := by
  apply Finset.eq_univ_of_card
  rw [prefix_card p _ (by omega),Fintype.card_fin]

theorem prefix_face_spec (p : Perm (Fin (n+2))) (i : Fin (n+1)) :
    permPrefix p (i.val+1) ∈ simplexBoundary n ∧ (permPrefix p (i.val+1)).card=i.val+1 := by
  have hc := prefix_card p (i.val+1) (by omega)
  refine ⟨?_,hc⟩
  simp [simplexBoundary,hc]
  omega

/-- Full physical flag of a permutation in the actual original face carrier. -/
def permCell (p : Perm (Fin (n+2))) : SC n :=
  fun i=>⟨permPrefix p (i.val+1),prefix_face_spec p i⟩

theorem permCell_chain (p : Perm (Fin (n+2))) : Chain (SR n) (permCell p) := by
  intro i j hij
  exact prefix_mono p (Nat.add_le_add_right (le_of_lt hij) 1)

def level (x : SC n) (k : ℕ) : Finset (Fin (n+2)) :=
  if h : 0<k ∧ k<n+2 then (x ⟨k-1,by omega⟩).val
  else if k=0 then ∅ else univ

theorem level_zero (x : SC n) : level x 0=∅ := by simp [level]
theorem level_full (x : SC n) : level x (n+2)=univ := by simp [level]
theorem level_internal (x : SC n) (i : Fin (n+1)) : level x (i.val+1)=(x i).val := by
  unfold level
  have hh : (0 : ℕ) < i.val + 1 ∧ i.val + 1 < n + 2 := by omega
  rw [dite_eq_left hh]
  congr 2

theorem level_card (x : SC n) (k : ℕ) (hk : k≤n+2) : (level x k).card=k := by
  by_cases h : 0<k ∧ k<n+2
  · unfold level
    rw [dite_eq_left h]
    have hh := (x ⟨k-1,by omega⟩).property.2
    change (x ⟨k-1,by omega⟩).val.card=k-1+1 at hh
    exact hh.trans (by omega)
  · by_cases h0:k=0
    · subst k; simp [level_zero]
    · have hN : k=n+2 := by omega
      subst k
      simp [level_full]

theorem level_mono (x : SC n) (hx : Chain (SR n) x) : Monotone (level x) := by
  intro a b hab
  by_cases ha0 : a=0
  · subst a; simp [level_zero]
  · by_cases hb : b<n+2
    · have ha : 0<a ∧ a<n+2 := by omega
      have hb' : 0<b ∧ b<n+2 := by omega
      unfold level
      rw [dite_eq_left ha,dite_eq_left hb']
      by_cases he : a=b
      · subst b; rfl
      · exact hx ⟨a-1,by omega⟩ ⟨b-1,by omega⟩ (by exact_mod_cast (show a-1<b-1 by omega))
    · have hb' : ¬(0<b ∧ b<n+2) := fun h=>hb h.2
      have hb0 : b≠0 := by omega
      have he : level x b=univ := by simp [level,hb',hb0]
      rw [he]; exact Finset.subset_univ _

theorem step_difference_single (x : SC n) (hx : Chain (SR n) x) (i : Fin (n+2)) :
    (level x (i.val+1) \ level x i.val).card=1 := by
  rw [Finset.card_sdiff_of_subset (level_mono x hx (Nat.le_succ _)),
    level_card x _ (by omega),level_card x _ (by omega)]
  omega

def newVertex (x : SC n) (hx : Chain (SR n) x) (i : Fin (n+2)) : Fin (n+2) :=
  Classical.choose (Finset.card_eq_one.mp (step_difference_single x hx i))

theorem newVertex_singleton (x : SC n) (hx : Chain (SR n) x) (i : Fin (n+2)) :
    level x (i.val+1) \ level x i.val={newVertex x hx i} :=
  Classical.choose_spec (Finset.card_eq_one.mp (step_difference_single x hx i))

theorem newVertex_mem (x : SC n) (hx : Chain (SR n) x) (i : Fin (n+2)) :
    newVertex x hx i ∈ level x (i.val+1) ∧ newVertex x hx i ∉ level x i.val := by
  have he : newVertex x hx i ∈ level x (i.val+1) \ level x i.val := by
    rw [newVertex_singleton x hx i]
    simp
  exact Finset.mem_sdiff.mp he

theorem newVertex_injective (x : SC n) (hx : Chain (SR n) x) :
    Function.Injective (newVertex x hx) := by
  intro i j h
  by_contra he
  rcases lt_or_gt_of_ne he with hlt|hlt
  · have hm : newVertex x hx i∈level x j.val :=
      level_mono x hx (by omega) (newVertex_mem x hx i).1
    exact (newVertex_mem x hx j).2 (h ▸ hm)
  · have hm : newVertex x hx j∈level x i.val :=
      level_mono x hx (by omega) (newVertex_mem x hx j).1
    exact (newVertex_mem x hx i).2 (h.symm ▸ hm)

/-- The unique permutation encoded by a full genuine face chain. -/
def chainPerm (x : SC n) (hx : Chain (SR n) x) : Perm (Fin (n+2)) :=
  Equiv.ofBijective (newVertex x hx) ⟨newVertex_injective x hx,
    Finite.surjective_of_injective (newVertex_injective x hx)⟩

theorem chainPerm_prefix (x : SC n) (hx : Chain (SR n) x) (k : ℕ) (hk : k≤n+2) :
    permPrefix (chainPerm x hx) k=level x k := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    let i := (chainPerm x hx).symm y
    have hh : chainPerm x hx i=y := (chainPerm x hx).apply_symm_apply y
    have hi : i.val<k := (mem_prefix (chainPerm x hx) i k).1 (by simpa [hh] using hy)
    have hv : newVertex x hx i∈level x k :=
      level_mono x hx (by omega) (newVertex_mem x hx i).1
    exact hh ▸ hv
  · rw [prefix_card _ _ hk,level_card _ _ hk]

theorem permCell_chainPerm (x : SC n) (hx : Chain (SR n) x) :
    permCell (chainPerm x hx)=x := by
  funext i
  apply Subtype.ext
  change permPrefix (chainPerm x hx) (i.val+1)=(x i).val
  rw [chainPerm_prefix _ _ _ (by omega),level_internal]

theorem level_permCell (p : Perm (Fin (n+2))) (k : ℕ) (hk : k≤n+2) :
    level (permCell p) k=permPrefix p k := by
  by_cases h0 : k=0
  · subst k; rw [level_zero,prefix_zero]
  · by_cases hN : k=n+2
    · subst k; rw [level_full,prefix_full]
    · have h : 0<k ∧ k<n+2 := by omega
      rw [level,dite_eq_left h]
      change permPrefix p (k-1+1)=permPrefix p k
      congr 1
      omega

theorem chainPerm_permCell (p : Perm (Fin (n+2))) :
    chainPerm (permCell p) (permCell_chain p)=p := by
  ext i
  have hp : p i∈level (permCell p) (i.val+1) \ level (permCell p) i.val := by
    rw [level_permCell _ _ (by omega),level_permCell _ _ (by omega),Finset.mem_sdiff,
      mem_prefix,mem_prefix]
    omega
  rw [newVertex_singleton (permCell p) (permCell_chain p) i,Finset.mem_singleton] at hp
  exact congrArg Fin.val hp.symm

def flagEquiv (n : ℕ) : Perm (Fin (n+2)) ≃ TopCell (SR n) where
  toFun p:=⟨permCell p,permCell_chain p⟩
  invFun x:=chainPerm x.val x.property
  left_inv := chainPerm_permCell
  right_inv x:=Subtype.ext (permCell_chainPerm x.val x.property)

theorem permCell_injective : Function.Injective (permCell (n:=n)) := by
  intro p q h
  exact (flagEquiv n).injective (Subtype.ext h)

theorem actual_shared_iff (p q : Perm (Fin (n+2))) :
    Shares (permCell p) (permCell q) ↔
      ∃ k : ℕ,0<k ∧ k<n+2 ∧ permPrefix p k=permPrefix q k := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.val+1,by omega,by omega,congrArg Subtype.val h⟩
  · rintro ⟨k,hk,hk',h⟩
    refine ⟨⟨k-1,by omega⟩,Subtype.ext ?_⟩
    change permPrefix p (k-1+1)=permPrefix q (k-1+1)
    rw [show k-1+1=k by omega]
    exact h

def adjacent (j : Fin (n+1)) : Perm (Fin (n+2)) := Equiv.swap j.castSucc j.succ

theorem adjacent_nontrivial (j : Fin (n+1)) : j.castSucc≠j.succ := by
  intro h
  have he:=congrArg Fin.val h
  simp at he

theorem adjacent_sign (j : Fin (n+1)) : sign (adjacent j) = -1 :=
  sign_swap (adjacent_nontrivial j)

theorem adjacent_prefix_away (p : Perm (Fin (n+2))) (j : Fin (n+1)) (k : ℕ)
    (hk : k≠j.val+1) : permPrefix (p*adjacent j) k=permPrefix p k := by
  unfold permPrefix adjacent
  change (initial k).image ((p : Fin (n+2)→Fin (n+2)) ∘ (Equiv.swap j.castSucc j.succ : Fin (n+2)→Fin (n+2)))=(initial k).image p
  rw [←Finset.image_image,swap_initial_away _ _ (by simp) _ (by simpa using hk)]

theorem adjacent_delete_eq (p : Perm (Fin (n+2))) (j : Fin (n+1)) :
    delete j (permCell (p*adjacent j))=delete j (permCell p) := by
  funext i
  apply Subtype.ext
  exact adjacent_prefix_away p j (i.val.val+1) (fun he=>i.property (Fin.ext (by omega)))

theorem adjacent_different (p : Perm (Fin (n+2))) (j : Fin (n+1)) :
    p*adjacent j≠p := by
  intro h
  have h' := congrArg (fun q : Perm (Fin (n+2))=>q j.castSucc) h
  simp only [adjacent,Perm.mul_apply,Equiv.swap_apply_left] at h'
  exact adjacent_nontrivial j (p.injective h').symm

theorem prefix_difference_singleton (p : Perm (Fin (n+2))) (i : Fin (n+2)) :
    permPrefix p (i.val+1) \ permPrefix p i.val={p i} := by
  ext y
  let t := p.symm y
  have ht : p t=y := p.apply_symm_apply y
  rw [←ht,Finset.mem_sdiff,mem_prefix,mem_prefix,Finset.mem_singleton]
  constructor
  · rintro ⟨h1,h2⟩
    exact congrArg p (Fin.ext (by omega))
  · intro h
    have hh := p.injective h
    subst t
    omega

theorem delete_prefix_away (p q : Perm (Fin (n+2))) (j : Fin (n+1))
    (hd : delete j (permCell p)=delete j (permCell q)) (k : ℕ)
    (hk : k≤n+2) (hne : k≠j.val+1) : permPrefix p k=permPrefix q k := by
  by_cases h0 : k=0
  · subst k; rw [prefix_zero,prefix_zero]
  · by_cases hN : k=n+2
    · subst k; rw [prefix_full,prefix_full]
    · let i : Fin (n+1) := ⟨k-1,by omega⟩
      have hi : i≠j := fun h=>hne (by have he := congrArg Fin.val h; dsimp [i] at he; omega)
      have he:=congrFun hd ⟨i,hi⟩
      have hv:=congrArg Subtype.val he
      change permPrefix p (k-1+1)=permPrefix q (k-1+1) at hv
      rwa [show k-1+1=k by omega] at hv

theorem delete_agrees_outside (p q : Perm (Fin (n+2))) (j : Fin (n+1))
    (hd : delete j (permCell p)=delete j (permCell q)) (i : Fin (n+2))
    (hu : i≠j.castSucc) (hv : i≠j.succ) : q i=p i := by
  have h0 : i.val≠j.val+1 := fun he=>hv (Fin.ext he)
  have h1 : i.val+1≠j.val+1 := fun h=>hu (Fin.ext (by simpa using Nat.add_right_cancel h))
  have he : {p i}=({q i} : Finset (Fin (n+2))) := by
    rw [←prefix_difference_singleton p i,←prefix_difference_singleton q i,
      delete_prefix_away p q j hd _ (by omega) h0,
      delete_prefix_away p q j hd _ (by omega) h1]
  exact (Finset.singleton_inj.mp he).symm

/-- Exactly the two literal completions of the same complementary row. -/
theorem delete_row_two (p q : Perm (Fin (n+2))) (j : Fin (n+1)) :
    delete j (permCell q)=delete j (permCell p) ↔ q=p ∨ q=p*adjacent j := by
  constructor
  · intro h
    let u:=j.castSucc
    let v:=j.succ
    have huv : u≠v := adjacent_nontrivial j
    have hfix : ∀ i,i≠u→i≠v→q i=p i := fun i=>delete_agrees_outside p q j h.symm i
    have hpair (i : Fin (n+2)) (hi : i=u ∨ i=v) : q i=p u ∨ q i=p v := by
      let t:=p.symm (q i)
      have ht : p t=q i := p.apply_symm_apply _
      by_cases hu:t=u
      · exact Or.inl (by rw [←ht,hu])
      · by_cases hv:t=v
        · exact Or.inr (by rw [←ht,hv])
        · have he : q t=q i := (hfix t hu hv).trans ht
          have hh:=q.injective he
          rcases hi with hi|hi
          · exact (hu (hh.trans hi)).elim
          · exact (hv (hh.trans hi)).elim
    have hu := hpair u (Or.inl rfl)
    have hv := hpair v (Or.inr rfl)
    rcases hu with hu|hu
    · have hv' : q v=p v := by
        rcases hv with hv|hv
        · exact (huv (q.injective (hu.trans hv.symm))).elim
        · exact hv
      left
      apply Equiv.ext
      intro i
      by_cases hi:i=u
      · rwa [hi]
      · by_cases hj:i=v
        · rwa [hj]
        · exact hfix i hi hj
    · have hv' : q v=p u := by
        rcases hv with hv|hv
        · exact hv
        · exact (huv (q.injective (hu.trans hv.symm))).elim
      right
      apply Equiv.ext
      intro i
      change q i=p (Equiv.swap u v i)
      by_cases hi:i=u
      · rw [hi,Equiv.swap_apply_left]; exact hu
      · by_cases hj:i=v
        · rw [hj,Equiv.swap_apply_right]; exact hv'
        · rw [Equiv.swap_apply_of_ne_of_ne hi hj]; exact hfix i hi hj
  · rintro (rfl|rfl)
    · rfl
    · exact adjacent_delete_eq p j

/-- Preceding actual face, or the empty vertex set at the lower boundary. -/
def partialLower (j : Fin (n+1)) (y : Facet (SX n) j) : Finset (Fin (n+2)) :=
  if h : 0<j.val then (y ⟨⟨j.val-1,by omega⟩,by intro he; have hh:=congrArg Fin.val he; change j.val-1=j.val at hh; omega⟩).val
  else ∅

/-- Following actual face, or all vertices at the upper boundary. -/
def partialUpper (j : Fin (n+1)) (y : Facet (SX n) j) : Finset (Fin (n+2)) :=
  if h : j.val+1<n+1 then (y ⟨⟨j.val+1,h⟩,by intro he; have hh:=congrArg Fin.val he; change j.val+1=j.val at hh; omega⟩).val
  else univ

theorem partialLower_card (j : Fin (n+1)) (y : Facet (SX n) j) :
    (partialLower j y).card=j.val := by
  unfold partialLower
  split_ifs with h
  · have hh := (y ⟨⟨j.val-1,by omega⟩,by intro he; have hh:=congrArg Fin.val he; change j.val-1=j.val at hh; omega⟩).property.2
    change _=j.val-1+1 at hh
    exact hh.trans (by omega)
  · simp
    omega

theorem partialUpper_card (j : Fin (n+1)) (y : Facet (SX n) j) :
    (partialUpper j y).card=j.val+2 := by
  unfold partialUpper
  split_ifs with h
  · exact (y ⟨⟨j.val+1,h⟩,by intro he; have hh:=congrArg Fin.val he; change j.val+1=j.val at hh; omega⟩).property.2
  · simp
    omega

theorem partialLower_subset (j : Fin (n+1)) (y : Facet (SX n) j)
    (hy : FacetChain (SR n) j y) : partialLower j y⊆partialUpper j y := by
  unfold partialLower partialUpper
  split_ifs with hl hu
  · exact hy _ _ (by change j.val-1<j.val+1; omega)
  · exact Finset.subset_univ _
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _

theorem partial_below (j : Fin (n+1)) (y : Facet (SX n) j)
    (hy : FacetChain (SR n) j y) (i : Fin (n+1)) (hi : i < j) :
    (y ⟨i,hi.ne⟩).val ⊆ partialLower j y := by
  have hj : 0<j.val := by omega
  rw [partialLower,dite_eq_left hj]
  let k : Fin (n+1) := ⟨j.val-1,by omega⟩
  have hk : k≠j := by intro h; have hh:=congrArg Fin.val h; dsimp [k] at hh; omega
  have hik : i≤k := by change i.val≤j.val-1; omega
  change (y ⟨i,hi.ne⟩).val⊆(y ⟨k,hk⟩).val
  rcases hik.eq_or_lt with he|hlt
  · rw [show (⟨i,hi.ne⟩ : {i : Fin (n+1) // i≠j})=⟨k,hk⟩ from Subtype.ext he]
  · exact hy ⟨i,hi.ne⟩ ⟨k,hk⟩ hlt

theorem partial_above (j : Fin (n+1)) (y : Facet (SX n) j)
    (hy : FacetChain (SR n) j y) (i : Fin (n+1)) (hi : j < i) :
    partialUpper j y⊆(y ⟨i,hi.ne.symm⟩).val := by
  have hj : j.val+1<n+1 := by omega
  rw [partialUpper,dite_eq_left hj]
  let k : Fin (n+1) := ⟨j.val+1,hj⟩
  have hk : k≠j := by intro h; have hh:=congrArg Fin.val h; dsimp [k] at hh; omega
  have hik : k ≤ i := by change j.val + 1 ≤ i.val; omega
  change (y ⟨k,hk⟩).val⊆(y ⟨i,hi.ne.symm⟩).val
  rcases hik.eq_or_lt with he|hlt
  · rw [show (⟨k,hk⟩ : {i : Fin (n+1) // i≠j})=⟨i,hi.ne.symm⟩ from Subtype.ext he]
  · exact hy ⟨k,hk⟩ ⟨i,hi.ne.symm⟩ hlt

theorem valid_partial_completion (j : Fin (n+1)) (y : Facet (SX n) j)
    (hy : FacetChain (SR n) j y) :
    ∃ p : Perm (Fin (n+2)), delete j (permCell p)=y := by
  have hs := partialLower_subset j y hy
  have hc : (partialUpper j y \ partialLower j y).card=2 := by
    rw [Finset.card_sdiff_of_subset hs,partialUpper_card,partialLower_card]
    omega
  have hpos : 0 < (partialUpper j y \ partialLower j y).card := by rw [hc]; omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hpos
  have ham := Finset.mem_sdiff.mp ha
  let S := insert a (partialLower j y)
  have hS : S.card=j.val+1 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem ham.2,partialLower_card]
  have hSu : S⊆partialUpper j y := Finset.insert_subset ham.1 hs
  have hSl : partialLower j y⊆S := Finset.subset_insert _ _
  have hmem : S∈simplexBoundary n := by simp [simplexBoundary,hS]; omega
  let F : SX n j := ⟨S,hmem,hS⟩
  let x:=insertCoord j y F
  have hx : Chain (SR n) x := by
    intro i k hik
    by_cases hi : i=j
    · subst i
      have hk : k≠j := hik.ne.symm
      change (insertCoord j y F j).val⊆(insertCoord j y F k).val
      rw [insert_coord_at,insert_coord_away _ _ _ _ hk]
      exact hSu.trans (partial_above j y hy k hik)
    · by_cases hk : k=j
      · subst k
        change (insertCoord j y F i).val⊆(insertCoord j y F j).val
        rw [insert_coord_at,insert_coord_away _ _ _ _ hi]
        exact (partial_below j y hy i hik).trans hSl
      · change (insertCoord j y F i).val⊆(insertCoord j y F k).val
        rw [insert_coord_away _ _ _ _ hi,insert_coord_away _ _ _ _ hk]
        exact hy ⟨i,hi⟩ ⟨k,hk⟩ hik
  refine ⟨chainPerm x hx,?_⟩
  rw [permCell_chainPerm x hx]
  exact delete_insert_coord j y F

/-- Actual two-orientation values propagate on all flags by generation of
the full symmetric group by adjacent transpositions, for arbitrary matrices. -/
theorem adjacent_propagation {Q : Type*} (T : Matrix Q Q ℂ)
    (f : Perm (Fin (n+2))→Matrix Q Q ℂ)
    (h : ∀ p (j : Fin (n+1)),f p+f (p*adjacent j)=T) :
    ∀ p,f p=if sign p=1 then f 1 else T-f 1 := by
  let P : Perm (Fin (n+2))→Prop :=
    fun r=>∀ p,f (p*r)=if sign r=1 then f p else T-f p
  have hgen : ∀ r∈Set.range (adjacent (n:=n)),P r := by
    rintro r ⟨j,rfl⟩ p
    have he : sign (adjacent j)≠1 := by rw [adjacent_sign]; decide
    rw [ite_eq_right he]
    exact eq_sub_of_add_eq' (h p j)
  have hall : ∀ r : Perm (Fin (n+2)),P r := by
    intro r
    have hr : r∈Submonoid.closure (Set.range (adjacent (n:=n))) := by
      change r∈Submonoid.closure (Set.range fun i : Fin (n+1)=>swap i.castSucc i.succ)
      rw [mclosure_swap_castSucc_succ]
      trivial
    induction hr using Submonoid.closure_induction with
    | mem r hr => exact hgen r hr
    | one => intro p; simp
    | mul r s _ _ hr hs =>
      intro p
      rw [←mul_assoc,hs,hr,Perm.sign_mul]
      rcases Int.units_eq_one_or (sign r) with h1|h1 <;>
        rcases Int.units_eq_one_or (sign s) with h2|h2 <;> simp [h1,h2]
  intro p
  simpa using hall p 1


/-- All actual simplex flags of the same sign admit a common finite palette,
with no shared original face between distinct flags of equal color. -/
theorem actual_orientation_coloring (hn : 3≤n) (e : ℤˣ) :
    ∃ c : {p : Perm (Fin (n+2)) // sign p=e}→Fin ((n+1).factorial/2),
      ∀ p q,p≠q→Shares (permCell p.val) (permCell q.val)→c p≠c q := by
  have hcol : ∃ c : {p : Perm (Fin (n+2)) // sign p=e}→Fin ((n+1).factorial/2),
      ∀ p q,p≠q→c p=c q→∀ k,0<k→k<n+2→permPrefix p.val k≠permPrefix q.val k := by
    rcases Nat.even_or_odd (n+2) with h|h
    · have hn4 : 4≤n := by obtain ⟨m,hm⟩:=h; omega
      obtain ⟨m,hm⟩:=Nat.exists_eq_add_of_le hn4
      have he : n=m+4 := by omega
      rw [he] at h ⊢
      exact even_orientation_coloring h e
    · exact odd_orientation_coloring h (by omega) e
  obtain ⟨c,hc⟩:=hcol
  refine ⟨c,?_⟩
  intro p q hne hshare he
  obtain ⟨k,hk,hk',hp⟩:=(actual_shared_iff p.val q.val).1 hshare
  exact hc p q hne he k hk hk' hp

/-- Native first-vertex clique size for each orientation exactly equals its
ordinary coloring palette size. -/
theorem actual_first_clique_card (hn : 3≤n) (e : ℤˣ) :
    Fintype.card (CanonicalPalette n e)=(n+1).factorial/2 :=
  canonical_palette_card e (by omega)

theorem actual_first_clique_shared (e f : ℤˣ) (p : CanonicalPalette n e)
    (q : CanonicalPalette n f) : Shares (permCell p.val) (permCell q.val) := by
  apply (actual_shared_iff p.val q.val).2
  refine ⟨1,by omega,by omega,?_⟩
  have hp : permPrefix p.val 1={p.val 0} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      have hh : i.val<1 := by simpa [initial] using hi
      have hi0 : i.val=0 := by omega
      have he : i=0 := Fin.ext hi0
      simp [he]
    · rw [Finset.card_singleton,prefix_card _ _ (by omega)]
  have hq : permPrefix q.val 1={q.val 0} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      have hh : i.val<1 := by simpa [initial] using hi
      have hi0 : i.val=0 := by omega
      have he : i=0 := Fin.ext hi0
      simp [he]
    · rw [Finset.card_singleton,prefix_card _ _ (by omega)]
  rw [hp,hq,p.property.1,q.property.1]

end
end D5.S3.Combinatorics.Probability.Topology.SimplexBoundaryFlagCarrier
