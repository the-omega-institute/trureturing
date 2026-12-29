/- GID: D5/S3/ObserverMemory/Dynamics/HiddenQueue
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Dynamics/HiddenQueue
   mirror-E: none(waiver:symbolic-queue-fiber)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Fin]
   utility: none
   digest: Exact target fibers of one complete traversal of a hidden additive queue. -/

import D5.S3.ObserverMemory.Dynamics.ScheduledQueue
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace D5.S3.ObserverMemory.Dynamics.HiddenQueue

variable {I A : Type*} [AddCommGroup A]
attribute [local instance] Classical.propDecidable

/-- Rows and frames are labelled separately from the ordered queue words. -/
structure State (I A : Type*) where
  rows : I → A
  frames : A × A
  queue : List A

/-- First-in, first-out update. The empty-queue case is immaterial for a complete
traversal with at least as many queued words as scheduled addresses. -/
noncomputable def step (truth : I → A) (i : I) (s : State I A) : State I A := by
  classical
  exact match s.queue with
    | [] => s
    | q :: qs =>
      let before : ScheduledQueue.State I A qs.length :=
        (fun j => s.rows j - truth j, Fin.cons q qs.get)
      let after := ScheduledQueue.step true i before
      ⟨fun j => truth j + after.1 j, (s.frames.2, s.frames.1 + (truth i - s.rows i)),
        List.ofFn after.2⟩

/-- The nonempty-queue update writes the selected row, advances the frames, and emits one word. -/
theorem step_cons (truth rows : I → A) (i : I)
    (f : A × A) (q : A) (qs : List A) :
    step truth i ⟨rows,f,q :: qs⟩ =
      ⟨Function.update rows i (truth i + q), (f.2,f.1 + (truth i - rows i)),
        qs ++ [q + (truth i - rows i)]⟩ := by
  classical
  apply (State.mk.injEq _ _ _ _ _ _).mpr
  refine ⟨?_, rfl, ?_⟩
  · funext j
    by_cases h : j = i
    · subst j
      simp [ScheduledQueue.step]
    · simp [ScheduledQueue.step, h]
  · change List.ofFn (Fin.snoc qs.get (q + -(rows i - truth i))) = _
    rw [List.ofFn_succ_last]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, List.ofFn_get]
    congr 2
    abel

/-- Apply the schedule from left to right. -/
noncomputable def run (truth : I → A) : List I → State I A → State I A
  | [], s => s
  | i :: is, s => run truth is (step truth i s)

/-- The two frame registers under the specified ordered errors. -/
def frameRun : List A → A × A → A × A
  | [], f => f
  | a :: as, f => frameRun as (f.2, f.1 + a)

/-- Sum errors separately at even and odd positions, numbering from zero. -/
def paritySums : List A → A × A
  | [] => (0,0)
  | a :: as => (a + (paritySums as).2, (paritySums as).1)

private def orient (m : ℕ) (x : A × A) : A × A :=
  if m % 2 = 0 then x else x.swap

omit [AddCommGroup A] in
private theorem orient_injective (m : ℕ) : Function.Injective (orient (A := A) m) := by
  unfold orient
  split
  · exact fun _ _ h => h
  · exact fun _ _ h => congrArg Prod.swap h

omit [AddCommGroup A] in
private theorem orient_succ (m : ℕ) (f : A × A) : orient (m+1) f = orient m f.swap := by
  unfold orient
  by_cases hm : m % 2 = 0
  · have h : (m+1) % 2 ≠ 0 := by omega
    simp [hm,h]
  · have h : (m+1) % 2 = 0 := by omega
    simp [hm,h]

private theorem frameRun_eq (l : List A) (f : A × A) :
    frameRun l f = orient l.length (f + paritySums l) := by
  induction l generalizing f with
  | nil => simp [frameRun, paritySums,orient,Prod.add_def]
  | cons a l ih =>
    simp only [frameRun,List.length_cons,orient_succ,ih]
    rw [paritySums]
    congr 1
    apply Prod.ext
    · change f.2 + (paritySums l).1 = f.2 + (paritySums l).1
      rfl
    · change f.1 + a + (paritySums l).2 = f.1 + (a + (paritySums l).2)
      exact add_assoc _ _ _

/-- The parity sums of visitwise differences are the differences of the parity sums. -/
theorem paritySums_sub_map (l : List I) (x y : I → A) :
    paritySums (l.map fun i => x i - y i) =
      paritySums (l.map x) - paritySums (l.map y) := by
  induction l with
  | nil => simp [paritySums]
  | cons i l ih =>
    simp only [List.map_cons,paritySums,ih,Prod.fst_sub,Prod.snd_sub]
    apply Prod.ext
    · change x i - y i + ((paritySums (l.map x)).2 - (paritySums (l.map y)).2) =
        (x i + (paritySums (l.map x)).2) - (y i + (paritySums (l.map y)).2)
      abel
    · rfl

/-- From common initial rows and frames, equality of final frames is equality of the two truth parity sums. -/
theorem frameRun_eq_iff (l : List I) (x y rows : I → A) (f : A × A) :
    frameRun (l.map fun i => x i - rows i) f = frameRun (l.map fun i => y i - rows i) f ↔
      paritySums (l.map x) = paritySums (l.map y) := by
  rw [frameRun_eq,frameRun_eq]
  simp only [List.length_map, (orient_injective l.length).eq_iff,add_right_inj,
    paritySums_sub_map,sub_left_inj]

private theorem normalized_run (truth old written : I → A) (l : List I) (hn : l.Nodup)
    (f : A × A) (rest : List A) :
    let s := run truth l ⟨old, f, l.map (fun i => written i - truth i) ++ rest⟩
    (∀ i, s.rows i = if i ∈ l then written i else old i) ∧
    s.frames = frameRun (l.map fun i => truth i - old i) f ∧
    s.queue = rest ++ l.map (fun i => written i - old i) := by
  classical
  induction l generalizing old f rest with
  | nil => simp [run,frameRun]
  | cons i l ih =>
    obtain ⟨hmiss,hdis⟩ := List.nodup_cons.mp hn
    let after := Function.update old i (written i)
    let later := rest ++ [written i - old i]
    have headRow : truth i + (written i - truth i) = written i := by abel
    have tailWord : (written i - truth i) + (truth i - old i) = written i - old i := by abel
    change
      let s := run truth l (step truth i ⟨old,f,(written i - truth i) ::
        (l.map (fun j => written j - truth j) ++ rest)⟩)
      (∀ j, s.rows j = if j ∈ i :: l then written j else old j) ∧
      s.frames = frameRun ((truth i - old i) :: l.map (fun j => truth j - old j)) f ∧
      s.queue = rest ++ ((written i - old i) :: l.map (fun j => written j - old j))
    simp only [step_cons, headRow, tailWord, List.append_assoc, frameRun]
    obtain ⟨hr,hf,hq⟩ := ih after hdis (f.2,f.1 + (truth i - old i)) later
    have same (j : I) (hj : j ∈ l) : after j = old j := by
      have hji : j ≠ i := fun h => hmiss (h ▸ hj)
      exact Function.update_of_ne hji _ _
    have ef : l.map (fun j => truth j - after j) = l.map (fun j => truth j - old j) :=
      List.map_inj_left.mpr fun j hj => by rw [same j hj]
    have eq : l.map (fun j => written j - after j) = l.map (fun j => written j - old j) :=
      List.map_inj_left.mpr fun j hj => by rw [same j hj]
    refine ⟨?_, hf.trans (congrArg (fun w => frameRun w _) ef), ?_⟩
    · intro j
      rw [hr j]
      by_cases hij : j = i
      · subst j
        simp [hmiss,after]
      · by_cases hj : j ∈ l <;> simp [hj,hij,after]
    · simpa [later,eq,List.append_assoc] using hq

/-- One complete traversal in visit order. The incoming heads is indexed by
its visited rows and the remaining words form the ordered suffix. -/
noncomputable def finalState {m : ℕ} (order : Fin m ≃ I)
    (truth rows : I → A) (frames : A × A) (incoming : I → A) (rest : List A) : State I A :=
  run truth (List.ofFn order) ⟨rows,frames,List.ofFn (incoming ∘ order) ++ rest⟩

private theorem finalState_formula {m : ℕ} (order : Fin m ≃ I)
    (truth rows : I → A) (frames : A × A) (incoming : I → A) (rest : List A) :
    let written := fun i => truth i + incoming i
    finalState order truth rows frames incoming rest =
      ⟨written,frameRun ((List.ofFn order).map fun i => truth i - rows i) frames,
        rest ++ (List.ofFn order).map (fun i => written i - rows i)⟩ := by
  classical
  let visits := List.ofFn order
  let written : I → A := fun i => truth i + incoming i
  have hn : visits.Nodup := List.nodup_ofFn.mpr order.injective
  have full (i : I) : i ∈ visits := List.mem_ofFn.mpr ⟨order.symm i,order.apply_symm_apply i⟩
  have hm : visits.map (fun i => written i - truth i) = List.ofFn (incoming ∘ order) := by
    rw [List.map_ofFn]
    congr
    funext j
    dsimp [written,Function.comp_def]
    abel
  obtain ⟨hr,hf,hq⟩ := normalized_run truth rows written visits hn frames rest
  rw [hm] at hr hf hq
  change run truth visits ⟨rows,frames,List.ofFn (incoming ∘ order) ++ rest⟩ = _
  cases s : run truth visits ⟨rows,frames,List.ofFn (incoming ∘ order) ++ rest⟩
  simp only [s,State.mk.injEq] at hr hf hq ⊢
  exact ⟨funext fun j => by simpa only [ite_eq_left (full j)] using hr j, hf,hq⟩

/-- Equality of complete final states fixes the initial queue for each
compatible target, and the remaining target condition is the pair of
parity-separated sums in visit order. -/
theorem compatible_iff {m : ℕ} (order : Fin m ≃ I)
    (truth other rows : I → A) (frames : A × A) (incoming : I → A) (rest : List A)
    (q : (I → A) × List A) :
    finalState order other rows frames q.1 q.2 = finalState order truth rows frames incoming rest ↔
    q = ((fun i => truth i + incoming i - other i), rest) ∧
      paritySums (List.ofFn (other ∘ order)) = paritySums (List.ofFn (truth ∘ order)) := by
  classical
  let written : I → A := fun i => truth i + incoming i
  rw [finalState_formula,finalState_formula]
  constructor
  · intro he
    obtain ⟨hr,hf,hq⟩ := (State.mk.injEq _ _ _ _ _ _).mp he
    have hsign := (frameRun_eq_iff (List.ofFn order) other truth rows frames).mp hf
    refine ⟨Prod.ext ?_ ?_, by simpa only [List.map_ofFn] using hsign⟩
    · funext i
      exact eq_sub_of_add_eq (by simpa only [add_comm] using congrFun hr i)
    · rw [hr] at hq
      exact List.append_cancel_right hq
  · rintro ⟨rfl,hs⟩
    have hp : (fun i => other i + (written i - other i)) = written := by
      funext j
      abel
    have hf : frameRun ((List.ofFn order).map fun i => other i - rows i) frames =
        frameRun ((List.ofFn order).map fun i => truth i - rows i) frames :=
      (frameRun_eq_iff (List.ofFn order) other truth rows frames).mpr (by
        simpa only [List.map_ofFn] using hs)
    apply (State.mk.injEq _ _ _ _ _ _).mpr
    refine ⟨hp,hf,?_⟩
    simp only [List.append_cancel_left_eq,List.map_inj_left]
    intro i _
    rw [congrFun hp i]

/-- A candidate target table can achieve the observed final state with some
initial queue. -/
def Fits {m : ℕ} (order : Fin m ≃ I) (truth rows : I → A) (frames : A × A)
    (incoming : I → A) (rest : List A) (other : I → A) : Prop :=
  ∃ q : (I → A) × List A,
    finalState order other rows frames q.1 q.2 = finalState order truth rows frames incoming rest

private theorem fits_iff {m : ℕ} (order : Fin m ≃ I) (truth rows : I → A) (frames : A × A)
    (incoming : I → A) (rest : List A) (other : I → A) :
    Fits order truth rows frames incoming rest other ↔
      paritySums (List.ofFn (other ∘ order)) = paritySums (List.ofFn (truth ∘ order)) := by
  simp [Fits,compatible_iff]

private def encode {m : ℕ} (tag : A × A) (tail : Fin m → A) : Fin (m + 2) → A :=
  let t := paritySums (List.ofFn tail)
  Fin.cons (tag.1 - t.1) (Fin.cons (tag.2 - t.2) tail)

private theorem encode_tag {m : ℕ} (tag : A × A) (tail : Fin m → A) :
    paritySums (List.ofFn (encode tag tail)) = tag := by
  erw [List.ofFn_succ, List.ofFn_succ]
  change (tag.1 - (paritySums (List.ofFn tail)).1 + (paritySums (List.ofFn tail)).1,
    tag.2 - (paritySums (List.ofFn tail)).2 + (paritySums (List.ofFn tail)).2) = tag
  simp

private theorem encode_tail {m : ℕ} (tag : A × A) (tail : Fin m → A) :
    Fin.tail (Fin.tail (encode tag tail)) = tail := by
  funext i
  simp [encode,Fin.tail]

private theorem encode_restore {m : ℕ} (f : Fin (m + 2) → A) :
    encode (paritySums (List.ofFn f)) (Fin.tail (Fin.tail f)) = f := by
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
  · rw [List.ofFn_succ, List.ofFn_succ]
    simp [encode,paritySums,show Fin.tail (Fin.tail f) = (fun i => f i.succ.succ) from rfl]
  · rw [List.ofFn_succ, List.ofFn_succ]
    simp [encode,paritySums,show Fin.tail (Fin.tail f) = (fun i => f i.succ.succ) from rfl]
  · simp [encode,Fin.tail]

private def tailEquiv {m : ℕ} (tag : A × A) :
    {f : Fin (m + 2) → A // paritySums (List.ofFn f) = tag} ≃ (Fin m → A) where
  toFun f := Fin.tail (Fin.tail f.val)
  invFun tail := ⟨encode tag tail, encode_tag tag tail⟩
  left_inv f := Subtype.ext (by
    change encode tag (Fin.tail (Fin.tail f.val)) = f.val
    exact (congrArg (fun tag => encode tag (Fin.tail (Fin.tail f.val))) f.property).symm.trans
      (encode_restore f.val))
  right_inv := encode_tail tag

private def fittingTables {m : ℕ} (order : Fin m ≃ I) (truth rows : I → A)
    (frames : A × A) (incoming : I → A) (rest : List A) :
    {other // Fits order truth rows frames incoming rest other} ≃
      {f : Fin m → A // paritySums (List.ofFn f) = paritySums (List.ofFn (truth ∘ order))} where
  toFun other := ⟨other.val ∘ order,(fits_iff order truth rows frames incoming rest other.val).mp other.property⟩
  invFun f := ⟨f.val ∘ order.symm, (fits_iff order truth rows frames incoming rest _).mpr (by
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using f.property)⟩
  left_inv other := Subtype.ext (by simp [Function.comp_assoc])
  right_inv f := Subtype.ext (by simp [Function.comp_assoc])

/-- The two leading parity representatives determine
themselves from the other entries. Empty and one-row traversals have just
one compatible target. -/
theorem card_fits {m : ℕ} (order : Fin m ≃ I) (truth rows : I → A)
    (frames : A × A) (incoming : I → A) (rest : List A) :
    Nat.card {other // Fits order truth rows frames incoming rest other} = Nat.card A ^ (m - 2) := by
  rw [Nat.card_congr (fittingTables order truth rows frames incoming rest)]
  cases m with
  | zero =>
    let : Unique {f : Fin 0 → A // paritySums (List.ofFn f) = paritySums (List.ofFn (truth ∘ order))} :=
      ⟨⟨⟨truth ∘ order,rfl⟩⟩,fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    simp
  | succ m =>
    cases m with
    | zero =>
      let : Unique {f : Fin 1 → A // paritySums (List.ofFn f) = paritySums (List.ofFn (truth ∘ order))} :=
        ⟨⟨⟨truth ∘ order,rfl⟩⟩,fun f => Subtype.ext (by
          funext i
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          have h := f.property
          simpa [List.ofFn_succ,paritySums] using h)⟩
      exact Nat.card_unique
    | succ m =>
      rw [Nat.card_congr (tailEquiv _),Nat.card_fun,Nat.card_fin]
      rfl

private theorem paritySums_ofFn {m : ℕ} (f : Fin m → A) :
    paritySums (List.ofFn f) = ∑ i : Fin m, if i.val % 2 = 0 then (f i,0) else (0,f i) := by
  induction m with
  | zero => simp [paritySums]
  | succ m ih =>
    rw [List.ofFn_succ,paritySums,ih,Fin.sum_univ_succ]
    change
      (f 0 + (∑ i : Fin m, if i.val % 2 = 0 then (f i.succ,0) else (0,f i.succ)).2,
        (∑ i : Fin m, if i.val % 2 = 0 then (f i.succ,0) else (0,f i.succ)).1) =
      (f 0,0) + ∑ i : Fin m, if i.succ.val % 2 = 0 then (f i.succ,0) else (0,f i.succ)
    have he :
        ((∑ i : Fin m, if i.val % 2 = 0 then (f i.succ,0) else (0,f i.succ)) : A × A).swap =
         ∑ i : Fin m, if i.succ.val % 2 = 0 then (f i.succ,0) else (0,f i.succ) := by
      let swapHom : (A × A) →+ A × A := ⟨⟨Prod.swap,rfl⟩, Prod.swap_add⟩
      change swapHom _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val % 2 = 0
      · have hj' : j.succ.val % 2 ≠ 0 := by simp only [Fin.val_succ]; omega
        simp only [ite_eq_left,ite_eq_right,hj,hj',not_false_eq_true,swapHom]; rfl
      · have hj' : j.succ.val % 2 = 0 := by simp only [Fin.val_succ]; omega
        simp only [ite_eq_left,ite_eq_right,hj,hj',not_false_eq_true,swapHom]; rfl
    rw [← he]
    simp [Prod.add_def]

private def layer {m : ℕ} (p : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => i.val % 2 = p

private theorem parity_fiber {m : ℕ} (f g : Fin m → A) :
    paritySums (List.ofFn f) = paritySums (List.ofFn g) ↔
    ∀ p < 2, ∑ i ∈ layer p, f i = ∑ i ∈ layer p, g i := by
  rw [paritySums_ofFn,paritySums_ofFn,Prod.ext_iff]
  have fst (f : Fin m → A) :
      (∑ i : Fin m, if i.val % 2 = 0 then (f i,0) else (0,f i)).1 =
      ∑ i ∈ layer 0, f i := by
    change (AddMonoidHom.fst A A) _ = _
    rw [map_sum]
    simp [layer,Finset.sum_filter,apply_ite]
  have snd (f : Fin m → A) :
      (∑ i : Fin m, if i.val % 2 = 0 then (f i,0) else (0,f i)).2 =
      ∑ i ∈ layer 1, f i := by
    change (AddMonoidHom.snd A A) _ = _
    rw [map_sum]
    unfold layer
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases Nat.mod_two_eq_zero_or_one j.val with h|h <;> simp [h]
  rw [fst,fst,snd,snd]
  constructor
  · rintro ⟨h0,h1⟩ p hp
    have hcase : p = 0 ∨ p = 1 := by omega
    rcases hcase with rfl|rfl
    · exact h0
    · exact h1
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide)⟩

private theorem parity_value {m : ℕ} (f : Fin m → A) (j : Fin m) (a : A) :
    (∃ g, paritySums (List.ofFn g) = paritySums (List.ofFn f) ∧ g j = a) ↔
      a = f j ∨ ∃ k : Fin m, k ≠ j ∧ k.val % 2 = j.val % 2 := by
  classical
  rw [show (a = f j ∨ ∃ k : Fin m, k ≠ j ∧ k.val % 2 = j.val % 2) =
    (a = f j ∨ ∃ k ∈ layer (j.val % 2), k ≠ j) by
      congr 1; simp [layer,and_comm,Finset.mem_filter]]
  have hj : j ∈ layer (j.val % 2) := by simp [layer]
  constructor
  · rintro ⟨g,hg,rfl⟩
    by_cases hex : ∃ k ∈ layer (j.val % 2), k ≠ j
    · exact Or.inr hex
    · left
      have hs : layer (j.val % 2) = {j} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hj,fun k hk => by
          by_contra hne
          exact hex ⟨k,hk,hne⟩⟩
      simpa [hs] using (parity_fiber g f).mp hg (j.val % 2) (by omega)
  · rintro (rfl|⟨k,hk,hkj⟩)
    · exact ⟨f,rfl,rfl⟩
    · let mid := Function.update f j a
      let g := Function.update mid k (f k + f j - a)
      refine ⟨g, (parity_fiber g f).mpr ?_, ?_⟩
      · intro p hp
        by_cases h : p = j.val % 2
        · subst p
          have hj' : j ∈ (layer (j.val % 2)).erase k :=
            Finset.mem_erase.mpr ⟨hkj.symm,hj⟩
          unfold g mid
          rw [Finset.sum_update_of_mem hk,Finset.sdiff_singleton_eq_erase,
            Finset.sum_update_of_mem hj',Finset.sdiff_singleton_eq_erase,
            ← Finset.sum_erase_add _ f hk, ← Finset.sum_erase_add _ f hj']
          abel
        · have hnj : j ∉ layer p := by
            simpa [layer,eq_comm] using h
          have hnk : k ∉ layer p := by
            have hk' : k.val % 2 = j.val % 2 := by simpa [layer] using hk
            simpa [layer,hk',eq_comm] using h
          rw [show g = Function.update mid k (f k + f j - a) from rfl,
            Finset.sum_update_of_notMem hnk,show mid = Function.update f j a from rfl,
            Finset.sum_update_of_notMem hnj]
      · simp [g,mid,hkj.symm]

/-- A queried row can take any prescribed value when its time-parity class has
another row. In a singleton class the observed state fixes that row. -/
theorem fits_value_iff {m : ℕ} (order : Fin m ≃ I) (truth rows : I → A)
    (frames : A × A) (incoming : I → A) (rest : List A) (j : Fin m) (a : A) :
    (∃ other, Fits order truth rows frames incoming rest other ∧ other (order j) = a) ↔
      a = truth (order j) ∨ ∃ k : Fin m, k ≠ j ∧ k.val % 2 = j.val % 2 := by
  rw [← show _ ↔ (a = truth (order j) ∨ _) from parity_value (truth ∘ order) j a]
  constructor
  · rintro ⟨other,h,hj⟩
    exact ⟨other ∘ order,(fits_iff order truth rows frames incoming rest other).mp h,hj⟩
  · rintro ⟨f,h,hj⟩
    have hf : (f ∘ order.symm) ∘ order = f := by simp [Function.comp_assoc]
    exact ⟨f ∘ order.symm,(fits_iff order truth rows frames incoming rest _).mpr
      (by rw [hf]; exact h),by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hj⟩


end D5.S3.ObserverMemory.Dynamics.HiddenQueue
