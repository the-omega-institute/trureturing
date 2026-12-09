/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantThirdsSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantThirdsSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every winner on the full copied network admits a rational thirds witness and a signed integer witness agreeing on all its zero and unit coordinates. All source roots and all main-clause winners can also be prescribed simultaneously. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsWitnesses
import D5.S3.Geometry.AngularReadouts.KleinOctantIntegralSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantThirdsSupport
open KleinOctantOccurrenceCopy KleinOctantThirdsWitnesses ExactOneRookBlocks
open KleinOctantThirdsLink (copier rows)
open KleinOctantIntegralLink (linear bit small)
open KleinOctantIntegralSupport (pinned)
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)
abbrev expanded := formula F copier

private theorem sumOne (j : Fin 3) :
    mark (decide (0=j))+mark (decide (1=j))+mark (decide (2=j))=mark true := by revert j; decide +kernel

private theorem assemble (a : Fin v → Bool) (h : Fin m → Fin 3) (w : Occ m → Fin 107 → Entry)
    (start : ∀ o : Occ m, w o 0=mark (a (F o.1 o.2)))
    (tip : ∀ o : Occ m, w o 21=mark (decide (o.2=h o.1))) (ok : ∀ o, good rows (w o)) :
    let z := pack (mark ∘ a) w
    good (expanded F) z ∧ (∀ x : Fin v, z (index (.inl x))=mark (a x)) ∧
      ∀ c : Fin m, fixed (expanded F) z (index (.inl c)) (h c) := by
  have agree (o : Occ m) : w o 0=(mark ∘ a) (F o.1 o.2) := start o
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x
    obtain ⟨i|⟨o,t⟩,rfl⟩ := index.surjective x
    · cases e : a i <;> simp [pack,permitted,mark,e]
    · simpa [pack] using (ok o).1 t.succ
  · intro c
    obtain ⟨i|⟨o,j⟩,rfl⟩ := index.surjective c
    · simpa only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inl,at_port F _ w agree,tip] using sumOne (h i)
    · simpa only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr,at_port F _ w agree] using (ok o).2 j
  · intro x; simp [pack]
  · intro c t
    simp only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inl,at_port F _ w agree,tip]

theorem prescribed (a : Fin v → Bool) (h : Fin m → Fin 3) : ∃ z, good (expanded F) z ∧
    (∀ x : Fin v, z (index (.inl x))=mark (a x)) ∧ ∀ c : Fin m, fixed (expanded F) z (index (.inl c)) (h c) := by
  classical
  choose w hw using fun o : Occ m => pair (a (F o.1 o.2)) (decide (o.2=h o.1))
  exact ⟨_,assemble F a h w (fun o => (hw o).2.1) (fun o => (hw o).2.2) (fun o => (hw o).1)⟩

theorem every (c : Fin (m+(m*3)*83)) (j : Fin 3) : ∃ z, good (expanded F) z ∧ fixed (expanded F) z c j := by
  classical
  obtain ⟨k|⟨o,e⟩,rfl⟩ := index.surjective c
  · obtain ⟨z,ok,_,pins⟩ := prescribed F (fun _ => false) (fun _ => j)
    exact ⟨z,ok,pins k⟩
  · obtain ⟨u,b,sample,goodSample,hroot,hout,pin⟩ := winner e j
    have chooseSlot : ∀ (p : Fin 3) (v : Bool), ∃ s : Fin 3, decide (p=s)=v := by decide +kernel
    obtain ⟨s,hs⟩ := chooseSlot o.2 b
    choose w hw using fun t => pair u t
    let tab (p : Occ m) := if p=o then sample else w (decide (p.2=s))
    have start (p : Occ m) : tab p 0=mark u := by by_cases eq : p=o <;> simp [tab,eq,hroot,(hw _).2.1]
    have tip (p : Occ m) : tab p 21=mark (decide (p.2=s)) := by
      by_cases eq : p=o
      · simpa [tab,eq,hs] using hout
      · simpa [tab,eq] using (hw (decide (p.2=s))).2.2
    have ok (p : Occ m) : good rows (tab p) := by by_cases eq : p=o <;> simp [tab,eq,goodSample,(hw _).1]
    refine ⟨_,(assemble F (fun _ => u) (fun _ => s) tab start tip ok).1,?_⟩
    intro t
    simp only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr,at_port F (mark ∘ fun _ => u) tab start]
    simpa [tab] using pin t

theorem simultaneous (c : Fin (m+(m*3)*83)) (j : Fin 3) :
    ∃ (a : Fin (v+(m*3)*106) → ℚ) (z : Fin (v+(m*3)*106) → ℤ),
      (∀ x, a x=0 ∨ a x=1/3 ∨ a x=2/3 ∨ a x=1) ∧ small z ∧
      linear (expanded F) a ∧ linear (expanded F) z ∧ pinned (expanded F) a c j ∧ pinned (expanded F) z c j ∧
      ∀ x, (a x=0 → z x=0) ∧ (a x=1 → z x=1) := by
  obtain ⟨w,⟨box,eqs⟩,pins⟩ := every F c j
  refine ⟨fun x => ((w x).1 : ℚ)/3,fun x => (w x).2,?_,fun x => ⟨(box x).2.2.1,(box x).2.2.2.1⟩,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨lo,hi,_⟩ := box x
    rcases (show (w x).1=0 ∨ (w x).1=1 ∨ (w x).1=2 ∨ (w x).1=3 by omega) with h|h|h|h <;> norm_num [h]
  · intro i
    have h : (w (expanded F i 0)).1+(w (expanded F i 1)).1+(w (expanded F i 2)).1=3 := congrArg Prod.fst (eqs i)
    have hc := congrArg (fun x : ℤ => (x : ℚ)) h
    push_cast at hc
    linarith
  · intro i; exact congrArg Prod.snd (eqs i)
  · intro t; dsimp only; rw [pins t]; by_cases e : t=j <;> simp [e,mark,bit]
  · intro t; dsimp only; rw [pins t]; by_cases e : t=j <;> simp [e,mark,bit]
  · intro x
    obtain ⟨_,_,_,_,zero,one⟩ := box x
    constructor
    · intro h; apply zero; exact_mod_cast (show ((w x).1 : ℚ)=0 by linarith)
    · intro h; apply one; exact_mod_cast (show ((w x).1 : ℚ)=3 by linarith)

end D5.S3.Geometry.AngularReadouts.KleinOctantThirdsSupport
