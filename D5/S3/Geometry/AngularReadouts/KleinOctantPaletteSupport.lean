/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPaletteSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPaletteSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For each fixed clause winner in an entire occurrence network, one witness uses zero, one half and one, and another uses minus one, zero and one. Both satisfy all the same linear equations and pins. The integer witness works modulo every modulus. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPaletteWitnesses
import D5.S3.Geometry.AngularReadouts.KleinOctantIntegralSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPaletteSupport
open KleinOctantOccurrenceCopy KleinOctantPaletteWitnesses ExactOneRookBlocks
open KleinOctantPaletteLink (copier link)
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)
abbrev expanded := formula F copier

private def low (h : Bool) : End h := ⟨0,by cases h <;> decide⟩
private def top (h : Bool) : End h := by cases h <;> exact Fin.last _
private def pattern (h : Bool) (k : Fin 3) (u : End h) (j : Fin 3) : End h :=
  if j=k then u else if j=k+1 then Fin.rev u else low h

private theorem at_slot (h : Bool) (k : Fin 3) (u : End h) : pattern h k u k=u := by simp [pattern]
private theorem pattern_sum (h : Bool) (k : Fin 3) (u : End h) :
    endVal (pattern h k u 0)+endVal (pattern h k u 1)+endVal (pattern h k u 2)=scale h := by
  revert k u; cases h <;> decide +kernel
private theorem onehot (h : Bool) (k j : Fin 3) :
    endVal (pattern h k (top h) j)=if j=k then scale h else 0 := by revert k j; cases h <;> decide +kernel

private theorem end_box (h : Bool) (u : End h) : inBox h (endVal u) := by
  revert u; cases h <;> unfold inBox <;> decide +kernel

private theorem assemble (h : Bool) (u : End h) (w : Occ m → Fin 29 → ℤ)
    (start : ∀ o, w o 0=endVal u) (ok : ∀ o, good h link (w o))
    (main : ∀ i, w (i,0) 18+w (i,1) 18+w (i,2) 18=scale h) :
    good h (expanded F) (pack (fun _ : Fin v => endVal u) w) := by
  constructor
  · intro x
    obtain ⟨i|⟨o,t⟩,rfl⟩ := index.surjective x
    · simp only [pack,Equiv.symm_apply_apply,Sum.elim_inl]
      exact end_box h u
    · simpa [pack] using (ok o).1 t.succ
  · intro c
    obtain ⟨i|⟨o,j⟩,rfl⟩ := index.surjective c
    · simpa only [expanded,formula,KleinOctantPaletteLink.copier,Equiv.symm_apply_apply,Sum.elim_inl,
        at_port F (fun _ => endVal u) w start] using main i
    · simpa only [expanded,formula,KleinOctantPaletteLink.copier,Equiv.symm_apply_apply,Sum.elim_inr,
        at_port F (fun _ => endVal u) w start] using (ok o).2 j

theorem every (h : Bool) (c : Fin (m+(m*3)*21)) (j : Fin 3) :
    ∃ z, good h (expanded F) z ∧ fixed h (expanded F) z c j := by
  classical
  obtain ⟨k|⟨o,e⟩,rfl⟩ := index.surjective c
  · choose w hw using fun v => pair h (low h) v
    let tab (p : Occ m) := w (pattern h j (top h) p.2)
    have start (p : Occ m) : tab p 0=endVal (low h) := (hw _).2.1
    have tip (p : Occ m) : tab p 18=endVal (pattern h j (top h) p.2) := (hw _).2.2
    refine ⟨_,assemble F h (low h) tab start (fun p => (hw _).1)
      (fun _ => by simpa only [tip] using pattern_sum h j (top h)),?_⟩
    intro t
    simp only [expanded,formula,KleinOctantPaletteLink.copier,Equiv.symm_apply_apply,Sum.elim_inl,
      at_port F (fun _ => endVal (low h)) tab start,tip,onehot]
  · obtain ⟨u,b,target,valid,hroot,hout,pin⟩ := winner h e j
    choose w hw using fun t => pair h u t
    let tab (p : Occ m) := if p=o then target else w (pattern h o.2 b p.2)
    have start (p : Occ m) : tab p 0=endVal u := by
      by_cases eq : p=o <;> simp [tab,eq,hroot,(hw _).2.1]
    have tip (p : Occ m) : tab p 18=endVal (pattern h o.2 b p.2) := by
      by_cases eq : p=o
      · simpa [tab,eq,at_slot] using hout
      · simpa [tab,eq] using (hw (pattern h o.2 b p.2)).2.2
    have okay (p : Occ m) : good h link (tab p) := by
      by_cases eq : p=o <;> simp [tab,eq,valid,(hw _).1]
    refine ⟨_,assemble F h u tab start okay (fun _ => by simpa only [tip] using pattern_sum h o.2 b),?_⟩
    intro t
    simp only [expanded,formula,KleinOctantPaletteLink.copier,Equiv.symm_apply_apply,Sum.elim_inr,
      at_port F (fun _ => endVal u) tab start]
    simpa [tab] using pin t

open KleinOctantIntegralLink (linear bit)
open KleinOctantIntegralSupport (pinned)

theorem two_witnesses (c : Fin (m+(m*3)*21)) (j : Fin 3) :
    (∃ a : Fin (v+(m*3)*28) → ℚ, (∀ x, a x=0 ∨ a x=1/2 ∨ a x=1) ∧
      linear (expanded F) a ∧ pinned (expanded F) a c j) ∧
    (∃ z : Fin (v+(m*3)*28) → ℤ, KleinOctantIntegralLink.small z ∧ linear (expanded F) z ∧
      pinned (expanded F) z c j ∧ ∀ n : ℕ, linear (expanded F) (fun x => (z x : ZMod n)) ∧
        pinned (expanded F) (fun x => (z x : ZMod n)) c j) := by
  obtain ⟨z,⟨bounds,eqs⟩,pins⟩ := every F true c j
  obtain ⟨t,⟨small,rows⟩,p⟩ := every F false c j
  have pt : pinned (expanded F) t c j := by intro i; simpa [bit,scale] using p i
  refine ⟨⟨fun x => (z x : ℚ)/2,?_,?_,?_⟩,⟨t,small,rows,pt,fun n => KleinOctantIntegralSupport.transport rows pt _⟩⟩
  · intro x
    obtain ⟨lo,hi⟩ := bounds x
    change 0≤z x at lo
    change z x≤2 at hi
    rcases (show z x=0 ∨ z x=1 ∨ z x=2 by omega) with e|e|e <;> norm_num [e]
  · intro i
    have hz : z (expanded F i 0)+z (expanded F i 1)+z (expanded F i 2)=2 := eqs i
    have eq := congrArg (fun a : ℤ => (a : ℚ)) hz
    push_cast at eq
    linarith
  · intro i
    have h := pins i
    by_cases eq : i=j <;> simp [scale,eq] at h <;> simp [bit,eq,h]

end D5.S3.Geometry.AngularReadouts.KleinOctantPaletteSupport
