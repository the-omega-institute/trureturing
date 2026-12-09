/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantIntegralSupport
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantIntegralSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every proposed single-clause winner has one bounded integer witness on the entire copied instance. Its images in all rings satisfy the pinned equations simultaneously. An internal winner forces a negative entry in every ordered-field solution. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIntegralLink
import D5.S3.Geometry.AngularReadouts.KleinOctantOccurrenceCopy

namespace D5.S3.Geometry.AngularReadouts.KleinOctantIntegralSupport
open KleinOctantOccurrenceCopy KleinOctantIntegralLink ExactOneRookBlocks
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)

def copier : Link 7 5 := ⟨link,7,bits,ends,exact⟩
abbrev expanded := formula F copier

def pinned {v m : ℕ} {R : Type*} [Zero R] [One R] (G : Formula v m) (a : Fin v → R)
    (c : Fin m) (j : Fin 3) := ∀ s, a (G c s)=bit (decide (s=j))

private theorem assemble (p : Bool) (w : Occ m → Fin 8 → ℤ)
    (start : ∀ o, w o 0=bit p) (localEq : ∀ o, linear link (w o)) (bounds : ∀ o, small (w o))
    (main : ∀ i, w (i,0) 7+w (i,1) 7+w (i,2) 7=1) :
    let z := pack (fun _ : Fin v => bit p) w
    linear (expanded F) z ∧ small z := by
  dsimp only
  constructor
  · intro c
    obtain ⟨i|⟨o,j⟩,rfl⟩ := index.surjective c
    · simpa only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inl,
        at_port F (fun _ => bit p) w start] using main i
    · simpa only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr,
        at_port F (fun _ => bit p) w start] using localEq o j
  · intro x
    obtain ⟨i|⟨o,t⟩,rfl⟩ := index.surjective x
    · cases p <;> simp [pack,bit]
    · simpa [pack] using bounds o t.succ

private theorem sumOne (j : Fin 3) : bit (decide (0=j))+bit (decide (1=j))+bit (decide (2=j))=(1:ℤ) := by
  revert j; decide +kernel
private theorem slot (t : Fin 3) (b : Bool) : ∃ j : Fin 3, decide (t=j)=b := by revert t b; decide +kernel

theorem every (c : Fin (m+(m*3)*5)) (j : Fin 3) :
    ∃ z, (linear (expanded F) z ∧ small z) ∧ pinned (expanded F) z c j := by
  classical
  obtain ⟨k|⟨o,h⟩,rfl⟩ := index.surjective c
  · choose w hw using fun b => pair false b
    let tab (p : Occ m) := w (decide (p.2=j))
    have start (p : Occ m) : tab p 0=bit false := (hw _).2.2.1
    have tip (p : Occ m) : tab p 7=bit (decide (p.2=j)) := (hw _).2.2.2
    refine ⟨_,assemble F false tab start (fun p => (hw _).1) (fun p => (hw _).2.1)
      (fun _ => by simpa only [tip] using sumOne j),?_⟩
    intro t
    simp only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inl,
      at_port F (fun _ => bit false) tab start,tip]
  · obtain ⟨u,b,chosen,hlin,hbox,hstart,htip,pins⟩ := winner h j
    obtain ⟨s,hs⟩ := slot o.2 b
    choose w hw using fun t => pair u t
    let tab (p : Occ m) := if p=o then chosen else w (decide (p.2=s))
    have start (p : Occ m) : tab p 0=bit u := by by_cases eq : p=o <;> simp [tab,eq,hstart,(hw _).2.2.1]
    have tip (p : Occ m) : tab p 7=bit (decide (p.2=s)) := by
      by_cases eq : p=o
      · simpa [tab,eq,hs] using htip
      · simpa [tab,eq] using (hw (decide (p.2=s))).2.2.2
    have localEq (p : Occ m) : linear link (tab p) := by by_cases eq : p=o <;> simp [tab,eq,hlin,(hw _).1]
    have bounds (p : Occ m) : small (tab p) := by by_cases eq : p=o <;> simp [tab,eq,hbox,(hw _).2.1]
    refine ⟨_,assemble F u tab start localEq bounds (fun _ => by simpa only [tip] using sumOne s),?_⟩
    intro t
    simp only [expanded,formula,copier,Equiv.symm_apply_apply,Sum.elim_inr,at_port F (fun _ => bit u) tab start]
    simpa [tab] using pins t

theorem transport {v m : ℕ} {G : Formula v m} {z : Fin v → ℤ} {c j}
    (eqs : linear G z) (pin : pinned G z c j) (R : Type*) [Ring R] :
    linear G (fun x => (z x : R)) ∧ pinned G (fun x => (z x : R)) c j := by
  constructor
  · intro i; simpa using congrArg (fun n : ℤ => (n : R)) (eqs i)
  · intro i
    have h := congrArg (fun a : ℤ => (a : R)) (pin i)
    simpa [bit,apply_ite] using h

theorem simultaneous (c : Fin (m+(m*3)*5)) (j : Fin 3) : ∃ z, small z ∧
    ∀ k : ℕ, linear (expanded F) (fun x => (z x : ZMod k)) ∧ pinned (expanded F) (fun x => (z x : ZMod k)) c j := by
  obtain ⟨z,⟨eqs,hz⟩,pins⟩ := every F c j
  exact ⟨z,hz,fun k => transport eqs pins (ZMod k)⟩

theorem negative_sum {R : Type*} [CommRing R] (o : Occ m) (z : Fin (v+(m*3)*7) → R)
    (eqs : linear (expanded F) z) (pin : pinned (expanded F) z (index (.inr (o,0))) 0) :
    z (port F o 3)+z (port F o 4)= -1 := by
  have loc : linear link (z ∘ port F o) := by
    intro j; simpa [expanded,formula,copier,Function.comp_apply] using eqs (index (.inr (o,j)))
  have h : z (port F o 3)+z (port F o 4)+2*z (port F o 1)=1+z (port F o 6) := balance loc
  have a : z (port F o 1)=1 := by simpa [expanded,formula,copier,link,bit] using pin 0
  have b : z (port F o 6)=0 := by simpa [expanded,formula,copier,link,bit] using pin 2
  linear_combination h-2*a+b

end D5.S3.Geometry.AngularReadouts.KleinOctantIntegralSupport
