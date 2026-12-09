/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantAffineControls
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantAffineControls
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four independently additive quarter-turn inputs, a fixed bias and six varying addressed edges realize every allowed five-port curvature. The five singleton port words force at least four cyclic inputs in any affine additive realization. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFivePorts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantAffineControls
open KleinOctantFivePorts KleinOctantFaceCochain KleinOctantExactOne KleinOctantBareLinks
set_option autoImplicit false
abbrev Q := ZMod 4
abbrev Controls := Site → Q

def profile (u : Controls) : Faces Q where
  lower x y := u (x,y)
  upper x y := if (x,y)=(false,false) then -1 else if (x,y)=(true,false) then
    1-(u (false,false)+u (false,true)+u (true,false)+u (true,true)) else 0

/-- The formulas use the original cochain orientation on the twelve edges. -/
def drive (u : Controls) : Cochain :=
  let a := u (false,false)
  let b := u (false,true)
  let c := u (true,false)
  let d := u (true,true)
  { horizontal := fun x y => if y then (if x then a+b+d-1 else 1-a) else 0
    vertical := fun x y => if x && y then a+b-1 else 0
    diagonal := fun x y => if y then (if x then a+b-1 else 0) else if x then -c else -a }

theorem realizes (u : Controls) : measure (drive u)=profile u ∧ Pinned (drive u) := by
  constructor
  · apply Faces.ext <;> funext x y <;> cases x <;> cases y <;>
      simp [KleinOctantFaceCochain.measure,drive,profile] <;> abel
  · exact ⟨by funext i; fin_cases i <;> rfl,by simp [period,drive]⟩

def input (b : Word) : Controls := fun s => if b (some s) then 1 else 0

theorem pattern_eq (b : Word) (ok : countOn b=1 ∨ countOn b=5) : profile (input b)=faces false b := by
  apply Faces.ext
  · rfl
  · funext x y
    exact (show ∀ w : Word, (countOn w=1 ∨ countOn w=5) → ∀ i j,
      (profile (input w)).upper i j=(faces false w).upper i j by decide +kernel) b ok x y

theorem chart_core {b : Word} {z : Chart} (h : fits false b z) : z.core=drive (input b) := by
  have ok := ((unique_fill ..).mp h).1
  have calibr := realizes (input b)
  have he := (pinned_iff (faces false b) z.core).mp ⟨h.1,h.2.1⟩
  have hd := (pinned_iff (faces false b) (drive (input b))).mp
    ⟨calibr.1.trans (pattern_eq b ok),calibr.2⟩
  exact he.2.trans hd.2.symm

def oriented (n : Bool) (u : Controls) : Cochain :=
  let e := drive u
  ⟨fun x y => signed n (e.horizontal x y),fun x y => signed n (e.vertical x y),
    fun x y => signed n (e.diagonal x y)⟩

theorem signed_realization (n : Bool) (b : Word) (ok : countOn b=1 ∨ countOn b=5) :
    measure (oriented n (input b))=faces n b ∧ Pinned (oriented n (input b)) := by
  have h := (realizes (input b)).1.trans (pattern_eq b ok)
  cases n
  · exact ⟨h,(realizes _).2⟩
  · constructor
    · apply Faces.ext <;> funext x y
      · have eq := congrArg (fun f : Faces Q => f.lower x y) h
        simpa [oriented,signed,KleinOctantFaceCochain.measure,faces,neg_sub,sub_eq_add_neg,
          add_comm,add_assoc,add_left_comm] using congrArg Neg.neg eq
      · have eq := congrArg (fun f : Faces Q => f.upper x y) h
        cases y <;> simpa [oriented,signed,KleinOctantFaceCochain.measure,faces,neg_sub,sub_eq_add_neg,
          add_comm,add_assoc,add_left_comm] using congrArg Neg.neg eq
    · exact ⟨by funext i; fin_cases i <;> exact neg_zero,by simp [oriented,period,signed,drive]⟩

theorem unique_controls {n : Bool} {b : Word} {z : Chart} (h : fits n b z) :
    ∃! u : Controls, oriented n u=z.core := by
  have rep := signed_realization n b (((unique_fill ..).mp h).1)
  refine ⟨input b,((pinned_iff _ _).mp rep).2.trans ((pinned_iff _ _).mp ⟨h.1,h.2.1⟩).2.symm,?_⟩
  intro u eq
  have f := (congrArg KleinOctantFaceCochain.measure eq).trans h.1
  funext s
  have one := congrArg (fun t : Faces Q => t.lower s.1 s.2) f
  have cal := congrArg (fun t : Faces Q => t.lower s.1 s.2) (realizes u).1
  change (drive u).horizontal s.1 s.2+(drive u).vertical (!s.1) s.2-(drive u).diagonal s.1 s.2=u s at cal
  cases n
  · exact cal.symm.trans one
  · apply neg_injective
    simpa only [KleinOctantFaceCochain.measure,oriented,faces,signed,ite_true,neg_add_rev,
      neg_sub,sub_eq_add_neg,neg_neg,add_comm,add_left_comm,add_assoc,input] using
      (congrArg Neg.neg cal).symm.trans (by
        simpa [KleinOctantFaceCochain.measure,oriented,faces,signed,neg_sub,sub_eq_add_neg,
          add_comm,add_left_comm,add_assoc,input] using one)

def changes (e : Edge) := ∃ u v : Controls, edgeValue (drive u) e≠edgeValue (drive v) e

theorem changing_edges (e : Edge) : changes e ↔
    (e.1=0 ∧ e.2.2=true) ∨ (e.1=1 ∧ e.2=(true,true)) ∨
    (e.1=2 ∧ e.2≠(false,true)) := by
  rcases e with ⟨k,x,y⟩
  fin_cases k <;> cases x <;> cases y <;> simp [changes,drive,edgeValue]
  all_goals exact ⟨fun _ => 0,fun _ => 1,by decide⟩

def basis (s : Site) : Controls := Pi.single s 1

private theorem decompose (u : Controls) : ∑ s, (u s).val • basis s=u := by
  funext t
  rw [Finset.sum_apply,Finset.sum_eq_single t]
  · change (u t).val • (basis t t)=u t
    simp [basis,nsmul_eq_mul,Q]
  · intro i _ hi
    change (u i).val • (basis i t)=0
    simp [basis,Pi.single_eq_of_ne hi.symm]
  · simp

/-- Even just the five singleton words require the affine image of the
    controls, projected to the four lower faces, to be the entire module. -/
theorem sharp {r : ℕ} (L : (Fin r → Q) →+ Controls) (bias : Controls)
    (zero : ∃ x, bias+L x=0) (hits : ∀ s, ∃ x, bias+L x=basis s) : 4≤r := by
  obtain ⟨x0,h0⟩ := zero
  have mem (s : Site) : basis s ∈ L.range := by
    obtain ⟨x,hx⟩ := hits s
    refine ⟨x-x0,?_⟩
    rw [map_sub,←hx,←sub_zero (bias+L x),←h0]
    abel
  have onto : Function.Surjective L := by
    intro u
    rw [←decompose u]
    exact L.range.sum_mem (fun s _ => L.range.nsmul_mem (mem s) _)
  have lim := Fintype.card_le_of_surjective L onto
  simp [Controls,Q,Site,ZMod.card] at lim
  by_contra! bad
  interval_cases r <;> norm_num at lim

theorem sharp_words {r : ℕ} (L : (Fin r → Q) →+ Controls) (bias : Controls)
    (allWords : ∀ b : Word, (countOn b=1 ∨ countOn b=5) → ∃ x, bias+L x=input b) : 4≤r := by
  apply sharp L bias
  · exact allWords (fun p => p.isNone) (by decide +kernel)
  · intro s
    let singleton : Word := fun p => decide (p=some s)
    have ok : countOn singleton=1 ∨ countOn singleton=5 := by
      dsimp [singleton]
      revert s
      decide +kernel
    obtain ⟨x,h⟩ := allWords singleton ok
    refine ⟨x,h.trans ?_⟩
    funext t
    simp [input,singleton,basis,Pi.single_apply,eq_comm]

end D5.S3.Geometry.AngularReadouts.KleinOctantAffineControls
