/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantResidueReadback
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantResidueReadback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On every positive binary denominator the complete geometric witness predicate is exactly row addition, pinned zeros, a nonzero terminal word and a common signed residue. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantResidueFormula

namespace D5.S3.Geometry.AngularReadouts.KleinOctantResidueReadback
set_option autoImplicit false

open KleinOctantSynchronousWeights KleinOctantSynchronousRows KleinOctantGridReadback
open KleinOctantFoldedInterval KleinOctantThirdsLink KleinOctantFoldedChain KleinOctantEndpointLifts
open KleinOctantFiniteRoots KleinOctantSupportPeriod TernarySupportTransfer

variable {m b : ℕ}
def zeroAt (w : Word m b) (j : Cell m) := ∀ h, w h j=0

def residue (M : ℕ) (d : Fin b → Digit) (w : Word m b) :=
  ∃ t : Fin M, ∀ i, fiber (zeros (phys d w i)) (iter (t.val:ℤ) i.val)

def pinned (w : Word m b) := ∀ j, pins j → zeroAt w j

theorem value_zero {d : Fin b → Digit} (hd : 0<readWord d) (w : Word m b) (j : Cell m) :
    value d w j=0 ↔ zeroAt w j := by
  have nz : (readWord d:ℚ)≠0 := by exact_mod_cast hd.ne'
  simp [value,div_eq_zero_iff,nz,KleinOctantResidueFormula.read_zero,zeroAt]

theorem word_criterion : ∃ M : ℕ, 0<M ∧ ∀ {m b} (d : Fin b → Digit) (w : Word m b),
    0<readWord d → (admissible d w ↔ rowsMatch lines d w (fun _ => 0) ∧
      pinned w ∧ ¬zeroAt w tipCell ∧ residue M d w) := by
  obtain ⟨M,hM,test⟩ := bounded_projection
  refine ⟨M,hM,?_⟩
  intro m b d w hd
  let a := phys d w
  have pos (j : Cell m) : 0≤value d w j := div_nonneg (by positivity) (by positivity)
  have gr (i : Fin (m+1)) : on_grid (readWord d) (a i) := by
    intro j
    refine ⟨readWord (fun h => w h (physical i j)),?_⟩
    change _*((_:ℚ)/_)=_
    push_cast
    field_simp
  have rowsAndGlue (s : sums 1 (value d w)) (p : pinned w) :
      (∀ i, equations 1 (a i)) ∧ (∀ i : Fin m, a i.castSucc (slack 47)+a i.succ (coord 0 2)=1) := by
    refine ⟨fun i => ⟨fun r => s (.inl (i,r)),fun e he => (value_zero hd w _).2
      (p _ (Or.inr ⟨i,e,he,rfl⟩))⟩,?_⟩
    intro i
    have he := s (.inr (.inl i))
    change a i.castSucc (slack 47)+a i.succ (coord 0 2)+value d w zeroCell=1 at he
    simpa only [(value_zero hd w _).2 (p _ (Or.inl rfl)),add_zero] using he
  have endval (he : value d w=extend 1 a) :
      value d w tipCell=1-a (Fin.last m) (coord 0 2)-a (Fin.last m) (coord 4 2) :=
    congrFun he tipCell
  constructor
  · rintro ⟨pr,he⟩
    obtain ⟨_,s,p,_⟩ := (KleinOctantSynchronousRows.exact _).1 pr
    rw [←he] at s p
    have pin : pinned w := fun j hj => (value_zero hd w j).1 (p j hj)
    obtain ⟨eqs,glue⟩ := rowsAndGlue s pin
    obtain ⟨f,hf,read⟩ := pr
    have range (i : Fin (m+1)) : 0<root 1 (a i) ∧ root 1 (a i)<1 := by
      have rel : root 1 (a i)=(mass (f i)).1 := by
        change 1-phys d w i (coord 0 2)=1-(f i (coord 0 2)).1
        rw [read]
      rw [rel]
      obtain ⟨lo,hi⟩ := interval (hf.1 i)
      constructor <;> linarith only [lo,hi]
    let v := f (Fin.last m)
    have goodTip := hf.2.2
    change ColorSameLayerWire.good (tip v) at goodTip
    have nz : (tip v).1≠0 := by
      intro bad
      have badZ := goodTip.2 bad
      rw [tip_eq (hf.1 _)] at badZ
      change 3*(mass v).2-1=0 at badZ
      omega
    have ident : (tip v).1=1-a (Fin.last m) (coord 0 2)-a (Fin.last m) (coord 4 2) := by
      change 1-(f _ _).1-(f _ _).1=1-_-_
      rw [read,read]
    have last := lt_of_le_of_ne goodTip.1 (Ne.symm nz)
    rw [ident] at last
    refine ⟨(rational_rows hd w).2 s,pin,?_,(test a hd gr (fun i j => pos (physical i j))
      eqs range glue last).1 ⟨f,hf,read⟩⟩
    intro off
    have bad := (value_zero hd w _).2 off
    rw [endval he] at bad
    exact last.ne' bad
  · rintro ⟨rows,pin,tipOn,t,ht⟩
    have s := (rational_rows hd w).1 rows
    have he := unique_extension s ((value_zero hd w _).2 (pin _ (Or.inl rfl)))
    change value d w=extend 1 a at he
    obtain ⟨eqs,glue⟩ := rowsAndGlue s pin
    have last : 0<value d w tipCell := lt_of_le_of_ne (pos _) (Ne.symm (mt (value_zero hd w _).1 tipOn))
    rw [endval he] at last
    obtain ⟨f,hf,read,_⟩ := glue_lifts a (t.val:ℤ) (fun i =>
      (local_iff (fun j => pos (physical i j)) (eqs i) _).1 (ht i)) glue last
    exact ⟨⟨f,hf,read⟩,he⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantResidueReadback
