/- GID: D5/S3/Geometry/AngularReadouts/ColorConflictModel
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorConflictModel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Paired nonnegative rational and signed integral witnesses sharing zeros in a ternary conflict graph are equivalent to an explicit 2-CNF with initial exclusions. Every satisfying Boolean assignment yields bounded fifths witnesses. -/
import D5.S3.Geometry.AngularReadouts.ColorFaceTwoSAT

namespace D5.S3.Geometry.AngularReadouts.ColorConflictModel
open ColorFaceFifths ColorFacePropagation ColorFaceTwoSAT
set_option autoImplicit false
variable {n : ℕ}
def rest {R : Type*} [Ring R] (x : Position n → R) (e : Position n × Position n) := 1-x e.1-x e.2
def rowSum {R : Type*} [Add R] (x : Position n → R) (v : Fin n) := x (v,0)+x (v,1)+x (v,2)
def Paired (E : Conflicts n) (B : Bans n) := ∃ (a : Position n → ℚ) (z : Position n → ℤ),
  (∀ v, rowSum a v=1 ∧ rowSum z v=1) ∧ (∀ p, 0≤a p ∧ (a p=0 → z p=0)) ∧
  (∀ e ∈ E, 0≤rest a e ∧ (rest a e=0 → rest z e=0)) ∧ ∀ p ∈ B, a p=0

def Fifths (E : Conflicts n) (B : Bans n) := ∃ w : Position n → ℤ × ℤ,
  (∀ v, rowSum w v=(5,1)) ∧ (∀ p, Box 5 (w p)) ∧
  (∀ e ∈ E, Box 5 ((5,1)-w e.1-w e.2)) ∧ ∀ p ∈ B, w p=0

theorem face_of_paired {E : Conflicts n} {B : Bans n} (h : Paired E B) : ∃ f, respects B f ∧ legal E f := by
  classical
  obtain ⟨a,z,sums,coords,edges,bans⟩ := h
  choose f fits using fun v => choose_face (fun k => a (v,k)) (fun k => z (v,k))
    (fun k => (coords (v,k)).1) (sums v).1 (sums v).2 (fun k => (coords (v,k)).2)
  refine ⟨f,?_,?_⟩
  · intro p hp
    have g := fits p.1 p.2
    have off := bans p hp
    change grade (f p.1) p.2=.absent
    cases e : grade (f p.1) p.2 <;> simp [e,ColorFaceFifths.fits,off] at g ⊢
  · intro e he
    exact clash (fits _ _) (fits _ _) (by unfold rest; ring : a e.1+a e.2+rest a e=1)
      (edges e he).1 (by unfold rest; ring : z e.1+z e.2+rest z e=1) (edges e he).2

theorem fifths_of_face {E : Conflicts n} {B : Bans n} {f : Fin n → Face}
    (bans : respects B f) (edges : legal E f) : Fifths E B := by
  refine ⟨fun p => weights (atFace f p),fun v => total (f v),fun p => bounded _,fun e he => edge_box _ _ (edges e he),?_⟩
  intro p hp
  change weights (atFace f p)=0
  rw [bans p hp]; rfl

theorem paired_of_fifths {E : Conflicts n} {B : Bans n} (h : Fifths E B) : Paired E B := by
  obtain ⟨w,sums,coords,edges,bans⟩ := h
  let a (p : Position n) := ((w p).1 : ℚ)/5
  let z (p : Position n) := (w p).2
  refine ⟨a,z,?_,?_,?_,?_⟩
  · intro v
    have hv : (w (v,0)).1+(w (v,1)).1+(w (v,2)).1=5 := congrArg Prod.fst (sums v)
    have rat := congrArg (fun t : ℤ => (t : ℚ)) hv
    push_cast at rat
    exact ⟨by unfold rowSum a; linarith,congrArg Prod.snd (sums v)⟩
  · intro p
    have lo : (0 : ℚ)≤(w p).1 := by exact_mod_cast (coords p).1
    refine ⟨by unfold a; linarith,fun zero => (coords p).2.2.2.2.1 ?_⟩
    exact_mod_cast (show ((w p).1 : ℚ)=0 by unfold a at zero; linarith)
  · intro e he
    have box := edges e he
    have lo : (0 : ℤ)≤5-(w e.1).1-(w e.2).1 := box.1
    have rat : (0 : ℚ)≤5-((w e.1).1 : ℚ)-(w e.2).1 := by exact_mod_cast lo
    refine ⟨by unfold rest a; linarith,fun zero => ?_⟩
    apply box.2.2.2.2.1
    change (5 : ℤ)-(w e.1).1-(w e.2).1=0
    exact_mod_cast (show (5 : ℚ)-((w e.1).1 : ℚ)-(w e.2).1=0 by unfold rest a at zero; linarith)
  · intro p hp; simp [a,bans p hp]

theorem twoSAT (E : Conflicts n) (B : Bans n) : Paired E B ↔ ∃ a, models (formula E B) a := by
  rw [←reduction]
  exact ⟨face_of_paired,fun ⟨_,b,e⟩ => paired_of_fifths (fifths_of_face b e)⟩

theorem grid_iff (E : Conflicts n) (B : Bans n) : Fifths E B ↔ ∃ a, models (formula E B) a := by
  refine ⟨fun h => (twoSAT E B).mp (paired_of_fifths h),fun h => ?_⟩
  obtain ⟨_,b,e⟩ := (reduction E B).mpr h
  exact fifths_of_face b e

end D5.S3.Geometry.AngularReadouts.ColorConflictModel
