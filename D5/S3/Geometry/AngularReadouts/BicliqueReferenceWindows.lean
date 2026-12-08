/- GID: D5/S3/Geometry/AngularReadouts/BicliqueReferenceWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueReferenceWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Adding two copies of a rigid nine-cycle compiles translated unary gap tests into physical bipartite windows, with exactly eighteen orientations per admitted original assignment. -/
import D5.S3.Geometry.AngularReadouts.NineResidueReference
import D5.S3.Geometry.AngularReadouts.BicliqueSupportWindows

namespace D5.S3.Geometry.AngularReadouts.BicliqueReferenceWindows
open NineResidueReference GapStarEdges BicliqueSupportWindows UnitBicliqueWindows
open UnitStarEdges StarCutWords StarQuotientWeights MixedStarGaps
set_option autoImplicit false
variable {n m : ℕ}

structure Palette where
  center : Z
  names : Names

def Palette.admits (p : Palette) (x : Z) := permits p.names p.center x

abbrev Listed (g : Labels n m) (p : Vertex n m → Palette) :=
  {c : Original (windows g) // ∀ i, (p i).admits (c.val i)}

private def free : Names := (none,none)
private def fixed : Names := (some zero,some zero)
private def neighbor : Names := (some unit,some zero)
private theorem any_pair : ∀ x y : Z, permits free x y := by decide
private theorem fixed_iff : ∀ x y : Z, permits fixed x y ↔ y=x := by decide
private theorem neighbor_iff : ∀ x y : Z, permits neighbor x y ↔ Adj x y := by decide

theorem reverse (p : Names) (x y : Z) : permits p x y ↔ permits p y x := by
  unfold permits
  rw [← neg_sub x y,MixedStarGaps.sign]

def entry (g : Labels n m) (p : Vertex n m → Palette) : (Fin n ⊕ Z) → (Fin m ⊕ Z) → Names
  | .inl i,.inl j => g i j
  | .inl i,.inr k => if k=(p (.inl i)).center then (p (.inl i)).names else free
  | .inr k,.inl j => if k=(p (.inr j)).center then (p (.inr j)).names else free
  | .inr i,.inr j => if j=i then fixed else if j=i+1 then neighbor else free

def augmented (g : Labels n m) (p : Vertex n m → Palette) : Labels (n+9) (m+9) := fun i j =>
  entry g p (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

def left (v : Fin n ⊕ Z) : Vertex (n+9) (m+9) := .inl (finSumFinEquiv v)
def right (v : Fin m ⊕ Z) : Vertex (n+9) (m+9) := .inr (finSumFinEquiv v)
def old : Vertex n m → Vertex (n+9) (m+9)
  | .inl i => left (.inl i)
  | .inr j => right (.inl j)

private theorem on_vertices (g : Labels n m) (p : Vertex n m → Palette) (v : Vertex (n+9) (m+9) → Z) :
    (∀ q ∈ windows (augmented g p), passes v q) ↔ ∀ i j, permits (entry g p i j) (v (left i)) (v (right j)) := by
  rw [valid]
  exact ⟨fun h i j => by simpa [augmented,left,right] using h (finSumFinEquiv i) (finSumFinEquiv j),
    fun h i j => by simpa [augmented,left,right] using h (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)⟩

def lift (f : Frame) (c : Vertex n m → Z) : Vertex (n+9) (m+9) → Z
  | .inl i => act f (Sum.elim (fun a => c (.inl a)) id (finSumFinEquiv.symm i))
  | .inr j => act f (Sum.elim (fun b => c (.inr b)) id (finSumFinEquiv.symm j))

@[simp] theorem lift_left (f : Frame) (c : Vertex n m → Z) (i : Fin n ⊕ Z) :
    lift f c (left i) = act f (Sum.elim (fun a => c (.inl a)) id i) := by simp [lift,left]
@[simp] theorem lift_right (f : Frame) (c : Vertex n m → Z) (i : Fin m ⊕ Z) :
    lift f c (right i) = act f (Sum.elim (fun a => c (.inr a)) id i) := by simp [lift,right]

private theorem lift_ok (g : Labels n m) (p : Vertex n m → Palette) (f : Frame) (c : Listed g p) :
    ∀ q ∈ windows (augmented g p), passes (lift f c.val.val) q := by
  rw [on_vertices]
  intro i j
  simp only [lift_left,lift_right,preserves]
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (valid g _).mp c.val.property i j
    | inr k =>
      simp only [entry,Sum.elim_inl,Sum.elim_inr,id_eq]
      split
      · rename_i eq; subst k
        exact (reverse ..).mpr (c.property (.inl i))
      · exact any_pair ..
  | inr k =>
    cases j with
    | inl j =>
      simp only [entry,Sum.elim_inl,Sum.elim_inr,id_eq]
      split
      · rename_i eq; subst k
        exact c.property (.inr j)
      · exact any_pair ..
    | inr j =>
      simp only [entry,Sum.elim_inr,id_eq]
      split
      · rename_i eq; exact (fixed_iff ..).mpr eq
      split
      · rename_i eq; exact (neighbor_iff ..).mpr (Or.inl eq)
      · exact any_pair ..

def frameOf (v : Vertex (n+9) (m+9) → Z) := orientation (fun k => v (left (.inr k)))
def lower (v : Vertex (n+9) (m+9) → Z) (i : Vertex n m) := undo (frameOf v) (v (old i))

private theorem reconstruct (g : Labels n m) (p : Vertex n m → Palette) (w : Original (windows (augmented g p))) :
    lift (frameOf w.val) (lower w.val) = w.val ∧
    (∀ q ∈ windows g, passes (lower w.val) q) ∧ ∀ i, (p i).admits (lower w.val i) := by
  let v := w.val
  let f := frameOf v
  have h := (on_vertices g p v).mp w.property
  have diag (k : Z) : v (right (.inr k))=v (left (.inr k)) := (fixed_iff ..).mp (by simpa [entry] using h (.inr k) (.inr k))
  have cycle (k : Z) : Adj (v (left (.inr k))) (v (left (.inr (k+1)))) := by
    rw [← diag (k+1)]
    have ne := (by decide : ∀ i : Z, i+1≠i) k
    exact (neighbor_iff ..).mp (by simpa [entry,ne] using h (.inr k) (.inr (k+1)))
  have lk (k : Z) : v (left (.inr k))=act f k := rigid _ cycle k
  have rk (k : Z) : v (right (.inr k))=act f k := (diag k).trans (lk k)
  have read (i : Vertex n m) : v (old i)=act f (lower v i) := (act_undo ..).symm
  constructor
  · funext x
    cases x with
    | inl i =>
      obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
      change lift f (lower v) (left u)=v (left u)
      cases u with
      | inl i => exact (lift_left ..).trans (read (.inl i)).symm
      | inr k => exact (lift_left ..).trans (lk k).symm
    | inr i =>
      obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective i
      change lift f (lower v) (right u)=v (right u)
      cases u with
      | inl j => exact (lift_right ..).trans (read (.inr j)).symm
      | inr k => exact (lift_right ..).trans (rk k).symm
  constructor
  · apply (valid g _).mpr
    intro i j
    apply (preserves _ f _ _).mp
    rw [← read,← read]
    exact h (.inl i) (.inl j)
  · intro i
    cases i with
    | inl i =>
      have t := h (.inl i) (.inr (p (.inl i)).center)
      simp only [entry,ite_true,rk] at t
      apply (preserves _ f _ _).mp
      rw [← read]
      exact (reverse ..).mp t
    | inr j =>
      have t := h (.inr (p (.inr j)).center) (.inl j)
      simp only [entry,ite_true,lk] at t
      apply (preserves _ f _ _).mp
      rw [← read]
      exact t

def equivalence (g : Labels n m) (p : Vertex n m → Palette) :
    Frame × Listed g p ≃ Original (windows (augmented g p)) where
  toFun x := ⟨lift x.1 x.2.val.val,lift_ok g p x.1 x.2⟩
  invFun w := (frameOf w.val,⟨⟨lower w.val,(reconstruct g p w).2.1⟩,(reconstruct g p w).2.2⟩)
  left_inv := by
    rintro ⟨f,c⟩
    have frame : frameOf (lift f c.val.val)=f := by
      simp [frameOf,orientation_act]
    apply Prod.ext frame
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i <;> simp [lower,old,frame]
  right_inv w := Subtype.ext (reconstruct g p w).1

end D5.S3.Geometry.AngularReadouts.BicliqueReferenceWindows
