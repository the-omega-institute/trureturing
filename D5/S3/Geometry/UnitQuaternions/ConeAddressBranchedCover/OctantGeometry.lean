/- GID: D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each simply branched octant double cover is nonorientable and each lifted vertex link is one twelve-cycle. -/

import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

namespace D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OctantGeometry

open D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CellGluing

private def increasingEdgeOrientation (corners : Bool → Corner) : Bool :=
  (corners false + 1) == corners true

private def orientationTwist (e : Edge) : Bool :=
  increasingEdgeOrientation (lowerCorners e) == increasingEdgeOrientation (upperCorners e)

/-- Opposite induced orientations on each glued edge characterize an orientation
of the lifted triangles. -/
def ConsistentOrientation (x : Labels) (positive : Face → Bool → Bool) : Prop :=
  ∀ (e : Edge) (sheet : Bool),
    positive (upperFace e) (sheet ^^ x e) = (positive (lowerFace e) sheet ^^ orientationTwist e)

private theorem rename_orientation (x : Labels) (rename : Face → Bool)
    (positive : Face → Bool → Bool) (valid : ConsistentOrientation x positive) :
    ConsistentOrientation (renameSheets rename x) (fun f b => positive f (b ^^ rename f)) := by
  intro e sheet
  have changeSheet :
      ((sheet ^^ renameSheets rename x e) ^^ rename (upperFace e)) =
        ((sheet ^^ rename (lowerFace e)) ^^ x e) := by
    unfold renameSheets
    cases sheet <;> cases (x e) <;> cases (rename (lowerFace e)) <;>
      cases (rename (upperFace e)) <;> rfl
  change positive (upperFace e) ((sheet ^^ renameSheets rename x e) ^^ rename (upperFace e)) =
    (positive (lowerFace e) (sheet ^^ rename (lowerFace e)) ^^ orientationTwist e)
  rw [changeSheet]
  exact valid e (sheet ^^ rename (lowerFace e))

private theorem no_complement_fixed (b : Bool) : b ≠ !b := by
  cases b <;> decide

private theorem normal_no_orientation (a b : Bool) (positive : Face → Bool → Bool) :
    ¬ ConsistentOrientation (normalLabels a b) positive := by
  intro valid
  cases a
  · have along2 := valid 2 false
    have along10 := valid 10 false
    have along9 := valid 9 false
    have along1 := valid 1 false
    change positive 5 false = (positive 0 false ^^ false) at along2
    change positive 5 false = (positive 6 false ^^ false) at along10
    change positive 7 false = (positive 6 false ^^ false) at along9
    change positive 7 false = (positive 0 false ^^ true) at along1
    simp only [Bool.xor_false, Bool.xor_true] at along2 along10 along9 along1
    exact no_complement_fixed _ (along2.symm.trans
      (along10.trans (along9.symm.trans along1)))
  · have along5 := valid 5 false
    have along3 := valid 3 false
    have along7 := valid 7 false
    have along6 := valid 6 false
    have along10 := valid 10 false
    have along9 := valid 9 false
    change positive 7 false = (positive 2 false ^^ false) at along5
    change positive 3 false = (positive 2 false ^^ false) at along3
    change positive 3 false = (positive 4 false ^^ true) at along7
    change positive 5 false = (positive 4 false ^^ false) at along6
    change positive 5 false = (positive 6 false ^^ false) at along10
    change positive 7 false = (positive 6 false ^^ false) at along9
    simp only [Bool.xor_false, Bool.xor_true] at along5 along3 along7 along6 along10 along9
    have endpoint := along9.trans (along10.symm.trans along6)
    have other := along5.trans (along3.symm.trans along7)
    exact no_complement_fixed _ (endpoint.symm.trans other)

/-- Every simply branched double lift of the eight-octant gluing is nonorientable. -/
theorem simply_branched_nonorientable (x : Labels) (branch : SimplyBranched x) :
    ¬ ∃ positive, ConsistentOrientation x positive := by
  rintro ⟨positive, valid⟩
  obtain ⟨rename, a, b, _, standard⟩ := every_branch_gluing_has_normal_form x branch
  have renamed := rename_orientation x rename positive valid
  rw [standard] at renamed
  exact normal_no_orientation a b _ renamed

private theorem walk_first (x : Labels) (v : Vertex) (n : ℕ) :
    (walk x v false n).1.val = n % 6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [walk, nextCorner, Fin.val_add, ih]
      omega

private theorem after_six_parity (x : Labels) (v : Vertex) :
    walk x v false 6 = (0,linkParity x v) := by
  apply Prod.ext
  · exact Fin.ext (walk_first x v 6)
  · simp [walk, nextCorner, linkParity]

private theorem after_six (x : Labels) (v : Vertex) (odd : linkParity x v = true) :
    walk x v false 6 = (0,true) := by rw [after_six_parity, odd]

private theorem six_more (x : Labels) (v : Vertex) (odd : linkParity x v = true) (n : ℕ) :
    walk x v false (n+6) = ((walk x v false n).1, !(walk x v false n).2) := by
  induction n with
  | zero => exact after_six x v odd
  | succ n ih =>
      rw [Nat.succ_add, walk, ih]
      simp [walk, nextCorner]

private theorem after_twelve (x : Labels) (v : Vertex) (odd : linkParity x v = true) :
    walk x v false 12 = (0,false) := by
  have h := six_more x v odd 6
  rw [after_six x v odd] at h
  exact h

private theorem walk_injective (x : Labels) (v : Vertex) (odd : linkParity x v = true) :
    Function.Injective (fun i : Fin 12 => walk x v false i.val) := by
  intro i j same
  change walk x v false i.val = walk x v false j.val at same
  have pos := congrArg (fun p : Fin 6 × Bool => p.1.val) same
  change (walk x v false i.val).1.val = (walk x v false j.val).1.val at pos
  simp only [walk_first] at pos
  have hi := i.isLt
  have hj := j.isLt
  have cases : i.val = j.val ∨ i.val = j.val+6 ∨ j.val = i.val+6 := by omega
  rcases cases with sameIndex | reverse | forward
  · exact Fin.ext sameIndex
  · have hs := congrArg Prod.snd same
    rw [reverse, six_more x v odd] at hs
    cases h : (walk x v false j.val).2 <;> simp_all
  · have hs := congrArg Prod.snd same
    rw [forward, six_more x v odd] at hs
    cases h : (walk x v false i.val).2 <;> simp_all

/-- The rooted lifted link is one successor-preserving twelve-cycle
exactly when the edge labels have odd parity around the chosen vertex. -/
theorem full_lift_link_cycle (x : Labels) (v : Vertex) :
    linkParity x v = true ↔
      ∃ e : Fin 12 ≃ (Fin 6 × Bool), e 0 = (0,false) ∧
        ∀ i, e (i+1) = nextCorner x v (e i) := by
  constructor
  · intro odd
    let f : Fin 12 → Fin 6 × Bool := fun i => walk x v false i.val
    have bijective : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨walk_injective x v odd, by decide⟩
    refine ⟨Equiv.ofBijective f bijective, rfl, fun i => ?_⟩
    change walk x v false (i+1).val = nextCorner x v (walk x v false i.val)
    have hval : (i+1).val = (i.val+1)%12 := by simp [Fin.val_add]
    rw [hval]
    by_cases inside : i.val+1 < 12
    · rw [Nat.mod_eq_of_lt inside, walk]
    · have endIndex : i.val+1 = 12 := by have ip := i.isLt; omega
      rw [endIndex, Nat.mod_self, ← walk]
      change walk x v false 0 = walk x v false (i.val + 1)
      rw [endIndex, after_twelve x v odd]
      rfl
  · rintro ⟨e, root, step⟩
    have follows (n : ℕ) (inside : n < 12) :
        e ⟨n,inside⟩ = walk x v false n := by
      induction n with
      | zero => exact root
      | succ n ih =>
          have before : n < 12 := by omega
          have next : (⟨n,before⟩ : Fin 12) + 1 = ⟨n+1,inside⟩ := by
            apply Fin.ext
            simp [Fin.val_add, Nat.mod_eq_of_lt inside]
          rw [← next, step, ih before, walk]
    cases parity : linkParity x v
    · have same : e 6 = e 0 := by
        rw [show e 6 = walk x v false 6 from follows 6 (by decide), after_six_parity, parity, root]
      exact False.elim ((by decide : (6 : Fin 12) ≠ 0) (e.injective same))
    · rfl

end D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.OctantGeometry
