import NativeHopfMatrix
namespace NativeHopfLift
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfGlobal NativeHopfSign NativeHopfMatrix
local notation "Q" => Quaternion ℝ
abbrev Label := (Bool × Bool) × Bool
noncomputable section

def pivot (q : Q) := if q.re ≠ 0 then q.re else if q.imI ≠ 0 then q.imI
  else if q.imJ ≠ 0 then q.imJ else q.imK
def label (q : Q) : Label := (bits q,decide (0 ≤ pivot q))

theorem separates (q : Q) (h : normSq q = 1) : label q ≠ label (-q) := by
  have nz : pivot q ≠ 0 := by
    rw [normSq_def'] at h
    unfold pivot
    split_ifs with a b c
    · exact a
    · exact b
    · exact c
    · intro d
      simp at a b c
      simp [a,b,c,d] at h
  have neg : pivot (-q) = -pivot q := by simp [pivot]; split_ifs <;> rfl
  intro e
  have t := congrArg Prod.snd e
  simp [label,neg] at t
  rcases lt_or_gt_of_ne nz with a|a
  · exact a.not_ge (t.mpr a.le)
  · exact a.not_ge (t.mp a.le)

theorem unique (p q : Q) (hp : normSq p = 1) (hq : normSq q = 1)
    (e : five p = five q) (b : label p = label q) : p = q := by
  have r : rotation p = rotation q := by
    rw [← recoverMatrix p hp,← recoverMatrix q hq,e,show bits p = bits q from congrArg Prod.fst b]
  simp only [rotation,Prod.mk.injEq,first,middle,NativeHopfCofactor.cross] at r
  have k : H p (axis 1 0) = H q (axis 1 0) ∧ H p (axis 0 1) = H q (axis 0 1) := by
    constructor
    · apply Quaternion.ext
      · simp [H,axis]; ring
      · exact r.1
      · exact r.2.2.2.1
      · exact r.2.2.2.2.2.2.1
    · apply Quaternion.ext
      · simp [H,axis]; ring
      · exact r.2.1
      · exact r.2.2.2.2.1
      · exact r.2.2.2.2.2.2.2.1
  have hv : star (axis 1 0) = -axis 1 0 := by ext <;> simp [axis]
  have hw : axis 1 0 * axis 0 1 ≠ axis 0 1 * axis 1 0 := by
    intro t
    have z := congrArg (fun a : Q => a.imK) t
    norm_num [axis] at z
  rcases (pair hp hq hv hw).mp k with t|t
  · exact t.symm
  · rw [t] at b
    exact (separates p hp b).elim

theorem sufficient : ∃ dec : Data → Label → Q, ∀ q : Q, normSq q = 1 →
    dec (five q) (label q) = q := by
  classical
  let good (d : Data) (b : Label) (q : Q) := normSq q = 1 ∧ five q = d ∧ label q = b
  refine ⟨fun d b => if h : ∃ q, good d b q then h.choose else 0,?_⟩
  intro q hq
  have a : ∃ p, good (five q) (label q) p := ⟨q,hq,rfl,rfl⟩
  dsimp only
  rw [dite_eq_left a]
  exact unique _ _ a.choose_spec.1 hq a.choose_spec.2.1 a.choose_spec.2.2

#print axioms sufficient

def eight (b : Label) := if b.2 then witness b.1 else -witness b.1

theorem lowerBound {A : Type} (enc : Q → A) (dec : Data → A → Q)
    (ok : ∀ q : Q, normSq q = 1 → dec (five q) (enc q) = q) :
    Function.Injective (enc ∘ eight) := by
  have w (b : Label) : normSq (eight b) = 1 ∧
      five (eight b) = (0,0,0,0,0) ∧ label (eight b) = b := by
    rcases b with ⟨⟨x,y⟩,z⟩
    cases x <;> cases y <;> cases z <;>
      norm_num [eight,witness,normSq_def',five,label,bits,bit,pivot,first,
        NativeHopfCofactor.height,NativeHopfCofactor.cross,H,axis]
  apply Function.LeftInverse.injective (g := fun a => label (dec (0,0,0,0,0) a))
  intro b
  simp only [Function.comp_apply,← (w b).2.1,ok _ (w b).1,(w b).2.2]

#print axioms unique
#print axioms lowerBound
end
end NativeHopfLift
