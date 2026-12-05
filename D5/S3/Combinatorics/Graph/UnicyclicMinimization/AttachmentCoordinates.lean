/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/AttachmentCoordinates
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Identifies the rooted attachment model with its indexed vertex coordinates. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentModel
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.ConstructionCount

open SimpleGraph
open D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score (Layer old old_injective extendPath attachLeaves tip leafSites addLeaf)

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath

/-- New vertices indexed chronologically, with the most recently added
vertex taking the last index. -/
noncomputable def layerEquiv (V : Type*) : (n : ℕ) → V ⊕ Fin n ≃ Layer V n
  | 0 => ⟨fun x => x.elim id Fin.elim0, Sum.inl,
      by rintro (v | i); exacts [rfl, Fin.elim0 i], fun _ => rfl⟩
  | n + 1 =>
    { toFun := fun
        | .inl v => some (layerEquiv V n (.inl v))
        | .inr i => Fin.lastCases none (fun j => some (layerEquiv V n (.inr j))) i
      invFun := fun
        | none => .inr (Fin.last n)
        | some v => (layerEquiv V n).symm v |>.map id Fin.castSucc
      left_inv := by
        rintro (v | i)
        · simp
        · refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := by
        rintro (_ | v)
        · simp
        · obtain ⟨v | j, rfl⟩ := (layerEquiv V n).surjective v <;> simp }

variable {V : Type*}

@[simp] theorem layerEquiv_old (n : ℕ) (v : V) :
    layerEquiv V n (.inl v) = old n v := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg some ih

noncomputable def fresh {n : ℕ} (j : Fin n) : Layer V n :=
  layerEquiv V n (.inr j)

@[simp] theorem fresh_last (n : ℕ) : fresh (V := V) (Fin.last n) = none := by
  simp [fresh, layerEquiv]
@[simp] theorem fresh_castSucc {n : ℕ} (i : Fin n) :
    fresh (V := V) i.castSucc = some (fresh i) := by
  simp [fresh, layerEquiv]

theorem fresh_ne_old {n : ℕ} (i : Fin n) (v : V) : fresh i ≠ old n v := by
  rw [← layerEquiv_old]
  intro h
  have he := (layerEquiv V n).injective h
  cases he

@[simp] theorem fresh_inj {n : ℕ} {i j : Fin n} :
    (fresh i : Layer V n) = fresh j ↔ i = j :=
  ⟨fun h => Sum.inr.inj ((layerEquiv V n).injective h), congrArg fresh⟩

@[simp] theorem attachLeaves_adj_old (G : SimpleGraph V) (rs : List V) (v w : V) :
    (attachLeaves G rs).Adj (old rs.length v) (old rs.length w) ↔ G.Adj v w := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact ih

@[simp] theorem attachLeaves_adj_fresh_old (G : SimpleGraph V) (rs : List V)
    (i : Fin rs.length) (v : V) :
    (attachLeaves G rs).Adj (fresh i) (old rs.length v) ↔
      v = rs.get (Fin.rev i) := by
  induction rs with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [fresh_last]
      change old rs.length v = old rs.length r ↔ _
      rw [(old_injective rs.length).eq_iff]
      simp
    · rw [fresh_castSucc]
      change (attachLeaves G rs).Adj (fresh j) (old rs.length v) ↔
        v = (r :: rs).get (Fin.rev j.castSucc)
      have he : Fin.rev j.castSucc = (Fin.rev j).succ := Fin.ext (by
        simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
        have := j.isLt
        omega)
      rw [he]
      exact ih j

@[simp] theorem attachLeaves_not_adj_fresh_fresh (G : SimpleGraph V) (rs : List V)
    (i j : Fin rs.length) : ¬ (attachLeaves G rs).Adj (fresh i) (fresh j) := by
  induction rs with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [attachLeaves, addLeaf]
      · simpa [attachLeaves, addLeaf] using fresh_ne_old j r
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [attachLeaves, addLeaf] using fresh_ne_old i r
      · simpa [attachLeaves, addLeaf] using ih i j

@[simp] theorem tip_succ_eq (r : V) (n : ℕ) :
    tip r (n + 1) = fresh (Fin.last n) := (fresh_last n).symm

@[simp] theorem extendPath_adj_old (G : SimpleGraph V) (r : V) (n : ℕ) (v w : V) :
    (extendPath G r n).Adj (old n v) (old n w) ↔ G.Adj v w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp] theorem extendPath_adj_fresh_old (G : SimpleGraph V) (r : V) (n : ℕ)
    (i : Fin n) (v : V) :
    (extendPath G r n).Adj (fresh i) (old n v) ↔ i.val = 0 ∧ v = r := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [fresh_last]
      change old n v = tip r n ↔ n = 0 ∧ v = r
      cases n with
      | zero => simp [tip, old]
      | succ n => simp [tip, old]
    · rw [fresh_castSucc]
      exact ih j

@[simp] theorem extendPath_adj_fresh_fresh (G : SimpleGraph V) (r : V) (n : ℕ)
    (i j : Fin n) : (extendPath G r n).Adj (fresh i) (fresh j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have step (k : Fin n) : fresh k = tip r n ↔ k.val + 1 = n := by
      cases n with
      | zero => exact Fin.elim0 k
      | succ n =>
        rw [tip_succ_eq, fresh_inj]
        exact ⟨fun e => by simp [e], fun e => Fin.ext (by simp; omega)⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [extendPath, addLeaf]
      · rw [fresh_last, fresh_castSucc]
        change fresh j = tip r n ↔ n + 1 = j.val ∨ j.val + 1 = n
        have hj := j.isLt
        rw [step]
        omega
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [fresh_last, fresh_castSucc]
        change fresh i = tip r n ↔ i.val + 1 = n ∨ n + 1 = i.val
        have hi := i.isLt
        rw [step]
        omega
      · rw [fresh_castSucc, fresh_castSucc]
        exact ih i j

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentPath
