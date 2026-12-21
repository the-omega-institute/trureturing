/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveOccurrence
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Occurrence for the binary uni-domination reduction. -/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fin.Rotate

set_option autoImplicit false

namespace Foucaud45946.Positive

section OrderedOccurrences

variable {S V : Type} [Fintype S] [LinearOrder S] [DecidableEq V]

def bucket (label : S → V) (v : V) : Finset S :=
  Finset.univ.filter (fun s => label s = v)

omit [LinearOrder S] in
@[simp] theorem mem_bucket (label : S → V) (s : S) (v : V) :
    s ∈ bucket label v ↔ label s = v := by simp [bucket]

def bucketOrder (label : S → V) (v : V) :
    Fin (bucket label v).card ≃o (bucket label v) :=
  (bucket label v).orderIsoOfFin rfl

def byBucket (label : S → V) : (Σ v, Fin (bucket label v).card) ≃ S :=
  (Equiv.sigmaCongrRight (fun v =>
    (bucketOrder label v).toEquiv.trans (Equiv.subtypeEquivRight
      (fun s => mem_bucket label s v)))).trans (Equiv.sigmaFiberEquiv label)

theorem byBucket_label (label : S → V) (v : V) (i : Fin (bucket label v).card) :
    label (byBucket label ⟨v, i⟩) = v :=
  (mem_bucket label _ _).mp ((bucketOrder label v) i).property

/-- Rotate each sorted occurrence bucket once, including the wraparound edge. -/
def nextOccurrence (label : S → V) : Equiv.Perm S :=
  (byBucket label).symm.trans
    ((Equiv.sigmaCongrRight (fun v => finRotate (bucket label v).card)).trans (byBucket label))

@[simp] theorem nextOccurrence_byBucket (label : S → V)
    (v : V) (i : Fin (bucket label v).card) :
    nextOccurrence label (byBucket label ⟨v, i⟩) =
      byBucket label ⟨v, finRotate (bucket label v).card i⟩ := by
  simp [nextOccurrence]

theorem nextOccurrence_label (label : S → V) (s : S) :
    label (nextOccurrence label s) = label s := by
  obtain ⟨⟨v, i⟩, rfl⟩ := (byBucket label).surjective s
  rw [nextOccurrence_byBucket, byBucket_label label, byBucket_label label]

private theorem rotate_constant {n : ℕ} (f : Fin n → Bool)
    (h : ∀ i, f i = f (finRotate n i)) (i j : Fin n) : f i = f j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have base (k : Fin (n+1)) : f 0 = f k := by
      induction k using Fin.induction with
      | zero => rfl
      | succ k ih =>
        have step := h k.castSucc
        have e : finRotate (n+1) k.castSucc = k.succ := finRotate_of_lt k.isLt
        rw [e] at step
        exact ih.trans step
    exact (base i).symm.trans (base j)

/-- Read the first occurrence of a present variable and use false for a missing variable. -/
def recover (label : S → V) (value : S → Bool) (v : V) : Bool :=
  if h : 0 < (bucket label v).card then value (byBucket label ⟨v, ⟨0, h⟩⟩) else false

theorem recover_occurrence (label : S → V) (value : S → Bool)
    (h : ∀ s, value s = value (nextOccurrence label s)) (s : S) :
    recover label value (label s) = value s := by
  obtain ⟨⟨v, i⟩, rfl⟩ := (byBucket label).surjective s
  rw [byBucket_label label, recover, dite_eq_left i.pos]
  apply rotate_constant (fun k => value (byBucket label ⟨v, k⟩)) ?_
  intro j
  simpa only [nextOccurrence_byBucket] using h (byBucket label ⟨v, j⟩)

private theorem rotate_no_fixed {n : ℕ} (i : Fin n) (h : 1 < n) :
    finRotate n i ≠ i := by
  obtain _ | _ | n := n
  · omega
  · omega
  · intro e
    have hv := congrArg Fin.val e
    rw [finRotate_apply, Fin.val_add, Fin.val_one] at hv
    have hb := i.isLt
    by_cases hn : i.val + 1 < n + 1 + 1
    · rw [Nat.mod_eq_of_lt hn] at hv
      omega
    · have he : i.val + 1 = n + 1 + 1 := by omega
      rw [he, Nat.mod_self] at hv
      omega

theorem nextOccurrence_no_fixed (label : S → V) (s : S)
    (h : 1 < (bucket label (label s)).card) : nextOccurrence label s ≠ s := by
  obtain ⟨⟨v, i⟩, rfl⟩ := (byBucket label).surjective s
  rw [byBucket_label label] at h
  rw [nextOccurrence_byBucket]
  intro e
  have hsig := (byBucket label).injective e
  let rank : (Σ w, Fin (bucket label w).card) → ℕ := fun p => p.2.val
  have hv := congrArg rank hsig
  exact rotate_no_fixed i h (Fin.ext hv)

end OrderedOccurrences

abbrev Slot (m : ℕ) := Fin m × Fin 3

def slotNumber {m : ℕ} : Slot m ≃ Fin (m * 3) := finProdFinEquiv

def slotLabel {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V) : Fin (m * 3) → V :=
  fun i => f (slotNumber.symm i).1 (slotNumber.symm i).2

@[simp] theorem slotLabel_number {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V) (s : Slot m) :
    slotLabel f (slotNumber s) = f s.1 s.2 := by simp [slotLabel]

def wire {m : ℕ} {V : Type} [DecidableEq V] (f : Fin m → Fin 3 → V) : Equiv.Perm (Slot m) :=
  slotNumber.trans ((nextOccurrence (slotLabel f)).trans slotNumber.symm)

theorem wire_label {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) (s : Slot m) :
    f (wire f s).1 (wire f s).2 = f s.1 s.2 := by
  simpa [wire, slotLabel] using nextOccurrence_label (slotLabel f) (slotNumber s)

end Foucaud45946.Positive
