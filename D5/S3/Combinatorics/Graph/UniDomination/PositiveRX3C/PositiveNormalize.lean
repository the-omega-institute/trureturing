/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveNormalize
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Normalize for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveGadgets
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveOccurrence
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace Foucaud45946.Positive

/-- The extra clause has its own three variables, including when the input is empty. -/
def withDummy {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V) :
    Fin (m + 1) → Fin 3 → V ⊕ Fin 3 :=
  Fin.lastCases (fun i => .inr i) (fun c i => .inl (f c i))

theorem withDummy_iff {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V) :
    Satisfiable (withDummy f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨v, h⟩
    refine ⟨fun a => v (.inl a), fun c => ?_⟩
    simpa [onTriple, withDummy] using h c.castSucc
  · rintro ⟨v, h⟩
    refine ⟨Sum.elim v (fun i => i == 0), ?_⟩
    intro c
    refine Fin.lastCases ?_ (fun b => ?_) c
    · simp only [withDummy, Fin.lastCases_last]
      change One true false false
      decide
    · simpa [onTriple, withDummy] using h b

/-- The original variable underlying a double-clause tag. -/
def unprime (j : Fin 6) : Fin 3 := ⟨j.val % 3, by omega⟩

/-- The primes are fresh for each source clause index and each slot. -/
def doubleVariable {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V)
    (b : Fin m) (j : Fin 6) : V ⊕ (Fin m × Fin 3) :=
  if j.val < 3 then .inl (f b (unprime j)) else .inr (b, unprime j)

def doubleNumber {m : ℕ} : Fin m × Fin 5 ≃ Fin (m * 5) := finProdFinEquiv

def allDoubles {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V) :
    Fin (m * 5) → Fin 3 → V ⊕ (Fin m × Fin 3) :=
  fun c s => doubleVariable f (doubleNumber.symm c).1
    (doubleTable (doubleNumber.symm c).2 s)

@[simp] theorem allDoubles_number {m : ℕ} {V : Type}
    (f : Fin m → Fin 3 → V) (b : Fin m) (j : Fin 5) (s : Fin 3) :
    allDoubles f (doubleNumber (b,j)) s = doubleVariable f b (doubleTable j s) := by
  simp [allDoubles]

theorem allDoubles_iff {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V) :
    Satisfiable (allDoubles f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨v, h⟩
    refine ⟨fun a => v (.inl a), fun b => ?_⟩
    have hlocal : Satisfies doubleTable (fun j => v (doubleVariable f b j)) := by
      intro j
      simpa only [onTriple, allDoubles_number] using h (doubleNumber (b,j))
    exact ((double_table_iff _).1 hlocal).1
  · rintro ⟨v, h⟩
    let w : V ⊕ (Fin m × Fin 3) → Bool := Sum.elim v (fun (b,s) => v (f b s))
    refine ⟨w, ?_⟩
    intro c
    obtain ⟨⟨b,j⟩, rfl⟩ := doubleNumber.surjective c
    have hlocal : Satisfies doubleTable (fun k => w (doubleVariable f b k)) :=
      (double_table_iff _).2 ⟨h b, rfl, rfl, rfl⟩
    simpa only [onTriple, allDoubles_number] using hlocal j

private theorem double_two_clauses :
    ∀ j : Fin 6, ∃ a b : Fin 5 × Fin 3,
      a.1 ≠ b.1 ∧ doubleTable a.1 a.2 = j ∧ doubleTable b.1 b.2 = j := by
  decide +kernel

/-- Every label that is used in a doubled formula occurs in at least two distinct clauses. -/
theorem allDoubles_two_clauses {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V)
    (c : Fin (m * 5)) (s : Fin 3) :
    ∃ a b : Slot (m * 5), a.1 ≠ b.1 ∧
      allDoubles f a.1 a.2 = allDoubles f c s ∧
      allDoubles f b.1 b.2 = allDoubles f c s := by
  obtain ⟨⟨block, j⟩, rfl⟩ := doubleNumber.surjective c
  obtain ⟨⟨ja, sa⟩, ⟨jb, sb⟩, hab, ha, hb⟩ := double_two_clauses (doubleTable j s)
  refine ⟨(doubleNumber (block,ja),sa), (doubleNumber (block,jb),sb), ?_, ?_, ?_⟩
  · intro h
    exact hab (congrArg Prod.snd (doubleNumber.injective h))
  · simp only [allDoubles_number, ha]
  · simp only [allDoubles_number, hb]

theorem allDoubles_bucket_gt_one {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) (s : Slot (m * 5)) :
    1 < (bucket (slotLabel (allDoubles f)) (allDoubles f s.1 s.2)).card := by
  obtain ⟨a, b, hab, ha, hb⟩ := allDoubles_two_clauses f s.1 s.2
  apply Finset.one_lt_card.mpr
  refine ⟨slotNumber a, ?_, slotNumber b, ?_, ?_⟩
  · simpa only [mem_bucket, slotLabel_number] using ha
  · simpa only [mem_bucket, slotLabel_number] using hb
  · intro h
    exact hab (congrArg Prod.fst (slotNumber.injective h))

theorem allDoubles_wire_ne {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) (s : Slot (m * 5)) :
    wire (allDoubles f) s ≠ s := by
  intro h
  have e := congrArg slotNumber h
  have hn := allDoubles_bucket_gt_one f s
  rw [← slotLabel_number (allDoubles f) s] at hn
  apply nextOccurrence_no_fixed _ _ hn
  simpa [wire] using e

/-- There are exactly 5(m+1) normalized clause indices. -/
def normalize {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V) :
    Fin ((m + 1) * 5) → Fin 3 → (V ⊕ Fin 3) ⊕ (Fin (m + 1) × Fin 3) :=
  allDoubles (withDummy f)

theorem normalize_iff {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V) :
    Satisfiable (normalize f) ↔ Satisfiable f :=
  (allDoubles_iff (withDummy f)).trans (withDummy_iff f)

end Foucaud45946.Positive
