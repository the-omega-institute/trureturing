/- GID: D5/S3/Combinatorics/Graph/UniDomination/PositiveRX3C/PositiveGraph
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Graph for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveLayout
import D5.S3.Combinatorics.Graph.UniDomination.PositiveRX3C.PositiveNormalize

set_option autoImplicit false

namespace Foucaud45946.Positive

def originalTag (s : Fin 3) : Fin 6 := ⟨s.val, by omega⟩

/-- The local extension sets the two wheel centers and the middle variable to true. -/
def graphAssignment {m : ℕ} {V : Type}
    (f : Fin m → Fin 3 → V) (value : V → Bool) : Row m → Bool
  | (b, .inl (k,s)) =>
    if k = 0 then value (f b s) else if k = 1 then false else !(value (f b s))
  | (b, .inr (.inl j)) => value (f b (unprime j))
  | (_, .inr (.inr (_,j))) => j == 0 || j == 4 || j == 8

theorem collection_ports {m : ℕ} (step : Equiv.Perm (Slot m)) (value : Row m → Bool)
    (h : Satisfies (rowAt step) value) (b : Fin m) :
    (∀ s, value (b, port 1 s) = false ∧
        value (b, port 2 s) = !(value (b, core (originalTag s)))) ∧
      onTriple (fun s => value (b, core (originalTag s))) := by
  constructor
  · intro s
    have hleg : Satisfies legTable (fun j => value (b, legVariable s j)) :=
      fun j => h (.inr (b, leg s j))
    obtain ⟨_, _, _, _, _, _, _, _, _, ha, hb⟩ := (leg_table_iff _).1 hleg
    exact ⟨ha, hb⟩
  · have hcore : Satisfies doubleTable (fun j => value (b, core j)) :=
      fun j => h (.inr (b, double j))
    exact ((double_table_iff _).1 hcore).1

private theorem graphAssignment_leg {m : ℕ} {V : Type} (f : Fin m → Fin 3 → V)
    (value : V → Bool) (b : Fin m) (s : Fin 3) :
    Satisfies legTable (fun j => graphAssignment f value (b, legVariable s j)) := by
  apply (leg_table_iff _).2
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have he : unprime (originalTag s) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  change (!value (f b s)) = (!value (f b (unprime (originalTag s))))
  rw [he]

private theorem graphAssignment_satisfies {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) (value : V → Bool) (h : Satisfies f value) :
    Satisfies (rowAt (wire f)) (graphAssignment f value) := by
  intro c
  rcases c with ⟨b,s⟩ | ⟨b, c⟩
  · have he := wire_label f (b,s)
    change One (value (f (wire f (b,s)).1 (wire f (b,s)).2)) false (!(value (f b s)))
    rw [he]
    exact one_complement _
  · rcases c with (dummy | s) | (j | ⟨s,j⟩)
    · exact h b
    · exact one_complement (value (f b s))
    · have hcore : Satisfies doubleTable (fun k => graphAssignment f value (b, core k)) :=
        (double_table_iff _).2 ⟨h b, rfl, rfl, rfl⟩
      exact hcore j
    · exact graphAssignment_leg f value b s j

theorem occurrence_values_equal {m : ℕ} (step : Equiv.Perm (Slot m))
    (value : Row m → Bool) (h : Satisfies (rowAt step) value) (s : Slot m) :
    value (s.1, port 0 s.2) = value ((step s).1, port 0 (step s).2) := by
  have a : One (value (s.1, port 0 s.2)) (value (s.1, port 1 s.2))
      (value (s.1, port 2 s.2)) := h (.inr (s.1, leftEq s.2))
  have b : One (value ((step s).1, port 0 (step s).2)) (value (s.1, port 1 s.2))
      (value (s.1, port 2 s.2)) := h (.inl s)
  exact eq_of_one_pair _ _ _ _ a b

/-- The recovered assignment can give arbitrary missing labels their default false value. -/
theorem graph_satisfiable_iff {m : ℕ} {V : Type} [DecidableEq V]
    (f : Fin m → Fin 3 → V) :
    Satisfiable (rowAt (wire f)) ↔ Satisfiable f := by
  constructor
  · rintro ⟨value, h⟩
    let copy : Fin (m * 3) → Bool :=
      fun i => value ((slotNumber.symm i).1, port 0 (slotNumber.symm i).2)
    have hnext (i : Fin (m * 3)) :
        copy i = copy (nextOccurrence (slotLabel f) i) := by
      simpa [copy, wire] using occurrence_values_equal (wire f) value h (slotNumber.symm i)
    refine ⟨recover (slotLabel f) copy, fun b => ?_⟩
    have hcopy (s : Fin 3) :
        recover (slotLabel f) copy (f b s) = value (b, port 0 s) := by
      simpa [copy] using recover_occurrence (slotLabel f) copy hnext (slotNumber (b,s))
    have ho := h (.inr (b, original))
    change One (value (b, port 0 0)) (value (b, port 0 1)) (value (b, port 0 2)) at ho
    simpa only [onTriple, hcopy] using ho
  · rintro ⟨value, h⟩
    exact ⟨graphAssignment f value, graphAssignment_satisfies f value h⟩

end Foucaud45946.Positive
