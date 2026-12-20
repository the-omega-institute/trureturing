/- GID: D5/S3/Combinatorics/Permutation/LinFu/Callan/SlotSplit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/LinFu/Callan/SlotSplit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The canonical cut identifies left and right expansion slots. -/

import D5.S3.Combinatorics.Permutation.LinFu.Callan.Trees

/-! The canonical cut identifies left and right expansion slots. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Permutation.LinFu.Callan

/-- A single encoder step at the given label, with its residual ordered forest. -/
def readSlot (i : Nat) (ts : List Tree) : Option (Op × List Tree) :=
  let j := ts.findIdx (fun t => t.label == i)
  ts[j]?.map fun t => (⟨j + 1, t.children.length⟩, ts.take j ++ t.children ++ ts.drop (j + 1))

theorem readSlot_append_left {i : Nat} (us vs : List Tree)
    (hi : ∃ t ∈ us, t.label = i) :
    readSlot i (us ++ vs) = (readSlot i us).map (fun (a, ts) => (a, ts ++ vs)) := by
  have hj : us.findIdx (fun t => t.label == i) < us.length := by
    apply List.findIdx_lt_length_of_exists
    obtain ⟨t, ht, rfl⟩ := hi
    exact ⟨t, ht, by simp⟩
  unfold readSlot
  simp only [List.findIdx_append, ite_eq_left hj, List.getElem?_append_left hj,
    List.take_append_of_le_length (Nat.le_of_lt hj), List.drop_append_of_le_length hj]
  cases us[us.findIdx (fun t => t.label == i)]? <;> simp [List.append_assoc]

theorem readSlot_append_right {i : Nat} (us vs : List Tree)
    (hi : ∀ t ∈ us, t.label ≠ i) :
    readSlot i (us ++ vs) =
      (readSlot i vs).map (fun (a, ts) => (⟨us.length + a.slot, a.degree⟩, us ++ ts)) := by
  have hj : us.findIdx (fun t => t.label == i) = us.length :=
    List.findIdx_eq_length_of_false (fun t ht => beq_eq_false_iff_ne.mpr (hi t ht))
  unfold readSlot
  simp only [List.findIdx_append, hj, Nat.lt_irrefl, ite_false]
  let j := vs.findIdx (fun t => t.label == i)
  change (us ++ vs)[j + us.length]?.map _ = (vs[j]?.map _).map _
  rw [Nat.add_comm j us.length, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]
  cases vs[j]? with
  | none => rfl
  | some t =>
    simp only [Option.map_some, List.take_length_add_append, Nat.add_assoc,
      List.drop_length_add_append, List.append_assoc]
    rfl

end D5.S3.Combinatorics.Permutation.LinFu.Callan
