/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unoriented strand edges and the expanded dart labeling of their core. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Strands

/-! # The paired strands of the suppressed core

The core has a separate edge for each reversal pair. A choice of one
representative per pair gives the edge and orientation indices of the
expanded chain.
-/

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) (hb : Nonempty (Branch G))

local notation "rank" => Fintype.equivFin (Start G)
local notation "rev" => reverse G hc hd hb

/-- A core edge is represented by the smaller start in its reversal pair. -/
def Edge := {i : Start G // rank i < rank (rev i)}

noncomputable instance edgeFintype : Fintype (Edge G hc hd hb) := by
  unfold Edge
  exact Fintype.ofFinite _

noncomputable instance edgeDecidableEq : DecidableEq (Edge G hc hd hb) :=
  Classical.decEq _

private def representative (e : Edge G hc hd hb) : Start G := e.val

private theorem representative_lt (e : Edge G hc hd hb) :
    rank (representative G hc hd hb e) < rank (rev (representative G hc hd hb e)) :=
  e.property

private theorem rank_ne_reverse (i : Start G) : rank i ≠ rank (rev i) :=
  fun h => reverse_ne G hc hd hb i ((Fintype.equivFin (Start G)).injective h).symm

/-- The two orientations of each core edge are exactly its two strand starts. -/
noncomputable def orient : Edge G hc hd hb × Fin 2 ≃ Start G where
  toFun p := if p.2 = 0 then representative G hc hd hb p.1
    else rev (representative G hc hd hb p.1)
  invFun i := if h : rank i < rank (rev i) then (⟨i, h⟩, 0)
    else (⟨rev i, by
      rw [reverse_involutive G hc hd hb i]
      exact lt_of_le_of_ne (le_of_not_gt h) (Ne.symm (rank_ne_reverse G hc hd hb i))⟩, 1)
  left_inv p := by
    rcases p with ⟨e, k⟩
    have hinv := reverse_involutive G hc hd hb (representative G hc hd hb e)
    have hlt := representative_lt G hc hd hb e
    rcases (show k = 0 ∨ k = 1 from by fin_cases k <;> decide) with rfl | rfl
    · dsimp only
      rw [ite_eq_left rfl, dite_eq_left hlt]
      rfl
    · have hn : ¬ rank (rev (representative G hc hd hb e)) <
          rank (rev (rev (representative G hc hd hb e))) := by
        rw [hinv]
        exact not_lt_of_gt hlt
      dsimp only
      rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), dite_eq_right hn]
      exact Prod.ext (Subtype.ext hinv) rfl
  right_inv i := by
    dsimp only
    by_cases h : rank i < rank (rev i)
    · rw [dite_eq_left h]
      rfl
    · rw [dite_eq_right h]
      exact reverse_involutive G hc hd hb i

@[simp] theorem orient_zero (e : Edge G hc hd hb) :
    orient G hc hd hb (e, 0) = representative G hc hd hb e := rfl

@[simp] theorem orient_one (e : Edge G hc hd hb) :
    orient G hc hd hb (e, 1) = rev (representative G hc hd hb e) := rfl

/-- Reversal exchanges the two orientations of a core edge. -/
theorem orient_reverse (e : Edge G hc hd hb) (k : Fin 2) :
    rev (orient G hc hd hb (e, k)) = orient G hc hd hb (e, 1 - k) := by
  fin_cases k
  · rfl
  · exact reverse_involutive G hc hd hb _

/-- The length of a core edge, measured in original graph edges. -/
noncomputable def edgeLength (e : Edge G hc hd hb) : ℕ :=
  length G hc hd hb (orient G hc hd hb (e, 0))

private theorem length_orient (e : Edge G hc hd hb) (k : Fin 2) :
    length G hc hd hb (orient G hc hd hb (e, k)) = edgeLength G hc hd hb e := by
  fin_cases k
  · rfl
  · simp [edgeLength]

theorem edgeLength_pos (e : Edge G hc hd hb) : 0 < edgeLength G hc hd hb e :=
  length_pos G hc hd hb _

theorem length_eq_edgeLength (i : Start G) :
    length G hc hd hb i = edgeLength G hc hd hb ((orient G hc hd hb).symm i).1 := by
  obtain ⟨⟨e, k⟩, rfl⟩ := (orient G hc hd hb).surjective i
  rw [Equiv.symm_apply_apply]
  exact length_orient G hc hd hb e k

/-- The branch from which an oriented strand starts. -/
def tail (i : Start G) : Branch G := ⟨i.val.fst, i.property⟩

/-- The branch at which an oriented strand ends. -/
noncomputable def head (i : Start G) : Branch G :=
  ⟨(last G hc hd hb i).snd, terminal_head G hc hd hb i⟩

@[simp] theorem tail_reverse (i : Start G) : tail G (rev i) = head G hc hd hb i := rfl

@[simp] theorem head_reverse (i : Start G) : head G hc hd hb (rev i) = tail G i := by
  rw [← tail_reverse, reverse_involutive G hc hd hb i]

/-- The oriented core-edge lengths label every graph dart exactly once. -/
noncomputable def edgeLabel :
    State (fun i => edgeLength G hc hd hb ((orient G hc hd hb).symm i).1) ≃ G.Dart :=
  (Equiv.sigmaCongrRight (fun i => finCongr (length_eq_edgeLength G hc hd hb i).symm)).trans
    (label G hc hd hb)

@[simp] theorem edgeLabel_apply
    (a : State (fun i => edgeLength G hc hd hb ((orient G hc hd hb).symm i).1)) :
    edgeLabel G hc hd hb a = atIndex G a.1 a.2 := rfl

/-- The core out-degree at a branch is its original graph degree. -/
theorem card_outgoing [DecidableEq V] (v : Branch G) :
    ({i : Start G | tail G i = v} : Finset _).card = G.degree v := by
  classical
  rw [← G.dart_fst_fiber_card_eq_degree v.val]
  apply Finset.card_bij' (fun i _ => i.val)
    (fun a ha => ⟨a, by
      have hv : a.fst = v.val := by simpa using ha
      rw [hv]
      exact v.property⟩)
  · intros
    rfl
  · intros
    rfl
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val
      (Finset.mem_filter.mp hi).2⟩
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext
      (Finset.mem_filter.mp ha).2⟩

/-- Summing the unoriented strand lengths counts the original graph edges. -/
theorem sum_edgeLength :
    G.edgeFinset.card = ∑ e, edgeLength G hc hd hb e := by
  have h := Fintype.card_congr (edgeLabel G hc hd hb)
  rw [Fintype.card_sigma, G.dart_card_eq_twice_card_edges] at h
  simp only [Fintype.card_fin] at h
  change totalLength _ = _ at h
  rw [total_length_of_pairs (orient G hc hd hb) (edgeLength G hc hd hb)] at h
  omega

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression
