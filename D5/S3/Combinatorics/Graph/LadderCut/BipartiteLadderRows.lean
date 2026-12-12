/- GID: D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Circular and Möbius seams in bipartition coordinates. -/

import D5.S3.Combinatorics.Graph.LadderCut.BipartiteLadder

/-! Physical rail rows and bipartition labels for both allowed seams. -/

set_option autoImplicit false

namespace BipartiteLadder

variable {n : ℕ} [NeZero n]

/-- The circular ladder is bipartite at even sizes and the Möbius ladder at
odd sizes. -/
def Allowed (n : ℕ) (twisted : Bool) : Prop :=
  if twisted then n % 2 = 1 else n % 2 = 0

private def seamFlip (twisted : Bool) (i : Fin n) (b : Bool) : Bool :=
  if i.val + 1 = n ∧ twisted = true then !b else b

/-- The graph on the source's physical rail-row labels. The Möbius seam
exchanges the rows and the circular seam preserves them. -/
def rowGraph (n : ℕ) [NeZero n] (twisted : Bool) (hn : 2 ≤ n) : SimpleGraph (Vertex n) where
  Adj u v :=
    (v.1 = u.1 ∧ v.2 = !u.2) ∨
    (v.1 = next u.1 ∧ v.2 = seamFlip twisted u.1 u.2) ∨
    (u.1 = next v.1 ∧ u.2 = seamFlip twisted v.1 v.2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h, h'⟩ | h | h
    · exact Or.inl ⟨h.symm, by simp [h']⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · cases u.2 <;> simp at h
    · exact next_ne hn u.1 h.symm
    · exact next_ne hn u.1 h.symm⟩

private def rowLabel (i : Fin n) (b : Bool) : Bool :=
  if i.val % 2 = 0 then b else !b

omit [NeZero n] in
private theorem rowLabel_not (i : Fin n) (b : Bool) :
    rowLabel i (!b) = !rowLabel i b := by
  simp [rowLabel, apply_ite]

omit [NeZero n] in
private theorem rowLabel_involution (i : Fin n) (b : Bool) :
    rowLabel i (rowLabel i b) = b := by
  by_cases h : i.val % 2 = 0 <;> simp [rowLabel, h]

/-- Change from bipartition color to physical rail row. -/
def rowLabels (n : ℕ) : Vertex n ≃ Vertex n where
  toFun v := (v.1, rowLabel v.1 v.2)
  invFun v := (v.1, rowLabel v.1 v.2)
  left_inv v := Prod.ext rfl (rowLabel_involution v.1 v.2)
  right_inv v := Prod.ext rfl (rowLabel_involution v.1 v.2)

private theorem row_forward {twisted : Bool} (h : Allowed n twisted) (i : Fin n) (b : Bool) :
    rowLabel (next i) (!b) = seamFlip twisted i (rowLabel i b) := by
  have hi := i.isLt
  have hs := (next i).isLt
  rcases next_index i with hn | ⟨hn, hw⟩
  · have hwrap : i.val + 1 ≠ n := by omega
    by_cases he : i.val % 2 = 0
    · have ho : (next i).val % 2 ≠ 0 := by omega
      simp [rowLabel, seamFlip, he, ho, hwrap]
    · have ho : (next i).val % 2 = 0 := by omega
      simp [rowLabel, seamFlip, he, ho, hwrap]
  · cases twisted
    · have he : i.val % 2 ≠ 0 := by simp [Allowed] at h; omega
      simp [rowLabel, seamFlip, hn, hw, he]
    · have he : i.val % 2 = 0 := by simp [Allowed] at h; omega
      simp [rowLabel, seamFlip, hn, hw, he]

omit [NeZero n] in
private theorem row_eq_iff (i : Fin n) (b c : Bool) :
    rowLabel i b = rowLabel i c ↔ b = c := by
  constructor
  · intro h
    simpa only [rowLabel_involution] using congrArg (rowLabel i) h
  · exact congrArg _

/-- The two physical seams, on their allowed sizes, have the same adjacency in
column and bipartition-color labels. -/
def rowGraphIso (twisted : Bool) (hn : 2 ≤ n) (h : Allowed n twisted) :
    graph n ≃g rowGraph n twisted hn where
  toEquiv := rowLabels n
  map_rel_iff' := by
    intro u v
    change
      ((v.1 = u.1 ∧ rowLabel v.1 v.2 = !rowLabel u.1 u.2) ∨
        (v.1 = next u.1 ∧ rowLabel v.1 v.2 = seamFlip twisted u.1 (rowLabel u.1 u.2)) ∨
        (u.1 = next v.1 ∧ rowLabel u.1 u.2 = seamFlip twisted v.1 (rowLabel v.1 v.2))) ↔
      (v.2 = !u.2 ∧ (v.1 = u.1 ∨ v.1 = next u.1 ∨ v.1 = prev u.1))
    constructor
    · rintro (⟨hc, hb⟩ | ⟨hc, hb⟩ | ⟨hc, hb⟩)
      · rw [← rowLabel_not, ← hc, row_eq_iff] at hb
        exact ⟨hb, Or.inl hc⟩
      · rw [← row_forward h, ← hc, row_eq_iff] at hb
        exact ⟨hb, Or.inr (Or.inl hc)⟩
      · rw [← row_forward h, ← hc, row_eq_iff] at hb
        exact ⟨by simp [hb], Or.inr (Or.inr (by simp [hc]))⟩
    · rintro ⟨hb, hc | hc | hc⟩
      · exact Or.inl ⟨hc, by rw [hb, hc, rowLabel_not]⟩
      · exact Or.inr (Or.inl ⟨hc, by rw [hb, hc, row_forward h]⟩)
      · have hc' : u.1 = next v.1 := by simp [hc]
        have hb' : u.2 = !v.2 := by simp [hb]
        exact Or.inr (Or.inr ⟨hc', by rw [hb', hc', row_forward h]⟩)

omit [NeZero n] in
private theorem mapped_survivors_bijOn {G H : SimpleGraph (Vertex n)} (e : G ≃g H)
    (d : Finset (Vertex n)) :
    Set.BijOn e {v | v ∉ d} {v | v ∉ d.map e.toEquiv.toEmbedding} := by
  have hm (v : Vertex n) : e v ∈ d.map e.toEquiv.toEmbedding ↔ v ∈ d :=
    Finset.mem_map' e.toEquiv.toEmbedding
  refine ⟨fun v hv => fun h => hv ((hm v).mp h), e.injective.injOn, ?_⟩
  intro w hw
  refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
  intro hd
  exact hw (by simpa using (hm (e.symm w)).mpr hd)

omit [NeZero n] in
/-- Relabeling commutes with the literal cut complex, including the
disconnectedness condition on the induced surviving graph. -/
theorem map_mem_tripleCut_iff {G H : SimpleGraph (Vertex n)} (e : G ≃g H)
    (s : Finset (Vertex n)) :
    s.map e.toEquiv.toEmbedding ∈ tripleCut H ↔ s ∈ tripleCut G := by
  have forward {G' H' : SimpleGraph (Vertex n)} (f : G' ≃g H') (t : Finset (Vertex n))
      (ht : t ∈ tripleCut G') : t.map f.toEquiv.toEmbedding ∈ tripleCut H' := by
    obtain ⟨ht, d, hd, hdis, hsub⟩ := ht
    have f' := f.induce (mapped_survivors_bijOn f d)
    refine ⟨ht.map, d.map f.toEquiv.toEmbedding, by simpa using hd, ?_,
      Finset.map_subset_map.mpr hsub⟩
    intro hc
    apply hdis
    intro a b
    exact f'.reachable_iff.mp (hc (f' a) (f' b))
  refine ⟨fun h => ?_, forward e s⟩
  have hr := forward e.symm (s.map e.toEquiv.toEmbedding) h
  simpa [Finset.map_map] using hr

/-- The paper's cut complex in its physical rail-row coordinates. -/
def sourceCut (n : ℕ) (hn : 5 ≤ n) (twisted : Bool) :
    PreAbstractSimplicialComplex (Vertex n) :=
  letI : NeZero n := ⟨by omega⟩
  tripleCut (rowGraph n twisted (by omega))

end BipartiteLadder
