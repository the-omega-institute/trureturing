/- GID: D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/GridBridge
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/GridBridge
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Row-list bond sums for the literal king grid. -/

/-
admission_basis: open-problem-resolution (#30655; Proved)
escape_witness: none (consumed helpers of the settlement on the live path of HardinA229753.result)
defects_rows: proof_shape=content; consumers=literal_bridge
hda_transpose_defects: proof_shape=content; consumers=HardinA229641Strip.result
literal_bridge: proof_shape=content; consumers=HardinA229753.result
-/

import D5.S3.StatisticalMechanics.Potts.KingDefects.KingGrid
import D5.S3.StatisticalMechanics.Potts.KingDefects.KingTwoGrid
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer

/-! Row-list costs split into horizontal and between-row sums. -/
open scoped BigOperators
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.GridBridge
open D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer

theorem defects_rows {q k : ℕ} (H V : Finset (Fin k × Fin k)) (n : ℕ)
    (f : Fin (n + 1) → Row q k) :
    defects H V (List.ofFn f) =
      (∑ i, bondDefects H (f i) (f i)) +
      ∑ i : Fin n, bondDefects V (f i.castSucc) (f i.succ) := by
  induction n with
  | zero => simp [List.ofFn_succ, defects, tailDefects]
  | succ n ih =>
    have h := ih (Fin.tail f)
    rw [List.ofFn_succ] at h
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [defects, tailDefects] at h ⊢
    simp only [Fin.tail, Fin.sum_univ_succ, Fin.succ_zero_eq_one,
      Fin.castSucc_zero, Fin.succ_castSucc] at h ⊢
    omega

set_option backward.isDefEq.respectTransparency false in
theorem literal_bridge {k : ℕ} (H V : Finset (Fin k × Fin k))
    (hH : ∀ r : Row 4 k, bondDefects H r r =
      ∑ j : Fin (k-1), if r (KingGrid.lo j) = r (KingGrid.hi j) then 1 else 0)
    (hV : ∀ r t : Row 4 k, bondDefects V r t =
      (∑ j, if r j = t j then 1 else 0) +
      (∑ j : Fin (k-1), if r (KingGrid.lo j) = t (KingGrid.hi j) then 1 else 0) +
      ∑ j : Fin (k-1), if r (KingGrid.hi j) = t (KingGrid.lo j) then 1 else 0)
    (n : ℕ) : literalCount (q := 4) H V 2 (n+1) = KingTwoGrid.L (n+1) k := by
  classical
  have hs (g : Fin (n+1) → Fin (n+1) → ℕ) :
      (∑ i : Fin (n+1-1), g (KingGrid.lo i) (KingGrid.hi i)) =
      ∑ i : Fin n, g i.castSucc i.succ := by
    let E : Fin (n+1-1) ≃ Fin n := finCongr (by omega)
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have hc (f : KingGrid.Cell (n+1) k → Fin 4) :
      defects H V (List.ofFn fun i j => f (i,j)) =
        (Finset.univ.filter fun e : KingGrid.Edge (n+1) k => KingGrid.mono f e).card := by
    rw [defects_rows]
    simp_rw [hH, hV]
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, KingGrid.sum_edges]
    dsimp only [KingGrid.mono, KingGrid.end0, KingGrid.end1]
    simp only [Finset.sum_add_distrib]
    rw [hs (fun x y => ∑ j, if f (x,j) = f (y,j) then 1 else 0),
      hs (fun x y => ∑ j : Fin (k-1),
        if f (x,KingGrid.lo j) = f (y,KingGrid.hi j) then 1 else 0),
      hs (fun x y => ∑ j : Fin (k-1),
        if f (x,KingGrid.hi j) = f (y,KingGrid.lo j) then 1 else 0)]
    simp only [add_assoc]
  unfold literalCount KingTwoGrid.L
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hc]
  rfl

/-- Swapping the scan direction transports horizontal bonds to equal-row cut bonds and interchanges the two diagonals. -/
theorem hda_transpose_defects {q n m : ℕ}
    (A : Fin (n + 1) × Fin (m + 1) → Fin q) :
    defects (Finset.univ.filter fun e => e.2.val = e.1.val + 1)
        (Finset.univ.filter fun e => e.2.val = e.1.val + 1 ∨ e.1.val = e.2.val + 1)
        (List.ofFn fun i j => A (i, j)) =
      defects ∅ (Finset.univ.diag ∪
        Finset.univ.filter fun e => e.2.val = e.1.val + 1 ∨ e.1.val = e.2.val + 1)
        (List.ofFn fun j i => A (i, j)) := by
  let forward (k : ℕ) : Fin k ↪ Fin (k + 1) × Fin (k + 1) :=
    ⟨fun i => (i.castSucc, i.succ), fun _ _ h => Fin.castSucc_injective _ (congrArg Prod.fst h)⟩
  let backward (k : ℕ) : Fin k ↪ Fin (k + 1) × Fin (k + 1) :=
    (forward k).trans (Equiv.prodComm _ _).toEmbedding
  have mem_forward {k : ℕ} (e : Fin (k + 1) × Fin (k + 1)) :
      e ∈ Finset.univ.map (forward k) ↔ e.2.val = e.1.val + 1 := by
    obtain ⟨x, y⟩ := e
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change (∃ i : Fin k, (i.castSucc, i.succ) = (x, y)) ↔ y.val = x.val + 1
    constructor
    · rintro ⟨i, h⟩
      cases h
      rfl
    · intro h
      have hy : x.val + 1 < k + 1 := h ▸ y.isLt
      have hx : x.val < k := Nat.lt_of_succ_lt_succ hy
      exact ⟨x.castLT hx, Prod.ext (Fin.castSucc_castLT x hx) (Fin.ext h.symm)⟩
  have mem_backward {k : ℕ} (e : Fin (k + 1) × Fin (k + 1)) :
      e ∈ Finset.univ.map (backward k) ↔ e.1.val = e.2.val + 1 := by
    change e ∈ Finset.univ.map ((forward k).trans (Equiv.prodComm _ _).toEmbedding) ↔ _
    rw [← Finset.map_map, Finset.mem_map_equiv]
    exact mem_forward e.swap
  have horizontal : (Finset.univ.filter fun e : Fin (m + 1) × Fin (m + 1) =>
      e.2.val = e.1.val + 1) = Finset.univ.map (forward m) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_forward]
  have diagonals (k : ℕ) : (Finset.univ.filter fun e : Fin (k + 1) × Fin (k + 1) =>
      e.2.val = e.1.val + 1 ∨ e.1.val = e.2.val + 1) =
      Finset.univ.map (forward k) ∪ Finset.univ.map (backward k) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      mem_forward, mem_backward]
  have diagonals_disjoint (k : ℕ) :
      Disjoint (Finset.univ.map (forward k)) (Finset.univ.map (backward k)) := by
    rw [Finset.disjoint_left]
    intro e hf hb
    have h₁ := (mem_forward e).mp hf
    have h₂ := (mem_backward e).mp hb
    omega
  have count_union {k : ℕ} {E F : Finset (Fin k × Fin k)} (h : Disjoint E F)
      (r t : Fin k → Fin q) :
      bondDefects (E ∪ F) r t = bondDefects E r t + bondDefects F r t := by
    simp only [bondDefects, Finset.card_filter]
    exact Finset.sum_union h
  have count_map {k l : ℕ} (e : Fin l ↪ Fin k × Fin k) (r t : Fin k → Fin q) :
      bondDefects (Finset.univ.map e) r t =
        ∑ i, if r (e i).1 = t (e i).2 then 1 else 0 := by
    rw [bondDefects, Finset.card_filter, Finset.sum_map]
  have hl : Disjoint (Finset.univ.diag : Finset (Fin (n + 1) × Fin (n + 1)))
      (Finset.univ.map (forward n) ∪ Finset.univ.map (backward n)) := by
    apply (Finset.disjoint_diag_offDiag (s := Finset.univ)).mono_right
    intro e he
    simp only [Finset.mem_union, mem_forward, mem_backward] at he
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun eq => by
      rcases e with ⟨x, y⟩
      change x = y at eq
      subst y
      simp at he⟩
  rw [defects_rows _ _ n, defects_rows _ _ m, horizontal, diagonals m, diagonals n]
  have no_horizontal {k : ℕ} (r : Fin k → Fin q) : bondDefects ∅ r r = 0 := by
    simp [bondDefects]
  simp_rw [no_horizontal, count_union (diagonals_disjoint m), count_union hl,
    count_union (diagonals_disjoint n),
    Finset.diag, count_map]
  dsimp only [forward, backward, Function.diag, Function.Embedding.coeFn_mk]
  simp only [Finset.sum_const_zero, zero_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (n + 1)))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),
    Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  have antidiagonal :
      (∑ j : Fin m, ∑ i : Fin n,
        if A (i.castSucc, j.succ) = A (i.succ, j.castSucc) then (1 : ℕ) else 0) =
      ∑ j : Fin m, ∑ i : Fin n,
        if A (i.succ, j.castSucc) = A (i.castSucc, j.succ) then 1 else 0 := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact ite_cond_congr (propext eq_comm)
  exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl antidiagonal)

end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.GridBridge
