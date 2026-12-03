/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiMatrixTreeLower
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiMatrixTreeLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/StatisticalMechanics/Sandpiles/GaoLiEarlierParents]
   utility: none
   digest: The matrix-tree determinant bounds the number of earlier-parent assignments. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiEarlierParents

open scoped BigOperators Matrix
open Finset Matrix
open D5.S3.Combinatorics.Graph.DirectedAllMinorsMatrixTree
open GaoLiStrongPath

namespace GaoLiStrongPath

set_option maxHeartbeats 350000 in
/-- The product of the available earlier-parent choices bounds a principal
Laplacian minor from below. -/
theorem det_ge_earlierAssignments {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (root : Fin N) (L : Matrix (Fin N) (Fin N) ℤ)
    (hcol : ∀ j, ∑ i, L i j = 0)
    (hoff : ∀ a b, a ≠ b → L a b = if G.Adj a b then -1 else 0) :
    (Nat.card (EarlierAssignment root G) : ℤ) ≤
      (L.submatrix (Subtype.val : {v : Fin N // v ≠ root} → Fin N) Subtype.val).det := by
  classical
  let R : Finset (Fin N) := {root}
  have hR : R.card = 1 := by simp [R]
  obtain ⟨matching, _, hdet⟩ :=
    directed_all_minors_matrix_tree L R R hR hR (by decide) hcol
  let row := Rᶜ.orderEmbOfFin (k := N - 1) (by simp [Finset.card_compl, hR])
  let E : Fin (N - 1) ≃ {v : Fin N // v ≠ root} :=
    (Rᶜ.orderIsoOfFin (by simp [Finset.card_compl, hR])).toEquiv.trans
      (Equiv.subtypeEquivRight (by intro x; simp [R]))
  have hrow : ∀ x, row x = (E x).val := by
    intro x
    simp [row, E, Finset.coe_orderIsoOfFin_apply]
  have hreduce : (L.submatrix row row).det =
      (L.submatrix (Subtype.val : {v : Fin N // v ≠ root} → Fin N) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self E]
    congr 1
  simp only [Int.cast_id] at hdet
  rw [← hreduce, hdet]
  let Forest : Type := {F : Finset (Fin N × Fin N) //
      (∀ e ∈ F, e.1 ≠ e.2) ∧
      (SimpleGraph.fromRel (fun x y => (x, y) ∈ F)).IsAcyclic ∧
      (∀ v, ∃! u, u ∈ R ∧ (SimpleGraph.fromRel (fun x y => (x, y) ∈ F)).Reachable v u) ∧
      (∀ v, ∃! w, w ∈ R ∧ (SimpleGraph.fromRel (fun x y => (x, y) ∈ F)).Reachable v w) ∧
      (∀ a b, (a, b) ∈ F → ∀ u ∈ R, (SimpleGraph.fromRel (fun x y => (x, y) ∈ F)).Reachable u a →
        (SimpleGraph.fromRel (fun x y => (x, y) ∈ F)).dist u a < (SimpleGraph.fromRel (fun x y => (x, y) ∈ F)).dist u b)}
  let toRooted (F : Forest) : RootedForest root := by
    refine ⟨F.val, F.property.1, F.property.2.1, ?_, ?_⟩
    · intro v
      obtain ⟨u, ⟨hu, hr⟩, _⟩ := F.property.2.2.1 v
      have he : u = root := by simpa [R] using hu
      exact he ▸ hr.symm
    · intro a b he
      obtain ⟨u, ⟨hu, hr⟩, _⟩ := F.property.2.2.1 a
      have heq : u = root := by simpa [R] using hu
      exact F.property.2.2.2.2 a b he root (by simp [R]) (heq ▸ hr.symm)
  let fromRooted (F : RootedForest root) : Forest := by
    refine ⟨F.val, F.property.1, F.property.2.1, ?_, ?_, ?_⟩
    · intro v
      refine ⟨root, ⟨by simp [R], (F.property.2.2.1 v).symm⟩, ?_⟩
      intro w hw
      simpa [R] using hw.1
    · intro v
      refine ⟨root, ⟨by simp [R], (F.property.2.2.1 v).symm⟩, ?_⟩
      intro w hw
      simpa [R] using hw.1
    · intro a b he u hu _
      have heq : u = root := by simpa [R] using hu
      subst u
      exact F.property.2.2.2 a b he
  let supported (F : Forest) : Prop := ∀ e ∈ F.val, G.Adj e.1 e.2
  have hterm (F : Forest) :
      (-1 : ℤ) ^ (N + 1 + (∑ u ∈ R, u.val) + (∑ w ∈ R, w.val)) *
        (Equiv.Perm.sign (matching F) : ℤ) *
        (∏ e ∈ F.val, L e.1 e.2) = if supported F then 1 else 0 := by
    have hsign : matching F = 1 := Subsingleton.elim _ _
    rw [hsign]
    simp only [Equiv.Perm.sign_one, Units.val_one, mul_one]
    by_cases hs : supported F
    · rw [ite_eq_left hs]
      have hp : (∏ e ∈ F.val, L e.1 e.2) = (-1 : ℤ) ^ F.val.card := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro e he
        rw [hoff e.1 e.2 (F.property.1 e he), ite_eq_left (hs e he)]
      have hn := rootedForest_card (toRooted F)
      change F.val.card + 1 = N at hn
      rw [hp, ← pow_add]
      rw [show N + 1 + (∑ u ∈ R, u.val) + (∑ w ∈ R, w.val) + F.val.card =
          2 * (N + (∑ u ∈ R, u.val)) by omega, pow_mul]
      norm_num
    · rw [ite_eq_right hs]
      have hex : ∃ e ∈ F.val, ¬ G.Adj e.1 e.2 := by
        by_contra! h
        exact hs h
      obtain ⟨e, he, hn⟩ := hex
      have hz : L e.1 e.2 = 0 := by rw [hoff e.1 e.2 (F.property.1 e he), ite_eq_right hn]
      rw [Finset.prod_eq_zero he hz, mul_zero]
  -- Use the theorem's enumeration when rewriting its dependent forest sum.
  run_tac Lean.Elab.Tactic.withMainContext do
    let ctx ← Lean.MonadLCtx.getLCtx
    let some decl := ctx.findFromUserName? (Lean.Name.mkSimple "hdet")
      | throwError "missing matrix-tree identity"
    let some sum := decl.type.getAppArgs[2]? | throwError "missing forest sum"
    let some univ := sum.getAppArgs[3]? | throwError "missing forest enumeration"
    let some ft := univ.getAppArgs[1]? | throwError "missing forest Fintype"
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal ← goal.define (Lean.Name.mkSimple "matrixTreeFintype") (← Lean.Meta.inferType ft) ft
    let (_, goal) ← goal.intro1
    Lean.Elab.Tactic.replaceMainGoal [goal]
  rename_i matrixTreeFintype
  let : Fintype Forest := matrixTreeFintype
  have hsum : (∑ F : Forest, (-1 : ℤ) ^
      (N + 1 + (∑ u ∈ R, u.val) + (∑ w ∈ R, w.val)) *
      (Equiv.Perm.sign (matching F) : ℤ) * (∏ e ∈ F.val, L e.1 e.2)) =
      ∑ F : Forest, (if supported F then 1 else 0 : ℤ) :=
    Finset.sum_congr rfl (fun F _ => hterm F)
  rw [hsum]
  let embed (p : EarlierAssignment root G) : {F : Forest // supported F} :=
    ⟨fromRooted (assignmentForest root p), fun e he =>
      (assignmentEdges_le root p e.1 e.2 he).2⟩
  have hinj : Function.Injective embed := by
    intro p q h
    apply assignmentForest_injective root (G := G)
    apply Subtype.ext
    exact congrArg (fun F : {F : Forest // supported F} => F.val.val) h
  have hcard := Nat.card_le_card_of_injective embed hinj
  rw [Nat.card_eq_fintype_card (α := {F : Forest // supported F})] at hcard
  have hcount : (∑ F : Forest, (if supported F then 1 else 0 : ℤ)) =
      (Fintype.card {F : Forest // supported F} : ℤ) := by
    classical
    rw [Finset.sum_boole, Fintype.card_subtype]
  rw [hcount]
  exact_mod_cast hcard

end GaoLiStrongPath
