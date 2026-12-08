import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61BoundedDegree
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Reg.Support.DependentFamily

/-! Source-bound registration for the bounded-degree endpoint in Mojallal #41886. -/

namespace Reg.D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61BoundedDegree

open _root_.D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61
open _root_.D5.S3.Combinatorics.SpectralGraph.UnequalSpiderPowerZeroForcing
  (SymGraphMatrices matrixNullity maxSymNullity)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

/-- Both observations use the same copy count, including the state at zero. -/
private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output role _ := Bool.rec ℝ ℕ role
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe : ∀ role param, signature.State param → signature.Output role param :=
  fun role _ =>
    Bool.rec (motive := fun i => ℕ → signature.Output i ())
      (fun r => fractionalZeroForcing (ConnectorPath r))
      (fun r => maxSymNullity (ConnectorPath r)) role

private def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ L : ℝ, ∃ r : ℕ, 0 < r ∧ (ConnectorPath r).Connected ∧
    Fintype.card (ConnectorPathVertex r) = 69 * r ∧
    (∀ x : ConnectorPathVertex r, (ConnectorPath r).degree x ≤ 70) ∧
    L < R.readout false () r - (R.readout true () r : ℝ)

private theorem fractional_le_card (r : ℕ) :
    fractionalZeroForcing (ConnectorPath r) ≤ ((69 * r : ℕ) : ℝ) := by
  have hunit : FeasibleWeight (ConnectorPath r) (fun _ => 1) := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    intro F hF
    simpa using (Nat.one_le_cast (α := ℝ)).mpr (Finset.card_pos.mpr hF.1)
  unfold fractionalZeroForcing
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact Finset.sum_nonneg (fun x _ => hw.1 x)
  · exact ⟨fun _ => 1, hunit, by
      simp
      ring⟩

private def intervention (role : Bool) : Realization signature :=
  realize signature
    (fun j param r =>
      if j = role then
        Bool.rec (motive := fun i => signature.Output i param) 0 (69 * r) j
      else actual.readout j param r)
    (fun e => nomatch e)

private theorem intervention_rejected (role : Bool) : ¬ arena.Law (intervention role) := by
  intro law
  obtain ⟨r, _, _, _, _, h⟩ := law 0
  cases role
  · change (0 : ℝ) < 0 - (maxSymNullity (ConnectorPath r) : ℝ) at h
    linarith [Nat.cast_nonneg (α := ℝ) (maxSymNullity (ConnectorPath r))]
  · change (0 : ℝ) < fractionalZeroForcing (ConnectorPath r) - ((69 * r : ℕ) : ℝ) at h
    linarith [fractional_le_card r]

/-- The mixed edge weights sum to zero within each copy. -/
private def connectorWeight (v : V17) : ℝ :=
  if v = 16 then -16 else 1

private theorem connectorWeight_ne_zero (v : V17) : connectorWeight v ≠ 0 := by
  by_cases hv : v = 16 <;> norm_num [connectorWeight, hv]

private theorem connectorWeight_sum : (∑ v : V17, connectorWeight v) = 0 := by
  have h (v : V17) :
      connectorWeight v = 1 + (if v = 16 then (-17 : ℝ) else 0) := by
    by_cases hv : v = 16 <;> norm_num [connectorWeight, hv]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The D blocks use the Laplacian, so each copy indicator lies in the kernel. -/
private def witnessMatrix (r : ℕ) :
    Matrix (ConnectorPathVertex r) (ConnectorPathVertex r) ℝ
  | .inl i, .inl j => if (ConnectorPath r).Adj (.inl i) (.inl j) then 1 else 0
  | .inl i, .inr (j, _, w) => if i = j then connectorWeight w else 0
  | .inr (i, _, v), .inl j => if j = i then connectorWeight v else 0
  | .inr (i, k, v), .inr (j, l, w) => if (i, k) = (j, l) then D.lapMatrix ℝ v w else 0

private theorem copyLaplacian_offDiag {v w : V17} (hne : v ≠ w) :
    D.lapMatrix ℝ v w ≠ 0 ↔ D.Adj v w := by
  change D.degMatrix ℝ v w - D.adjMatrix ℝ v w ≠ 0 ↔ D.Adj v w
  rw [SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hne, SimpleGraph.adjMatrix_apply]
  by_cases h : D.Adj v w <;> simp [h]

private theorem witnessMatrix_allowed (r : ℕ) : witnessMatrix r ∈ SymGraphMatrices (ConnectorPath r) := by
  refine ⟨Matrix.IsSymm.ext ?_, ?_⟩
  · rintro (i | ⟨i, k, v⟩) (j | ⟨j, l, w⟩)
    · by_cases h : (ConnectorPath r).Adj (.inl i) (.inl j)
      · simp [witnessMatrix, h, (ConnectorPath r).adj_symm h]
      · have h' : ¬ (ConnectorPath r).Adj (.inl j) (.inl i) :=
          fun hj => h ((ConnectorPath r).adj_symm hj)
        simp [witnessMatrix, h, h']
    · rfl
    · rfl
    · by_cases h : (i, k) = (j, l)
      · simpa only [witnessMatrix, ite_eq_left h, ite_eq_left h.symm] using
          (D.isSymm_lapMatrix ℝ).apply v w
      · simp only [witnessMatrix, ite_eq_right h, ite_eq_right (Ne.symm h)]
  · rintro (i | ⟨i, k, v⟩) (j | ⟨j, l, w⟩) hne
    · change (if (ConnectorPath r).Adj (.inl i) (.inl j) then (1 : ℝ) else 0) ≠ 0 ↔ _
      by_cases h : (ConnectorPath r).Adj (.inl i) (.inl j) <;> simp [h]
    · change (if i = j then connectorWeight w else 0) ≠ 0 ↔ i = j
      by_cases h : i = j <;> simp [h, connectorWeight_ne_zero]
    · change (if j = i then connectorWeight v else 0) ≠ 0 ↔ j = i
      by_cases h : j = i <;> simp [h, connectorWeight_ne_zero]
    · change (if (i, k) = (j, l) then D.lapMatrix ℝ v w else 0) ≠ 0 ↔
        i = j ∧ k = l ∧ D.Adj v w
      by_cases h : (i, k) = (j, l)
      · have hi : i = j := congrArg Prod.fst h
        have hk : k = l := congrArg Prod.snd h
        subst j
        subst l
        have hvw : v ≠ w := fun hvw => hne (congrArg
          (fun x : V17 => (Sum.inr (i, k, x) : ConnectorPathVertex r)) hvw)
        simpa using copyLaplacian_offDiag hvw
      · have h' : ¬ (i = j ∧ k = l ∧ D.Adj v w) := fun ha => h (Prod.ext ha.1 ha.2.1)
        rw [ite_eq_right h]
        exact iff_of_false (fun hzero => hzero rfl) h'

private def copyIndicator {r : ℕ} (q : Fin r × Fin 4) : ConnectorPathVertex r → ℝ
  | .inl _ => 0
  | .inr (i, k, _) => if q = (i, k) then 1 else 0

private theorem sum_copyIndicator_mul {r : ℕ} (q : Fin r × Fin 4)
    (f : ConnectorPathVertex r → ℝ) :
    (∑ y, f y * copyIndicator q y) = ∑ v : V17, f (.inr (q.1, q.2, v)) := by
  rcases q with ⟨i, k⟩
  rw [Fintype.sum_sum_type]
  simp only [copyIndicator, mul_zero, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single k]
    · simp
    · intro l hl
      simp [Prod.mk.injEq, Ne.symm hl]
  · intro j hj
    simp [Prod.mk.injEq, Ne.symm hj]

private def kernelIndicator {r : ℕ} (q : Fin r × Fin 4) :
    LinearMap.ker (witnessMatrix r).mulVecLin :=
  ⟨copyIndicator q, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext x
    change (∑ y, witnessMatrix r x y * copyIndicator q y) = 0
    rw [sum_copyIndicator_mul]
    rcases q with ⟨j, l⟩
    rcases x with i | ⟨i, k, v⟩
    · by_cases h : i = j
      · simpa only [witnessMatrix, ite_eq_left h] using connectorWeight_sum
      · simp [witnessMatrix, h]
    · by_cases h : (i, k) = (j, l)
      · have hrow := congrFun (D.lapMatrix_mulVec_one_eq_zero ℝ) v
        change (∑ w : V17, D.lapMatrix ℝ v w * (1 : ℝ)) = 0 at hrow
        simpa only [witnessMatrix, ite_eq_left h, mul_one] using hrow
      · simp only [witnessMatrix, ite_eq_right h, Finset.sum_const_zero]⟩

private theorem kernelIndicator_independent (r : ℕ) :
    LinearIndependent ℝ (@kernelIndicator r) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let pivot : ConnectorPathVertex r := .inr (i.1, i.2, 0)
  have hp := congrArg
    (fun v : LinearMap.ker (witnessMatrix r).mulVecLin => (v : ConnectorPathVertex r → ℝ) pivot) hc
  change (↑(∑ j, c j • kernelIndicator j) : ConnectorPathVertex r → ℝ) pivot = 0 at hp
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hp
  have hentry (j : Fin r × Fin 4) :
      c j * (kernelIndicator j : ConnectorPathVertex r → ℝ) pivot = if j = i then c j else 0 := by
    change c j * (if j = i then 1 else 0) = _
    split <;> simp
  simpa only [hentry, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hp

private theorem connectorPath_max_nullity_lower (r : ℕ) :
    4 * r ≤ maxSymNullity (ConnectorPath r) := by
  have hker : 4 * r ≤ matrixNullity (witnessMatrix r) := by
    simpa only [matrixNullity, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using
      (kernelIndicator_independent r).fintype_card_le_finrank
  unfold maxSymNullity
  refine hker.trans (le_csSup ⟨Fintype.card (ConnectorPathVertex r), ?_⟩ ?_)
  · rintro _ ⟨A, _, rfl⟩
    simpa only [matrixNullity, Module.finrank_pi] using
      (Submodule.finrank_le (LinearMap.ker A.mulVecLin))
  · exact ⟨witnessMatrix r, witnessMatrix_allowed r, rfl⟩

def evidence : Registration arena (type_of% connected_bounded_degree_gap_unbounded) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨connected_bounded_degree_gap_unbounded, intervention false, intervention_rejected false⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention i, ?_, rfl, intervention_rejected i⟩
      intro j hj
      funext param r
      simp only [intervention, realize, ite_eq_right hj]
    · intro e
      exact nomatch e
  dependence := by
    intro i
    obtain ⟨r, _, _, _, _, _⟩ := connected_bounded_degree_gap_unbounded 0
    let s := 207 * r + 1
    refine ⟨(), r, s, ?_⟩
    cases i
    · change fractionalZeroForcing (ConnectorPath r) ≠ fractionalZeroForcing (ConnectorPath s)
      have hz := fractional_le_card r
      have hs := connectorPath_fractional_lower s
      have hlarge : (69 : ℝ) * (r : ℝ) < (s : ℝ) / 3 := by
        dsimp only [s]
        push_cast
        linarith
      push_cast at hz
      exact (show fractionalZeroForcing (ConnectorPath r) <
          fractionalZeroForcing (ConnectorPath s) by
        linarith [Nat.cast_nonneg (α := ℝ) s]).ne
    · change maxSymNullity (ConnectorPath r) ≠ maxSymNullity (ConnectorPath s)
      have hrank := connectorPath_max_nullity_upper r
      have hker := connectorPath_max_nullity_lower s
      have hlarge : 13 * r < 4 * s := by
        dsimp only [s]
        omega
      exact (lt_of_le_of_lt hrank (lt_of_lt_of_le hlarge hker)).ne

/-- The two raw selectors descend through the same existential lambda and all
four conjunction tails. The second selects the natural value inside its cast. -/
def connectedBoundedDegreeGapRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@connected_bounded_degree_gap_unbounded) (Realization signature) ℕ Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61.connected_bounded_degree_gap_unbounded.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61BoundedDegree.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61BoundedDegree
    definition := none
    coordinates := #[]
    readouts := #[
      { path := #["body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false },
      { path := #["body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61BoundedDegree
