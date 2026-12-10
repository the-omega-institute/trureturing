/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisConnectedBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisConnectedBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bound the number of opposite-corner unions by the squared number of oriented edges and give a linear division-free rational circuit for variable-or-constant weights on one covered connected table. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedWeights
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedBounds
open Finset MvPolynomial Nc KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisOppositeClasses KleinOctantSATAxisConnectedWeights
set_option autoImplicit false

private theorem length_bound {A B : Type} (f : A → List B) (k : ℕ) (h : ∀ x,(f x).length≤k) (xs : List A) :
    (xs.flatMap f).length≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h x
    omega

theorem equation_bound (T : Table 3) : (equations T).length≤(6*T.rows)^2 := by
  let es := (List.ofFn T.atIndex).flatMap views
  have card : es.length≤6*T.rows := by
    simpa [es,Nat.mul_comm] using length_bound views 6 (fun _ => Nat.le_refl 6) (List.ofFn T.atIndex)
  unfold equations
  refine (length_bound _ es.length ?_ es).trans ?_
  · intro e
    rw [List.length_map]
    exact List.length_filter_le ..
  · simpa only [pow_two] using Nat.mul_le_mul card card

theorem file_union_visits (T : Table 3) :
    (equations T).length*T.vertices ≤ 36*(file T).length^3 := by
  have rows_le : T.rows≤(file T).length := by have := (file_bounds T).1; omega
  have vertices_le : T.vertices≤(file T).length := by have := (file_bounds T).1; omega
  have b := (equation_bound T).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 rows_le) 2)
  exact (Nat.mul_le_mul b vertices_le).trans_eq (by ring)

variable {X : Type}
private theorem term_cost {n : ℕ} (w : Fin n → X ⊕ ℚ) :
    Computes (∏ v,OmegaMatching.leaf (w v)) (2*n+1) := by
  classical
  have go (s : Finset (Fin n)) : Computes (∏ v ∈ s,OmegaMatching.leaf (w v)) (2*s.card+1) := by
    induction s using Finset.induction_on with
    | empty => simpa using (CSize.const (X:=X) (1:ℚ)).1
    | insert v s hv ih =>
      have leaf : Computes (OmegaMatching.leaf (w v)) 1 := by
        cases w v with
        | inl x => exact (CSize.var x).1
        | inr q => exact (CSize.const q).1
      rw [prod_insert hv,card_insert_of_notMem hv]
      exact (leaf.join ih (Or.inr rfl)).mono (by omega)
  simpa using go univ

/-- Gate bound for the solver's six-term expression, including its zero output. -/
theorem gates (T : Table 3) (seed : Fin T.rows) (w : Fin T.vertices → Axis → X ⊕ ℚ) :
    Computes (evaluate T seed (fun v a => OmegaMatching.leaf (w v a))) (12*T.vertices+13) := by
  classical
  cases h : KleinOctantSATAxisConnectedSolver.solveFrom T seed with
  | none =>
    simp only [evaluate,h]
    simpa only [map_zero] using (CSize.const (X:=X) (0:ℚ)).1.mono (show 1≤12*T.vertices+13 by omega)
  | some b =>
    simp only [evaluate,h]
    let term (σ : Equiv.Perm Axis) := ∏ v,OmegaMatching.leaf (w v (σ (b[v])))
    have each (σ : Equiv.Perm Axis) : CSize (term σ) (2*T.vertices+1) (univ.sup fun τ => (term τ).totalDegree) :=
      ⟨term_cost _,le_sup (f:=fun τ => (term τ).totalDegree) (mem_univ σ)⟩
    have cost := (CSize.sum univ (fun σ _ => each σ)).1
    apply cost.mono
    simp [Axis,Fintype.card_perm,Nat.factorial]
    omega

open scoped Classical in
theorem witness_gates (T : Table 3) (seed : Fin T.rows)
    (conn : ∀ t,Relation.ReflTransGen (Touch T.atIndex) seed t) (cover : ∀ v,∃ t i,T.atIndex t i=v)
    (w : Fin T.vertices → Axis → X ⊕ ℚ) :
    Computes (∑ a : Solution T.atIndex, ∏ v,OmegaMatching.leaf (w v (a.val v))) (12*T.vertices+13) := by
  rw [←evaluate_eq T seed conn cover (fun v i => OmegaMatching.leaf (w v i))]
  exact gates ..

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisConnectedBounds
