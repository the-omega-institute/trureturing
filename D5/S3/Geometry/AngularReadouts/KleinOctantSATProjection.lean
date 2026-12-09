/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One rational grid polynomial per input length projects to the supported assignment enumerator of every dense CNF with at most that many clauses and that many slots. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRootWeights
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATProjection
set_option autoImplicit false

open MvPolynomial KleinOctantMixedClausePairs KleinOctantSATRootWeights KleinOctantSATPadding
open KleinOctantCompiledCertificates KleinOctantUnrestrictedSum KleinOctantFullClauseSum
open KleinOctantClauseLayout KleinOctantClausePinTable KleinOctantClauseBits KleinOctantThirdsLink
variable {c n : ℕ}

abbrev Address (n : ℕ) :=
  Fin (n+n*2+1) × Fin 107 × Fin (width (n+n*2) (n*2+1)) × Bool

noncomputable def gridPoly (n : ℕ) : MvPolynomial (Address n) ℚ :=
  KleinOctantUnrestrictedSum.eval (m:=n+n*2) (n:=n*2+1) fun i j h v => X (i,j,h,v)

noncomputable def enumerator (f : Matrix c n) : MvPolynomial (Used f × Bool) ℚ := by
  letI : Fintype (Supported f) := Fintype.ofFinite _
  exact ∑ x : Supported f, ∏ j, X (j,x.val j)

/-- Additional clauses are tautologies. The old support determines all projected variables. -/
def pad (f : Matrix c n) : Matrix n n := fun r j v =>
  if h : r.val<c then f ⟨r.val,h⟩ j v else true

theorem models_pad (f : Matrix c n) (bound : c≤n) (x : Fin n → Bool) :
    models (pad f) x ↔ models f x := by
  constructor
  · intro h r
    have := h (r.castLE bound)
    simpa [pad,r.isLt] using this
  · intro h r
    by_cases hr : r.val<c
    · obtain ⟨j,ok⟩ := h ⟨r.val,hr⟩
      exact ⟨j,by simpa [pad,hr] using ok⟩
    · exact ⟨r,by simp [pad,hr]⟩

private theorem padded_eval {R : Type*} [CommSemiring R] (f : Matrix c n) (bound : c≤n)
    (W : Fin n → Bool → R) : evaluate (pad f) W=evaluate f W := by
  classical
  let : Fintype (Models (pad f)) := Fintype.ofFinite _
  let : Fintype (Models f) := Fintype.ofFinite _
  rw [assignment_sum,assignment_sum]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (models_pad f bound)) _ _ (fun _ => rfl)

private local instance {V : Type} : Zero (V ⊕ ℚ) := ⟨.inr 0⟩
private local instance {V : Type} : One (V ⊕ ℚ) := ⟨.inr 1⟩

def substitution (f : Matrix c n) (a : Address n) : (Used f × Bool) ⊕ ℚ := by
  let s := clauseSet (pad f)
  let p := signs n n
  let leaf := pinUnused f (fun j v => Sum.inl (j,v) : Used f → Bool → (Used f × Bool) ⊕ ℚ)
  exact if (∀ r, 0<full (s r)) ∧ KleinOctantDenseClauseVerifier.permission s p a.1 a.2.1 a.2.2.1 (finTwoEquiv.symm a.2.2.2)=true then
    lowWeights _ _ (pairedWeights leaf) a.1 a.2.1 a.2.2.1 a.2.2.2 else .inr 0

theorem substitution_range (f : Matrix c n) (a : Address n) :
    (∃ t, substitution f a=Sum.inl t) ∨ substitution f a=.inr 0 ∨ substitution f a=.inr 1 := by
  rcases a with ⟨i,j,h,v⟩
  cases v <;> simp only [substitution,lowWeights,pairedWeights,pinUnused] <;>
    repeat' split
  all_goals first | exact Or.inl ⟨_,rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

private theorem permission_iff {m t : ℕ} (s : KleinOctantClauseReduction.Clauses m t) (p : Fin (m+1) → Bool)
    (i j h) (v : Bool) : KleinOctantDenseClauseVerifier.permission s p i j h (finTwoEquiv.symm v)=true ↔
    permits s p i j h.val v := by
  simp only [KleinOctantDenseClauseVerifier.permission,decide_eq_true_eq]
  cases v <;> rfl

private theorem root_leaf (f : Matrix c n) (a : Address n) :
    OmegaMatching.leaf (lowWeights _ _ (pairedWeights (pinUnused f
      (fun j v => Sum.inl (j,v) : Used f → Bool → (Used f × Bool) ⊕ ℚ)))
      a.1 a.2.1 a.2.2.1 a.2.2.2)=
    lowWeights _ _ (pairedWeights (pinUnused f (fun j v => X (j,v))))
      a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  rcases a with ⟨i,j,h,v⟩
  simp only [lowWeights]
  split
  · split
    · unfold pairedWeights
      split
      · unfold pinUnused
        split
        · rfl
        · cases v
          · rfl
          · exact map_zero (C (σ:=Used f × Bool) (R:=ℚ))
      · rfl
    · rfl
  · rfl

private theorem map_grid (n : ℕ) {V : Type} (ρ : Address n → V ⊕ ℚ) :
    bind₁ (OmegaMatching.leaf ∘ ρ) (gridPoly n)=KleinOctantUnrestrictedSum.eval
      (m:=n+n*2) (n:=n*2+1) (fun i j h v => OmegaMatching.leaf (ρ (i,j,h,v))) := by
  classical
  rw [gridPoly,expansion,expansion]
  simp [term,map_sum,map_prod,Function.comp_apply]

private theorem zero_grid (n : ℕ) {V : Type} :
    KleinOctantUnrestrictedSum.eval (m:=n+n*2) (n:=n*2+1)
      (fun _ _ _ _ => (0 : MvPolynomial V ℚ))=0 := by
  classical
  rw [expansion]
  apply Finset.sum_eq_zero
  intro a _
  unfold term
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n+n*2+1)))
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 107))
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0,by unfold width; omega⟩ : Fin (width (n+n*2) (n*2+1)))) rfl

theorem project (f : Matrix c n) (bound : c≤n) :
    bind₁ (OmegaMatching.leaf ∘ substitution f) (gridPoly n)=enumerator f := by
  classical
  let s := clauseSet (pad f)
  let p := signs n n
  let W := pinUnused f (fun j v => X (R:=ℚ) (j,v))
  have mapped : bind₁ (OmegaMatching.leaf ∘ substitution f) (gridPoly n)=evaluate (pad f) W := by
    rw [map_grid]
    by_cases ne : ∀ r, 0<full (s r)
    · rw [evaluate,ite_eq_left ne]
      congr 1
      funext i j h v
      by_cases ok : permits s p i j h.val v
      · dsimp only [s,p] at ok ne
        simpa [substitution,permission_iff,ne,ok,maskWeight,W] using root_leaf f (i,j,h,v)
      · dsimp only [s,p] at ok ne
        simp [substitution,permission_iff,maskWeight,ne,ok,OmegaMatching.leaf]
    · rw [evaluate,ite_eq_right ne]
      convert zero_grid n using 2
      funext i j h v
      simp [substitution,s,ne,OmegaMatching.leaf]
  exact mapped.trans ((padded_eval f bound W).trans (normalized f _))

theorem computes (f : Matrix c n) (bound : c≤n) (s : ℕ) (h : Statement.Computes (gridPoly n) s) :
    Statement.Computes (enumerator f) s :=
  project f bound ▸ OmegaMatching.computes_project (substitution f) h


end D5.S3.Geometry.AngularReadouts.KleinOctantSATProjection
