/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantObservedCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantObservedCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The observed witness polynomial has a division-free arithmetic circuit exponential only in the number of three-way clauses. Projecting one of these polynomials onto a rational permanent forces the same explicit gate budget past the imported permanent lower bound. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantObservedSum
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantObservedCircuit
open KleinOctantMaskedAssignments KleinOctantPartialReadings KleinOctantParityBranches KleinOctantParityFactors
open KleinOctantObservedSum ExactOneRookBlocks Nc Finset MvPolynomial
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m) (T : Trace F)
variable {V : Type} (W : Fin v → Bool → MvPolynomial V ℚ)
attribute [local instance] KleinOctantParityFactors.componentType KleinOctantObservedSum.branches

def branchCost (v s : ℕ) := v*(2*(v*(s+1)+1)+2)+1
def budget (v s q : ℕ) := 3^q*(branchCost v s+1)+1

theorem size_of_excluded (s : ℕ) (pos : 1 ≤ s) (cost : ∀ x d, CSize (W x d) s 1) (p : Plan m) (safe : Excluded F T p) :
    CSize (traceValue F T W) (budget v s (Nat.card (Open p))) v := by
  classical
  have zero := (CSize.const (X:=V) (0:ℚ)).mono pos (Nat.zero_le 1)
  have termCost (b : Branch p) : CSize (term F T p W b) (branchCost v s) v := by
    have boundDegree : (term F T p W b).totalDegree ≤ v := by
      unfold term
      have h (a : Fin v → Bool) : CSize (if residual F T p b a then ∏ x, W x (a x) else 0)
          (v*(s+1)+1) v := by
        split
        · simpa using CSize.prod univ (fun x _ => cost x (a x))
        · simpa using (CSize.const (X:=V) (0:ℚ)).mono (Nat.le_add_left 1 _) (Nat.zero_le v)
      exact (CSize.sum univ (fun a _ => h a)).2
    by_cases src : sources F T
    · by_cases col : Nonempty (Colors F p)
      · let base := col.some
        have sideBound (c : Component F p) (d : Bool) :
            CSize (side F p (literal F T p W b) base c d) (v*(s+1)+1) v := by
          let S := univ.filter (fun x => component F p x=c)
          have sc : S.card ≤ v := (card_le_univ S).trans_eq (Fintype.card_fin v)
          have gate (x : Fin v) : CSize (literal F T p W b x (base.val x ^^ d)) s 1 := by
            unfold literal
            split
            · exact cost ..
            · simpa using zero
          exact (CSize.prod S fun x _ => gate x).mono (by gcongr) (by simpa using sc)
        have count : Fintype.card (Component F p)≤v := by
          simpa using Fintype.card_le_of_surjective (component F p) (fun c => Quotient.exists_rep c)
        refine ⟨?_,boundDegree⟩
        rw [branch_product F T p W b src base]
        apply ((CSize.prod univ fun c _ => (sideBound c true).add (sideBound c false)).1).mono
        simp only [card_univ,branchCost]
        rw [show v*(s+1)+1+(v*(s+1)+1)+1+1=2*(v*(s+1)+1)+2 by ring]
        gcongr
      · rw [impossible F T p W b (Or.inr (not_nonempty_iff.mp col))]
        simpa [branchCost] using (CSize.const (X:=V) (0:ℚ)).mono
          (s' := branchCost v s) (Nat.le_add_left 1 _) (Nat.zero_le v)
    · rw [impossible F T p W b (Or.inl src)]
      simpa [branchCost] using (CSize.const (X:=V) (0:ℚ)).mono
        (s' := branchCost v s) (Nat.le_add_left 1 _) (Nat.zero_le v)
  rw [partition_of_excluded F T p W safe]
  have bc : Fintype.card (Branch p)=3^Nat.card (Open p) := by
    rw [←Nat.card_eq_fintype_card,branch_count]
  simpa only [card_univ,bc,budget] using CSize.sum univ (fun b _ => termCost b)

theorem size (s : ℕ) (pos : 1 ≤ s) (cost : ∀ x d, CSize (W x d) s 1) (p : Plan m) (safe : Sound F T p) :
    CSize (traceValue F T W) (budget v s (Nat.card (Open p))) v :=
  size_of_excluded F T W s pos cost p (Sound.excluded F T safe)

theorem permanent_obstruction : ∃ n₀ : ℕ, ∀ n≥n₀, ∀ {v m : ℕ} (F : Formula v m) (T : Trace F)
    {V : Type} (W : Fin v → Bool → MvPolynomial V ℚ) (σ : V → (Fin n × Fin n) ⊕ ℚ),
    bind₁ (OmegaMatching.leaf ∘ σ) (traceValue F T W)=Statement.perm ℚ n →
    ∀ s, 1 ≤ s → (∀ x d, CSize (W x d) s 1) →
    Statement.Beyond (1/1600^2) n (budget v s (Nat.card (Open (plan F T)))) := by
  obtain ⟨n₀,large⟩ := OmegaMatching.rationalPermanentFixed
  refine ⟨n₀,fun n hn {_ _} F T {_} W σ proj s hs hc => large n hn _ ?_⟩
  rw [←proj]
  exact OmegaMatching.computes_project σ (size F T W s hs hc _ (plan_sound F T)).1

end D5.S3.Geometry.AngularReadouts.KleinOctantObservedCircuit
