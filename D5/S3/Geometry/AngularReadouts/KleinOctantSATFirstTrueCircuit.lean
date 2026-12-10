/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Division-free circuits for the paired face polynomial yield circuits for the symbolic CNF model sum by affine substitutions at the block-count nodes and one rational linear combination. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueInterpolation
import D5.S3.Combinatorics.AlgebraicComplexity.Nc.PermValiant

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCircuit
open Complexity.SAT MvPolynomial Finset
open KleinOctantSATFirstTrueTable KleinOctantSATFirstTrueCoefficient
open KleinOctantSATFirstTrueInterpolation KleinOctantSATClauseFreeVariables
open KleinOctantSATFirstTrueBijection (Sat)
open scoped Classical
set_option autoImplicit false
variable (f : CNF)

abbrev Label := Var f × Bool
noncomputable def pinned := face f (fun i => (X i : MvPolynomial (Index f) ℚ))
noncomputable def modelSum : MvPolynomial (Label f) ℚ := ∑ a : Sat f, ∏ v, X (v,a.val v)
private noncomputable def entry (z : ℚ) (i : Index f) : MvPolynomial (Label f) ℚ :=
  localWeight f (fun v b => X (v,b)) i * C z

private theorem affine (z : ℚ) (i : Index f) : Nc.IsAffine (entry f z i) := by
  unfold entry localWeight
  rcases (number f).symm i with ⟨v,b⟩ | j
  · exact Or.inr ⟨(v,b),z,0,by simp [KleinOctantSATFirstTrueWeights.weight,mul_comm]⟩
  · exact Or.inl ⟨z,by simp [KleinOctantSATFirstTrueWeights.weight]⟩

private theorem sample (z : ℚ) :
    MvPolynomial.aeval (entry f z) (pinned f) = face f (entry f z) := by
  simp only [pinned,KleinOctantSATFirstTrueCoefficient.expand,map_sum,map_prod,apply_ite,aeval_X,map_one]

theorem pinned_cost {s : ℕ} (h : Statement.Computes (pinned f) s) :
    Statement.Computes (modelSum f) ((quota f+1)*(5*s+3)+1) := by
  let term (j : Fin (quota f+1)) := C (multiplier j) * face f (entry f j.val)
  have each (j : Fin (quota f+1)) : Nc.Computes (term j) (5*s+2) := by
    have hp : Nc.Computes (pinned f) s := h
    have hs := hp.aeval (entry f j.val) (affine f j.val)
    rw [sample] at hs
    exact ((Nc.CSize.const (X:=Label f) (multiplier j)).1.join hs (Or.inr rfl)).mono (by omega)
  have eq : modelSum f = ∑ j, term j := by
    simp only [modelSum,term]
    exact readout f (fun v b => (X (v,b) : MvPolynomial (Label f) ℚ))
  rw [eq]
  have bounded (j : Fin (quota f+1)) : Nc.CSize (term j) (5*s+2) (univ.sup fun i => (term i).totalDegree) :=
    ⟨each j,le_sup (f:=fun i => (term i).totalDegree) (mem_univ j)⟩
  change Nc.Computes _ _
  simpa only [card_univ,Fintype.card_fin,Nat.add_assoc] using (Nc.CSize.sum univ (fun j _ => bounded j)).1

private theorem indeterminate_projection {V E : Type} [Fintype V] [Fintype E] (d : E → V × V)
    (F : Fintype {b : V → Bool // KleinOctantSATPathIndependentEncoding.Independent d b})
    {s : ℕ} (h : Statement.Computes (KleinOctantSATPathGraphCircuit.P d) s) :
    Statement.Computes (∑ a ∈ @univ _ F, ∏ v, if a.val v then (X v : MvPolynomial V ℚ) else 1) s := by
  rw [Subsingleton.elim F (Subtype.fintype (KleinOctantSATPathIndependentEncoding.Independent d))]
  exact KleinOctantSATPathGraphCircuit.same_budget d (fun i : V => Sum.inl i) h

theorem from_face {s : ℕ} (h : Statement.Computes
    (KleinOctantSATPathGraphCircuit.P (KleinOctantSATPathGraphFiles.endpoints (table f))) s) :
    Statement.Computes (modelSum f) ((quota f+1)*(5*s+3)+1) := by
  apply pinned_cost
  rw [pinned,KleinOctantSATFirstTrueCoefficient.expand]
  exact indeterminate_projection (KleinOctantSATPathGraphFiles.endpoints (table f)) _ h

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueCircuit
