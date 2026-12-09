/- GID: D5/S3/Geometry/AngularReadouts/ExactOneJointChordCircuit
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneJointChordCircuit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomially many compatible matching choices suffice for nonuniform rational VP. Selecting local vertices gives a sufficient condition from their degree product and the residual cycle rank. -/
import D5.S3.Geometry.AngularReadouts.ExactOneJointChordDensity
import D5.S3.Geometry.AngularReadouts.ExactOneChordCircuit
import D5.S3.Geometry.AngularReadouts.ExactOneChordDensitySharp

namespace D5.S3.Geometry.AngularReadouts.ExactOneJointChordCircuit
open ExactOneJointChordDensity ExactOneChordParity ExactOneMatchingChordCode ExactOneMatchingSupport
open ExactOneMatchingWeights ExactOneMatchingEdges SignedMatchingIsolation Finset MvPolynomial
set_option autoImplicit false
variable {n : ℕ}

theorem size {V : Type} (E : Edges n) (A : Matrix (Fin n) (Fin n) (MvPolynomial V ℚ))
    (s : ℕ) (input : ∀ i j, Nc.CSize (A i j) s 1) :
    Nc.CSize (total E A) (Nat.card {q : Perm n // Supported E q}*(n*(s+1)+2)+1) n := by
  classical
  let := supportedType E
  rw [terms]
  have term (q : {q : Perm n // Supported E q}) :
      Nc.CSize (∏ j, A (q.val j) j) (n*(s+1)+1) n := by
    simpa using Nc.CSize.prod univ (fun j _ => input (q.val j) j)
  simpa [Nat.card_eq_fintype_card,Nat.add_assoc] using Nc.CSize.sum univ (fun q _ => term q)

/-- The circuit description may depend on the mask and the rational constants at each order. -/
theorem member_of_count (E : ∀ n, Edges n) (a : ∀ n, Matrix (Fin n) (Fin n) ℚ) (c : ℕ)
    (bound : ∀ n, Nat.card {q : Perm n // Supported (E n) q}≤(n+1)^c) :
    ExactOneComponentVP.family E a ∈ Statement.VP ℚ := by
  let d := 2*c+16*2^c+16
  refine ⟨d,?_⟩
  intro n
  have varBound : n^2≤n^d+d := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [d]
    · exact (Nat.pow_le_pow_right hn (show 2≤d by dsimp [d]; omega)).trans (Nat.le_add_right _ _)
  refine ⟨?_,?_⟩
  · change Fintype.card (Fin n × Fin n)≤_
    simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using varBound
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) := fun i j => C (a n i j)*X (i,j)
  have h := size (E n) A 3 (fun i j => (Nc.CSize.const _).mul (Nc.CSize.var _))
  exact ⟨h.2.trans ((Nat.le_self_pow (by decide : 2≠0) n).trans varBound),
    h.1.mono (ExactOneChordCircuit.polynomial_budget _ _ _ (bound n))⟩

theorem member (E : ∀ n, Edges n) (a : ∀ n, Matrix (Fin n) (Fin n) ℚ) (c : ℕ)
    (bounded : ∀ n (p : Perm n), Supported (E n) p →
      ∃ (k : ℕ) (v : Fin k → Vertex n),
        let H := prune (E n) p
        (∏ j, (star H (v j)).card)*2^rank (residual H p v)≤(n+1)^c) :
    ExactOneComponentVP.family E a ∈ Statement.VP ℚ := by
  apply member_of_count E a c
  intro n
  by_cases h : ∃ p, Supported (E n) p
  · obtain ⟨p,hp⟩ := h
    obtain ⟨_,v,small⟩ := bounded n p hp
    have good := supported_prune (E n) p hp
    rw [←Nat.card_congr (Equiv.subtypeEquivRight good)]
    exact (residual_bound _ p ((good p).mpr hp) v).trans small
  · let : IsEmpty {q : Perm n // Supported (E n) q} := ⟨fun q => h ⟨q.val,q.property⟩⟩
    simp

/-- A family in VP whose used support has cycle rank n−1 in every positive order. -/
def hubMask : (n : ℕ) → Edges n
  | 0 => fun _ _ => false
  | _+1 => ExactOneChordDensitySharp.mask 0

theorem hub_member (a : ∀ n, Matrix (Fin n) (Fin n) ℚ) :
    ExactOneComponentVP.family hubMask a ∈ Statement.VP ℚ := by
  apply member_of_count _ a 1
  intro n
  cases n with
  | zero => exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  | succ n =>
    change Nat.card {q : Perm (n+1) // Supported (ExactOneChordDensitySharp.mask 0) q}≤_
    rw [ExactOneChordDensitySharp.count,pow_one]
    omega

end D5.S3.Geometry.AngularReadouts.ExactOneJointChordCircuit
