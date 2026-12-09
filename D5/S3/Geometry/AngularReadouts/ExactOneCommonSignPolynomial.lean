/- GID: D5/S3/Geometry/AngularReadouts/ExactOneCommonSignPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneCommonSignPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A locally certified common-sign family equals the unsigned masked permanent times one global sign, as a polynomial identity over any commutative ring. The certified all-positive family includes the full generic rational permanent. -/
import D5.S3.Geometry.AngularReadouts.ExactOneCommonSignCertificate

namespace D5.S3.Geometry.AngularReadouts.ExactOneCommonSignPolynomial
open ExactOneCommonSignCertificate ExactOneSignedCancellation ExactOneMatchingSupport ExactOneMatchingWeights
open SignedMatchingIsolation MvPolynomial
set_option autoImplicit false

theorem same_coefficient {n : ℕ} {E neg : Edges n} (h : ¬Mixed E neg) {p q : Perm n}
    (hp : Supported E p) (hq : Supported E q) : coefficient E neg p=coefficient E neg q := by
  have signs (r : Perm n) (ok : Supported E r) : coefficient E neg r=1 ∨ coefficient E neg r= -1 := by
    have bounds := abs_le.mp (unit_bound E neg r)
    have nz := (supported_iff E neg r).mpr ok
    omega
  rcases signs p hp with a|a <;> rcases signs q hq with b|b
  · exact a.trans b.symm
  · exact False.elim (h ⟨⟨p,a⟩,q,b⟩)
  · exact False.elim (h ⟨⟨q,b⟩,p,a⟩)
  · exact a.trans b.symm

theorem factor {n : ℕ} {E neg : Edges n} {c : Raw n} (pass : verify E neg c=true)
    (p : Perm n) (ok : Supported E p) {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    total E (fun i j => if neg i j then -A i j else A i j) =
      (coefficient E neg p:R) * (masked E A).permanent := by
  classical
  have same := ((certified E neg).mp ⟨c,pass⟩).2
  rw [←masked_permanent,terms E (fun i j => if neg i j then -A i j else A i j),terms E A,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [same_coefficient same ok q.property]
  simp only [coefficient,SignedMatchingIsolation.monomial,Int.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  cases s : neg (q.val j) j <;> simp [signMatrix,q.property j,s]

/-- Specializing matrix entries to independent variables preserves the entire polynomial. -/
theorem symbolic {n : ℕ} {E neg : Edges n} {c : Raw n} (pass : verify E neg c=true)
    (p : Perm n) (ok : Supported E p) :
    let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) := fun i j => X (i,j)
    total E (fun i j => if neg i j then -A i j else A i j) =
      (coefficient E neg p: MvPolynomial _ ℚ)*(masked E A).permanent := factor pass p ok _

theorem full_permanent (n : ℕ) :
    (∃ c : Raw n, verify (fun _ _ => true) (fun _ _ => false) c=true) ∧
    total (fun _ _ : Fin n => true) (fun i j => X (R:=ℚ) (i,j))=Statement.perm ℚ n := by
  let p := Equiv.refl (Fin n)
  let C : SignedRankCertificate.Labels n := fun _ => (0,false)
  constructor
  · refine ⟨pack p C,(pack_verify _ _ p (fun _ => rfl) C).mpr ?_⟩
    intro i j _
    simp [C,ExactOneAlternatingParity.arc,signMatrix]
  · rw [masked_permanent (fun _ _ : Fin n => true) (fun i j => X (R:=ℚ) (i,j))]
    rfl

end D5.S3.Geometry.AngularReadouts.ExactOneCommonSignPolynomial
