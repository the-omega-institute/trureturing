/- GID: D5/S3/Geometry/AngularReadouts/ExactOneAlternatingParity
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneAlternatingParity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relative to any allowed perfect matching, an executable reachability scan on two copies of the columns decides whether the geometrically encoded signed sum admits cancellation at positive rational magnitudes. -/
import D5.S3.Geometry.AngularReadouts.ExactOneSignedCancellation
import D5.S3.Geometry.AngularReadouts.SignedCycleCover
import D5.S3.Geometry.AngularReadouts.FiniteReachabilityScan

namespace D5.S3.Geometry.AngularReadouts.ExactOneAlternatingParity
open ExactOneSignedCancellation ExactOneMatchingSupport SignedMatchingIsolation NegativeClosedWalk SignedCycleCover
set_option autoImplicit false

/-- j may replace its row by the row of k. Multiplication by the sign of its old edge records the change. -/
def arc {n : ℕ} (E neg : Edges n) (base : Fin n → Fin n) (j k : Fin n) :=
  signMatrix E neg (base k) j * signMatrix E neg (base j) j

theorem relative_weight {n : ℕ} (E neg : Edges n) (p σ : Perm n) :
    weight (arc E neg p) σ=coefficient E neg (σ.trans p)*coefficient E neg p := by
  unfold weight arc coefficient monomial
  rw [Finset.prod_mul_distrib]
  rfl

private theorem unit_sign {n : ℕ} (E neg : Edges n) (p : Perm n) (ok : Supported E p) :
    coefficient E neg p=1 ∨ coefficient E neg p= -1 := by
  have b := abs_le.mp (unit_bound E neg p)
  have nz := (supported_iff E neg p).mpr ok
  omega

theorem parity_iff {n : ℕ} (E neg : Edges n) (p : Perm n) (ok : Supported E p) :
    (∃ j, Relation.ReflTransGen (Lift (arc E neg p)) (j,false) (j,true)) ↔ Mixed E neg := by
  have diag (i) : arc E neg p i i=1 := by
    cases s : neg (p i) i <;> simp [arc,signMatrix,ok i,s]
  rw [←negative_iff _ diag]
  have flip {q : Perm n} (opp : coefficient E neg q * coefficient E neg p<0) :
      ∃ σ, weight (arc E neg p) σ<0 := by
    let σ := q.trans p.symm
    have same : σ.trans p=q := Equiv.ext (fun j => by simp [σ])
    exact ⟨σ,by simpa [relative_weight,same] using opp⟩
  constructor
  · rintro ⟨σ,h⟩
    rw [relative_weight] at h
    let q := σ.trans p
    change coefficient E neg q * coefficient E neg p<0 at h
    have b := abs_le.mp (unit_bound E neg q)
    rcases unit_sign E neg p ok with pos|minus
    · rw [pos,mul_one] at h
      exact ⟨⟨p,pos⟩,q,by omega⟩
    · rw [minus,mul_neg_one] at h
      exact ⟨⟨q,by omega⟩,p,minus⟩
  · rintro ⟨⟨a,ha⟩,b,hb⟩
    rcases unit_sign E neg p ok with pos|minus
    · exact flip (q:=b) (by rw [pos,hb]; decide)
    · exact flip (q:=a) (by rw [minus,ha]; decide)

def lifted {n : ℕ} (E neg : Edges n) (base : Fin n → Fin n) (u v : Fin n × Bool) :=
  let s := arc E neg base u.1 v.1
  decide (s≠0) && (v.2 == (u.2 ^^ decide (s<0)))

def check {n : ℕ} (E neg : Edges n) (base : Fin n → Fin n) :=
  (List.finRange n).any fun j => FiniteReachabilityScan.check (lifted E neg base) (j,false) (j,true)

theorem check_iff {n : ℕ} (E neg : Edges n) (p : Perm n) (ok : Supported E p) :
    check E neg p=true ↔ Mixed E neg := by
  rw [←parity_iff E neg p ok]
  simp only [check,List.any_eq_true,List.mem_finRange,true_and,FiniteReachabilityScan.check_iff]
  have same : (fun u v => lifted E neg p u v=true) = Lift (arc E neg p) := by
    funext u v
    apply propext
    simp [lifted,Lift]
  rw [same]

theorem geometric {n : ℕ} (E neg : Edges n) (p : Perm n) (ok : Supported E p) :
    check E neg p=true ↔ ∃ w : Matrix (Fin n) (Fin n) ℚ, (∀ i j, 0<w i j) ∧
      ExactOneMatchingWeights.total E (signed neg w)=0 := by
  rw [check_iff E neg p ok,cancellation_iff]
  exact (or_iff_right ((decision E).mpr ⟨p,ok⟩ |> not_not_intro)).symm

end D5.S3.Geometry.AngularReadouts.ExactOneAlternatingParity
