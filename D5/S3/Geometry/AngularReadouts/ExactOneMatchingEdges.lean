/- GID: D5/S3/Geometry/AngularReadouts/ExactOneMatchingEdges
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneMatchingEdges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Return reachability relative to one supported matching finds exactly the edges used by some supported matching. Removing all other edges preserves the geometric coordinate sum over every commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.ExactOneAlternatingParity

namespace D5.S3.Geometry.AngularReadouts.ExactOneMatchingEdges
open ExactOneMatchingSupport ExactOneMatchingWeights SignedMatchingIsolation SignedCycleCover
open NegativeClosedWalk Relation
set_option autoImplicit false

/-- A return walk may stop on its first visit to its destination. -/
private theorem first_arrival {V : Type*} {r : V → V → Prop} {a b : V}
    (h : ReflTransGen r a b) : ReflTransGen (fun u v => u≠b ∧ r u v) a b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head x y edge _ ih =>
    by_cases hx : x=b
    · subst x; exact .refl
    · exact ih.head ⟨hx,edge⟩

/-- Column j can take the row of k precisely when this move can be closed up to a cycle. -/
theorem used_iff {n : ℕ} (E : Edges n) (p : Perm n) (base : Supported E p) (j k : Fin n) :
    (∃ q : Perm n, Supported E q ∧ q j=p k) ↔
    E (p k) j=true ∧ ReflTransGen (fun x y => E (p y) x=true) k j := by
  constructor
  · rintro ⟨q,ok,h⟩
    refine ⟨h ▸ ok j,?_⟩
    let s : Perm n := q.trans p.symm
    have sj : s j=k := by simp [s,h]
    have step (x) : E (p (s x)) x=true := by simpa [s] using ok x
    have orbit : Equiv.Perm.SameCycle s k j := sj ▸ Equiv.Perm.sameCycle_apply_left.mpr .rfl
    obtain ⟨m,returning⟩ := orbit.exists_nat_pow_eq
    have path (t : ℕ) : ReflTransGen (fun x y => E (p y) x=true) k ((s^t) k) := by
      induction t with
      | zero => exact .refl
      | succ t ih => simpa [pow_succ',Equiv.Perm.mul_apply] using ih.tail (step ((s^t) k))
    exact returning ▸ path m
  · rintro ⟨edge,back⟩
    by_cases eq : j=k
    · exact ⟨p,base,congrArg p eq⟩
    -- Mark only the requested arc negative. A first-return path then closes it with positive edges.
    let g (x y : Fin n) : ℤ := if E (p y) x then (if x=j ∧ y=k then -1 else 1) else 0
    have diag (x) : g x x=1 := by simp [g,base x,show ¬(x=j ∧ x=k) from fun h => eq (h.1.symm.trans h.2)]
    have marked : Lift g (j,false) (k,true) := by simp [Lift,g,edge]
    have positive {x y : Fin n} (h : x≠j ∧ E (p y) x=true) : Lift g (x,true) (y,true) := by
      simp [Lift,g,h.1,h.2]
    have liftBack {a b} (path : ReflTransGen (fun x y => x≠j ∧ E (p y) x=true) a b) :
        ReflTransGen (Lift g) (a,true) (b,true) := by
      induction path with
      | refl => exact .refl
      | tail _ last ih => exact ih.tail (positive last)
    obtain ⟨s,negative⟩ := (negative_iff g diag).mpr ⟨j,(liftBack (first_arrival back)).head marked⟩
    have nz := Finset.prod_ne_zero_iff.mp (show (∏ x, g x (s x))≠0 from ne_of_lt negative)
    have ok (x) : E (p (s x)) x=true := by
      cases allowed : E (p (s x)) x
      · exact False.elim (nz x (Finset.mem_univ _) (by simp [g,allowed]))
      · rfl
    have chosen : s j=k := by
      by_contra miss
      have unit (x) : g x (s x)=1 := by
        have other : ¬(x=j ∧ s x=k) := by rintro ⟨rfl,found⟩; exact miss found
        simp [g,ok x,other]
      simp [weight,unit] at negative
    exact ⟨s.trans p,ok,congrArg p chosen⟩

/-- Keep exactly the allowed cells on a return cycle of the contracted graph. -/
def prune {n : ℕ} (E : Edges n) (p : Perm n) : Edges n := fun i j =>
  E i j && FiniteReachabilityScan.check (fun x y => E (p y) x) (p.symm i) j

theorem prune_iff {n : ℕ} (E : Edges n) (p : Perm n) (base : Supported E p) (i j : Fin n) :
    prune E p i j=true ↔ ∃ q : Perm n, Supported E q ∧ q j=i := by
  simpa [prune,FiniteReachabilityScan.check_iff] using (used_iff E p base j (p.symm i)).symm

theorem supported_prune {n : ℕ} (E : Edges n) (p : Perm n) (base : Supported E p) (q : Perm n) :
    Supported (prune E p) q ↔ Supported E q := by
  constructor
  · intro h j
    exact (Bool.and_eq_true_iff.mp (h j)).1
  · intro h j
    exact (prune_iff E p base (q j) j).mpr ⟨q,h,rfl⟩

theorem total_prune {n : ℕ} (E : Edges n) (p : Perm n) (base : Supported E p)
    {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    total (prune E p) A=total E A := by
  classical
  let := ExactOneMatchingWeights.supportedType (prune E p)
  let := ExactOneMatchingWeights.supportedType E
  rw [terms,terms]
  let eq := Equiv.subtypeEquivRight (fun q => supported_prune E p base q)
  exact eq.sum_comp (fun q => ∏ j, A (q.val j) j)

end D5.S3.Geometry.AngularReadouts.ExactOneMatchingEdges
