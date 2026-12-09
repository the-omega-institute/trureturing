/- GID: D5/S3/Geometry/AngularReadouts/ExactOneCyclicComponent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneCyclicComponent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single component of arbitrary size can have exactly two matching monomials. Diagonal edges and one cyclic shift give linear rational arithmetic circuits. -/
import D5.S3.Geometry.AngularReadouts.ExactOneComponentCircuit
import Mathlib.GroupTheory.Perm.Fin

namespace D5.S3.Geometry.AngularReadouts.ExactOneCyclicComponent
open ExactOneMatchingComponents ExactOneMatchingSupport ExactOneMatchingWeights SignedMatchingIsolation
open Finset MvPolynomial
set_option autoImplicit false
variable {n : ℕ}

/-- Diagonal entries together with the entries of one cyclic shift. -/
def mask (n : ℕ) : Edges n := fun i j => decide (i=j ∨ i=finRotate n j)

private theorem orbit (h : 2≤n) (x y : Fin n) : ∃ t : ℕ, (finRotate n^t) x=y := by
  have moved (z : Fin n) : finRotate n z≠z :=
    Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le h]; exact mem_univ z)
  exact ((isCycle_finRotate_of_le h).sameCycle (moved x) (moved y)).exists_nat_pow_eq

theorem one_tag (h : 2≤n) (x y : Fin n) : tag (mask n) 1 x=tag (mask n) 1 y := by
  have walk (i j : Fin n) : Walk (mask n) 1 i j := by
    obtain ⟨t,ht⟩ := orbit h i j
    have path (m : ℕ) : Walk (mask n) 1 i ((finRotate n^m) i) := by
      induction m with
      | zero => exact .refl
      | succ m ih =>
        apply ih.tail
        simp [mask,pow_succ',Equiv.Perm.mul_apply]
    exact ht ▸ path t
  exact (tag_eq ..).mpr ⟨walk x y,walk y x⟩

theorem two_matchings (h : 2≤n) (q : Perm n) : Supported (mask n) q ↔ q=1 ∨ q=finRotate n := by
  constructor
  · intro allowed
    have option (x) : q x=x ∨ q x=finRotate n x := of_decide_eq_true (allowed x)
    by_cases stays : ∀ x, q x=x
    · exact Or.inl (Equiv.ext stays)
    obtain ⟨x,moved⟩ := Classical.not_forall.mp stays
    have next {y} (hy : q y=finRotate n y) : q (finRotate n y)=finRotate n (finRotate n y) := by
      rcases option (finRotate n y) with fixed|go
      · have eq := q.injective (hy.trans fixed.symm)
        exact fixed.trans (congrArg (finRotate n) eq)
      · exact go
    right
    apply Equiv.ext
    intro y
    obtain ⟨t,ht⟩ := orbit h x y
    have all (m : ℕ) : q ((finRotate n^m) x)=finRotate n ((finRotate n^m) x) := by
      induction m with
      | zero => exact (option x).resolve_left moved
      | succ m ih => simpa only [pow_succ',Equiv.Perm.mul_apply] using next ih
    exact ht ▸ all t
  · rintro (rfl|rfl) j <;> simp [mask]

theorem formula (h : 2≤n) {W : Type*} [CommSemiring W] (A : Matrix (Fin n) (Fin n) W) :
    total (mask n) A=(∏ j, A j j)+(∏ j, A (finRotate n j) j) := by
  classical
  let r := finRotate n
  have diff : (1 : Perm n)≠r := (isCycle_finRotate_of_le h).ne_one.symm
  let weight (q : Perm n) := ∏ j, masked (mask n) A (q j) j
  rw [masked_permanent,Matrix.permanent]
  change ∑ q, weight q=_
  have restrict : ∑ q ∈ ({1,r} : Finset (Perm n)), weight q=∑ q, weight q := by
    apply sum_subset (subset_univ _)
    intro q _ outside
    have no : ¬ Supported (mask n) q := by simpa [two_matchings h q,r] using outside
    obtain ⟨j,bad⟩ := Classical.not_forall.mp no
    exact prod_eq_zero (mem_univ j) (by simp [masked,bad])
  rw [←restrict,sum_pair diff]
  simp [weight,masked,mask,r]

theorem circuit (h : 2≤n) {V : Type} (A : Matrix (Fin n) (Fin n) (MvPolynomial V ℚ))
    (s : ℕ) (inputs : ∀ i j, Nc.CSize (A i j) s 1) :
    Nc.CSize (total (mask n) A) (2*n*(s+1)+3) n := by
  rw [formula h]
  have H := (Nc.CSize.prod univ fun j _ => inputs j j).add
    (Nc.CSize.prod univ fun j _ => inputs (finRotate n j) j)
  apply H.mono <;> simp
  ring_nf
  omega

end D5.S3.Geometry.AngularReadouts.ExactOneCyclicComponent
