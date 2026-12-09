/- GID: D5/S3/Geometry/AngularReadouts/ExactOneMatchingSignFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneMatchingSignFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: In a feasible mask, the matching signs agree precisely when every used edge sign factors into one row sign and one column sign. Unused edges impose no constraints. -/
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingEdges
import D5.S3.Geometry.AngularReadouts.ExactOneCommonSignCertificate

namespace D5.S3.Geometry.AngularReadouts.ExactOneMatchingSignFactors
open ExactOneMatchingSupport ExactOneMatchingEdges SignedMatchingIsolation ExactOneSignedCancellation
open ExactOneAlternatingParity SignedRankCertificate
set_option autoImplicit false

/-- The sign constraints use exactly the entries that occur in some supported matching. -/
theorem factor_iff {n : ℕ} (E neg : Edges n) (p : Perm n) (base : Supported E p) :
    ¬ Mixed E neg ↔ ∃ r c : Fin n → Bool, ∀ i j, prune E p i j=true → neg i j=(r i ^^ c j) := by
  constructor
  · intro common
    let C := certificate (arc E neg p)
    have localOK : Local (arc E neg p) C :=
      complete _ (fun walk => common ((parity_iff E neg p base).mp walk))
    have edge {x y : Fin n} (ok : E (p y) x=true) : arc E neg p x y≠0 := by
      cases s : neg (p y) x <;> cases t : neg (p x) x <;> simp [arc,signMatrix,ok,base x,s,t]
    have monotone {x y : Fin n} (walk : Relation.ReflTransGen (fun a b => E (p b) a=true) x y) :
        (C x).1 ≤ (C y).1 := by
      induction walk with
      | refl => exact le_rfl
      | tail _ last ih => exact ih.trans (localOK _ _ (edge last)).1
    refine ⟨fun i => (C (p.symm i)).2,fun j => (C j).2 ^^ neg (p j) j,?_⟩
    intro i j keep
    let k := p.symm i
    have pk : p k=i := p.apply_symm_apply i
    obtain ⟨allowed,back⟩ := (used_iff E p base j k).mp (by
      simpa only [pk] using (prune_iff E p base i j).mp keep)
    obtain ⟨le,sign⟩ := localOK j k (edge allowed)
    have link := sign (le_antisymm le (monotone back))
    rw [←pk]
    change neg (p k) j = ((C (p.symm (p k))).2 ^^ ((C j).2 ^^ neg (p j) j))
    rw [p.symm_apply_apply,link]
    cases a : neg (p k) j <;> cases b : neg (p j) j <;> cases t : (C j).2 <;>
      simp [arc,signMatrix,allowed,base j,a,b]
  · rintro ⟨r,c,factors⟩
    let unit (b : Bool) : ℤ := if b then -1 else 1
    have split (a b) : unit (a ^^ b)=unit a*unit b := by cases a <;> cases b <;> decide
    have same (q : Perm n) (ok : Supported E q) :
        coefficient E neg q=(∏ i, unit (r i))*(∏ j, unit (c j)) := by
      have entries (j) : signMatrix E neg (q j) j=unit (r (q j))*unit (c j) := by
        have sign := factors (q j) j ((prune_iff E p base _ _).mpr ⟨q,ok,rfl⟩)
        simpa [signMatrix,ok j,sign,unit] using split (r (q j)) (c j)
      simp only [coefficient,SignedMatchingIsolation.monomial,entries,Finset.prod_mul_distrib]
      rw [Equiv.prod_comp q (fun i => unit (r i))]
    rintro ⟨⟨a,pos⟩,b,minus⟩
    have left := same a ((supported_iff E neg a).mp (by omega))
    have right := same b ((supported_iff E neg b).mp (by omega))
    omega

end D5.S3.Geometry.AngularReadouts.ExactOneMatchingSignFactors
