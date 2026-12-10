/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathIndependentQuota
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathIndependentQuota
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent sets of size at least k are exactly the shared path witnesses obeying two unary lists and a quota on public vertices. Each coefficient of the univariate activity polynomial counts a single cardinality layer. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentProjection
import Mathlib.Algebra.Polynomial.BigOperators

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentQuota
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
open KleinOctantSATPathIndependentEncoding
set_option autoImplicit false
variable {V E : Type} (d : E → V × V)
private theorem allowed_pair : ∀ x y : Axis,x≠0 → y≠1 →
    (∀ b,¬(x=twist b 1 ∧ y=twist b 0)) → Fits x y := by unfold Fits; decide +kernel

theorem paint_extends (a : V → Bool) :
    (∃ z : Model (ends d) orient,relative _ _ z=paint a) ↔ Independent d a := by
  rw [possible]
  constructor
  · intro h e he
    apply h (.inl e)
    simp [ends,orient,paint,leftAxis,rightAxis,he.1,he.2]
  · intro h j
    rcases j with e|⟨v,b⟩
    · have ok := h e
      cases hx : a (d e).1 <;> cases hy : a (d e).2 <;> simp_all [ends,orient,paint,leftAxis,rightAxis]
    · change ¬(leftAxis (a v)=twist b 1 ∧ rightAxis (a v)=twist b 0)
      generalize a v=x
      cases b <;> cases x <;> decide

variable [Fintype V]
def size (a : V → Bool) := (univ.filter (fun v => a v=true)).card

def Quota (k : ℕ) := ∃ z : Model (ends d) orient,
  let p := relative _ _ z
  (∀ v,p (.inl v)≠0 ∧ p (.inr v)≠1) ∧ k ≤ size (KleinOctantSATPathIndependentEncoding.read p)

theorem quota_iff (k : ℕ) : Quota d k ↔ ∃ a,Independent d a ∧ k ≤ size a := by
  constructor
  · rintro ⟨z,lists,large⟩
    let p := relative (ends d) orient z
    let a := KleinOctantSATPathIndependentEncoding.read p
    have ok := (possible (ends d) orient p).mp ⟨z,rfl⟩
    have fits (v : V) : Fits (p (.inl v)) (p (.inr v)) :=
      allowed_pair _ _ (lists v).1 (lists v).2 (fun b => ok (.inr (v,b)))
    have eq : paint a=p := by
      funext i
      rcases i with v|v
      · rcases fits v with ⟨hl,_⟩|⟨hl,_⟩ <;> simp [a,paint,KleinOctantSATPathIndependentEncoding.read,leftAxis,hl]
      · rcases fits v with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [a,paint,KleinOctantSATPathIndependentEncoding.read,rightAxis,hl,hr]
    exact ⟨a,(paint_extends d a).mp ⟨z,eq.symm⟩,large⟩
  · rintro ⟨a,ha,large⟩
    obtain ⟨z,hz⟩ := (paint_extends d a).mpr ha
    refine ⟨z,?_,?_⟩
    · intro v
      rw [hz]
      cases h : a v <;> simp [paint,leftAxis,rightAxis,h]
    · simpa only [hz,inverse] using large

open scoped Classical in
theorem coefficient [Fintype E] (k : ℕ) :
    (KleinOctantSATPathIndependentProjection.partition d (fun _ => (Polynomial.X : Polynomial ℕ))).coeff k =
      (univ.filter (fun a : {a : V → Bool // Independent d a} => size a.val=k)).card := by
  rw [KleinOctantSATPathIndependentProjection.project,Polynomial.finsetSum_coeff]
  have prod (a : V → Bool) : (∏ v,if a v=true then (Polynomial.X : Polynomial ℕ) else 1)=Polynomial.X^(size a) := by
    rw [←Finset.prod_filter]; simp [size]
  simp only [prod,Polynomial.coeff_X_pow]
  simp [eq_comm,Finset.sum_boole]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentQuota
