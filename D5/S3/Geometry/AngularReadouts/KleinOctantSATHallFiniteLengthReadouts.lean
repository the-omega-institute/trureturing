/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallFiniteLengthReadouts
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallFiniteLengthReadouts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational function in six squared lengths that takes values in a fixed finite alphabet on all nondegenerate realizable rational data away from common poles is constant. This holds entrywise for a matrix and hence fixes its Hall value across the whole regular domain. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronLengthBox
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallRationalLengths
import Mathlib.Order.Interval.Set.Infinite

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallFiniteLengthReadouts
set_option autoImplicit false

open Finset Set MvPolynomial KleinOctantSATTetrahedronLengthBox KleinOctantSATMetricParameterVP
open KleinOctantSATBalancedCellPacking KleinOctantSATHallThreshold KleinOctantSATHallRationalLengths

theorem identity (f : P) (h : ∀ x,Realizable x → eval x f=0) : f=0 := by
  obtain ⟨r,hr,realize⟩ := box
  let s : Fin 6 → Set ℚ := fun _ => Ioo (1-r) (1+r)
  apply MvPolynomial.funext_set s (fun _ => Set.Ioo_infinite (by linarith))
  intro x hx
  rw [h x (realize x (fun i => hx i (Set.mem_univ i))),map_zero]

theorem constant_on_domain (alphabet : Finset ℚ) (guard p q : P) (hg : guard≠0) (hq : q≠0)
    (h : ∀ x,Realizable x → eval x guard≠0 → eval x q≠0 → eval x p/eval x q∈alphabet) :
    ∃ a∈alphabet,p=C a*q := by
  have zero : guard*q*(∏ a ∈ alphabet,(p-C a*q))=0 := by
    apply identity
    intro x real
    simp only [map_mul,map_prod,map_sub,eval_C]
    by_cases gd : eval x guard=0
    · simp [gd]
    by_cases den : eval x q=0
    · simp [den]
    have term := h x real gd den
    apply mul_eq_zero_of_right
    exact prod_eq_zero term (sub_eq_zero.mpr (div_mul_cancel₀ _ den).symm)
  obtain ⟨a,ha,term⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp zero).resolve_left (mul_ne_zero hg hq))
  exact ⟨a,ha,sub_eq_zero.mp term⟩

variable {n : ℕ}
theorem matrix_constant (alphabet : Finset ℚ) (p q : Cell n → P) (hq : ∀ c,q c≠0)
    (h : ∀ x,Realizable x → (∀ c,eval x (q c)≠0) → ∀ c,eval x (p c)/eval x (q c)∈alphabet) :
    ∃ entries : Cell n → ℚ,(∀ c,entries c∈alphabet) ∧ ∀ c,p c=C (entries c)*q c := by
  have regularPoly : denominator q≠0 := Finset.prod_ne_zero_iff.mpr (fun c _ => hq c)
  have localChoice (c : Cell n) := constant_on_domain alphabet (denominator q) (p c) (q c)
    regularPoly (hq c) (fun x hx safe _ => h x hx ((regular x q).mp safe) c)
  choose values hv eq using localChoice
  exact ⟨values,hv,eq⟩

theorem hall_constant (alphabet : Finset ℚ) (p q : Cell n → P) (hq : ∀ c,q c≠0)
    (h : ∀ x,Realizable x → (∀ c,eval x (q c)≠0) → ∀ c,eval x (p c)/eval x (q c)∈alphabet) :
    ∃ v : ℚ,∀ x : Fin 6 → ℚ,(∀ c,eval x (q c)≠0) →
      aeval (fun c => eval x (p c)/eval x (q c)) (polynomial (bank n n))=v := by
  obtain ⟨a,_,eq⟩ := matrix_constant alphabet p q hq h
  refine ⟨aeval a (polynomial (bank n n)),fun x den => ?_⟩
  have entries : (fun c => eval x (p c)/eval x (q c))=a := by
    funext c
    simp [eq,den]
  rw [entries]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallFiniteLengthReadouts
