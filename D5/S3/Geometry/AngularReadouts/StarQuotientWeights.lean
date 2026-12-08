/- GID: D5/S3/Geometry/AngularReadouts/StarQuotientWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarQuotientWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting normalized residue witnesses after equality contraction requires all attained noncentral classes, including classes absent from residual rows. Their assignments preserve arbitrary witness weights by a bijection. -/
import D5.S3.Geometry.AngularReadouts.StarEqualityQuotient

namespace D5.S3.Geometry.AngularReadouts.StarQuotientWeights
open MixedStarGaps StarEqualityQuotient
set_option autoImplicit false
variable {V : Type} [DecidableEq V]

/-- All attained noncentral classes in the specified leaf universe. -/
abbrev Root (qs : List (Check V)) := {r : Option V // ∃ v : V, rootMap qs (some v) = some r}

noncomputable def extend (qs : List (Check V)) (d : Root qs → Fin 9) (r : Option V) : Fin 9 := by
  classical
  exact if h : ∃ v : V, rootMap qs (some v) = some r then d ⟨r,h⟩ else 0

private theorem at_root (qs : List (Check V)) (d : Root qs → Fin 9) (k : Root qs) :
    extend qs d k.val = d k := by
  classical
  rcases k with ⟨r,h⟩
  simp [extend,h]

private theorem lift_injective (qs : List (Check V)) :
    Function.Injective (fun d : Root qs → Fin 9 => pullback qs (extend qs d)) := by
  intro d e eq
  funext k
  obtain ⟨v,hv⟩ := k.property
  have h := congrFun eq v
  simpa only [pullback,hv,value,Option.elim_some,at_root] using h

private theorem restrict_lift (qs : List (Check V)) (t : Option V → Fin 9) :
    pullback qs (extend qs (fun k => t k.val)) = pullback qs t := by
  classical
  funext v
  unfold pullback
  cases h : rootMap qs (some v) with
  | none => rfl
  | some r =>
    let k : Root qs := ⟨r,v,h⟩
    exact at_root qs (fun k => t k.val) k

abbrev Original (qs : List (Check V)) := {c : V → Fin 9 // ∀ q ∈ qs, passes c q}
abbrev Reduced (qs : List (Check V)) :=
  {d : Root qs → Fin 9 // ∀ row ∈ residual qs, passes (extend qs d) row}

noncomputable def witnesses (qs : List (Check V)) : Reduced qs ≃ Original qs := by
  let lift (d : Reduced qs) : Original qs :=
    ⟨_,(pullback_valid qs (extend qs d.val)).mp d.property⟩
  apply Equiv.ofBijective lift
  constructor
  · intro d e eq
    exact Subtype.ext (lift_injective qs (congrArg Subtype.val eq))
  · intro c
    obtain ⟨t,back⟩ := factor qs c.val c.property
    have eq : pullback qs (extend qs (fun k => t k.val)) = c.val :=
      (restrict_lift qs t).trans (funext (fun v => back (some v)))
    exact ⟨⟨_,(pullback_valid qs _).mpr (eq ▸ c.property)⟩,Subtype.ext eq⟩

open scoped Classical in
/-- Specialize the weight to a monomial over ℚ to preserve the residue-witness polynomial. -/
theorem weighted_sum [Fintype V] {R : Type*} [AddCommMonoid R] (qs : List (Check V))
    (weight : (V → Fin 9) → R) :
    (∑ c : Original qs, weight c.val) =
      ∑ d : Reduced qs, weight (pullback qs (extend qs d.val)) := by
  exact ((witnesses qs).sum_comp (fun c => weight c.val)).symm

open scoped Classical in
/-- Every attained noncentral class can freely choose one of nine residues once all
rows have disappeared. This includes isolated leaves in the specified universe. -/
theorem count_empty [Fintype V] (qs : List (Check V)) (empty : residual qs = []) :
    Fintype.card (Original qs) = 9 ^ Fintype.card (Root qs) := by
  let free : (Root qs → Fin 9) ≃ Reduced qs :=
    { toFun := fun d => ⟨d,by simp [empty]⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa using Fintype.card_congr (free.trans (witnesses qs)).symm

end D5.S3.Geometry.AngularReadouts.StarQuotientWeights
