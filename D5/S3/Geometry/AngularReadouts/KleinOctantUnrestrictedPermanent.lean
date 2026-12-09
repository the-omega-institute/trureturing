/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantUnrestrictedPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantUnrestrictedPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original unrestricted synchronous transfer on an explicit family of grids projects directly to the rational permanent by constants and variables. The inherited gate lower bound excludes the family from VP. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFullClauseSum
import D5.S3.Geometry.AngularReadouts.KleinOctantRookBitProjection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedPermanent
set_option autoImplicit false

open KleinOctantRookMasks KleinOctantRookPermanent KleinOctantRookBitProjection
open KleinOctantClauseLayout KleinOctantClauseReduction KleinOctantClauseWeights KleinOctantClausePinTable
open KleinOctantFullClauseSum KleinOctantUnrestrictedSum KleinOctantGridReadback MvPolynomial
variable {m q : ℕ}

noncomputable def fullPoly (m q : ℕ) : MvPolynomial (Var m q) ℚ :=
  eval (n:=q*q) (fun i j h v => X (i,j,h,v))

noncomputable def select (e : Fin (m+1) ≃ Test q) : Var m q → (Var m q) ⊕ ℚ := by
  classical
  exact fun v => if permits (checks e) (signs e) v.1 v.2.1 v.2.2.1.val v.2.2.2 then .inl v else .inr 0

theorem restrict (hq : 0<q) (e : Fin (m+1) ≃ Test q) :
    bind₁ (OmegaMatching.leaf ∘ select e) (fullPoly m q)=poly hq e := by
  classical
  let : Fintype (Grids m (3*scale m (q*q))) := Fintype.ofEquiv _ grids
  let : Fintype (Solutions (checks e) (signs e)) := Fintype.ofFinite _
  let : Fintype (Arrays (checks e) (signs e)) := Fintype.ofEquiv _ (correspond _ _ (fun i => nonempty hq (e i)))
  let W : Weight m (q*q) (MvPolynomial (Var m q) ℚ) := fun i j h v => X (i,j,h,v)
  have mapped : bind₁ (OmegaMatching.leaf ∘ select e) (fullPoly m q)=KleinOctantUnrestrictedSum.eval (maskWeight (checks e) (signs e) W) := by
    unfold fullPoly
    rw [expansion,expansion]
    simp only [term,map_sum,map_prod,bind₁_X_right,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro a _
    repeat' (apply Finset.prod_congr rfl; intro _ _)
    unfold select maskWeight
    split <;> simp_all [OmegaMatching.leaf,W]
  exact mapped.trans (restrict_sum (checks e) (signs e) (fun i => nonempty hq (e i)) W)

noncomputable def direct (e : Fin (m+1) ≃ Test q) : Var m q → (Fin q × Fin q) ⊕ ℚ :=
  fun v => (select e v).elim substitute Sum.inr

theorem project (hq : 0<q) (e : Fin (m+1) ≃ Test q) :
    bind₁ (OmegaMatching.leaf ∘ direct e) (fullPoly m q)=Statement.perm ℚ q := by
  have eq := KleinOctantRookBitProjection.project hq e
  rw [←restrict hq e,bind₁_bind₁] at eq
  convert eq using 2
  apply congrArg bind₁
  funext v
  simp only [direct,Function.comp_apply]
  cases h : select e v with
  | inl x => simp [OmegaMatching.leaf]
  | inr c => simp [OmegaMatching.leaf]

theorem circuit_bound : ∃ q₀, ∀ q ≥ q₀, 0<q → ∀ (m : ℕ), (Fin (m+1) ≃ Test q) → ∀ s : ℕ,
    Statement.Computes (fullPoly m q) s → Statement.Beyond (1/1600^2) q s := by
  obtain ⟨q₀,h⟩ := OmegaMatching.rationalPermanentFixed
  refine ⟨q₀,fun q hq pos m e s computes => h q hq s ?_⟩
  simpa only [project pos e] using OmegaMatching.computes_project (direct e) computes

noncomputable def family : Statement.Family ℚ where
  vars q := Var (steps q) q
  poly q := fullPoly (steps q) q

theorem not_vp : family ∉ Statement.VP ℚ := by
  rintro ⟨d,hd⟩
  obtain ⟨q₀,hl⟩ := circuit_bound
  obtain ⟨q,hq,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) (q₀+1) d
  exact small (hl q (by omega) (by omega) _ (order (by omega)) _ (hd q).2.2)


end D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedPermanent
