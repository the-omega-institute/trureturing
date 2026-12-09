/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantRookBitProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantRookBitProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full collection of bit weights on the clause-restricted rational arrays projects leaf by leaf to the rational permanent. This gives the explicit permanent gate lower bound at the same budget. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantRookPermanent
import D5.S3.Combinatorics.AlgebraicComplexity.Matching.Projection

namespace D5.S3.Geometry.AngularReadouts.KleinOctantRookBitProjection
set_option autoImplicit false

open KleinOctantRookMasks KleinOctantRookPermanent KleinOctantClauseWeights KleinOctantClauseReduction
open KleinOctantEndpointLifts KleinOctantThirdsLink MvPolynomial
variable {m q : ℕ}
abbrev Width (m q : ℕ) := q*q+(2*m+7)
abbrev Var (m q : ℕ) := Fin (m+1) × Fin 107 × Fin (Width m q) × Bool

def bit (a : Fin (m+1) → Array107 ℚ) (q : ℕ) (i : Fin (m+1)) (j : Fin 107) (h : ℕ) :=
  (⌊(3*(scale m (q*q):ℚ))*a i j⌋₊).testBit h

noncomputable def poly (hq : 0<q) (e : Fin (m+1) ≃ Test q) : MvPolynomial (Var m q) ℚ := by
  letI : Fintype (Solutions (checks e) (signs e)) := Fintype.ofFinite _
  letI : Fintype (Arrays (checks e) (signs e)) := Fintype.ofEquiv _ (correspond _ _ (fun i => nonempty hq (e i)))
  exact ∑ a : Arrays (checks e) (signs e), ∏ i, ∏ j, ∏ h : Fin (Width m q),
    X (i,j,h,bit a.val q i j h.val)

def substitute : Var m q → (Fin q × Fin q) ⊕ ℚ := fun (i,j,h,b) =>
  if i=0 ∧ j=coord 4 0 ∧ b=true then
    if low : h.val<q*q then .inl (finProdFinEquiv.symm ⟨h.val,low⟩) else .inr 1
  else .inr 1

private theorem term (a : Fin (m+1) → Array107 ℚ) :
    (∏ i, ∏ j, ∏ h : Fin (Width m q), OmegaMatching.leaf (substitute (i,j,h,bit a q i j h.val)))=
    weight (Matrix.of fun i j : Fin q => X (R:=ℚ) (i,j)) a := by
  classical
  rw [Finset.prod_eq_single (0 : Fin (m+1))]
  case h₀ => intro i _ ne; simp [substitute,ne,OmegaMatching.leaf]
  case h₁ => simp
  rw [Finset.prod_eq_single (coord 4 0)]
  case h₀ => intro j _ ne; simp [substitute,ne,OmegaMatching.leaf]
  case h₁ => simp
  rw [Fin.prod_univ_add]
  have high (h : Fin (2*m+7)) : OmegaMatching.leaf (substitute
      (0,coord 4 0,Fin.natAdd (q*q) h,bit a q 0 (coord 4 0) (q*q+h.val)))=(1 : MvPolynomial (Fin q × Fin q) ℚ) := by
    by_cases e : bit a q 0 (coord 4 0) (q*q+h.val)=true <;> simp [substitute,Fin.natAdd,e,OmegaMatching.leaf]
  simp only [Fin.val_natAdd,high,Finset.prod_const_one,mul_one]
  rw [←finProdFinEquiv.prod_comp,Fintype.prod_prod_type]
  unfold weight
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  let t := cell j i
  have low := t.isLt
  change OmegaMatching.leaf (substitute (0,coord 4 0,Fin.castAdd (2*m+7) t,bit a q 0 (coord 4 0) t.val))=_
  change _=if bit a q 0 (coord 4 0) t.val then X (j,i) else 1
  have inv : finProdFinEquiv.symm t=(j,i) := finProdFinEquiv.symm_apply_apply _
  cases bit a q 0 (coord 4 0) t.val
  · simp [substitute,OmegaMatching.leaf]
  · simp only [substitute,Fin.val_castAdd,low,dite_true,ite_true,true_and,OmegaMatching.leaf,inv,Sum.elim_inl]

theorem project (hq : 0<q) (e : Fin (m+1) ≃ Test q) :
    bind₁ (OmegaMatching.leaf ∘ substitute) (poly hq e)=Statement.perm ℚ q := by
  classical
  let : Fintype (Solutions (checks e) (signs e)) := Fintype.ofFinite _
  let : Fintype (Arrays (checks e) (signs e)) := Fintype.ofEquiv _ (correspond _ _ (fun i => nonempty hq (e i)))
  unfold poly
  simp only [map_sum,map_prod,bind₁_X_right,Function.comp_apply]
  simp_rw [term]
  exact permanent hq e (Matrix.of fun i j => X (R:=ℚ) (i,j))

theorem circuit_bound : ∃ q₀, ∀ q ≥ q₀, ∀ (hq : 0<q) (m : ℕ) (e : Fin (m+1) ≃ Test q) (s : ℕ),
    Statement.Computes (poly hq e) s → Statement.Beyond (1/1600^2) q s := by
  obtain ⟨q₀,h⟩ := OmegaMatching.rationalPermanentFixed
  refine ⟨q₀,fun q hq pos m e s computes => h q hq s ?_⟩
  simpa only [project pos e] using OmegaMatching.computes_project substitute computes

def steps (q : ℕ) := q+q*(q.choose 2)-1

noncomputable def order (hq : 0<q) : Fin (steps q+1) ≃ Test q := Fintype.equivOfCardEq (by
  rw [Fintype.card_fin,length]; unfold steps; omega)

noncomputable def family : Statement.Family ℚ where
  vars q := Var (steps q) q
  poly q := if hq : 0<q then poly hq (order hq) else 1

theorem variable_count (q : ℕ) :
    Fintype.card (family.vars q)=214*(steps q+1)*Width (steps q) q := by
  change Fintype.card (Var (steps q) q)=_
  simp [Var]; ring

theorem not_vp : family ∉ Statement.VP ℚ := by
  rintro ⟨d,hd⟩
  obtain ⟨q₀,hl⟩ := circuit_bound
  obtain ⟨q,hq,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) (q₀+1) d
  have pos : 0<q := by omega
  have gates := (hd q).2.2
  change Statement.Computes (if hq : 0<q then poly hq (order hq) else 1) _ at gates
  simp only [pos,dite_true] at gates
  exact small (hl q (by omega) pos _ (order pos) _ gates)


end D5.S3.Geometry.AngularReadouts.KleinOctantRookBitProjection
