/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGridWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGridWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The original folded-grid polynomial is a Boolean sum of explicit bounded arithmetic circuits. Its witness bits are precisely the physical numerator columns and the two forced auxiliary words. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantGridFormula
import D5.S3.Geometry.AngularReadouts.KleinOctantUnrestrictedPermanent
import D5.S3.Geometry.AngularReadouts.SlotCircuitVNP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGridWitness
set_option autoImplicit false

open BooleanLookupFormula KleinOctantGridFormula KleinOctantSynchronousRows KleinOctantSynchronousWeights
open TernarySupportTransfer KleinOctantUnrestrictedSum KleinOctantUnrestrictedPermanent
open KleinOctantGridReadback KleinOctantRookBitProjection KleinOctantResidueReadback MvPolynomial
variable {m q : ℕ}
abbrev Index (m q : ℕ) := Fin (Width m q) × Cell m
abbrev Mixed (m q : ℕ) := Var m q ⊕ Index m q
abbrev Poly (m q : ℕ) := MvPolynomial (Var m q) ℚ

def guess (h : Fin (Width m q)) (j : Cell m) : Mixed m q := .inr (h,j)
def factor (h : Fin (Width m q)) (i : Fin (m+1)) (j : Fin 107) : Formula (Mixed m q) :=
  let bit := Formula.var (guess h (KleinOctantSynchronousRows.physical i j))
  .add (.mul (.sub (.scalar 1) bit) (.var (.inl (i,j,h,false)))) (.mul bit (.var (.inl (i,j,h,true))))

abbrev Position (m q : ℕ) := Fin (Width m q) × Fin (m+1) × Fin 107
noncomputable def weights (m q : ℕ) := allF fun (s : Position m q) => factor s.1 s.2.1 s.2.2

noncomputable def body (M m q : ℕ) := Formula.mul
  (formula (@guess m q) (denominator m (q*q)) M) (weights m q)

noncomputable def label : Mixed m q → Var m q ⊕ Fin (Fintype.card (Index m q)) :=
  Sum.map id (Fintype.equivFin _)
noncomputable def summand (M m q : ℕ) := (body M m q).eval (C (R:=ℚ)) (X ∘ label)

def flag (s : Digit) := decide (s.val=1)
theorem flag_eq (s : Digit) : flag s=true ↔ s≠0 := by fin_cases s <;> decide

noncomputable def enumerate : Word m (Width m q) ≃ (Fin (Fintype.card (Index m q)) → Bool) where
  toFun w k := let p := (Fintype.equivFin (Index m q)).symm k; flag (w p.1 p.2)
  invFun z h j := if z (Fintype.equivFin _ (h,j)) then 1 else 0
  left_inv w := by
    funext h j
    simp only [Equiv.symm_apply_apply]
    generalize w h j=s
    fin_cases s <;> rfl
  right_inv z := by
    funext k
    simp only [Prod.mk.eta,Equiv.apply_symm_apply]
    cases z k <;> rfl

noncomputable def assign (w : Word m (Width m q)) : Mixed m q → Poly m q :=
  Sum.elim X fun s => if flag (w s.1 s.2) then 1 else 0

theorem weight_eval (w : Word m (Width m q)) : (weights m q).eval C (assign w)=
    ∏ h, columnWeight (fun h i j t => (X (R:=ℚ) (i,j,h,flag t))) h (w h) := by
  classical
  have atBit (s : Position m q) : (factor s.1 s.2.1 s.2.2).eval C (assign w)=
      X (s.2.1,s.2.2,s.1,flag (w s.1 (KleinOctantSynchronousRows.physical s.2.1 s.2.2))) := by
    cases e : flag (w s.1 (KleinOctantSynchronousRows.physical s.2.1 s.2.2)) <;>
      simp [factor,guess,Formula.eval,assign,e]
  simp only [weights,allF,RayDynamicGeometry.every,Formula.eval_product,List.map_map,
    Function.comp_def,atBit,Finset.prod_map_toList,columnWeight]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro h _
  rw [Fintype.prod_prod_type]

def wordG (m q : ℕ) := Width m q*((m+1)*107)
def gateSize (M m q : ℕ) := 4*(KleinOctantGridFormula.gates M m (Width m q)+5*wordG m q+1)+1
def degSize (M m q : ℕ) := KleinOctantGridFormula.degree M m (Width m q)+2*wordG m q

theorem size (M m q : ℕ) : Nc.CSize (summand M m q) (gateSize M m q) (degSize M m q) := by
  have g := KleinOctantGridFormula.bounds (@guess m q) (denominator m (q*q)) M
  have wt := all_bounds (fun (s : Position m q) => factor s.1 s.2.1 s.2.2) 4 2
    (fun _ => ⟨le_rfl,le_rfl⟩)
  simp only [Position,Fintype.card_prod,Fintype.card_fin] at wt
  have wb : (weights m q).gates≤5*wordG m q ∧ (weights m q).degree≤2*wordG m q := wt
  exact (SlotCircuitVNP.formula_size (body M m q) label).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add g.1 wb.1) 1)) 1)
    (Nat.add_le_add g.2 wb.2)

open scoped Classical in
theorem expansion : ∃ M : ℕ, 0<M ∧ ∀ m q, fullPoly m q=
    ∑ e : Fin (Fintype.card (Index m q)) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (summand M m q) := by
  classical
  obtain ⟨M,hM,ok⟩ := word_criterion
  refine ⟨M,hM,?_⟩
  intro m q
  unfold fullPoly KleinOctantUnrestrictedSum.eval
  rw [unrestricted denom_pos]
  apply Fintype.sum_equiv enumerate
  intro w
  let d := denominator m (q*q)
  let sub := Sum.elim (X (R:=ℚ) (σ:=Var m q)) (fun i => if enumerate w i then 1 else 0)
  have link : sub ∘ label = assign w := by
    funext s
    rcases s with l|⟨h,j⟩
    · rfl
    · simp [sub,label,enumerate,assign]
  have hv (h j) : assign w (guess h j)=if w h j=0 then 0 else 1 := by
    change (if flag (w h j) then 1 else 0)=_
    by_cases e : w h j=0 <;> simp [flag_eq,e]
  have accept := eval_parts (@guess m q) d w denom_pos M C (assign w) hv
  change _=aeval sub (summand M m q)
  rw [summand,SlotCircuitVNP.formula_subst,link,body,Formula.eval,weight_eval,accept]
  have same {P Q : Prop} [Decidable P] [Decidable Q] (e : P ↔ Q) (r : Poly m q) :
      (if P then r else 0)=(if Q then 1 else 0)*r := by
    by_cases p : P
    · simp [p,e.mp p]
    · simp [p,mt e.mpr p]
  apply @same
  exact ok d w denom_pos


end D5.S3.Geometry.AngularReadouts.KleinOctantGridWitness
