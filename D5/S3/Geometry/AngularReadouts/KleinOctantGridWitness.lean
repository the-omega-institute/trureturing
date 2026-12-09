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
namespace Precision
open KleinOctantClauseLayout (width)
variable {m p : ℕ}
abbrev Address (m p : ℕ) := Fin (m+1) × Fin 107 × Fin (width m p) × Bool

noncomputable def polynomial (m p : ℕ) : MvPolynomial (Address m p) ℚ :=
  KleinOctantUnrestrictedSum.eval (m:=m) (n:=p) fun i j h v => X (i,j,h,v)

abbrev Index (m p : ℕ) := Fin (width m p) × Cell m
abbrev Mixed (m p : ℕ) := Address m p ⊕ Index m p
abbrev Poly (m p : ℕ) := MvPolynomial (Address m p) ℚ

def guess (h : Fin (width m p)) (j : Cell m) : Mixed m p := .inr (h,j)
def factor (h : Fin (width m p)) (i : Fin (m+1)) (j : Fin 107) : Formula (Mixed m p) :=
  let bit := Formula.var (guess h (KleinOctantSynchronousRows.physical i j))
  .add (.mul (.sub (.scalar 1) bit) (.var (.inl (i,j,h,false)))) (.mul bit (.var (.inl (i,j,h,true))))

abbrev Position (m p : ℕ) := Fin (width m p) × Fin (m+1) × Fin 107
noncomputable def weights (m p : ℕ) := allF fun (s : Position m p) => factor s.1 s.2.1 s.2.2

noncomputable def body (M m p : ℕ) := Formula.mul
  (formula (@guess m p) (denominator m p) M) (weights m p)

noncomputable def label : Mixed m p → Address m p ⊕ Fin (Fintype.card (Index m p)) :=
  Sum.map id (Fintype.equivFin _)
noncomputable def summand (M m p : ℕ) := (body M m p).eval (C (R:=ℚ)) (X ∘ label)

def flag (s : Digit) := decide (s.val=1)
theorem flag_eq (s : Digit) : flag s=true ↔ s≠0 := by fin_cases s <;> decide

noncomputable def enumerate : Word m (width m p) ≃ (Fin (Fintype.card (Index m p)) → Bool) where
  toFun w k := let p := (Fintype.equivFin (Index m p)).symm k; flag (w p.1 p.2)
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

noncomputable def assign (w : Word m (width m p)) : Mixed m p → Poly m p :=
  Sum.elim X fun s => if flag (w s.1 s.2) then 1 else 0

theorem weight_eval (w : Word m (width m p)) : (weights m p).eval C (assign w)=
    ∏ h, columnWeight (fun h i j t => (X (R:=ℚ) (i,j,h,flag t))) h (w h) := by
  classical
  have atBit (s : Position m p) : (factor s.1 s.2.1 s.2.2).eval C (assign w)=
      X (s.2.1,s.2.2,s.1,flag (w s.1 (KleinOctantSynchronousRows.physical s.2.1 s.2.2))) := by
    cases e : flag (w s.1 (KleinOctantSynchronousRows.physical s.2.1 s.2.2)) <;>
      simp [factor,guess,Formula.eval,assign,e]
  simp only [weights,allF,RayDynamicGeometry.every,Formula.eval_product,List.map_map,
    Function.comp_def,atBit,Finset.prod_map_toList,columnWeight]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro h _
  rw [Fintype.prod_prod_type]

def wordG (m p : ℕ) := width m p*((m+1)*107)
def gateSize (M m p : ℕ) := 4*(KleinOctantGridFormula.gates M m (width m p)+5*wordG m p+1)+1
def degSize (M m p : ℕ) := KleinOctantGridFormula.degree M m (width m p)+2*wordG m p

theorem size (M m p : ℕ) : Nc.CSize (summand M m p) (gateSize M m p) (degSize M m p) := by
  have g := KleinOctantGridFormula.bounds (@guess m p) (denominator m p) M
  have wt := all_bounds (fun (s : Position m p) => factor s.1 s.2.1 s.2.2) 4 2
    (fun _ => ⟨le_rfl,le_rfl⟩)
  simp only [Position,Fintype.card_prod,Fintype.card_fin] at wt
  have wb : (weights m p).gates≤5*wordG m p ∧ (weights m p).degree≤2*wordG m p := wt
  exact (SlotCircuitVNP.formula_size (body M m p) label).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.add_le_add g.1 wb.1) 1)) 1)
    (Nat.add_le_add g.2 wb.2)

open scoped Classical in
theorem expansion : ∃ M : ℕ, 0<M ∧ ∀ m p, polynomial m p=
    ∑ e : Fin (Fintype.card (Index m p)) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (summand M m p) := by
  classical
  obtain ⟨M,hM,ok⟩ := word_criterion
  refine ⟨M,hM,?_⟩
  intro m p
  unfold polynomial KleinOctantUnrestrictedSum.eval
  rw [unrestricted denom_pos]
  apply Fintype.sum_equiv enumerate
  intro w
  let d := denominator m p
  let sub := Sum.elim (X (R:=ℚ) (σ:=Address m p)) (fun i => if enumerate w i then 1 else 0)
  have link : sub ∘ label = assign w := by
    funext s
    rcases s with l|⟨h,j⟩
    · rfl
    · simp [sub,label,enumerate,assign]
  have hv (h j) : assign w (guess h j)=if w h j=0 then 0 else 1 := by
    change (if flag (w h j) then 1 else 0)=_
    by_cases e : w h j=0 <;> simp [flag_eq,e]
  have accept := eval_parts (@guess m p) d w denom_pos M C (assign w) hv
  change _=aeval sub (summand M m p)
  rw [summand,SlotCircuitVNP.formula_subst,link,body,Formula.eval,weight_eval,accept]
  have same {P Q : Prop} [Decidable P] [Decidable Q] (e : P ↔ Q) (r : Poly m p) :
      (if P then r else 0)=(if Q then 1 else 0)*r := by
    by_cases hp : P
    · simp [hp,e.mp hp]
    · simp [hp,mt e.mpr hp]
  apply @same
  exact ok d w denom_pos

end Precision

variable {m q : ℕ}
abbrev Index (m q : ℕ) := Precision.Index m (q*q)
abbrev Mixed (m q : ℕ) := Precision.Mixed m (q*q)
abbrev Poly (m q : ℕ) := Precision.Poly m (q*q)
abbrev Position (m q : ℕ) := Precision.Position m (q*q)
export Precision (flag flag_eq)

abbrev guess {m q : ℕ} := @Precision.guess m (q*q)
abbrev factor {m q : ℕ} := @Precision.factor m (q*q)
noncomputable abbrev weights (m q : ℕ) := Precision.weights m (q*q)
noncomputable abbrev body (M m q : ℕ) := Precision.body M m (q*q)
noncomputable abbrev label {m q : ℕ} := @Precision.label m (q*q)
noncomputable abbrev summand (M m q : ℕ) := Precision.summand M m (q*q)
noncomputable abbrev enumerate {m q : ℕ} := @Precision.enumerate m (q*q)
noncomputable abbrev assign {m q : ℕ} := @Precision.assign m (q*q)
theorem weight_eval (w : Word m (Width m q)) : (weights m q).eval C (assign w)=
    ∏ h, columnWeight (fun h i j t => (X (R:=ℚ) (i,j,h,flag t))) h (w h) :=
  Precision.weight_eval w
abbrev wordG (m q : ℕ) := Precision.wordG m (q*q)
abbrev gateSize (M m q : ℕ) := Precision.gateSize M m (q*q)
abbrev degSize (M m q : ℕ) := Precision.degSize M m (q*q)
theorem size (M m q : ℕ) : Nc.CSize (summand M m q) (gateSize M m q) (degSize M m q) :=
  Precision.size M m (q*q)

open scoped Classical in
theorem expansion : ∃ M : ℕ, 0<M ∧ ∀ m q, fullPoly m q=
    ∑ e : Fin (Fintype.card (Index m q)) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (summand M m q) := by
  obtain ⟨M,hM,h⟩ := Precision.expansion
  exact ⟨M,hM,fun m q => h m (q*q)⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantGridWitness
