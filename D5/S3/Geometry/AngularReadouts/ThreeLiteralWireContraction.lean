/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralWireContraction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralWireContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The contraction of clause minors over independently selected variable-ring edges equals twelve to the clause count times the number of satisfying assignments. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralClausePermanent
import Std.Sat.CNF.Sat

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralWireContraction
open ThreeLiteralClausePermanent Finset
set_option autoImplicit false
open scoped Classical
variable {n m : ℕ}
abbrev Lit (n : ℕ) := Std.Sat.Literal (Fin n)
abbrev Occ (m : ℕ) := Fin m × Fin 3
abbrev Formula (n m : ℕ) := Occ m → Lit n

/-- Each occurrence has a unique position on its variable and polarity ring. -/
structure Layout (n m : ℕ) where
  len : Lit n → ℕ
  slot : Occ m ≃ (p : Lit n) × Fin (len p)

noncomputable def arrange (F : Formula n m) : Layout n m where
  len p := Fintype.card {o : Occ m // F o = p}
  slot := (Equiv.sigmaFiberEquiv F).symm.trans (Equiv.sigmaCongrRight (fun _ => Fintype.equivFin _))

theorem arrange_literal (F : Formula n m) (o : Occ m) : ((arrange F).slot o).1 = F o := rfl

abbrev Edges (L : Layout n m) := (p : Lit n) → Fin (L.len p + 1) → Bool
abbrev Assignment (n : ℕ) := Fin n → Bool

def incoming (L : Layout n m) (x : Edges L) (o : Occ m) :=
  x (L.slot o).1 (L.slot o).2.castSucc
def outgoing (L : Layout n m) (x : Edges L) (o : Occ m) :=
  x (L.slot o).1 (L.slot o).2.succ

def mask (f : Fin 3 → Bool) : Mask :=
  ⟨(f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat, by
    cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;> decide⟩

private theorem mask_eq : ∀ f g : Fin 3 → Bool, mask f = mask g ↔ ∀ i, f i = g i := by decide +kernel
private theorem mask_live : ∀ f : Fin 3 → Bool, mask f ≠ 0 ↔ ∃ i, f i = true := by decide +kernel

/-- Exactly one entering and one leaving edge at each variable vertex.
An empty polarity ring has one edge, the loop at that vertex. -/
def rootOK (L : Layout n m) (x : Edges L) : Prop :=
  ∀ v : Fin n, x (v,false) 0 ≠ x (v,true) 0 ∧
    x (v,false) (Fin.last _) ≠ x (v,true) (Fin.last _)

noncomputable def mass (L : Layout n m) (x : Edges L) : ℤ := by
  classical
  exact if rootOK L x then ∏ c : Fin m,
    signature (mask (fun i => incoming L x (c,i))) (mask (fun i => outgoing L x (c,i))) else 0

def active (L : Layout n m) (x : Edges L) : Prop :=
  rootOK L x ∧ (∀ o, incoming L x o = outgoing L x o) ∧
    ∀ c : Fin m, ∃ i, incoming L x (c,i) = true

theorem mass_eq (L : Layout n m) (x : Edges L) :
    mass L x = (if active L x then (12 : ℤ)^m else 0) := by
  classical
  by_cases h : active L x
  · rw [ite_eq_left h]
    simp only [mass,ite_eq_left h.1,clause_signature]
    have hc (c : Fin m) : mask (fun i => incoming L x (c,i)) = mask (fun i => outgoing L x (c,i)) ∧
        mask (fun i => incoming L x (c,i)) ≠ 0 :=
      ⟨(mask_eq _ _).mpr (fun i => h.2.1 (c,i)),(mask_live _).mpr (h.2.2 c)⟩
    calc
      _ = ∏ _ : Fin m, (12 : ℤ) := prod_congr rfl fun c _ => ite_eq_left (hc c)
      _ = _ := by simp
  · rw [ite_eq_right h]
    by_cases hv : rootOK L x
    · simp only [mass,ite_eq_left hv,clause_signature]
      by_contra nz
      have all := Finset.prod_ne_zero_iff.mp nz
      have localOK (c : Fin m) : mask (fun i => incoming L x (c,i)) = mask (fun i => outgoing L x (c,i)) ∧
          mask (fun i => incoming L x (c,i)) ≠ 0 := by
        by_contra bad
        exact all c (mem_univ _) (ite_eq_right bad)
      exact h ⟨hv,fun o => (mask_eq _ _).mp (localOK o.1).1 o.2,
        fun c => (mask_live _).mp (localOK c).2⟩
    · simp [mass,hv]

def reads (a : Assignment n) (p : Lit n) := a p.1 == p.2
def satisfies (F : Formula n m) (a : Assignment n) := ∀ c : Fin m, ∃ i : Fin 3, reads a (F (c,i)) = true
def put (L : Layout n m) (a : Assignment n) : Edges L := fun p _ => reads a p

private theorem constant_chain {k : ℕ} (f : Fin (k+1) → Bool)
    (h : ∀ j : Fin k, f j.castSucc = f j.succ) (i : Fin (k+1)) : f i = f 0 := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact (h i).symm.trans ih

theorem is_assignment (L : Layout n m) (x : Edges L) (h : active L x) :
    x = put L (fun v => x (v,true) 0) := by
  funext p i
  have constant (p : Lit n) (i : Fin (L.len p+1)) : x p i = x p 0 := by
    apply constant_chain
    intro j
    have agree := h.2.1 (L.slot.symm ⟨p,j⟩)
    let agrees (z : (p : Lit n) × Fin (L.len p)) := x z.1 z.2.castSucc = x z.1 z.2.succ
    change agrees (L.slot (L.slot.symm ⟨p,j⟩)) at agree
    rw [L.slot.apply_symm_apply] at agree
    exact agree
  rw [constant]
  obtain ⟨v,b⟩ := p
  have opposite := (h.1 v).1
  cases b <;> cases h₀ : x (v,false) 0 <;> cases h₁ : x (v,true) 0 <;>
    simp_all [put,reads]

theorem assignment_active (L : Layout n m) (a : Assignment n) :
    active L (put L a) ↔ satisfies (fun o => (L.slot o).1) a := by
  have roots : rootOK L (put L a) := by
    intro v
    cases h : a v <;> simp [put,reads,h]
  simp [active,roots,incoming,outgoing,put,satisfies]

/-- The assignment is recovered from the first positive edge of each variable. -/
def activeEquiv (L : Layout n m) :
    {x : Edges L // active L x} ≃ {a : Assignment n // satisfies (fun o => (L.slot o).1) a} where
  toFun x := ⟨fun v => x.val (v,true) 0, (assignment_active _ _).mp (by
    rw [← is_assignment L x.val x.property]
    exact x.property)⟩
  invFun a := ⟨put L a.val,(assignment_active _ _).mpr a.property⟩
  left_inv x := Subtype.ext (is_assignment _ _ x.property).symm
  right_inv a := Subtype.ext (funext fun v => by simp [put,reads])

noncomputable def contraction (L : Layout n m) : ℤ := ∑ x : Edges L, mass L x

theorem contraction_count (L : Layout n m) :
    contraction L = (12 : ℤ)^m * Fintype.card {a : Assignment n // satisfies (fun o => (L.slot o).1) a} := by
  classical
  unfold contraction
  simp only [mass_eq]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := active L) (F := inferInstance) _ (fun _ => by simp)]
  simp [Fintype.card_congr (activeEquiv L),mul_comm]

/-- Interpret the three literals in each clause using the standard library's CNF. -/
def toCNF (F : Formula n m) : Std.Sat.CNF (Fin n) :=
  ⟨Array.ofFn fun c => Std.Sat.CNF.Clause.ofLiterals (List.ofFn fun i => F (c,i))⟩

theorem eval_iff (F : Formula n m) (a : Assignment n) :
    (toCNF F).eval a = true ↔ satisfies F a := by
  unfold Std.Sat.CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  simp only [toCNF,Array.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
    Std.Sat.CNF.Clause.eval,Std.Sat.CNF.Clause.literals_ofLiterals,List.any_eq_true,
    List.mem_ofFn,satisfies,reads]
  constructor
  · intro h c
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := h c
    exact ⟨i,hi⟩
  · intro h c
    obtain ⟨i,hi⟩ := h c
    exact ⟨_,⟨i,rfl⟩,hi⟩

theorem formula_contraction (F : Formula n m) :
    contraction (arrange F) = (12 : ℤ)^m * Fintype.card {a : Assignment n // (toCNF F).eval a = true} := by
  rw [contraction_count]
  congr 2
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun a => (eval_iff F a).symm)

theorem edge_count (L : Layout n m) :
    Fintype.card ((p : Lit n) × Fin (L.len p + 1)) = 3*m + 2*n := by
  have h := Fintype.card_congr L.slot
  simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_prod] at h ⊢
  rw [Finset.sum_add_distrib,← h]
  simp [Lit,Nat.mul_comm]

end D5.S3.Geometry.AngularReadouts.ThreeLiteralWireContraction
