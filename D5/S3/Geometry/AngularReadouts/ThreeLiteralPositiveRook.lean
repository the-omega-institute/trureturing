/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralPositiveRook
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralPositiveRook
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A deterministic Boolean OR along each row completes the rook constraints to a three-literal perfect-matching formula with a unique prefix assignment. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralRookAssignments

import D5.S3.Geometry.AngularReadouts.ThreeLiteralWitnessPolynomial
import D5.S3.Geometry.AngularReadouts.AngularTileGrid

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralPositiveRook
open ThreeLiteralWireContraction ThreeLiteralRookClauses ThreeLiteralRookAssignments RookCancellation
set_option autoImplicit false
variable {n : ℕ}

abbrev Cuts (n : ℕ) := n*(n+1)
abbrev Vars (n : ℕ) := Area n+Cuts n
abbrev Count (n : ℕ) := Clauses n+(n*2+Area n*3)

def edge (x : Fin (Area n)) : Fin (Vars n) := finSumFinEquiv (.inl x)
def state (i : Fin n) (t : Fin (n+1)) : Fin (Vars n) := finSumFinEquiv (.inr (finProdFinEquiv (i,t)))

private def gate {q : ℕ} (u x v : Fin q) (k p : Fin 3) : Lit q :=
  if k=0 then (if p=0 then (u,false) else (v,true))
  else if k=1 then (if p=0 then (x,false) else (v,true))
  else if p=0 then (v,false) else if p=1 then (u,true) else (x,true)

private theorem gate_iff {q : ℕ} (a : Assignment q) (u x v : Fin q) :
    (∀ k : Fin 3, ∃ p : Fin 3, reads a (gate u x v k p) = true) ↔ a v = (a u || a x) := by
  cases hu : a u <;> cases hx : a x <;> cases hv : a v <;>
    simp [Fin.forall_fin_succ,Fin.exists_fin_succ,gate,reads,hu,hx,hv]

private def pins (n : ℕ) := (finProdFinEquiv : (Fin n × Fin 2) ≃ Fin (n*2))
private def gates (n : ℕ) := (finProdFinEquiv : (Fin (Area n) × Fin 3) ≃ Fin (Area n*3))

def formula (n : ℕ) : Formula (Vars n) (Count n) := fun o =>
  match finSumFinEquiv.symm o.1 with
  | .inl c => (edge ((board n (c,o.2)).1),(board n (c,o.2)).2)
  | .inr a =>
    match finSumFinEquiv.symm a with
    | .inl e => let (i,t) := (pins n).symm e
                if t=0 then (state i 0,false) else (state i (Fin.last n),true)
    | .inr e => let (xy,k) := (gates n).symm e
                let (i,j) := finProdFinEquiv.symm xy
                gate (state i j.castSucc) (edge xy) (state i j.succ) k o.2

def RowSystem (a : Assignment (Vars n)) :=
  Rooks (a ∘ edge) ∧ (∀ i, a (state i 0) = false ∧ a (state i (Fin.last n)) = true) ∧
  ∀ i j, a (state i j.succ) = (a (state i j.castSucc) || a (edge (cell i j)))

theorem formula_iff (a : Assignment (Vars n)) : (toCNF (formula n)).eval a = true ↔ RowSystem a := by
  rw [eval_iff]
  unfold RowSystem
  rw [← board_iff,eval_iff]
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro c
      simpa [formula,reads] using h (finSumFinEquiv (.inl c))
    · intro i
      constructor
      · have ht := h (finSumFinEquiv (.inr (finSumFinEquiv (.inl (pins n (i,0)))) ))
        simpa only [formula,Equiv.symm_apply_apply,ite_true,reads,beq_iff_eq,exists_const] using ht
      · have ht := h (finSumFinEquiv (.inr (finSumFinEquiv (.inl (pins n (i,1)))) ))
        simpa only [formula,Equiv.symm_apply_apply,show (1 : Fin 2) ≠ 0 by decide,ite_false,reads,beq_iff_eq,exists_const] using ht
    · intro i j
      apply (gate_iff ..).mp
      intro k
      have ht := h (finSumFinEquiv (.inr (finSumFinEquiv (.inr (gates n (cell i j,k))))))
      simpa only [formula,cell,Equiv.symm_apply_apply] using ht
  · rintro ⟨hb,hp,hg⟩ c
    obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective c
    cases s with
    | inl c => simpa [formula,reads] using hb c
    | inr s =>
      obtain ⟨t,rfl⟩ := finSumFinEquiv.surjective s
      cases t with
      | inl t =>
        obtain ⟨⟨i,t⟩,rfl⟩ := (pins n).surjective t
        use 0
        simp only [formula,Equiv.symm_apply_apply]
        split <;> simp [reads,hp]
      | inr t =>
        obtain ⟨⟨xy,k⟩,rfl⟩ := (gates n).surjective t
        obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective xy
        simpa only [formula,cell,Equiv.symm_apply_apply] using (gate_iff ..).mpr (hg i j) k

def seen (a : Assignment (Area n)) (i : Fin n) (t : Fin (n+1)) : Bool :=
  decide (∃ j : Fin n, j.val < t.val ∧ a (cell i j) = true)

private theorem seen_step (a : Assignment (Area n)) (i j : Fin n) :
    seen a i j.succ = (seen a i j.castSucc || a (cell i j)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [seen,decide_eq_true_eq,Bool.or_eq_true,Fin.val_succ,Fin.val_castSucc]
  constructor
  · rintro ⟨k,hk,ha⟩
    by_cases e : k=j
    · exact Or.inr (e ▸ ha)
    · exact Or.inl ⟨k,by have ne := Fin.val_ne_of_ne e; omega,ha⟩
  · rintro (⟨k,hk,ha⟩ | ha)
    · exact ⟨k,by omega,ha⟩
    · exact ⟨j,by omega,ha⟩

theorem system_state {a : Assignment (Vars n)} (h : RowSystem a) (i : Fin n) (t : Fin (n+1)) :
    a (state i t) = seen (a ∘ edge) i t := by
  induction t using Fin.induction with
  | zero => simpa [seen] using (h.2.1 i).1
  | succ j ih => rw [h.2.2,seen_step,ih]; rfl

/-- The polynomial has one original variable per cell and one auxiliary variable per cut. -/
def extend (g : Assignment (Area n)) (v : Fin (Vars n)) : Bool :=
  Sum.elim g (fun ij => let (i,t) := finProdFinEquiv.symm ij; seen g i t) (finSumFinEquiv.symm v)

@[simp] theorem extend_edge (g : Assignment (Area n)) (x : Fin (Area n)) :
    extend g (edge x) = g x := by simp only [extend,edge,Equiv.symm_apply_apply,Sum.elim_inl]

@[simp] theorem extend_state (g : Assignment (Area n)) (i : Fin n) (t : Fin (n+1)) :
    extend g (state i t) = seen g i t := by
  simp only [extend,state,Equiv.symm_apply_apply,Sum.elim_inr]

def permBoard (σ : Equiv.Perm (Fin n)) (x : Fin (Area n)) : Bool :=
  let (i,j) := finProdFinEquiv.symm x
  decide (σ j = i)

@[simp] theorem perm_cell (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permBoard σ (cell i j) = decide (σ j = i) := by simp [permBoard,cell]

private theorem encode_ok (σ : Equiv.Perm (Fin n)) :
    (toCNF (formula n)).eval (extend (permBoard σ)) = true := by
  rw [formula_iff]
  constructor
  · constructor
    · intro i j k
      simp only [Function.comp_apply,extend_edge,perm_cell,decide_eq_true_eq]
      intro hj hk
      exact σ.injective (hj.trans hk.symm)
    · intro j i k
      simp only [Function.comp_apply,extend_edge,perm_cell,decide_eq_true_eq]
      intro hi hk
      exact hi.symm.trans hk
  · constructor
    · intro i
      simp only [extend_state,seen,Fin.val_zero,Nat.not_lt_zero,false_and,exists_false,
        decide_false,Fin.val_last,decide_eq_true_eq,true_and]
      exact ⟨σ.symm i,(σ.symm i).isLt,by simp⟩
    · intro i j
      simp only [extend_state,extend_edge,seen_step]

private theorem encode_onto (a : Assignment (Vars n)) (h : RowSystem a) :
    ∃ σ : Equiv.Perm (Fin n), extend (permBoard σ) = a := by
  have row (i : Fin n) : ∃ j, a (edge (cell i j)) = true := by
    have hp := (system_state h i (Fin.last n)).symm.trans (h.2.1 i).2
    obtain ⟨j,_,hj⟩ := of_decide_eq_true hp
    exact ⟨j,hj⟩
  let g (i : Fin n) := (row i).choose
  have hg i : a (edge (cell i (g i))) = true := (row i).choose_spec
  have inj : Function.Injective g := by
    intro i k e
    exact h.1.2 (g i) i k (hg i) (e ▸ hg k)
  let e := Equiv.ofBijective g inj.bijective_of_finite
  have eq : permBoard e.symm = a ∘ edge := by
    funext x
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective x
    change permBoard e.symm (cell i j) = a (edge (cell i j))
    rw [perm_cell]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,e.symm_apply_eq]
    constructor
    · rintro rfl
      exact hg i
    · intro hj
      exact h.1.1 i j (g i) hj (hg i)
  refine ⟨e.symm,?_⟩
  funext v
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective v
  cases z with
  | inl x => exact (extend_edge ..).trans (congrFun eq x)
  | inr z =>
    obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective z
    change extend (permBoard e.symm) (state i t) = a (state i t)
    rw [extend_state,eq,← system_state h]

noncomputable def assignmentEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {a : Assignment (Vars n) // (toCNF (formula n)).eval a = true} :=
  Equiv.ofBijective (fun σ => ⟨extend (permBoard σ),encode_ok σ⟩) (by
    constructor
    · intro σ τ he
      apply Equiv.ext
      intro j
      have h := congrFun (congrArg Subtype.val he) (edge (cell (σ j) j))
      exact (show τ j = σ j by simpa using h.symm).symm
    · intro a
      obtain ⟨σ,eq⟩ := encode_onto a.val ((formula_iff _).mp a.property)
      exact ⟨σ,Subtype.ext eq⟩)

open ThreeLiteralWitnessPolynomial MvPolynomial Finset

def inputWeight {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R) (v : Fin (Vars n)) : R :=
  Sum.elim (fun x => let (i,j) := finProdFinEquiv.symm x; A i j) (fun _ => 1)
    (finSumFinEquiv.symm v)

@[simp] theorem weight_cell {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    inputWeight A (edge (cell i j)) = A i j := by simp only [inputWeight,edge,cell,Equiv.symm_apply_apply,Sum.elim_inl]

@[simp] theorem weight_state {R : Type*} [One R] (A : Matrix (Fin n) (Fin n) R) (i : Fin n) (t : Fin (n+1)) :
    inputWeight A (state i t) = 1 := by simp [inputWeight,state]

private theorem product_perm {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) (σ : Equiv.Perm (Fin n)) :
    (∏ v, if extend (permBoard σ) v then inputWeight A v else 1) = ∏ j, A (σ j) j := by
  rw [← finSumFinEquiv.prod_comp (fun v : Fin (Vars n) => if extend (permBoard σ) v then inputWeight A v else 1),
    Fintype.prod_sum_type]
  have aux (x : Fin (Cuts n)) : inputWeight A (finSumFinEquiv (.inr x)) = 1 := by
    obtain ⟨⟨i,t⟩,rfl⟩ := finProdFinEquiv.surjective x
    exact weight_state A i t
  simp only [aux,ite_self,prod_const_one,mul_one]
  change (∏ x : Fin (Area n), if extend (permBoard σ) (edge x) then inputWeight A (edge x) else 1) = _
  rw [← finProdFinEquiv.prod_comp (fun x : Fin (Area n) => if extend (permBoard σ) (edge x) then inputWeight A (edge x) else 1),
    Fintype.prod_prod_type_right]
  apply prod_congr rfl
  intro j _
  change (∏ i, if extend (permBoard σ) (edge (cell i j)) then inputWeight A (edge (cell i j)) else 1) = _
  simp

theorem positive_permanent {R : Type*} [CommSemiring R] [Algebra ℚ R] (A : Matrix (Fin n) (Fin n) R) :
    aeval (inputWeight A) (witnesses (formula n)) = A.permanent := by
  classical
  rw [eval_witness,← (assignmentEquiv n).sum_comp]
  exact sum_congr rfl fun σ _ => product_perm A σ

theorem angular_positive (n : ℕ) :
    let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℚ) := Matrix.of fun i j => X (i,j)
    aeval (inputWeight A) (witnesses (formula n)) = AngularTileGrid.polynomial n := by
  rw [AngularTileGrid.polynomial_eq_permanent]
  exact positive_permanent _

theorem model_count (n : ℕ) :
    Fintype.card {a : Assignment (Vars n) // (toCNF (formula n)).eval a = true} = n.factorial := by
  rw [← Fintype.card_congr (assignmentEquiv n),Fintype.card_perm, Fintype.card_fin]

end D5.S3.Geometry.AngularReadouts.ThreeLiteralPositiveRook
