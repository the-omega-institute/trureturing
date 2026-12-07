/- GID: D5/S3/Geometry/AngularReadouts/SlotCutFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotCutFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A factorization of the visible acceptance table gives separated polynomial factors. Evaluating separated factors on native slot words bounds the rank of any sampled table. -/
import D5.S3.Geometry.AngularReadouts.SingleWindowFactors

namespace D5.S3.Geometry.AngularReadouts.SlotCutFactors
open FreeSlotPolynomial PartialSlotFeasibility IntervalTape MvPolynomial
set_option autoImplicit false

abbrev Half (n : ℕ) := MvPolynomial (Fin n × Name) ℚ

def Separated (c n d : ℕ) (ws : List Window) : Prop :=
  ∃ (l : Fin d → Half c) (r : Fin d → Half n),
    unrestricted (c+n) ws=∑ k, rename (fun p : Fin c × Name => (Fin.castAdd n p.1,p.2)) (l k) *
      rename (fun p : Fin n × Name => (Fin.natAdd c p.1,p.2)) (r k)

theorem lift {c n d : ℕ} (ws : List Window) (ok : (Fin (c+n) → Name) → Bool)
    (spec : ∀ s, ok s=true ↔ feasible (fun i => some (s i)) ws)
    (L : (Fin c → Name) → Fin d → ℚ) (H : Fin d → (Fin n → Name) → ℚ)
    (fac : ∀ l r, (if ok (Fin.append l r) then (1:ℚ) else 0)=∑ k, L l k*H k r) :
    Separated c n d ws := by
  refine ⟨fun k => ∑ l : Fin c → Name, C (L l k) * ∏ i, X (i,l i),
    fun k => ∑ r : Fin n → Name, C (H k r) * ∏ i, X (i,r i),?_⟩
  rw [LaminarSlotPolynomial.visible_of_test _ _ ok spec]
  simp only [map_sum,map_mul,map_prod,rename_C,rename_X]
  rw [←SingleWindowFactors.regroup]
  let mono (l : Fin c → Name) (r : Fin n → Name) : Half (c+n) :=
    (∏ i, X (Fin.castAdd n i,l i)) * ∏ j, X (Fin.natAdd c j,r j)
  change _=∑ l, ∑ r, (∑ k, C (L l k)*C (H k r))*mono l r
  rw [←Fintype.sum_prod_type (fun p : (Fin c → Name) × (Fin n → Name) =>
    (∑ k, C (L p.1 k)*C (H k p.2))*mono p.1 p.2)]
  apply Fintype.sum_equiv (Fin.appendEquiv c n).symm
  intro s
  obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv c n (α:=Name)).surjective s
  simp only [Equiv.symm_apply_apply]
  change (if ok (Fin.append l r) then _ else 0) = (∑ k, C (L l k)*C (H k r))*mono l r
  have eq := congrArg (C : ℚ → Half (c+n)) (fac l r)
  simp only [map_sum,map_mul] at eq
  rw [←eq]
  cases yes : ok (Fin.append l r) <;> simp [mono,Fin.prod_univ_add]

open scoped Classical in
theorem sample {c n d : ℕ} {I J : Type} [Fintype I] [Fintype J] (ws : List Window)
    (x : I → Fin c → Name) (y : J → Fin n → Name) (matrix : Matrix I J ℚ)
    (entry : ∀ i j, matrix i j =
      if feasible (fun t => some (Fin.append (x i) (y j) t)) ws then 1 else 0)
    (h : Separated c n d ws) : matrix.rank ≤ d := by
  obtain ⟨l,r,fac⟩ := h
  let lhs : Matrix I (Fin d) ℚ := Matrix.of fun s k => eval (SingleWindowFactors.select (x s)) (l k)
  let rhs : Matrix (Fin d) J ℚ := Matrix.of fun k t => eval (SingleWindowFactors.select (y t)) (r k)
  have matrixEq : matrix=lhs*rhs := by
    ext s t
    let word := Fin.append (x s) (y t)
    have row : SingleWindowFactors.select word ∘ (fun p : Fin c × Name => (Fin.castAdd n p.1,p.2))=
        SingleWindowFactors.select (x s) := by
      funext p; simp only [word,SingleWindowFactors.select,Function.comp_apply,Fin.append_left]
    have col : SingleWindowFactors.select word ∘ (fun p : Fin n × Name => (Fin.natAdd c p.1,p.2))=
        SingleWindowFactors.select (y t) := by
      funext p; simp only [word,SingleWindowFactors.select,Function.comp_apply,Fin.append_right]
    have eq := congrArg (eval (SingleWindowFactors.select word)) fac
    simpa only [SingleWindowFactors.select_record,entry,Matrix.mul_apply,map_sum,map_mul,
      eval_rename,row,col,lhs,rhs,Matrix.of_apply] using eq
  have le := (Matrix.rank_mul_le_left lhs rhs).trans lhs.rank_le_card_width
  simpa only [←matrixEq,Fintype.card_fin] using le

end D5.S3.Geometry.AngularReadouts.SlotCutFactors
