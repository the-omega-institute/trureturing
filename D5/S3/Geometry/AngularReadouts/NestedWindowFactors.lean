/- GID: D5/S3/Geometry/AngularReadouts/NestedWindowFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/NestedWindowFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nested-window polynomials have sharp separated-product counts attained on sixteen frames over the rationals. -/
import D5.S3.Geometry.AngularReadouts.NestedWindowRank

namespace D5.S3.Geometry.AngularReadouts.NestedWindowFactors
open SingleWindowStates SingleWindowRank NestedWindowStates NestedWindowRank IntervalTape FreeSlotPolynomial
open PartialSlotFeasibility MvPolynomial
set_option autoImplicit false
variable {R : Type} [CommRing R] [Algebra ℚ R]

def value (c n : ℕ) (o w : Window) (v : Fin (c+n) → Name → R) : R :=
  ∑ k : Index o.color w.color,
    (∑ l : Fin c → Name, algebraMap ℚ R (leftEntry o.color w.color (classifyPair 0 o w l) k) *
      ∏ i, v (Fin.castAdd n i) (l i)) *
    (∑ r : Fin n → Name, algebraMap ℚ R (rightEntry o.color w.color k (classifyPair c o w r)) *
      ∏ i, v (Fin.natAdd c i) (r i))

theorem polynomial (c n : ℕ) (o w : Window) (nest : Nested o w) :
    unrestricted (c+n) [o,w]=value c n o w (fun i s => X (i,s)) := by
  let ok (s : Fin (c+n) → Name) := NestedWindowStates.accepts o w (fun i => s (Fin.castAdd n i))
    (fun i => s (Fin.natAdd c i))
  have spec (s : Fin (c+n) → Name) : ok s=true ↔ feasible (fun i => some (s i)) [o,w] :=
    (feasible_split o w nest ..).trans (by rw [Fin.append_castAdd_natAdd (f:=fun i => some (s i))])
  rw [LaminarSlotPolynomial.visible_of_test _ _ ok spec,value,←SingleWindowFactors.regroup]
  let L (l : Fin c → Name) k := leftEntry o.color w.color (classifyPair 0 o w l) k
  let H k (r : Fin n → Name) := rightEntry o.color w.color k (classifyPair c o w r)
  let mono (l : Fin c → Name) (r : Fin n → Name) : MvPolynomial (Fin (c+n) × Name) ℚ :=
    (∏ i, X (Fin.castAdd n i,l i)) * ∏ j, X (Fin.natAdd c j,r j)
  change _=∑ l, ∑ r, (∑ k, algebraMap ℚ _ (L l k)*algebraMap ℚ _ (H k r))*mono l r
  rw [←Fintype.sum_prod_type (fun p : (Fin c → Name) × (Fin n → Name) =>
    (∑ k, algebraMap ℚ _ (L p.1 k)*algebraMap ℚ _ (H k p.2))*mono p.1 p.2)]
  apply Fintype.sum_equiv (Fin.appendEquiv c n).symm
  intro s
  obtain ⟨⟨l,r⟩,rfl⟩ := (Fin.appendEquiv c n (α:=Name)).surjective s
  simp only [Equiv.symm_apply_apply]
  change (if ok (Fin.append l r) then _ else 0) =
    (∑ k, algebraMap ℚ _ (L l k)*algebraMap ℚ _ (H k r))*mono l r
  have eq := congrArg (algebraMap ℚ (MvPolynomial (Fin (c+n) × Name) ℚ))
    (NestedWindowRank.separated o.color w.color (classifyPair 0 o w l) (classifyPair c o w r))
  simp only [map_sum,map_mul,reads] at eq
  rw [←eq]
  cases h : NestedWindowStates.accepts o w l r <;> simp [ok,mono,h,Fin.prod_univ_add]

/-- The lower bound tests arbitrary left-only and right-only polynomial factors
    at the native slot words that realize every pair of states. -/
theorem polynomial_lower_bound (a b : Fin 3) {d : ℕ}
    (l r : Fin d → MvPolynomial (Fin 8 × Name) ℚ)
    (fac : unrestricted (8+8) [⟨0,16,a⟩,⟨4,12,b⟩] =
      ∑ k, rename (fun p : Fin 8 × Name => (Fin.castAdd 8 p.1,p.2)) (l k) *
        rename (fun p : Fin 8 × Name => (Fin.natAdd 8 p.1,p.2)) (r k)) :
    width (a-b)*width b ≤ d := by
  let lhs : Matrix Pair (Fin d) ℚ := Matrix.of fun s k => eval (SingleWindowFactors.select (leftWord s)) (l k)
  let rhs : Matrix (Fin d) Pair ℚ := Matrix.of fun k u => eval (SingleWindowFactors.select (rightWord u)) (r k)
  have matrixEq : boundary a b=lhs*rhs := by
    ext s u
    let word := Fin.append (leftWord s) (rightWord u)
    have mask : (fun i => some (word i)) =
        Fin.append (fun i => some (leftWord s i)) (fun i => some (rightWord u i)) := by
      funext i; induction i using Fin.addCases <;> simp only [word,Fin.append_left,Fin.append_right]
    have row : SingleWindowFactors.select word ∘ (fun p : Fin 8 × Name => (Fin.castAdd 8 p.1,p.2))=
        SingleWindowFactors.select (leftWord s) := by
      funext p; simp only [word,SingleWindowFactors.select,Function.comp_apply,Fin.append_left]
    have col : SingleWindowFactors.select word ∘ (fun p : Fin 8 × Name => (Fin.natAdd 8 p.1,p.2))=
        SingleWindowFactors.select (rightWord u) := by
      funext p; simp only [word,SingleWindowFactors.select,Function.comp_apply,Fin.append_right]
    have eq := congrArg (eval (SingleWindowFactors.select word)) fac
    have nested : Nested ⟨0,16,a⟩ ⟨4,12,b⟩ := ⟨(by decide : 0 ≤ 4),(by decide : 12 ≤ 16)⟩
    rw [←sixteen a b s u]
    cases h : NestedWindowStates.accepts ⟨0,16,a⟩ ⟨4,12,b⟩ (leftWord s) (rightWord u) <;>
      simpa only [SingleWindowFactors.select_record,mask,←feasible_split _ _ nested,h,Matrix.mul_apply,
        map_sum,map_mul,eval_rename,row,col,lhs,rhs,Matrix.of_apply,Bool.false_eq_true,ite_false,ite_true] using eq
  have le := (Matrix.rank_mul_le_left lhs rhs).trans lhs.rank_le_card_width
  simpa only [←matrixEq,NestedWindowRank.rank,Fintype.card_fin] using le

end D5.S3.Geometry.AngularReadouts.NestedWindowFactors
