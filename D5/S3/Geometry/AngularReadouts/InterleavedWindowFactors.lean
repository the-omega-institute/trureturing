/- GID: D5/S3/Geometry/AngularReadouts/InterleavedWindowFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/InterleavedWindowFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rational compatibility rank bounds separated products for interleaved windows and is attained on sixteen frames. -/
import D5.S3.Geometry.AngularReadouts.InterleavedWindowStates

namespace D5.S3.Geometry.AngularReadouts.InterleavedWindowFactors
open IntervalTape FreeSlotPolynomial PartialSlotFeasibility LaminarSlotWindows
open NestedWindowStates NestedWindowRank MvPolynomial
open InterleavedWindowStates (Interleaved compatible overlap)
set_option autoImplicit false

def boundary (a b : Fin 3) : Matrix Pair Pair ℚ :=
  Matrix.of fun l r => if compatible (residue a) (residue b) l r then 1 else 0

private theorem columns {I J : Type} [Fintype I] [Fintype J] (m : Matrix I J ℚ) :
    ∃ (l : I → Fin m.rank → ℚ) (r : Fin m.rank → J → ℚ),
      ∀ i j, m i j=∑ k, l i k*r k j := by
  classical
  rw [m.rank_eq_finrank_span_cols]
  let S := Submodule.span ℚ (Set.range m.col)
  let basis := Module.finBasis ℚ S
  let column (j : J) : S := ⟨m.col j,Submodule.subset_span ⟨j,rfl⟩⟩
  refine ⟨fun i k => (basis k).val i,fun k j => basis.repr (column j) k,?_⟩
  intro i j
  have eq := congrArg (fun v : S => v.val i) (basis.sum_repr (column j))
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul] at eq
  trans (∑ k, basis.repr (column j) k * (basis k).val i)
  · exact eq.symm
  · apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]

abbrev Half (n : ℕ) := MvPolynomial (Fin n × Name) ℚ

/-- A product can use arbitrary polynomials on each side of the specified cut. -/
def Separated (c n d : ℕ) (ws : List Window) : Prop :=
  ∃ (l : Fin d → Half c) (r : Fin d → Half n),
    unrestricted (c+n) ws=∑ k, rename (fun p : Fin c × Name => (Fin.castAdd n p.1,p.2)) (l k) *
      rename (fun p : Fin n × Name => (Fin.natAdd c p.1,p.2)) (r k)

theorem upper (c n : ℕ) (u v : Window) (h : Interleaved u v c) :
    Separated c n (boundary u.color v.color).rank [u,v] := by
  obtain ⟨la,rb,fac⟩ := columns (boundary u.color v.color)
  let L (l : Fin c → Name) k := la (classifyPair 0 u (overlap u v) l) k
  let H k (r : Fin n → Name) := rb k (classifyPair c v (overlap u v) r)
  refine ⟨fun k => ∑ l : Fin c → Name, C (L l k) * ∏ i, X (i,l i),
    fun k => ∑ r : Fin n → Name, C (H k r) * ∏ i, X (i,r i),?_⟩
  let ok (s : Fin (c+n) → Name) := InterleavedWindowStates.accepts u v
    (fun i => s (Fin.castAdd n i)) (fun i => s (Fin.natAdd c i))
  have spec (s : Fin (c+n) → Name) : ok s=true ↔ feasible (fun i => some (s i)) [u,v] :=
    (InterleavedWindowStates.feasible_split u v h ..).trans (by rw [Fin.append_castAdd_natAdd (f:=fun i => some (s i))])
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
  have eq := congrArg (C : ℚ → Half (c+n))
    (fac (classifyPair 0 u (overlap u v) l) (classifyPair c v (overlap u v) r))
  simp only [map_sum,map_mul] at eq
  rw [←eq]
  change _ = C (if InterleavedWindowStates.accepts u v l r then 1 else 0) * mono l r
  cases yes : InterleavedWindowStates.accepts u v l r <;> simp [ok,mono,yes,Fin.prod_univ_add]

theorem lower (a b : Fin 3) {d : ℕ} (h : Separated 8 8 d [⟨0,12,a⟩,⟨4,16,b⟩]) :
    (boundary a b).rank ≤ d := by
  obtain ⟨l,r,fac⟩ := h
  let lhs : Matrix Pair (Fin d) ℚ := Matrix.of fun s k => eval (SingleWindowFactors.select (leftWord s)) (l k)
  let rhs : Matrix (Fin d) Pair ℚ := Matrix.of fun k t => eval (SingleWindowFactors.select (rightWord t)) (r k)
  have matrixEq : boundary a b=lhs*rhs := by
    ext s t
    let word := Fin.append (leftWord s) (rightWord t)
    have mask : (fun i => some (word i)) =
        Fin.append (fun i => some (leftWord s i)) (fun i => some (rightWord t i)) := by
      funext i; induction i using Fin.addCases <;> simp only [word,Fin.append_left,Fin.append_right]
    have row : SingleWindowFactors.select word ∘ (fun p : Fin 8 × Name => (Fin.castAdd 8 p.1,p.2))=
        SingleWindowFactors.select (leftWord s) := by
      funext p; simp only [word,SingleWindowFactors.select,Function.comp_apply,Fin.append_left]
    have col : SingleWindowFactors.select word ∘ (fun p : Fin 8 × Name => (Fin.natAdd 8 p.1,p.2))=
        SingleWindowFactors.select (rightWord t) := by
      funext p; simp only [word,SingleWindowFactors.select,Function.comp_apply,Fin.append_right]
    have eq := congrArg (eval (SingleWindowFactors.select word)) fac
    cases yes : compatible (residue a) (residue b) s t <;>
      simpa only [SingleWindowFactors.select_record,mask,←InterleavedWindowStates.sixteen,yes,
        boundary,Matrix.of_apply,Matrix.mul_apply,map_sum,map_mul,eval_rename,row,col,lhs,rhs,
        Bool.false_eq_true,ite_false,ite_true] using eq
  have le := (Matrix.rank_mul_le_left lhs rhs).trans lhs.rank_le_card_width
  simpa only [←matrixEq,Fintype.card_fin] using le

end D5.S3.Geometry.AngularReadouts.InterleavedWindowFactors
