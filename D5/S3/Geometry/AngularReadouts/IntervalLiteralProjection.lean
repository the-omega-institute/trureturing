/- GID: D5/S3/Geometry/AngularReadouts/IntervalLiteralProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalLiteralProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complementary Boolean frame slots and one directed ban per binary clause transfer the literal witness polynomial to contiguous windows. -/
import D5.S3.Geometry.AngularReadouts.IntervalWeightedSum
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWitnessPolynomial

namespace D5.S3.Geometry.AngularReadouts.IntervalLiteralProjection
open ThreeLiteralWireContraction ThreeLiteralWitnessPolynomial IntervalDifferenceCompiler
open IntervalWeightedSum IntervalRayColoring
set_option autoImplicit false
variable {q m : ℕ}

def pos (i : Fin q) : Fin (q+q) := finSumFinEquiv (.inl i)
def neg (i : Fin q) : Fin (q+q) := finSumFinEquiv (.inr i)
def wire (p : Lit q) : Fin (q+q) := if p.2 then pos p.1 else neg p.1
def opposite (p : Lit q) : Lit q := (p.1,!p.2)

def encode (a : Assignment q) : Assignment (q+q) := fun i =>
  Sum.elim a (fun k => !a k) (finSumFinEquiv.symm i)

private theorem encode_pos (a : Assignment q) (i : Fin q) : encode a (pos i) = a i := by
  simp only [encode,pos,Equiv.symm_apply_apply,Sum.elim_inl]

private theorem encode_neg (a : Assignment q) (i : Fin q) : encode a (neg i) = !a i := by
  simp only [encode,neg,Equiv.symm_apply_apply,Sum.elim_inr]

private theorem on_wire (a : Assignment q) (p : Lit q) : encode a (wire p) = reads a p := by
  obtain ⟨i,b⟩ := p
  cases b <;> cases h : a i <;> simp [wire,encode_pos,encode_neg,reads,h]

private theorem on_opposite (a : Assignment q) (p : Lit q) : reads a (opposite p) = !reads a p := by
  obtain ⟨i,b⟩ := p
  cases b <;> cases h : a i <;> simp [reads,opposite,h]

def bans (F : Formula q m) : List (Ban (q+q)) :=
  List.ofFn (fun i : Fin q => ⟨pos i,neg i,0⟩) ++
  List.ofFn (fun i : Fin m => ⟨wire (opposite (F (i,0))),wire (F (i,1)),2⟩)

theorem ban_count (F : Formula q m) : (bans F).length=q+m := by simp [bans]

private theorem valid_iff (F : Formula q m) (b : Assignment (q+q)) :
    Valid b (bans F) ↔
      (∀ i, b (neg i) = !b (pos i)) ∧
      ∀ i, bit (b (wire (F (i,1)))) - bit (b (wire (opposite (F (i,0)))) ) ≠ 2 := by
  have comp : ∀ x y, bit y - bit x ≠ 0 ↔ y = !x := by decide
  unfold Valid bans
  rw [List.forall_mem_append]
  simp only [List.forall_mem_ofFn_iff,Allows,comp]

private theorem reconstruct (b : Assignment (q+q)) (h : ∀ i, b (neg i) = !b (pos i)) :
    encode (b ∘ pos) = b := by
  funext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl k => exact encode_pos _ k
  | inr k => exact (encode_neg _ k).trans (h k).symm

private theorem encoded_iff (F : Formula q m) (a : Assignment q)
    (dup : ∀ i, F (i,1)=F (i,2)) :
    Valid (encode a) (bans F) ↔ (toCNF F).eval a=true := by
  rw [valid_iff,eval_iff]
  have comps : ∀ i, encode a (neg i) = !encode a (pos i) := by simp only [encode_neg,encode_pos,implies_true]
  simp only [comps,implies_true,true_and,on_wire,on_opposite,satisfies]
  apply forall_congr'
  intro i
  change _ ↔ ∃ p : Fin 3, reads a (F (i,p)) = true
  simp [Fin.exists_fin_succ,← dup i]
  cases reads a (F (i,0)) <;> cases reads a (F (i,1)) <;> decide

private def assignmentEquiv (F : Formula q m) (dup : ∀ i, F (i,1)=F (i,2)) :
    {a : Assignment q // (toCNF F).eval a=true} ≃
    {b : Assignment (q+q) // Valid b (bans F)} where
  toFun a := ⟨encode a.val,(encoded_iff F a.val dup).mpr a.property⟩
  invFun b := ⟨b.val ∘ pos,(encoded_iff F _ dup).mp (by
    rw [reconstruct _ ((valid_iff F _).mp b.property).1]; exact b.property)⟩
  left_inv a := Subtype.ext (funext (encode_pos a.val))
  right_inv b := Subtype.ext (reconstruct _ ((valid_iff F _).mp b.property).1)

def weights {R : Type*} [One R] (w : Fin q → R) (i : Fin (q+q)) :=
  Sum.elim w (fun _ => 1) (finSumFinEquiv.symm i)

private theorem encode_monomial {R : Type*} [CommSemiring R] (w : Fin q → R) (a : Assignment q) :
    monomial (weights w) (encode a) = monomial w a := by
  unfold monomial
  rw [← finSumFinEquiv.prod_comp (fun i => if encode a i then weights w i else 1),
    Fintype.prod_sum_type]
  simp only [encode,weights,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,ite_self,Finset.prod_const_one,mul_one]

theorem literal_sum {R : Type*} [CommSemiring R] [Algebra ℚ R] (F : Formula q m)
    (dup : ∀ i, F (i,1)=F (i,2)) (w : Fin q → R) :
    partition (weights w) (bans F) =
      (2:R)^(q+q+(q+m)) * MvPolynomial.aeval w (witnesses F) := by
  classical
  rw [weighted,ban_count,eval_witness,← (assignmentEquiv F dup).sum_comp]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => encode_monomial w a.val)

end D5.S3.Geometry.AngularReadouts.IntervalLiteralProjection
