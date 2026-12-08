/- GID: D5/S3/Geometry/AngularReadouts/BicliqueClauseSelectors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueClauseSelectors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every satisfying Boolean assignment has exactly one first-true selector per three-literal clause and one supported residue on each of its six private ports. -/
import D5.S3.Geometry.AngularReadouts.BicliqueSelectorPorts
import D5.S3.Geometry.AngularReadouts.ThreeLiteralWitnessPolynomial

namespace D5.S3.Geometry.AngularReadouts.BicliqueClauseSelectors
open BicliquePairPorts BicliqueSelectorPorts BicliqueSupportWindows ThreeLiteralWireContraction MvPolynomial
set_option autoImplicit false
variable {n m : ℕ} {R : Type} [CommSemiring R]

/-- All pairs (candidate position, earlier or equal position). -/
def triangle : Fin 6 → Fin 3 × Fin 3 := ![(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)]

def forbidden (sign : Bool) (t p : Fin 3) := if p=t then !sign else sign

def port (F : Formula n m) (c : Fin m) (k : Fin 6) : Column (n+m) :=
  let (t,p) := triangle k
  let lit := F (c,p)
  ⟨exclude (forbidden lit.2 t p) t,finSumFinEquiv (.inl lit.1),finSumFinEquiv (.inr c),
    fun h => by cases finSumFinEquiv.injective h⟩

def columns (F : Formula n m) (j : Fin (m*6)) := let (c,k) := finProdFinEquiv.symm j; port F c k

def combine {A B C : Type} (f : A → C) (g : B → C) (a : Fin n → A) (b : Fin m → B) (i : Fin (n+m)) :=
  Sum.elim (f ∘ a) (g ∘ b) (finSumFinEquiv.symm i)

def leafWeight (w : Fin n → R) (i : Fin (n+m)) (x : Z) : R :=
  Sum.elim (fun i => weight (w i) x) (fun _ => if x.val<3 then 1 else 0) (finSumFinEquiv.symm i)

private theorem pos_expand (x : Z) : (if x.val<3 then (1:R) else 0) =
    ∑ s : Fin 3, if x=position s then 1 else 0 := by
  have h : ∀ x : Z, (if x.val<3 then 1 else 0 : ℕ) =
      ∑ s : Fin 3, if x=position s then 1 else 0 := by decide
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_sum] using congrArg (Nat.cast (R:=R)) (h x)

private theorem palettes (w : Fin n → R) (f : (Fin (n+m) → Z) → R) :
    (∑ p, (∏ i, leafWeight w i (p i)) * f p) =
    ∑ a : Fin n → Bool, (∏ i, if a i then w i else 1) * ∑ b : Fin m → Fin 3, f (combine bit position a b) := by
  let e := (Equiv.arrowCongr (finSumFinEquiv : Fin n ⊕ Fin m ≃ _) (Equiv.refl Z)).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) Z)
  rw [← e.symm.sum_comp,Fintype.sum_prod_type]
  have row (a : Fin n → Z) (b : Fin m → Z) :
      (∏ i, leafWeight w i (e.symm (a,b) i)) = (∏ i, weight (w i) (a i)) * ∏ j, if (b j).val<3 then 1 else 0 := by
    rw [← finSumFinEquiv.prod_comp (fun i => leafWeight w i (e.symm (a,b) i)),Fintype.prod_sum_type]
    simp [e,leafWeight]
  simp only [row,mul_assoc,← Finset.mul_sum]
  simp only [weight_expand]
  rw [BicliqueSupportSum.expand bit (fun i b => if b then w i else 1)]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  simp only [pos_expand (R:=R)]
  rw [BicliqueSupportSum.expand position (fun (_ : Fin m) (_ : Fin 3) => (1:R))]
  simp only [Finset.prod_const_one,one_mul]
  rfl

def first (values : Fin 3 → Bool) : Fin 3 := if values 0 then 0 else if values 1 then 1 else 2

private theorem local_rule : ∀ (a pol : Fin 3 → Bool) (s : Fin 3),
    (∀ k : Fin 6, ¬(a (triangle k).2=forbidden (pol (triangle k).2) (triangle k).1 (triangle k).2 ∧ s=(triangle k).1)) ↔
      (∃ p, a p=pol p) ∧ s=first (fun p => a p == pol p) := by decide

def selected (F : Formula n m) (a : Assignment n) (c : Fin m) := first (fun p => reads a (F (c,p)))

private theorem accepted (F : Formula n m) (a : Assignment n) (s : Fin m → Fin 3) :
    (∀ j : Fin (m*6), ((columns F j).count ((combine bit position a s) (columns F j).src)
      ((combine bit position a s) (columns F j).dst))=1) ↔
    (toCNF F).eval a=true ∧ s=selected F a := by
  rw [eval_iff,funext_iff]
  have atPort (c : Fin m) (k : Fin 6) :
      (columns F (finProdFinEquiv (c,k))).count
        ((combine bit position a s) (columns F (finProdFinEquiv (c,k))).src)
        ((combine bit position a s) (columns F (finProdFinEquiv (c,k))).dst) = 1 ↔
      ¬ (a (F (c,(triangle k).2)).1 = forbidden (F (c,(triangle k).2)).2 (triangle k).1 (triangle k).2 ∧ s c=(triangle k).1) := by
    simp [columns,port,combine,table]
  rw [← finProdFinEquiv.forall_congr_right]
  simp only [Prod.forall,atPort]
  have perClause (c : Fin m) := local_rule (fun p => a (F (c,p)).1) (fun p => (F (c,p)).2) (s c)
  simp only [perClause,forall_and,satisfies,reads,selected,beq_iff_eq]

open scoped Classical in
theorem polynomial [Algebra ℚ R] (F : Formula n m) (w : Fin n → R) :
    aeval (assignment (columns F) (leafWeight w)) (StarResiduePolynomial.polynomial (windows (labels (columns F)))) =
      aeval w (ThreeLiteralWitnessPolynomial.witnesses F) := by
  rw [evaluate,palettes,ThreeLiteralWitnessPolynomial.eval_witness]
  let W (a : Assignment n) := ∏ i, if a i then w i else 1
  have local01 (a : Assignment n) (s : Fin m → Fin 3) (j : Fin (m*6)) :
      let p := columns F j
      let x := combine bit position a s
      p.count (x p.src) (x p.dst) = if p.count (x p.src) (x p.dst)=1 then 1 else 0 := by
    obtain ⟨⟨c,k⟩,rfl⟩ := finProdFinEquiv.surjective j
    dsimp only
    simp [columns,port,combine,table]
    split_ifs <;> grind
  have all (a : Assignment n) (s : Fin m → Fin 3) :
      (∏ j, ((columns F j).count (combine bit position a s (columns F j).src)
        (combine bit position a s (columns F j).dst) : R)) =
      if (toCNF F).eval a=true ∧ s=selected F a then 1 else 0 := by
    conv_lhs => arg 2; ext j; rw [local01 a s j]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one,accepted]
  simp only [all]
  trans ∑ a, if (toCNF F).eval a=true then W a else 0
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : (toCNF F).eval a=true <;> simp [h,W]
  · rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun _ => by simp) W

end D5.S3.Geometry.AngularReadouts.BicliqueClauseSelectors
