/- GID: D5/S3/Geometry/AngularReadouts/ConcentricSlotFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ConcentricSlotFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native polynomial on a chain of concentric windows is a product of eight-frame polynomials and admits a linear-size division-free rational formula. -/
import D5.S3.Geometry.AngularReadouts.ConcentricSlotWindows
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula

namespace D5.S3.Geometry.AngularReadouts.ConcentricSlotFormula
open ConcentricSlotWindows FreeSlotPolynomial PartialSlotFeasibility MvPolynomial
open BooleanLookupFormula
set_option autoImplicit false

abbrev Word := Fin 8 → Name
def test (c : Fin 3) (s : Word) :=
  SingleWindowFactors.accepts (localWindow c) (fun i : Fin 4 => s (Fin.castAdd 4 i))
    (fun i : Fin 4 => s (Fin.natAdd 4 i))

theorem local_spec (c : Fin 3) (s : Word) :
    test c s=true ↔ feasible (fun i => some (s i)) [localWindow c] := by
  unfold test
  rw [SingleWindowFactors.feasible_split _ (by decide : 0<4) (by decide : 4<8)]
  rw [Fin.append_castAdd_natAdd (m:=4) (n:=4) (f:=fun i => some (s i))]

def accepts {k : ℕ} (cs : Fin k → Fin 3) (s : Fin (Length k) → Name) :=
  decide (∀ j, test (cs j) (fun t => s (position k (j,t)))=true)

theorem spec {k : ℕ} (cs : Fin k → Fin 3) (s : Fin (Length k) → Name) :
    accepts cs s=true ↔ feasible (fun i => some (s i)) (windows cs) := by
  simp only [accepts,decide_eq_true_eq,feasible_shells,local_spec]

def vars {k : ℕ} (j : Fin k) (p : Fin 8 × Name) := (position k (j,p.1),p.2)

theorem polynomial {k : ℕ} (cs : Fin k → Fin 3) :
    unrestricted (Length k) (windows cs)=
      ∏ j, rename (vars j) (unrestricted 8 [localWindow (cs j)]) := by
  classical
  rw [LaminarSlotPolynomial.visible_of_test _ _ _ (spec cs)]
  simp_rw [fun j => LaminarSlotPolynomial.visible_of_test 8 _ _ (local_spec (cs j))]
  simp only [map_sum,apply_ite (rename _),map_prod,rename_X,map_zero]
  rw [Fintype.prod_sum]
  let e := ((position k).symm.arrowCongr (Equiv.refl Name)).trans (Equiv.curry (Fin k) (Fin 8) Name)
  apply Fintype.sum_equiv e
  intro s
  change (if accepts cs s then ∏ i, X (i,s i) else 0) =
    ∏ j, if test (cs j) (fun t => s (position k (j,t))) then
      ∏ t, (X (position k (j,t),s (position k (j,t))) : MvPolynomial _ ℚ) else 0
  rw [Fintype.prod_ite_zero]
  simp only [accepts,decide_eq_true_eq]
  congr 1
  rw [← Fintype.prod_prod_type',(position k).prod_comp (fun i => (X (i,s i) : MvPolynomial _ ℚ))]

private noncomputable def atom {σ : Type} (v : Fin 8 × Name → σ) (c : Fin 3) (s : Word) : Formula σ :=
  if test c s then Formula.product (List.ofFn fun i => .var (v (i,s i))) else .scalar 0

private noncomputable def block {σ : Type} (v : Fin 8 × Name → σ) (c : Fin 3) : Formula σ :=
  Formula.sum (Finset.univ.toList.map (atom v c))

private theorem eval_block {σ : Type} (v : Fin 8 × Name → σ) (c : Fin 3) :
    (block v c).eval C X=rename v (unrestricted 8 [localWindow c]) := by
  rw [LaminarSlotPolynomial.visible_of_test _ _ _ (local_spec c)]
  simp only [block,Formula.eval_sum,List.map_map,map_sum]
  rw [Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : test c s=true
  · simp only [Function.comp_apply,atom,h,ite_true,Formula.eval_product,List.map_ofFn,List.prod_ofFn,map_prod,rename_X,Formula.eval]
  · simp [Function.comp_apply,atom,h,Formula.eval]

private theorem block_cost {σ : Type} (v : Fin 8 × Name → σ) (c : Fin 3) :
    (block v c).gates ≤ 9*36^8 ∧ (block v c).degree ≤ 8 := by
  have atoms (s : Word) : (atom v c s).gates ≤ 8 ∧ (atom v c s).degree ≤ 8 := by
    unfold atom
    split
    · have h := Formula.product_bounds (List.ofFn fun i : Fin 8 => Formula.var (v (i,s i))) 0 1 (by
        intro q hq
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
        simp [Formula.gates,Formula.degree])
      simpa using h
    · simp [Formula.gates,Formula.degree]
  unfold block
  have h := Formula.sum_bounds (Finset.univ.toList.map (atom v c)) 8 8 (by
    intro q hq; obtain ⟨s,_,rfl⟩ := List.mem_map.mp hq; exact atoms s)
  simpa [Word,Fintype.card_fun,names] using h

noncomputable def formula {k : ℕ} (cs : Fin k → Fin 3) : Formula (Fin (Length k) × Name) :=
  Formula.product (List.ofFn fun j => block (vars j) (cs j))

theorem computes {k : ℕ} (cs : Fin k → Fin 3) :
    (formula cs).eval C X=unrestricted (Length k) (windows cs) := by
  rw [polynomial]
  simp [formula,Formula.eval_product,List.map_ofFn,List.prod_ofFn,Function.comp_def,eval_block]

theorem cost {k : ℕ} (cs : Fin k → Fin 3) :
    (formula cs).gates ≤ (9*36^8+1)*k ∧ (formula cs).degree ≤ 8*k := by
  have h := Formula.product_bounds (List.ofFn fun j => block (vars j) (cs j)) (9*36^8) 8 (by
    intro q hq; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq; exact block_cost _ _)
  simpa only [formula,List.length_ofFn] using h

end D5.S3.Geometry.AngularReadouts.ConcentricSlotFormula
