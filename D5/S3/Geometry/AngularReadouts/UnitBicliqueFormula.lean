/- GID: D5/S3/Geometry/AngularReadouts/UnitBicliqueFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitBicliqueFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit division-free rational formula computes each nonempty-sided complete bipartite unit-star residue polynomial with linear binary gate count and formal degree at most its vertex count. -/
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula
import D5.S3.Geometry.AngularReadouts.UnitBicliqueWindows

namespace D5.S3.Geometry.AngularReadouts.UnitBicliqueFormula
open BooleanLookupFormula UnitStarEdges UnitBicliqueWindows StarQuotientWeights
set_option autoImplicit false
variable {σ R : Type} [CommRing R] {m n k : ℕ}
abbrev Input (m n : ℕ) := Vertex m n × Fin 9

private def sumF {s : ℕ} (f : Fin s → Formula σ) := Formula.sum (List.ofFn f)
private def prodF {s : ℕ} (f : Fin s → Formula σ) := Formula.product (List.ofFn f)

private def fixed (vars : Fin k → Fin 9 → σ) (x : Fin 9) :=
  prodF (fun i => .var (vars i x))
private def near (vars : Fin k → Fin 9 → σ) (x : Fin 9) :=
  prodF (fun i => .add (.var (vars i (x+1))) (.var (vars i (x-1))))

private def leftVar (i : Fin m) (x : Fin 9) : Input m n := (.inl i,x)
private def rightVar (j : Fin n) (y : Fin 9) : Input m n := (.inr j,y)

def expression (m n : ℕ) : Formula (Input m n) :=
  .sub (.add (sumF fun x => .mul (fixed leftVar x) (near rightVar x))
             (sumF fun y => .mul (fixed rightVar y) (near leftVar y)))
    (sumF fun x => sumF fun y => if Adj x y then .mul (fixed leftVar x) (fixed rightVar y) else .scalar 0)

open scoped Classical in
theorem native (i : Fin m) (j : Fin n) (h : ℚ →+* R) (w : Input m n → R) :
    (expression m n).eval h w =
      ∑ c : Original (rows m n), (∏ l, w (.inl l,c.val (.inl l))) * ∏ r, w (.inr r,c.val (.inr r)) := by
  classical
  refine Eq.trans ?_ (UnitBicliqueWindows.native i j (fun l x => w (.inl l,x)) (fun r x => w (.inr r,x)))
  have sum {s : ℕ} (f : Fin s → Formula (Input m n)) : (sumF f).eval h w = ∑ i, (f i).eval h w := by
    simp [sumF,Formula.eval_sum,List.map_ofFn,List.sum_ofFn]
  have prod {s : ℕ} (f : Fin s → Formula (Input m n)) : (prodF f).eval h w = ∏ i, (f i).eval h w := by
    simp [prodF,Formula.eval_product,List.map_ofFn,List.prod_ofFn]
  simp only [expression,Formula.eval,sum,fixed,near,prod,UnitBicliqueWeights.formula]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp [Formula.eval,prod]
  rfl

private def Bound (f : Formula σ) (g d : ℕ) := f.gates ≤ g ∧ f.degree ≤ d

private theorem sum_bound {s g d : ℕ} (f : Fin s → Formula σ) (h : ∀ i, Bound (f i) g d) :
    Bound (sumF f) ((g+1)*s) d := by
  simpa [Bound,sumF] using Formula.sum_bounds (List.ofFn f) g d (by simpa [Bound] using h)

private theorem fixed_bound (vars : Fin k → Fin 9 → σ) (x : Fin 9) : Bound (fixed vars x) k k := by
  simpa [Bound,fixed,prodF] using Formula.product_bounds (List.ofFn (fun i => Formula.var (vars i x))) 0 1
    (by simp [Formula.gates,Formula.degree])

private theorem near_bound (vars : Fin k → Fin 9 → σ) (x : Fin 9) : Bound (near vars x) (2*k) k := by
  simpa [Bound,near,prodF] using Formula.product_bounds
    (List.ofFn (fun i => Formula.add (.var (vars i (x+1))) (.var (vars i (x-1))))) 1 1
    (by simp [Formula.gates,Formula.degree])

private theorem mul_bound {f g : Formula σ} {a b c d : ℕ} (hf : Bound f a b) (hg : Bound g c d) :
    Bound (.mul f g) (a+c+1) (b+d) := by
  exact ⟨Nat.add_le_add_right (Nat.add_le_add hf.1 hg.1) 1,Nat.add_le_add hf.2 hg.2⟩

theorem bounds (m n : ℕ) :
    (expression m n).gates ≤ 108*(m+n)+209 ∧ (expression m n).degree ≤ m+n := by
  let l := @leftVar m n
  let r := @rightVar m n
  have first := sum_bound _ (fun x => mul_bound (fixed_bound l x) (near_bound r x))
  have second := sum_bound _ (fun y => mul_bound (fixed_bound r y) (near_bound l y))
  have overlap (x y : Fin 9) :
      Bound (if Adj x y then .mul (fixed l x) (fixed r y) else .scalar 0) (m+n+1) (m+n) := by
    split
    · exact mul_bound (fixed_bound l x) (fixed_bound r y)
    · simp [Bound,Formula.gates,Formula.degree]
  have both := sum_bound _ (fun x => sum_bound _ (overlap x))
  obtain ⟨fg,fd⟩ := first
  obtain ⟨sg,sd⟩ := second
  obtain ⟨bg,bd⟩ := both
  change _ + _ + 1 + _ + 1 ≤ _ ∧ max (max _ _) _ ≤ _
  dsimp only [l,r] at fg fd sg sd bg bd
  constructor <;> omega

end D5.S3.Geometry.AngularReadouts.UnitBicliqueFormula
