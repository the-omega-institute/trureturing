/- GID: D5/S3/Geometry/AngularReadouts/RayDynamicGeometry
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayDynamicGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For each raw letter the Boolean gate prefix selects the native lift row; the resulting formula checks all coordinate transitions. -/
import D5.S3.Geometry.AngularReadouts.RayRegisterReadout

namespace D5.S3.Geometry.AngularReadouts.RayDynamicGeometry
open BooleanLookupFormula RayLiftWiring RayTableauBits RayRegisterReadout
open PrimitiveGateReduction IntervalBlueprintSlots BinaryLiftTrace
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R]

def check (c₀ : Fin 3) (j : Fin (3*n)) (a : Fin 3) : Expr n :=
  Formula.sum (List.ofFn fun t : Fin 3 =>
    .mul (run advance (before (frame j)) c₀ t)
      (gateLookup (frame j) (fun g => row j (atLetter (fromGate t g) (subletter j)) a)))

theorem check_eval (c₀ : Fin 3) (j : Fin (3*n)) (a : Fin 3) (b : Index n → Bool) (c : ℚ →+* R) :
    (check c₀ j a).eval c (assign b)=(row j (digitsOf c₀ (readGate b) j) a).eval c (assign b) := by
  rw [check,Formula.eval_sum,List.map_ofFn,List.sum_ofFn,native_digit]
  simp only [Function.comp_apply,Formula.eval,offset_eval,gate_eval,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_ite_eq,ite_eq_left (Finset.mem_univ _)]

def rowGates (n : ℕ) := (runBound n + 64*(8200*(3*n+3)+4)+2)*3
def rowDegree (n : ℕ) := 12*(n+1)+6+8*(3*n+3)+3

theorem check_bounds (c₀ : Fin 3) (j : Fin (3*n)) (a : Fin 3) :
    (check c₀ j a).gates≤rowGates n ∧ (check c₀ j a).degree≤rowDegree n := by
  unfold check
  refine (Formula.sum_bounds _ (runBound n+64*(8200*(3*n+3)+4)+1) (rowDegree n) ?_).imp
    (by simp [rowGates]) id
  intro f h
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp h
  have off := run_bounds (by decide : 3≤9) advance (before (frame j)) c₀ t
  have read := gate_bounds (frame j) (fun g => row j (atLetter (fromGate t g) (subletter j)) a)
    _ _ (fun _ => row_bounds ..)
  dsimp only [Formula.gates,Formula.degree,rowDegree]
  constructor <;> omega

/-- A product checks every predicate in a list, including the empty conjunction. -/
def every {I σ : Type*} (xs : List I) (f : I → Formula σ) := Formula.product (xs.map f)

open scoped Classical in
theorem every_eval {I σ : Type*} (xs : List I) (f : I → Formula σ) (p : I → Prop)
    (c : ℚ →+* R) (z : σ → R) (h : ∀ i, (f i).eval c z=if p i then 1 else 0) :
    (every xs f).eval c z=if ∀ i∈xs, p i then 1 else 0 := by
  classical
  induction xs with
  | nil => simp [every,Formula.product,Formula.eval]
  | cons i xs ih =>
    change (f i).eval c z * (every xs f).eval c z=_
    rw [h,ih]
    by_cases hi : p i <;> simp [hi]

theorem every_bounds {I σ : Type*} (xs : List I) (f : I → Formula σ) (g d : ℕ)
    (h : ∀ i, (f i).gates≤g ∧ (f i).degree≤d) :
    (every xs f).gates≤(g+1)*xs.length ∧ (every xs f).degree≤d*xs.length := by
  simpa only [every,List.length_map] using Formula.product_bounds (xs.map f) g d
    (by intro q hq; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq; exact h i)

def transitions (n : ℕ) (c₀ : Fin 3) : Expr n :=
  every (List.finRange (3*n)) fun j => every (List.finRange 3) (check c₀ j)

open scoped Classical in
theorem transitions_eval (c₀ : Fin 3) (b : Index n → Bool) (ok : regular b) (c : ℚ →+* R) :
    (transitions n c₀).eval c (assign b)=if ∀ j, Rows (digitsOf c₀ (readGate b) j)
      (readState b j.succ) (readState b j.castSucc) (readCarries b j) then 1 else 0 := by
  classical
  unfold transitions
  rw [every_eval (p:=fun j => Rows (digitsOf c₀ (readGate b) j) (readState b j.succ)
    (readState b j.castSucc) (readCarries b j))]
  · simp
  · intro j
    unfold Rows
    simp only [every_eval _ _ _ _ _ (fun a => (check_eval c₀ j a b c).trans (row_eval b ok c j _ a)),
      List.mem_finRange,forall_const]
    split <;> simp_all

theorem transitions_bounds (n : ℕ) (c₀ : Fin 3) :
    (transitions n c₀).gates≤((rowGates n+1)*3+1)*(3*n) ∧
    (transitions n c₀).degree≤rowDegree n*3*(3*n) := by
  unfold transitions
  simpa using every_bounds (List.finRange (3*n)) _ ((rowGates n+1)*3) (rowDegree n*3)
    (fun j => by simpa using every_bounds (List.finRange 3) (check c₀ j) _ _ (check_bounds c₀ j))

end D5.S3.Geometry.AngularReadouts.RayDynamicGeometry
