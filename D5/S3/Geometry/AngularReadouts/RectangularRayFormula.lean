/- GID: D5/S3/Geometry/AngularReadouts/RectangularRayFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RectangularRayFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A division-free formula on the original quadratic Boolean tableau recognizes precisely the certificates of an arbitrary rectangular query. -/
import D5.S3.Geometry.AngularReadouts.RayBoundaryFormula

namespace D5.S3.Geometry.AngularReadouts.RectangularRayFormula
open RayBoundaryFormula RayDynamicGeometry RayRegisterReadout RayLiftWiring RayTableauBits BooleanLookupFormula
open BlueprintRayAddress BinaryLiftTrace RectangularRayCertificate IntervalSlotReader IntervalTape
open PrimitiveGateReduction SparseSlotOrientations FreeSlotPolynomial
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [CommRing R]

def windows (n : ℕ) (ws : List Window) := every ws (window (n:=n))
def pins (ps : Pins n) := every ps.entries (fun x => indicator (fun g => decide (slot g=readName x.2)) x.1)

open scoped Classical in
theorem windows_eval (ws : List Window) (b : Index n → Bool) (c : ℚ →+* R) :
    (windows n ws).eval c (assign b)=if SlotCompletion.tests (List.ofFn (readGate b)) ws then 1 else 0 := by
  unfold windows SlotCompletion.tests
  rw [every_eval _ _ (fun w => (SlotCompletion.slice (List.ofFn (readGate b)) w).foldl accumulate 1=IntervalRayColoring.obs w.color)
    _ _ (by intro w; rw [window_eval]; split <;> simp_all)]
  split <;> simp_all

open scoped Classical in
theorem pins_eval (ps : Pins n) (b : Index n → Bool) (c : ℚ →+* R) :
    (pins ps).eval c (assign b)=if ∀ x∈ps.entries,
      ((List.ofFn (readGate b))[x.1.val]?).map slot=some (readName x.2) then 1 else 0 := by
  unfold pins
  rw [every_eval _ _ (fun x => slot (readGate b x.1)=readName x.2) _ _ (by
    intro x; rw [indicator_eval]; split <;> simp_all)]
  simp

def accept (ps : Pins n) (ws : List Window) (c₀ : Fin 3) (box : Ray) : Expr n :=
  .mul (legalCarries n) (.mul (terminal n) (.mul (transitions n c₀)
    (.mul (boxCheck n box) (.mul (windows n ws) (pins ps)))))

private theorem and_indicator (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1:R) else 0)*(if q then 1 else 0)=if p ∧ q then 1 else 0 := by
  by_cases a : p <;> simp [a]

theorem accept_eval (ps : Pins n) (ws : List Window) (c₀ : Fin 3) (box : Ray)
    (b : Index n → Bool) (c : ℚ →+* R) :
    (accept ps ws c₀ box).eval c (assign b)=if Accept ps ws c₀ box b then 1 else 0 := by
  classical
  simp only [accept,Formula.eval,legal_eval]
  by_cases ok : regular b
  · simp only [ite_eq_left ok,one_mul,terminal_eval,transitions_eval _ _ ok,box_eval,windows_eval,pins_eval,and_indicator]
    by_cases ha : Accept ps ws c₀ box b
    · have h : ray (readState b (Fin.last (3*n)))=(1,1,1) ∧
            (∀ j, Rows (digitsOf c₀ (readGate b) j) (readState b j.succ) (readState b j.castSucc) (readCarries b j)) ∧
            root b≤box ∧ observations ps ws (List.ofFn (readGate b)) :=
        ⟨ha.2.1.1,ha.2.1.2,ha.2.2⟩
      rw [ite_eq_left ha]
      exact ite_eq_left h
    · have h : ¬(ray (readState b (Fin.last (3*n)))=(1,1,1) ∧
            (∀ j, Rows (digitsOf c₀ (readGate b) j) (readState b j.succ) (readState b j.castSucc) (readCarries b j)) ∧
            root b≤box ∧ observations ps ws (List.ofFn (readGate b))) := fun ⟨t,r,v,p⟩ => ha ⟨ok,⟨t,r⟩,v,p⟩
      rw [ite_eq_right ha]
      exact ite_eq_right h
  · have bad : ¬Accept ps ws c₀ box b := fun h => ok h.1
    simp [ok,bad]

def gateBound (n w p : ℕ) :=
  13*((3*n)*(3*(3*n+4))) + (6*(3*n+2)+3)*3 + ((rowGates n+1)*3+1)*(3*n) +
  (3*(3*n+2)+1)*3 + (runBound n+1)*w + 253*p + 5

def degreeBound (n w p : ℕ) :=
  2*((3*n)*(3*(3*n+4))) + 2*(3*n+2)*3 + rowDegree n*3*(3*n) +
  (3*n+2)*3 + 12*(n+1)*w + 6*p

theorem bounds (ps : Pins n) (ws : List Window) (c₀ : Fin 3) (box : Ray) :
    (accept ps ws c₀ box).gates≤gateBound n ws.length ps.entries.length ∧
    (accept ps ws c₀ box).degree≤degreeBound n ws.length ps.entries.length := by
  have w := every_bounds ws (window (n:=n)) (runBound n) (12*(n+1))
    (fun _ => run_bounds (by decide : 9≤9) _ _ _ _)
  have p := every_bounds ps.entries _ 252 6 (fun x => indicator_bounds (fun g => decide (slot g=readName x.2)) x.1)
  have l := legal_bounds n
  have t := terminal_bounds n
  have r := transitions_bounds n c₀
  have bx := box_bounds n box
  simp only [accept,windows,pins,Formula.gates,Formula.degree,gateBound,degreeBound]
  constructor <;> omega

end D5.S3.Geometry.AngularReadouts.RectangularRayFormula
