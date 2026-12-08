/- GID: D5/S3/Geometry/AngularReadouts/SparseEdgeSlotWeight
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SparseEdgeSlotWeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A zero-one specialization of the exact rational polynomial counts primitive coordinates passing a listed unordered-slot test, and its positivity on the sparse edge positions detects graph three-colorability. -/
import D5.S3.Geometry.AngularReadouts.SparseEdgeSlotColoring

namespace D5.S3.Geometry.AngularReadouts.SparseEdgeSlotWeight
open SparseEdgeSlotColoring IntervalGraphCompiler IntervalSlotReader SparsePinnedRay
open FreeSlotPolynomial SparseSlotOrientations IntervalTape PrimitiveGateReduction
open ExactArrivalProjection UnitSlabRecords AxisFramePolynomial AxisRaySums BlueprintRayAddress MvPolynomial
set_option autoImplicit false
variable {n : ℕ}

/-- Out-of-range positions are allowed as input to the counting theorem only under its stated fit bound. -/
def row (js : List ℕ) (x : Var n) : ℚ :=
  if x.1.val ∈ js ∧ ¬separated (readName x.2) then 0 else 1

open scoped Classical in
private theorem term_eval (js : List ℕ) (fit : ∀ i∈js, i<n) (gs : List Gate) (len : gs.length=n) :
    aeval (row js) (term n gs)=if accepts js gs then 1 else 0 := by
  classical
  obtain ⟨a,rfl⟩ : ∃ a : Fin n → Gate, List.ofFn a=gs := by subst n; exact ⟨gs.get,List.ofFn_get gs⟩
  rw [term_on,map_prod]
  simp only [aeval_X]
  split <;> rename_i cond
  · apply Finset.prod_eq_one
    intro i _
    have pass : i.val∈js → separated (slot (a i)) := by
      intro hi
      obtain ⟨g,atGate,sep⟩ := cond i.val hi
      have eq : a i=g := by simpa using atGate
      exact eq ▸ sep
    simpa [row,native] using pass
  · have bad : ∃ i : Fin n, i.val∈js ∧ ¬separated (slot (a i)) := by
      by_contra! good
      exact cond (fun i hi => ⟨a ⟨i,fit i hi⟩,by simp [fit i hi],good ⟨i,fit i hi⟩ hi⟩)
    obtain ⟨i,hi,out⟩ := bad
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [row,native,hi,out]

def accepted (js : List ℕ) (ws : List Window) (p : Ray) : Prop :=
  verify (∅ : Pins n) ws 0 p=true ∧ firstDepth p=some (3*n) ∧
    ∃ gs, reads n p=some gs ∧ accepts js gs

noncomputable def points (n : ℕ) (js : List ℕ) (ws : List Window) (box : Ray) : Finset Ray := by
  classical
  exact (Finset.Iic box).filter (accepted (n:=n) js ws)

theorem exact_count (js : List ℕ) (fit : ∀ i∈js, i<n) (ws : List Window) (box : Ray) :
    aeval (row js) (layer (3*n) (∅ : Pins n) ws 0 box)=((points n js ws box).card : ℚ) := by
  classical
  rw [layer,map_sum,Finset.sum_filter,points,Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  by_cases yes : verify (∅ : Pins n) ws 0 p=true
  · obtain ⟨gs,len,rfl,_,_⟩ := (RectangularRayQueries.gate_witness ..).mp yes
    have read := SparseEdgeSlotColoring.read_address gs
    rw [len] at read
    rw [score_address _ _ _ _ _ len yes,term_eval js fit gs len]
    simp only [accepted,yes,read,Option.some.injEq,exists_eq_left',true_and]
    split <;> simp_all
  · simp [accepted,score,yes]

theorem positive (js : List ℕ) (fit : ∀ i∈js, i<n) (ws : List Window) (b : Ray) :
    0<aeval (row js) (layer (3*n) (∅ : Pins n) ws 0 b) ↔ ExistsAt n ws js b := by
  rw [exact_count js fit]
  simp [points,Finset.card_pos,Finset.Nonempty,accepted,ExistsAt]

theorem graph {v : ℕ} (es : List (Edge v)) :
    let n := length es
    0<aeval (row (positions es)) (layer (3*n) (∅ : Pins n) (compile es) 0 (box n)) ↔
      ∃ c : Coloring v, Proper c es := by
  dsimp only
  rw [positive, SparseEdgeSlotColoring.graph]
  intro i hi
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp hi
  exact (PlaneGraphTape.site_bounds es a mem).2

end D5.S3.Geometry.AngularReadouts.SparseEdgeSlotWeight
