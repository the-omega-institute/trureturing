/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFixedCoinRow
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFixedCoinRow
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Require an exact coin length in the existing bounded-word initialization. One forbidden blank at the last coin suffices, and the zero-coin case uses no extra constraint. Distinct coin vectors give distinct initial rows. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATOneHotModelCount

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinRow
open Complexity CSPSAT FiniteRows
set_option autoImplicit false
variable (M : Machine) (W : ℕ) (pfx : Word)

/-- The old initial-row constraints force blank cells to form a suffix. -/
def marker : (k : ℕ) → pfx.length+k≤W → Instance (2*W+1) (M.states+3)
  | 0,_ => []
  | k+1,fit => [[(rightSlot W ⟨pfx.length+k,by omega⟩,symbolValue M .blank)]]

def initialProblem (k : ℕ) (fit : pfx.length+k≤W) :=
  InitialWord.problem M W pfx k fit ++ marker M W pfx k fit

private theorem read_cell (xs : Word) (i : ℕ) (h : pfx.length+i < W) :
    CookLevin.initialRow M W (pfx++xs) (rightSlot W ⟨pfx.length+i,h⟩)=
      symbolValue M ((xs.map Symbol.bit).getD i .blank) := by
  rw [CookLevin.initialRow,InitialWord.encode_window,FiniteRows.encode_right]
  change symbolValue M (((pfx++xs).map Symbol.bit).getD (pfx.length+i) .blank)=_
  rw [List.map_append,InitialWord.getD_append_right (by simp)]
  simp

private theorem nonblank (xs : Word) (i : ℕ) :
    symbolValue M ((xs.map Symbol.bit).getD i .blank)≠symbolValue M .blank ↔ i<xs.length := by
  by_cases h : i<xs.length
  · simp [List.getD,h]
    intro eq; cases symbolValue_injective M eq
  · simp [List.getD,h]

theorem marker_correct (k : ℕ) (fit : pfx.length+k≤W) (xs : Word) (cap : xs.length≤k) :
    Satisfied (CookLevin.initialRow M W (pfx++xs)) (marker M W pfx k fit) ↔ xs.length=k := by
  cases k with
  | zero => simp [marker,Satisfied,show xs.length=0 by omega]
  | succ k =>
    simp only [marker,Satisfied,List.mem_singleton,forall_eq,TupleSatisfied,exists_eq_left]
    rw [read_cell,nonblank]
    omega

theorem initial_iff (k : ℕ) (fit : pfx.length+k≤W) (row : Row M W) :
    Satisfied row (initialProblem M W pfx k fit) ↔
      ∃ r : Fin k → Bool,row=CookLevin.initialRow M W (pfx++List.ofFn r) := by
  rw [initialProblem,Tableau.satisfied_append_iff,InitialWord.problem_iff]
  constructor
  · rintro ⟨⟨xs,cap,rfl⟩,hm⟩
    have size := (marker_correct M W pfx k fit xs cap).mp hm
    let r (i : Fin k) := xs[i.val]'(by omega)
    have eq : List.ofFn r=xs := by apply List.ext_getElem <;> simp [r,size]
    exact ⟨r,by rw [eq]; rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨⟨List.ofFn r,by simp,rfl⟩,(marker_correct M W pfx k fit _ (by simp)).mpr (by simp)⟩

theorem injective (k : ℕ) (fit : pfx.length+k≤W) :
    Function.Injective (fun r : Fin k → Bool => CookLevin.initialRow M W (pfx++List.ofFn r)) := by
  intro a b eq
  funext i
  have h := congrFun eq (rightSlot W ⟨pfx.length+i.val,by omega⟩)
  dsimp only at h
  rw [read_cell,read_cell] at h
  have sym := symbolValue_injective M h
  simpa [List.getD,i.isLt] using sym

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCoinRow
