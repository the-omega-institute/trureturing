/- GID: D5/S3/Geometry/AngularReadouts/SerialPaddedCell
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SerialPaddedCell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One common five-edge topology per input edge lets all original and private leaves have explicit serial positions. Ordinary edges uniquely determine the two padded leaves. -/
import D5.S3.Geometry.AngularReadouts.UniformEdgePathFibers
import D5.S3.Geometry.AngularReadouts.SerialEdgeFibers

namespace D5.S3.Geometry.AngularReadouts.SerialPaddedCell
open TwoStepLiftMultiplicity SixFrameResidueLifts UniformEdgePathFibers GapStarEdges
open DoubleLeafPathReplacement PartialSlotFeasibility
set_option autoImplicit false

def fixed : Names := (some StarCutWords.zero,some StarCutWords.zero)
def free : Names := (none,some StarCutWords.zero)

def rows (s : Names) (j : Fin 5) : Names :=
  if special s then names (first s) j else (![fixed,plain s,fixed,free,fixed] : Fin 5 → Names) j

abbrev Moves (s : Names) (z : Z) (uv : Z × Z) :=
  (j : Fin 5) → Middle (rows s j) (sinks z uv.1 uv.2 j-sources uv.1 uv.2 j)

abbrev Cell (s : Names) (z : Z) := (uv : Z × Z) × Moves s z uv

private theorem fixed_size : ∀ x : Z, Nat.card (Middle fixed x) = if x=0 then 1 else 0 := by
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  decide
private theorem free_size : ∀ x : Z, Nat.card (Middle free x)=1 := by
  simp only [Nat.card_eq_fintype_card,Fintype.card_coe]
  decide

private theorem ordinary (s : Names) (hs : special s=false) (z : Z) (uv : Z × Z) :
    Nat.card (Moves s z uv) = if uv=(0,0) then Nat.card (Middle (plain s) z) else 0 := by
  have atRow (j : Fin 5) : rows s j=(![fixed,plain s,fixed,free,fixed] : Fin 5 → Names) j := by simp [rows,hs]
  rw [Nat.card_pi]
  simp only [atRow,Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
  change Nat.card (Middle fixed (uv.1-0)) * (Nat.card (Middle (plain s) (z-uv.1)) *
    (Nat.card (Middle fixed (uv.2-0)) * (Nat.card (Middle free (z-uv.2)) * Nat.card (Middle fixed (uv.2-uv.1))))) = _
  simp only [sub_zero,fixed_size,free_size,one_mul]
  rcases uv with ⟨u,v⟩
  by_cases hu : u=0 <;> by_cases hv : v=0 <;> simp [hu,hv]

theorem count (s : Names) (x y : Z) :
    Nat.card (Cell s (y-x)) = if GapStarEdges.permits s x y then (if special s then 2 else 1) else 0 := by
  classical
  rw [← local_count s 0 x y]
  cases hs : special s with
  | true =>
    simp only [Local,hs,ite_true]
    apply Nat.card_congr
    apply Equiv.sigmaCongrRight
    intro uv
    apply Equiv.piCongrRight
    intro j
    simpa only [rows,hs,ite_true,add_sub_add_left_eq_sub] using
      (middleEquiv (names (first s) j) 0 (x+sources uv.1 uv.2 j) (x+sinks (y-x) uv.1 uv.2 j)).symm
  | false =>
    simp only [Local,hs,Bool.false_eq_true,ite_false]
    rw [Nat.card_congr (middleEquiv ..),Nat.card_sigma]
    change (∑ uv, Nat.card (Moves s (y-x) uv)) = _
    simp only [ordinary s hs,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end D5.S3.Geometry.AngularReadouts.SerialPaddedCell
