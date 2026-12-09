/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGridFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGridFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One nonuniform division-free arithmetic formula on the original synchronous word bits tests grid admissibility exactly, with polynomial gate and formal degree bounds. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantResidueReadback
import D5.S3.Geometry.AngularReadouts.TernaryCarryWindowFormula

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGridFormula
set_option autoImplicit false

open BooleanLookupFormula RayDynamicGeometry TernarySupportTransfer KleinOctantSynchronousRows
open KleinOctantGridReadback KleinOctantSynchronousWeights KleinOctantResidueReadback KleinOctantResidueFormula
open TernaryCarryWindowFormula
variable {m b : ℕ} {σ R : Type*} [CommRing R]

noncomputable def allF {I : Type*} [Fintype I] (f : I → Formula σ) := every Finset.univ.toList f

open scoped Classical in
theorem all_eval {I : Type*} [Fintype I] (f : I → Formula σ) (P : I → Prop)
    (c : ℚ →+* R) (v : σ → R) (h : ∀ i, (f i).eval c v=if P i then 1 else 0) :
    (allF f).eval c v=if ∀ i, P i then 1 else 0 := by
  rw [allF,every_eval _ _ P _ _ h]
  simp

theorem all_bounds {I : Type*} [Fintype I] (f : I → Formula σ) (g d : ℕ)
    (h : ∀ i, (f i).gates≤g ∧ (f i).degree≤d) :
    (allF f).gates≤(g+1)*Fintype.card I ∧ (allF f).degree≤d*Fintype.card I := by
  simpa [allF] using every_bounds Finset.univ.toList f g d h

variable (x : Fin b → Cell m → σ) (d : Fin b → Digit)
noncomputable def row (r : Row m) := verify (fun h =>
  (⟨fun j => .var (x h (lines r j)),d h⟩ : Input σ)) blank blank

open scoped Classical in
noncomputable def pinsAt (j : Cell m) : Formula σ :=
  if pins j then zeroWord (fun h => .var (x h j)) else .scalar 1

noncomputable def formula (M : ℕ) : Formula σ :=
  .mul (allF (row x d)) (.mul (allF (pinsAt x)) (.mul
    (negBit (zeroWord (fun h => .var (x h tipCell))))
    (accepts M (fun h i j => x h (physical i j)))))

open scoped Classical in
theorem eval_parts (w : Word m b) (hd : 0<readWord d) (M : ℕ)
    (c : ℚ →+* R) (v : σ → R) (hx : ∀ h j, v (x h j)=if w h j=0 then 0 else 1) :
    (formula x d M).eval c v=if rowsMatch lines d w (fun _ => 0) ∧ pinned w ∧
      ¬zeroAt w tipCell ∧ residue M d w then 1 else 0 := by
  classical
  have rows : (allF (row x d)).eval c v=if rowsMatch lines d w (fun _ => 0) then 1 else 0 := by
    unfold rowsMatch
    refine (all_eval _ (fun r => readWord (fun i => w i (lines r 0))+readWord (fun i => w i (lines r 1))+readWord (fun i => w i (lines r 2))=readWord d) c v ?_).trans ?_
    swap
    · simp
    intro r
    let z : Fin b → TernaryCarryWindow.Col := fun h => ⟨fun j => w h (lines r j),d h⟩
    let inputs : Fin b → Input σ := fun h => ⟨fun j => .var (x h (lines r j)),d h⟩
    change (verify inputs blank blank).eval c v=_
    rw [verify_eval inputs z blank blank TernaryCarryWindow.empty TernaryCarryWindow.empty c v
      (fun h => ⟨rfl,fun j => hx h (lines r j)⟩) (blank_reads c v) (blank_reads c v)]
    simp [TernaryCarryWindow.exact,TernaryCarryWindow.rowSum,TernaryCarryWindow.targetSum,z]
  have zero (j : Cell m) : (zeroWord (fun h => .var (x h j))).eval c v=if zeroAt w j then 1 else 0 := by
    by_cases hj : zeroAt w j <;> simp only [zeroAt] at hj <;> simpa [read_zero,zeroAt,hj] using zero_eval (fun h => .var (x h j)) (fun h => w h j) c v (fun h => hx h j)
  have pp : (allF (pinsAt x)).eval c v=if pinned w then 1 else 0 := by
    unfold pinned
    refine (all_eval _ (fun j => pins j → zeroAt w j) c v ?_).trans ?_
    swap
    · split <;> simp_all
    intro j
    by_cases p : pins j <;> simp [pinsAt,p,zero,Formula.eval]
  have sign := accepts_eval w d hd M (fun h i j => x h (physical i j)) c v
    (fun h i j => hx h (physical i j))
  unfold residue

  simp only [formula,Formula.eval,rows,pp,negBit,map_one,zero,sign]
  split_ifs <;> simp_all

def rowsN (m : ℕ) := (m+1)*83+m+1
def cellsN (m : ℕ) := (m+1)*107+2
def gates (M m b : ℕ) := (2045*(b+1)+1)*rowsN m+(2*b+1)*cellsN m+2*b+gateBound M m b+4
def degree (M m b : ℕ) := 9*(b+1)*rowsN m+b*cellsN m+b+degreeBound M m b

theorem bounds (M : ℕ) : (formula x d M).gates≤gates M m b ∧ (formula x d M).degree≤degree M m b := by
  classical
  have nrows : Fintype.card (Row m)=rowsN m := by simp [Row,rowsN,Nat.add_assoc]
  have ncells : Fintype.card (Cell m)=cellsN m := by simp [Cell,cellsN]
  have sm : small (blank : Input σ) := fun _ => ⟨rfl,Nat.zero_le _⟩
  have rr := all_bounds (row x d) (2045*(b+1)) (9*(b+1)) (fun r =>
    verify_bounds _ _ _ (fun _ _ => ⟨rfl,le_rfl⟩) sm sm)
  have pp := all_bounds (pinsAt x) (2*b) b (by
    intro j
    by_cases h : pins j
    · simpa [pinsAt,h] using zero_bounds (fun h => x h j)
    · simp [pinsAt,h,Formula.gates,Formula.degree])
  have term := zero_bounds (fun h => x h tipCell)
  have sig := accepts_bounds M (fun h i j => x h (physical i j))
  rw [nrows] at rr
  rw [ncells] at pp
  simp only [formula,negBit,Formula.gates,Formula.degree,Nat.zero_add,Nat.zero_max,gates,degree]
  omega

open scoped Classical in
theorem criterion : ∃ M : ℕ, 0<M ∧ ∀ {m b} (x : Fin b → Cell m → σ) (d : Fin b → Digit)
    (w : Word m b) (c : ℚ →+* R) (v : σ → R), 0<readWord d →
    (∀ h j, v (x h j)=if w h j=0 then 0 else 1) →
    (formula x d M).eval c v=if admissible d w then 1 else 0 := by
  obtain ⟨M,pos,test⟩ := word_criterion
  refine ⟨M,pos,?_⟩
  intro m b x d w c v hd hv
  simpa only [test d w hd] using eval_parts x d w hd M c v hv


end D5.S3.Geometry.AngularReadouts.KleinOctantGridFormula
