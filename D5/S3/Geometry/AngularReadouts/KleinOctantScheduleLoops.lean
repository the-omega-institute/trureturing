/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantScheduleLoops
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantScheduleLoops
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Four ascending natural counters enumerate the permission commands in their physical order. No inverse coordinate permutation or table of wires is needed to generate this binary stream. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantScheduleCell
import D5.S3.Geometry.AngularReadouts.KleinOctantDimensionSchedule

namespace D5.S3.Geometry.AngularReadouts.KleinOctantScheduleLoops
set_option autoImplicit false
open KleinOctantCursorStack KleinOctantCursorRouting KleinOctantScheduleCell KleinOctantBinaryGrid
open KleinOctantClauseLayout KleinOctantPrefixStack KleinOctantPermissionWires TernarySupportTransfer
open Complexity

def axis {α : Type} (limit : ℕ) (body : ℕ → List α) := (List.range limit).flatMap body

private def visit {α : Type} (k : ℕ) (f : Fin k → List α) := (List.ofFn f).flatten

private theorem axis_visit {α : Type} (k : ℕ) (f : ℕ → List α) :
    axis k f=visit k (fun i => f i.val) := by
  unfold axis visit
  rw [List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem
  · simp
  · simp

private theorem product_visit {α : Type} {m n : ℕ} (f : Fin (m*n) → List α) :
    visit (m*n) f=visit m (fun i => visit n (fun j => f (finProdFinEquiv (i,j)))) := by
  unfold visit
  rw [KleinOctantCompilerGuard.splitBits f,List.flatten_flatten,List.map_ofFn]
  rfl

def positions (c n : ℕ) :=
  axis (c+n*2+1) fun r => axis 107 fun x =>
    axis (width (c+n*2) (n*2+1)) fun h => cell c n r x h false ++ cell c n r x h true

private def atIndex (c n : ℕ) (k : Fin (((c+n*2+1)*107)*width (c+n*2) (n*2+1)*2)) :=
  let a : Addr (c+n*2) (width (c+n*2) (n*2+1)) := permIndex.symm k
  route (indexedWire (c:=c) (n:=n) a.1.1.1 a.1.1.2 a.1.2 a.2)

private theorem index_route {c n : ℕ} (r : Fin (c+n*2+1)) (x : Fin 107)
    (h : Fin (width (c+n*2) (n*2+1))) (v : Digit) :
    atIndex c n (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (r,x),h),v)) =
      cell c n r.val x.val h.val (decide (v.val=1)) := by
  change atIndex c n (permIndex (((r,x),h),v))=_
  simp only [atIndex,Equiv.symm_apply_apply]
  exact (cell_route r x h v).symm

theorem positions_eq (c n : ℕ) : positions c n=(indexedTable c n).flatMap route := by
  have tab : (indexedTable c n).flatMap route=visit _ (atIndex c n) := by
    simp only [indexedTable,List.flatMap_def,List.map_ofFn,visit,Function.comp_def]
    rfl
  rw [tab,product_visit,product_visit,product_visit]
  have two (r x h : ℕ) : visit 2 (fun v => cell c n r x h (decide (v.val=1)))=
      cell c n r x h false ++ cell c n r x h true := by
    rw [visit,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
    simp
  simp only [positions,axis_visit,index_route,two]

def write (c n : ℕ) := script ((filePrefix c n).map OpCode.emit ++ positions c n)

theorem write_eq (c n : ℕ) : write c n=schedule c n := by rw [write,positions_eq,schedule]

theorem reduction_of_writer (emit : Word → Word) (efficient : PolyTime emit) (empty : emit []=[])
    (writes : ∀ c n, emit (KleinOctantDimensionSchedule.dimensions c n)=write c n) :
    PolyRed KleinOctantBinaryCNF.sourceLanguage KleinOctantBinaryGrid.language := by
  have eq := KleinOctantDimensionSchedule.writer_eq emit empty (fun c n => (writes c n).trans (write_eq c n))
  refine ⟨KleinOctantBinaryCNF.compile,?_,KleinOctantBinaryCNF.correct⟩
  rw [←funext eq]
  exact KleinOctantDimensionSchedule.writer_polytime efficient


end D5.S3.Geometry.AngularReadouts.KleinOctantScheduleLoops
