/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPairedTriangleTest
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPairedTriangleTest
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Check the three cyclic endpoint pairs of a decoded face, preserving the full table, outer cursor, and counters. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedEdgeTest

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedTriangleTest
open Complexity StackProgram KleinOctantSATSharedAxisFaces
open KleinOctantSATPairedEdgeCount (payload)
open KleinOctantSATPairedRowCheck (rowOK count)
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers)
set_option autoImplicit false

def state (tail w : Word) (m n : ℕ) (r : Face ℕ) : Registers 13 :=
  ![tail,w,unary m,unary n,unary (r 0),unary (r 1),unary (r 2),[],[],[],[],[],[],[]]

private def nextCorner : Fin 3 → Fin 3 := ![1,2,0]
private def corner : Fin 3 → Fin 14 := ![4,5,6]
private def slot (k : Fin 3) : Fin 11 → Fin 14 :=
  ![7,corner k,8,9,corner (nextCorner k),10,11,12,1,2,13]
private theorem slot_inj (k : Fin 3) : Function.Injective (slot k) := by
  fin_cases k <;> decide

private def edge (k : Fin 3) := StackFrame.lift (slot k) KleinOctantSATPairedEdgeTest.test
private theorem projected (k : Fin 3) (tail w : Word) (m n : ℕ) (r : Face ℕ) :
    StackFrame.pull (slot k) (state tail w m n r)=KleinOctantSATPairedEdgeTest.state w (r k) (r (nextCorner k)) m := by
  funext j; fin_cases k <;> fin_cases j <;> rfl

private theorem edge_run (k : Fin 3) (rs : List (Face ℕ)) (tail : Word) (n : ℕ) (r : Face ℕ) :
    let s := state tail (payload rs) rs.length n r
    ∃ t≤22*(payload rs).length+12*rs.length+23, Exec (edge k) (edge k).start s t
      (decide (count rs (r k) (r (nextCorner k))=2),s) := by
  let s := state tail (payload rs) rs.length n r
  obtain ⟨t,ht,inner⟩ := KleinOctantSATPairedEdgeTest.test_run rs (r k) (r (nextCorner k))
  have input := projected k tail (payload rs) rs.length n r
  obtain ⟨out,run,pull,keep⟩ := StackFrame.exec_lift _ (slot_inj k) _ inner s input
  have eq : out=s := by
    funext j
    by_cases h : ∃ i, j=slot k i
    · obtain ⟨i,rfl⟩ := h
      exact congrFun (pull.trans input.symm) i
    · exact keep j (fun i he => h ⟨i,he⟩)
  rw [eq] at run
  exact ⟨t,ht,run⟩

private theorem and_run {A B : Type} (p : Program 13 A) (q : Program 13 B) (s : Registers 13)
    {a b : Bool} {u v : ℕ}
    (hp : ∃ t≤u, Exec p p.start s t (a,s)) (hq : ∃ t≤v, Exec q q.start s t (b,s)) :
    ∃ t≤u+v, Exec (seq p q) (seq p q).start s t (a && b,s) := by
  obtain ⟨t,ht,left⟩ := hp
  cases a with
  | false => exact ⟨t,by omega,exec_seq_failure p q left⟩
  | true =>
    obtain ⟨z,hz,right⟩ := hq
    refine ⟨t+z,by omega,?_⟩
    rw [Bool.true_and]
    exact exec_seq p q left right

def check := seq (seq (edge 0) (edge 1)) (edge 2)
def encoding := (KleinOctantSATPairedEdgeTest.encoding.sum KleinOctantSATPairedEdgeTest.encoding).sum
  KleinOctantSATPairedEdgeTest.encoding

theorem triangle_run (rs : List (Face ℕ)) (tail : Word) (n : ℕ) (r : Face ℕ) :
    let s := state tail (payload rs) rs.length n r
    ∃ t≤66*(payload rs).length+36*rs.length+69, Exec check check.start s t (rowOK rs r,s) := by
  let s := state tail (payload rs) rs.length n r
  have first := and_run (edge 0) (edge 1) s (edge_run 0 rs tail n r) (edge_run 1 rs tail n r)
  obtain ⟨t,ht,run⟩ := and_run _ (edge 2) s first (edge_run 2 rs tail n r)
  exact ⟨t,by omega,run⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPairedTriangleTest
