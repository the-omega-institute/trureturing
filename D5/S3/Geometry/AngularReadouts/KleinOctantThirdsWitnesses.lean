/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantThirdsWitnesses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantThirdsWitnesses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite table of vertex profiles gives simultaneous thirds-grid and signed integer certificates with Boolean terminals for every single winner and all four terminal pairs. The integer entry respects both endpoint faces of each rational coordinate. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantThirdsLink

namespace D5.S3.Geometry.AngularReadouts.KleinOctantThirdsWitnesses
open KleinOctantThirdsLink ExactOneRookBlocks
set_option autoImplicit false
abbrev Entry := ℤ × ℤ
def mark (b : Bool) : Entry := if b then (3,1) else 0
def permitted (p : Entry) := 0≤p.1 ∧ p.1≤3 ∧ -1≤p.2 ∧ p.2≤1 ∧ (p.1=0 → p.2=0) ∧ (p.1=3 → p.2=1)
def good {v m : ℕ} (F : Formula v m) (z : Fin v → Entry) :=
  (∀ x, permitted (z x)) ∧ ∀ c, z (F c 0)+z (F c 1)+z (F c 2)=mark true
def fixed {v m : ℕ} (F : Formula v m) (z : Fin v → Entry) (c : Fin m) (j : Fin 3) :=
  ∀ t, z (F c t)=mark (decide (t=j))

/-- The three numerators sum to three. The indicated color receives the integer unit. -/
private def profile : Fin 18 → (Color → ℤ) × Color :=
  ![(![0,0,3],2),
    (![0,1,2],1),
    (![0,1,2],2),
    (![0,2,1],1),
    (![0,2,1],2),
    (![0,3,0],1),
    (![1,0,2],0),
    (![1,0,2],2),
    (![1,1,1],0),
    (![1,1,1],1),
    (![1,1,1],2),
    (![1,2,0],0),
    (![1,2,0],1),
    (![2,0,1],0),
    (![2,0,1],2),
    (![2,1,0],0),
    (![2,1,0],1),
    (![3,0,0],0)]

private abbrev Sample := Fin 35
private def vertices : Sample → Vertex → Fin 18 :=
  ![![0,6,5,13,7,5,11,4,9,13,7,5],
    ![0,0,11,2,9,15,15,17,2,9,9,11],
    ![17,11,0,10,10,1,1,1,10,15,15,1],
    ![17,0,5,0,17,5,0,17,5,0,17,5],
    ![5,0,17,0,5,17,0,5,17,0,5,17],
    ![5,11,0,15,12,0,6,1,10,15,12,0],
    ![2,2,9,15,0,3,17,3,2,15,9,15],
    ![4,5,6,12,10,6,6,0,12,10,10,6],
    ![2,2,8,5,7,13,9,17,4,9,14,3],
    ![2,2,15,15,2,9,3,3,15,9,0,17],
    ![0,6,5,9,13,11,5,4,13,7,7,5],
    ![17,17,0,10,10,1,1,1,10,15,15,1],
    ![3,3,2,16,1,2,10,2,3,17,8,10],
    ![1,6,10,13,9,10,11,5,0,15,12,10],
    ![4,10,6,10,13,6,9,3,13,5,10,9],
    ![3,15,10,17,1,2,10,1,10,15,1,10],
    ![1,9,10,15,1,10,10,2,15,10,1,4],
    ![0,1,15,9,2,11,15,4,9,9,2,17],
    ![0,2,12,2,8,17,12,3,8,2,8,12],
    ![2,2,9,7,5,3,17,3,2,13,9,13],
    ![1,3,10,12,6,10,10,2,12,10,6,14],
    ![5,3,7,8,3,7,17,2,3,8,8,7],
    ![2,4,9,11,7,16,9,1,10,8,9,9],
    ![4,4,6,3,10,13,13,17,3,10,14,1],
    ![4,5,6,3,10,13,13,17,3,10,10,6],
    ![0,9,15,9,9,15,11,2,16,2,2,15],
    ![1,9,4,9,8,11,10,2,8,16,9,10],
    ![1,9,11,9,8,4,10,2,8,16,9,10],
    ![2,9,9,1,10,15,15,4,1,10,4,9],
    ![4,10,1,13,9,9,9,3,13,4,4,9],
    ![2,11,9,4,9,16,9,1,10,8,9,9],
    ![2,11,9,15,2,9,9,0,15,9,2,16],
    ![2,11,16,15,9,9,9,0,15,2,2,9],
    ![5,11,0,10,15,6,0,1,15,12,12,0],
    ![3,12,8,12,8,8,2,0,17,2,2,8]]

def realize (state : Vertex → Fin 18) : Fin 107 → Entry :=
  let atVertex (v : Vertex) (i : Color) : Entry :=
    let t := profile (state v)
    (t.1 i, if t.2=i then 1 else 0)
  pack atVertex (fun e => mark true-atVertex (forbid e).1 (forbid e).2.2-atVertex (forbid e).2.1 (forbid e).2.2)

private def sample (s : Sample) := realize (vertices s)

private def byWinner : Fin 83 → Color → Sample :=
  ![![2,4,0],![11,7,1],![4,0,2],![15,8,3],![3,4,6],
    ![4,0,5],![6,10,3],![1,4,7],![4,3,13],![12,14,3],
    ![3,4,9],![4,0,5],![11,4,3],![7,0,4],![1,2,32],
    ![11,4,3],![7,0,4],![1,5,30],![11,1,4],![7,4,1],
    ![1,7,24],![11,4,3],![7,0,4],![1,5,31],![2,4,0],
    ![4,0,2],![0,2,3],![2,4,0],![4,0,18],![0,5,3],
    ![2,6,4],![4,10,3],![0,3,21],![2,4,0],![4,0,17],
    ![0,5,3],![4,12,3],![0,14,4],![2,3,27],![4,3,29],
    ![0,4,23],![2,9,3],![15,3,4],![8,4,0],![3,6,5],
    ![15,4,3],![8,0,4],![3,5,22],![15,1,4],![8,4,3],
    ![3,7,8],![15,3,4],![8,4,0],![3,9,5],![3,6,4],
    ![4,10,3],![6,3,19],![3,12,4],![4,14,0],![6,3,5],
    ![3,4,16],![4,0,20],![6,5,3],![4,12,3],![0,14,4],
    ![5,3,26],![6,4,3],![10,3,4],![3,13,25],![1,4,6],
    ![4,3,34],![7,13,3],![4,12,3],![3,14,4],![13,3,33],
    ![4,3,28],![3,4,10],![13,9,3],![3,4,16],![4,0,9],
    ![9,5,3],![11,6,3],![7,10,3]]

private def endpoint (s : Sample) (x : Fin 107) := decide ((sample s x).1=3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem valid : ∀ s : Sample, good rows (sample s) ∧ sample s 0=mark (endpoint s 0) ∧
    sample s 21=mark (endpoint s 21) := by unfold good permitted; decide +kernel

theorem pair (u b : Bool) : ∃ z, good rows z ∧ z 0=mark u ∧ z 21=mark b := by
  let s : Sample := if u then (if b then 3 else 2) else (if b then 1 else 0)
  exact ⟨sample s,(valid s).1,by cases u <;> cases b <;> decide +kernel,by cases u <;> cases b <;> decide +kernel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem winner (c : Fin 83) (j : Fin 3) : ∃ (u b : Bool) (z : Fin 107 → Entry),
    good rows z ∧ z 0=mark u ∧ z 21=mark b ∧ fixed rows z c j := by
  let s := byWinner c j
  refine ⟨_,_,sample s,(valid s).1,(valid s).2.1,(valid s).2.2,?_⟩
  dsimp only [s]; revert c j; unfold fixed; decide +kernel

end D5.S3.Geometry.AngularReadouts.KleinOctantThirdsWitnesses
