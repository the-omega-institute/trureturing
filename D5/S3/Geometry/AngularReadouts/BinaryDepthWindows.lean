/- GID: D5/S3/Geometry/AngularReadouts/BinaryDepthWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryDepthWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The executable fixed-depth primitive-ray verifier accepts exactly the native framed window predicate using a quadratic number of gate runs. -/
import D5.S3.Geometry.AngularReadouts.BinaryDepthReader
import D5.S3.Geometry.AngularReadouts.PackedSlotQueries
import D5.S3.Geometry.AngularReadouts.SortedRayRecords

namespace D5.S3.Geometry.AngularReadouts.BinaryDepthWindows
open BinaryDepthReader PackedRayFrames IntervalBlueprintSlots IntervalSlotReader
open BlueprintRayAddress IntervalTape IntervalRayColoring PackedSlotQueries
set_option autoImplicit false

def gateRuns (c : Fin 3) (o : Observation) : Option (List GateRun) :=
  let (ps,buf) := withZeros o.batches o.zeros
  match buf with
  | .empty => some (compressedGates c ps)
  | _ => none

private theorem parse_rest (ks : List Block) (buf : Buffer) :
    SortedRayRecords.parse (word ks++buf.word)=
      match buf with | .empty => some ks | _ => none := by
  induction ks with
  | nil => cases buf <;> rfl
  | cons k ks ih =>
    change (SortedRayRecords.parse (word ks++buf.word)).map (k::·)=_
    rw [ih]; cases buf <;> rfl

theorem gates_exact (c : Fin 3) (o : Observation) :
    (gateRuns c o).map expand=(SortedRayRecords.parse o.view.1).map (gates c) := by
  have wordEq := withZeros_word o.batches o.zeros
  rcases h : withZeros o.batches o.zeros with ⟨ps,buf⟩
  rw [h] at wordEq
  change frameWord ps ++ buf.word=_ at wordEq
  change _=(SortedRayRecords.parse (o.batches.flatMap BinaryRayTrace.digits++List.replicate o.zeros 0)).map _
  rw [← wordEq]
  change _=(SortedRayRecords.parse (word (ps.flatMap Piece.blocks)++buf.word)).map _
  rw [parse_rest]
  cases buf <;> simp [gateRuns,h,compressed_exact]

def verify (n : ℕ) (p : Ray) (c : Fin 3) (ws : List Window) : Bool :=
  match (primitiveAt n p).bind (gateRuns c) with
  | none => false
  | some rs => ws.all (fun w => decide (windowValue rs w=obs w.color))

theorem verify_iff (n : ℕ) (p : Ray) (c : Fin 3) (ws : List Window) :
    verify n p c ws=true ↔ ∃ ds ks, ProjectiveRayTerminal.primitiveRead n p=some ds ∧
      SortedRayRecords.parse ds=some ks ∧ SlotCompletion.tests (gates c ks) ws := by
  rw [← primitive_exact]
  cases h : primitiveAt n p with
  | none => simp [verify,h]
  | some o =>
    have g := gates_exact c o
    cases r : gateRuns c o <;> cases k : SortedRayRecords.parse o.view.1 <;>
      simp_all [verify,List.all_eq_true,tests_exact]

theorem gate_bound (n : ℕ) (p : Ray) (c : Fin 3) (o : Observation) (rs : List GateRun)
    (hr : readAt n p=some o) (hg : gateRuns c o=some rs) :
    rs.length≤4*BinaryRayTrace.budget p+2 := by
  have count := withZeros_count o.batches o.zeros
  have batches := batch_bound n p o hr
  rcases h : withZeros o.batches o.zeros with ⟨ps,buf⟩
  rw [h] at count
  change ps.length≤_ at count
  cases buf <;> simp [gateRuns,h] at hg
  subst rs
  rw [compressed_count]
  omega

end D5.S3.Geometry.AngularReadouts.BinaryDepthWindows
