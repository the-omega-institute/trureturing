/- GID: D5/S3/Geometry/AngularReadouts/PackedQueryResources
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PackedQueryResources
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sparse window and pin verifier is a fold over bounded binary offsets and packed gate runs; its visit count and variable-width multiplication operands are polynomial in the binary instance. -/
import D5.S3.Geometry.AngularReadouts.ProjectiveBoxWitness

namespace D5.S3.Geometry.AngularReadouts.PackedQueryResources
open BlueprintRayAddress PackedRayFrames IntervalSlotReader PackedSlotQueries IntervalTape SparsePinnedRay
open SparseSlotOrientations PackedRayBitBounds BinaryDepthReader BinaryDepthWindows ProjectiveBoxWitness
set_option autoImplicit false
variable {n : ℕ}

/-- A visit stores the query's remaining offset before inspecting a gate run. -/
def visits : ℕ → List GateRun → List (ℕ × GateRun)
  | _,[] => []
  | k,r::rs => (k,r)::visits (k-r.2) rs

def residue (v : ℕ × GateRun) := repeatResidue (min v.1 v.2.2) (modNine v.2.1)
def probe (v : ℕ × GateRun) : Option Gate := if v.1<v.2.2 then some v.2.1 else none

theorem prefix_value (k : ℕ) (rs : List GateRun) : prefixSum k rs=((visits k rs).map residue).sum := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => cases r; simp only [visits,prefixSum,List.map_cons,List.sum_cons,residue,ih]

theorem point (k : ℕ) (rs : List GateRun) : gateAt rs k=(visits k rs).findSome? probe := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => obtain ⟨g,l⟩ := r; by_cases h : k<l <;> simp [gateAt,visits,probe,h,ih]

private theorem count_visits (k : ℕ) (rs : List GateRun) : (visits k rs).length=rs.length := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih => simp [visits,ih]

private theorem operands (k : ℕ) (rs : List GateRun) (v : ℕ × GateRun) (h : v∈visits k rs) :
    v.1≤k ∧ v.2∈rs := by
  induction rs generalizing k with
  | nil => simp [visits] at h
  | cons r rs ih =>
    rw [visits,List.mem_cons] at h
    rcases h with rfl|next
    · exact ⟨le_rfl,List.mem_cons_self⟩
    · obtain ⟨a,b⟩ := ih _ next
      exact ⟨a.trans (Nat.sub_le ..),List.mem_cons_of_mem _ b⟩

/-- Two prefix offsets for each window and one random access for each pin. -/
def requests (ps : Pins n) (ws : List Window) :=
  ws.flatMap (fun w => [max w.first w.last,w.first]) ++ ps.entries.map (fun x => x.1.val)

theorem request_count (ps : Pins n) (ws : List Window) : (requests ps ws).length=2*ws.length+ps.entries.length := by
  simp [requests,List.length_flatMap,Nat.mul_comm]

def endpointBits (ws : List Window) := (ws.map fun w => w.first.size+w.last.size).sum

theorem request_width (ps : Pins n) (ws : List Window) (k : ℕ) (h : k∈requests ps ws) :
    k.size≤n.size+endpointBits ws := by
  simp only [requests,List.mem_append,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
  rcases h with ⟨w,hw,h|h⟩|⟨x,_,rfl⟩
  · subst k
    have a := List.single_le_sum (by intro j _; exact Nat.zero_le j) _
      (List.mem_map_of_mem (f:=fun w : Window => w.first.size+w.last.size) hw)
    unfold endpointBits
    rcases le_total w.first w.last with s|s
    · rw [max_eq_right s]; omega
    · rw [max_eq_left s]; omega
  · subst k
    have a := List.single_le_sum (by intro j _; exact Nat.zero_le j) _
      (List.mem_map_of_mem (f:=fun w : Window => w.first.size+w.last.size) hw)
    unfold endpointBits; omega
  · exact (Nat.size_le_size x.1.isLt.le).trans (Nat.le_add_right ..)

def schedule (ps : Pins n) (ws : List Window) (rs : List GateRun) := (requests ps ws).flatMap (visits · rs)

theorem schedule_length (ps : Pins n) (ws : List Window) (rs : List GateRun) :
    (schedule ps ws rs).length=(2*ws.length+ps.entries.length)*rs.length := by
  simp [schedule,List.length_flatMap,count_visits,request_count]

/-- The bound includes out-of-range or reversed window endpoints, every query
    that may be reached after earlier successful tests, and the residue product before taking mod 9. -/
theorem budget (ps : Pins n) (ws : List Window) (c : Fin 3) (p box : Ray) (inside : p≤box)
    (o : Observation) (rs : List GateRun) (hr : readProjective (3*n) p=some o) (hg : gateRuns c o=some rs) :
    (schedule ps ws rs).length≤(2*ws.length+ps.entries.length)*runLimit box ∧
    ∀ v∈schedule ps ws rs, v.1.size≤n.size+endpointBits ws ∧ v.2.2.size≤n.size ∧
      ((min v.1 v.2.2)*(modNine v.2.1).val).size≤n.size+3 := by
  have rr : readAt (3*n) p=some o := by
    unfold readProjective at hr
    cases e : readAt (3*n) p with
    | none => simp [e] at hr
    | some u =>
      simp only [e] at hr
      change (if ProjectiveRayTerminal.balanced u.ray then some u else none)=some o at hr
      split at hr <;> cases hr
      rfl
  obtain ⟨cap,fields,_⟩ := packed_fields _ _ _ inside _ _ _ rr hg
  refine ⟨by rw [schedule_length]; gcongr,?_⟩
  intro v hv
  obtain ⟨k,hk,visited⟩ := List.mem_flatMap.mp hv
  obtain ⟨off,run⟩ := operands _ _ _ visited
  refine ⟨(Nat.size_le_size off).trans (request_width _ _ _ hk),fields _ run,?_⟩
  apply Nat.size_le.mpr
  have bits := Nat.size_le.mp (fields _ run)
  have small : (min v.1 v.2.2)<2^n.size := (min_le_right ..).trans_lt bits
  have digit := (modNine v.2.1).isLt
  have prod := Nat.mul_le_mul_left (min v.1 v.2.2) (show (modNine v.2.1).val≤8 by omega)
  rw [pow_add]; omega

end D5.S3.Geometry.AngularReadouts.PackedQueryResources
