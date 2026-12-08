/- GID: D5/S3/Geometry/AngularReadouts/PackedSlotQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PackedSlotQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Modulo-nine window queries and a slot weight shared within each run agree with their expanded values on the compressed ray frame sequence. -/
import D5.S3.Geometry.AngularReadouts.PackedRayFrames
import D5.S3.Geometry.AngularReadouts.SlotWeightFilter

namespace D5.S3.Geometry.AngularReadouts.PackedSlotQueries
open IntervalSlotReader IntervalTape IntervalRayColoring PackedRayFrames
set_option autoImplicit false

private def repeatResidue (n : ℕ) (x : Fin 9) : Fin 9 :=
  ⟨(n*x.val)%9,Nat.mod_lt _ (by decide)⟩

private theorem repeatResidue_eq (n : ℕ) (x : Fin 9) : repeatResidue n x=n • x := by
  induction n with
  | zero => simp [repeatResidue]
  | succ n ih =>
    rw [succ_nsmul,← ih]
    apply Fin.ext
    simp [repeatResidue,Fin.add_def,Nat.succ_mul]

def prefixSum : ℕ → List GateRun → Fin 9
  | _,[] => 0
  | k,(g,n)::rs => repeatResidue (min k n) (modNine g) + prefixSum (k-n) rs

theorem prefix_exact (rs : List GateRun) (k : ℕ) :
    prefixSum k rs = (((expand rs).take k).map modNine).sum := by
  induction rs generalizing k with
  | nil => simp [prefixSum,expand]
  | cons r rs ih =>
    obtain ⟨g,n⟩ := r
    rw [prefixSum,ih,repeatResidue_eq]
    change _ = (((List.replicate n g ++ expand rs).take k).map modNine).sum
    simp [List.take_append,List.sum_replicate]

def windowValue (rs : List GateRun) (w : Window) : Fin 9 :=
  1+prefixSum (max w.first w.last) rs-prefixSum w.first rs

theorem window_exact (rs : List GateRun) (w : Window) :
    windowValue rs w=(SlotCompletion.slice (expand rs) w).foldl accumulate 1 := by
  unfold windowValue SlotCompletion.slice
  by_cases h : w.first≤w.last
  · rw [max_eq_right h,endpoint_difference _ _ _ h]
    simp only [prefixValue,fold_add,prefix_exact]
    abel
  · have empty : w.last-w.first=0 := by omega
    simp [max_eq_left (by omega : w.last≤w.first),empty]

theorem tests_exact (rs : List GateRun) (ws : List Window) :
    (∀ w ∈ ws, windowValue rs w=obs w.color) ↔ SlotCompletion.tests (expand rs) ws := by
  simp only [window_exact,SlotCompletion.tests]

variable {R : Type*} [CommSemiring R]

/-- Each run specifies its own row of slot weights. -/
abbrev WeightedRun (R : Type*) := (Slot → R) × GateRun
def runProduct : List (WeightedRun R) → R
  | [] => 1
  | (f,g,n)::rs => (f (slot g))^n * runProduct rs

private theorem prepend_rows (n : ℕ) (f : Slot → R) (s : Slot) (fs : List (Slot → R)) (ss : List Slot) :
    SlotWeightFilter.term (List.replicate n f++fs) (List.replicate n s++ss)=
      (f s)^n * SlotWeightFilter.term fs ss := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,SlotWeightFilter.term,ih,pow_succ']
    rw [mul_assoc]

theorem weight_exact (rs : List (WeightedRun R)) :
    runProduct rs=SlotWeightFilter.term (rs.flatMap (fun r => List.replicate r.2.2 r.1))
      ((expand (rs.map Prod.snd)).map slot) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨f,g,n⟩ := r
    change (f (slot g))^n * runProduct rs = SlotWeightFilter.term
      (List.replicate n f ++ _) ((List.replicate n g ++ _).map slot)
    rw [List.map_append,List.map_replicate,prepend_rows,ih]
    rfl

end D5.S3.Geometry.AngularReadouts.PackedSlotQueries
