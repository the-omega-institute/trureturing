/- GID: D5/S3/Geometry/AngularReadouts/PackedRayBitBounds
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PackedRayBitBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Raw quotient steps, partial batches and the materialized gate-run list have binary size bounds for arbitrary rectangular coordinate caps and binary depths. -/
import D5.S3.Geometry.AngularReadouts.BinaryDepthWindows
import D5.S3.Geometry.AngularReadouts.RectangularRayQueries

namespace D5.S3.Geometry.AngularReadouts.PackedRayBitBounds
open BlueprintRayAddress CanonicalRayTerminal QuotientRayWalk BinaryRayTrace BinaryDepthReader
open BinaryDepthWindows PackedRayFrames IntervalBlueprintSlots IntervalSlotReader SortedRayRecords
set_option autoImplicit false

def axisBits (box : Ray) := max box.1.size (max box.2.1.size box.2.2.size)

theorem mass_bits (p box : Ray) (inside : p≤box) : (mass p).size≤axisBits box+2 := by
  have one (v : ℕ) (hv : v.size≤axisBits box) : v<2^(axisBits box) := Nat.size_le.mp hv
  have x := one _ ((Nat.size_le_size inside.1).trans (le_max_left ..))
  have y := one _ ((Nat.size_le_size inside.2.1).trans ((le_max_left ..).trans (le_max_right ..)))
  have z := one _ ((Nat.size_le_size inside.2.2).trans ((le_max_right ..).trans (le_max_right ..)))
  apply Nat.size_le.mpr
  rw [pow_add]
  unfold mass
  omega

/-- A complete batch also bounds every intermediate product needed when the depth truncates it. -/
theorem quotient_fields (p r : Ray) (b : Batch) (ok : next p=some (b,r)) :
    b.2 ≤ mass p ∧ ∀ k≤b.2, mass (extend k r) ≤ mass p := by
  unfold BinaryRayTrace.next at ok
  split at ok
  · contradiction
  cases eq : peel p with
  | none => simp [eq] at ok
  | some v =>
    obtain ⟨d,q⟩ := v
    have le := peel_mass _ _ _ eq
    have pos := peel_positive _ _ _ eq
    by_cases h : d=0
    · simp [eq,h] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨Nat.zero_le _,by intro k hk; obtain rfl := Nat.eq_zero_of_le_zero hk; simpa [extend] using le⟩
    · simp [eq,h] at ok
      obtain ⟨rfl,rfl⟩ := ok
      change ones q ≤ mass p ∧ ∀ k≤ones q, mass (extend k (remainder q)) ≤ mass p
      refine ⟨(Nat.div_le_self ..).trans (le_trans (by unfold mass; omega : q.1-1 ≤ mass q) le),?_⟩
      intro k hk
      have back := congrArg mass (decomposition q pos)
      have small := Nat.mul_le_mul_right ((remainder q).2.1+(remainder q).2.2) hk
      simp only [mass,extend] at back le ⊢
      omega

/-- Applies after any successful prefix, including prefixes followed by rejection. -/
theorem prefix_fields (p q r box : Ray) (t : ℕ) (ds : Word) (b : Batch)
    (inside : p≤box) (prefixRead : walk t p=some (ds,q)) (step : next q=some (b,r)) :
    (mass q).size≤axisBits box+2 ∧ b.2.size≤axisBits box+2 ∧
      ∀ k≤b.2, (mass (extend k r)).size≤axisBits box+2 := by
  have bound := (Nat.size_le_size (walk_mass _ _ _ _ prefixRead)).trans (mass_bits _ _ inside)
  have localBounds := quotient_fields _ _ _ step
  exact ⟨bound,(Nat.size_le_size localBounds.1).trans bound,fun k hk =>
    (Nat.size_le_size (localBounds.2 k hk)).trans bound⟩

private theorem observation_length (n : ℕ) (p : Ray) (o : Observation) (hr : readAt n p=some o) :
    o.view.1.length=n := by
  have walkOk := exact_read n p
  rw [hr] at walkOk
  exact word_length n p o.view.1 (by rw [← reader,← walkOk]; rfl)

theorem frames_total (n : ℕ) (p : Ray) (o : Observation) (c : Fin 3) (rs : List GateRun)
    (hr : readAt (3*n) p=some o) (hg : gateRuns c o=some rs) : (rs.map Prod.snd).sum=n := by
  have e := gates_exact c o
  rw [hg] at e
  cases parsed : parse o.view.1 with
  | none => simp [parsed] at e
  | some ks =>
    simp [parsed] at e
    have word := parse_inverse _ _ parsed
    have len := observation_length _ _ _ hr
    rw [word,word_size] at len
    have count : (expand rs).length=ks.length := by rw [e,gates_length]
    simpa [expand,List.length_flatMap,show ks.length=n by omega] using count

def runLimit (box : Ray) := 4*((2*(axisBits box+2)+1)*(axisBits box+3))+2

/-- Slot indices take six bits; every repeat count fits a fixed n.size-bit field. -/
theorem packed_fields (n : ℕ) (p box : Ray) (inside : p≤box) (o : Observation)
    (c : Fin 3) (rs : List GateRun) (hr : readAt (3*n) p=some o) (hg : gateRuns c o=some rs) :
    rs.length≤runLimit box ∧ (∀ r∈rs, r.2.size≤n.size) ∧
    ((rs.map fun r => 6+r.2.size).sum)≤(6+n.size)*runLimit box := by
  have bits := mass_bits _ _ inside
  have runCap : rs.length≤runLimit box := by
    apply (gate_bound _ _ _ _ _ hr hg).trans
    have fuel := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 bits) 1) (Nat.add_le_add_right bits 1)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 4 fuel) 2
  have total := frames_total _ _ _ _ _ hr hg
  have fields (r : GateRun) (hr : r∈rs) : r.2.size≤n.size := by
    apply Nat.size_le_size
    rw [← total]
    exact List.single_le_sum (by intro x _; exact Nat.zero_le x) _ (List.mem_map_of_mem hr)
  refine ⟨runCap,fields,?_⟩
  have small : (rs.map fun r => 6+r.2.size).sum≤(rs.map fun _ => 6+n.size).sum :=
    List.sum_le_sum (by intro r h; exact Nat.add_le_add_left (fields r h) 6)
  simpa [Nat.mul_comm] using small.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (6+n.size) runCap)

end D5.S3.Geometry.AngularReadouts.PackedRayBitBounds
