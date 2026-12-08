/- GID: D5/S3/Geometry/AngularReadouts/UnitSlabSlotAlphabet
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitSlabSlotAlphabet
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At offset zero the unit slab excludes gate 42 from every tape supported on the unordered slots (0,0) and (2,5). -/
import D5.S3.Geometry.AngularReadouts.UnitSlabRecords

namespace D5.S3.Geometry.AngularReadouts.UnitSlabSlotAlphabet
open BlueprintRayAddress ProjectiveRayTerminal IntervalBlueprintSlots SortedRayRecords IntervalSlotReader
open PrimitiveGateReduction GateOffsetRotation UnitSlabRecords
set_option autoImplicit false

abbrev allowed (g : Gate) := slot g=(0,0) ∨ slot g=(2,5)

private theorem table : ∀ g : Gate, allowed g ↔ g=0 ∨ g=21 ∨ g=42 := by decide

private def raw (gs : List Gate) := encode (word (blocksFor 0 gs))

private def bump (g : Gate) (p : Ray) : Ray :=
  let (x,y,z) := p
  if g=0 then (x+3*(y+z),y,z) else if g=21 then (x,y+3*(z+x),z) else (x,y,z+3*(x+y))

private theorem prepend (g : Gate) (gs : List Gate) (h : allowed g) :
    raw (g::gs)=bump g (raw gs) := by
  have one : encode (word (blocksFor 1 gs))=cycle (raw gs) := rotate_raw gs 0
  have two : encode (word (blocksFor 2 gs))=cycle (cycle (raw gs)) :=
    (rotate_raw gs 1).trans (congrArg cycle one)
  rcases (table g).mp h with rfl|rfl|rfl
  · change lift 1 (lift 1 (lift 1 (raw gs)))=_
    obtain ⟨x,y,z⟩ := raw gs
    simp [bump,lift,mass]; omega
  · change lift 2 (lift 1 (lift 1 (encode (word (blocksFor 1 gs)))))=_
    rw [one]
    obtain ⟨x,y,z⟩ := raw gs
    simp [bump,cycle,lift,mass]; omega
  · change lift 3 (lift 1 (lift 1 (encode (word (blocksFor 2 gs)))))=_
    rw [two]
    obtain ⟨x,y,z⟩ := raw gs
    simp [bump,cycle,lift,mass]; omega

private theorem gcd_axis (x y z : ℕ) :
    Nat.gcd (x+3*(y+z)) (Nat.gcd y z)=Nat.gcd x (Nat.gcd y z) := by
  exact Nat.gcd_add_right_left_of_dvd x
    (dvd_mul_of_dvd_right (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)) 3)

private theorem content_bump (g : Gate) (p : Ray) : content (bump g p)=content p := by
  obtain ⟨x,y,z⟩ := p
  simp only [bump]
  split
  · exact gcd_axis ..
  split
  · change Nat.gcd x (Nat.gcd (y+3*(z+x)) z)=_
    rw [Nat.gcd_left_comm,← Nat.gcd_comm z x,gcd_axis]
    simp [content,Nat.gcd_comm,Nat.gcd_left_comm]
  · change Nat.gcd x (Nat.gcd y (z+3*(x+y)))=_
    rw [Nat.gcd_comm y, Nat.gcd_left_comm,gcd_axis]
    simp [content,Nat.gcd_comm,Nat.gcd_left_comm]

private theorem unit (gs : List Gate) (ok : ∀ g ∈ gs, allowed g) : content (raw gs)=1 := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    rw [prepend _ _ (ok _ List.mem_cons_self),content_bump]
    exact ih fun v hv => ok v (List.mem_cons_of_mem _ hv)

private theorem alphabet (gs : List Gate) (ok : ∀ g ∈ gs, allowed g) (z : (raw gs).2.2≤1) :
    ∃ bs : List Bool, bs.map code=gs := by
  induction gs with
  | nil => exact ⟨[],rfl⟩
  | cons g gs ih =>
    have hg := ok _ List.mem_cons_self
    rw [prepend _ _ hg] at z
    have tail := ih (fun v hv => ok v (List.mem_cons_of_mem _ hv))
    rcases (table g).mp hg with rfl|rfl|rfl
    · obtain ⟨bs,eq⟩ := tail z
      exact ⟨false::bs,congrArg (0::·) eq⟩
    · obtain ⟨bs,eq⟩ := tail z
      exact ⟨true::bs,congrArg (21::·) eq⟩
    · have pos := encode_positive (word (blocksFor 0 gs))
      change 0<(raw gs).1 ∧ 0<(raw gs).2.1 ∧ 0<(raw gs).2.2 at pos
      change (raw gs).2.2+3*((raw gs).1+(raw gs).2.1)≤1 at z
      omega

theorem binary (gs : List Gate) (ok : ∀ g ∈ gs, allowed g) (z : (address 0 gs).2.2≤1) :
    ∃ bs : List Bool, bs.map code=gs := by
  apply alphabet gs ok
  change (primitive (raw gs)).2.2≤1 at z
  simpa [primitive,unit gs ok] using z

theorem code_address (bs : List Bool) : address 0 (bs.map code)=point bs := by
  have u (g) (h : g ∈ bs.map code) : allowed g := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    cases b <;> decide
  change primitive (raw (bs.map code))=_
  simp only [primitive,unit _ u,Nat.div_one]
  change raw (bs.map code)=_
  clear u
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,prepend _ _ (by cases b <;> decide),ih]
    cases b <;> simp [point,pair,bump,code,Nat.add_comm]

end D5.S3.Geometry.AngularReadouts.UnitSlabSlotAlphabet
