/- GID: D5/S3/Geometry/AngularReadouts/RectangularFileCharges
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RectangularFileCharges
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Metered decoding, pin comparisons and joint division agree with the file verifier on all input bitstrings and have bounds in the query file length alone. -/
import D5.S3.Geometry.AngularReadouts.RectangularDecodeWork
import D5.S3.Geometry.AngularReadouts.BinaryRayDivisionWork

namespace D5.S3.Geometry.AngularReadouts.RectangularFileCharges
open RectangularQueryFile RectangularDecodeWork BlueprintRayAddress BinaryDepthReader
open ProjectiveRayTerminal BinaryDepthWindows ProjectiveBoxWitness
set_option autoImplicit false

/-- The length guard can reject after at most one look past the data length. -/
def fits : List Bool → List Bool → Bool
  | [],_ => true
  | _::_,[] => false
  | _::ps,_::ds => fits ps ds

theorem fits_spec (proof data : List Bool) : fits proof data=decide (proof.length≤data.length) := by
  induction proof generalizing data with
  | nil => simp [fits]
  | cons p ps ih => cases data <;> simp [fits,ih]

abbrev Reader := ℕ → Ray → Option Observation × ℕ

private def bodyUsing (reader : Reader) (q : Query) (p : Ray) : Bool × ℕ :=
  if p≤q.box then
    let (out,divs) := reader (3*q.frames) p
    let passed := do
      let o ← out
      if balanced o.ray then
        let rs ← gateRuns q.offset o
        return SparsePinnedRay.testRuns q.pins q.windows rs
      none
    (passed.getD false,divs)
  else (false,0)

private theorem body_spec (reader : Reader) (cap : ℕ → ℕ) (monotone : Monotone cap)
    (correct : ∀ depth p, (reader depth p).1 = readAt depth p ∧ (reader depth p).2 ≤ cap (mass p).size)
    (q : Query) (p : Ray) :
    (bodyUsing reader q p).1=(decide (p≤q.box) && ProjectiveBoxWitness.check q.pins q.windows q.offset p) ∧
    (bodyUsing reader q p).2≤cap ((file q).length+2) := by
  by_cases inside : p≤q.box
  · have axis : PackedRayBitBounds.axisBits q.box≤(file q).length := by
      have bound := file_bound q; unfold PackedRayBitBounds.axisBits; omega
    have bits := (PackedRayBitBounds.mass_bits p q.box inside).trans (Nat.add_le_add_right axis 2)
    obtain ⟨out,charged⟩ := correct (3*q.frames) p
    refine ⟨?_,by simp [bodyUsing,inside]; exact charged.trans (monotone bits)⟩
    simp only [bodyUsing,inside,ite_true,out,decide_true,Bool.true_and,ProjectiveBoxWitness.check,readProjective]
    cases readAt (3*q.frames) p with
    | none => rfl
    | some o =>
      by_cases terminal : balanced o.ray
      · cases e : gateRuns q.offset o <;> simp [terminal,e]
      · simp [terminal]
  · simp [bodyUsing,inside]

structure Result where
  accepted : Bool
  fieldWork : ℕ
  keyComparisons : ℕ
  dividerGates : ℕ
  deriving Repr

def inspectUsing (reader : Reader) (data proof : List Bool) : Result :=
  if fits proof data then
    let (ds,d) := decode data
    let (ps,t) := decode proof
    let (q,k) := (ds.map schema).getD (none,0)
    let (ok,s) := match q,ps.bind ticketWords with
      | some q,some p => bodyUsing reader q p
      | _,_ => (false,0)
    ⟨ok,d+t,k,s⟩
  else ⟨false,0,0,0⟩

/-- On an in-box canonical ticket the file evaluator charges exactly its reader's divisions. -/
theorem ticket_using (reader : Reader) (q : Query) (p : Ray) (inside : p ≤ q.box) :
    (inspectUsing reader (file q) (ticket p)).dividerGates = (reader (3*q.frames) p).2 := by
  have project (ns : Option (List ℕ)) : ((ns.map schema).getD (none,0)).1 = ns.bind parseWords := by
    cases ns with
    | none => rfl
    | some ns => exact (schema_spec ns).1
  have query : ((((decode (file q)).1).map schema).getD (none,0)).1 = some q := by
    rw [project,(decode_spec _).1]
    exact roundtrip q
  have cert : ((decode (ticket p)).1).bind ticketWords = some p := by
    rw [(decode_spec _).1]
    exact (read_ticket_iff ..).mpr rfl
  simp only [inspectUsing,fits_spec,decide_eq_true (ticket_fits_file q p inside),ite_true,query,cert]
  simp [bodyUsing,inside]

theorem all_files_using (reader : Reader) (cap : ℕ → ℕ) (monotone : Monotone cap)
    (correct : ∀ depth p, (reader depth p).1 = readAt depth p ∧ (reader depth p).2 ≤ cap (mass p).size)
    (data proof : List Bool) :
    let r := inspectUsing reader data proof
    let L := data.length
    r.accepted=verifyFile data proof ∧ r.fieldWork≤2*(L+1)^2 ∧
      2*r.keyComparisons≤L^2 ∧ r.dividerGates≤cap (L+2) := by
  dsimp only
  by_cases short : proof.length≤data.length
  · have fieldCap := Nat.add_le_add (decode_spec data).2 ((decode_spec proof).2.trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right short 1) 2))
    have v (ns : List ℕ) := schema_spec ns
    simp only [inspectUsing,fits_spec,decide_eq_true short,ite_true,(decode_spec data).1,(decode_spec proof).1,
      verifyFile,parse,readTicket]
    cases h : readFields data with
    | none => simp; omega
    | some ns =>
      have len := (field_bounds _ _ h).1
      have key := (v ns).2.trans (Nat.pow_le_pow_left len 2)
      simp only [Option.map_some,Option.getD_some,Option.bind_some]
      cases e : schema ns with
      | mk qo k =>
        have qval := (v ns).1
        rw [e] at qval key
        cases qo with
        | none => simp [← qval]; omega
        | some q =>
          have fileEq : file q=data := (parse_iff ..).mp (by simp [parse,h,← qval])
          cases t : (readFields proof).bind ticketWords with
          | none => simp [← qval]; omega
          | some p =>
            have spec := body_spec reader cap monotone correct q p
            rw [fileEq] at spec
            simp only [← qval]
            exact ⟨spec.1,by omega,key,spec.2⟩
  · have no : verifyFile data proof=false := Bool.eq_false_iff.mpr (fun yes => short (accepted_length _ _ yes))
    simp [inspectUsing,fits_spec,short,no]

abbrev inspect := inspectUsing BinaryRayDivisionWork.read

theorem on_ticket (q : Query) (p : Ray) (inside : p ≤ q.box) :
    (inspect (file q) (ticket p)).dividerGates = (BinaryRayDivisionWork.read (3*q.frames) p).2 :=
  ticket_using BinaryRayDivisionWork.read q p inside

theorem all_files (data proof : List Bool) :
    let r := inspect data proof
    let L := data.length
    r.accepted=verifyFile data proof ∧ r.fieldWork≤2*(L+1)^2 ∧
      2*r.keyComparisons≤L^2 ∧ r.dividerGates≤18*(L+2)^3 :=
  all_files_using BinaryRayDivisionWork.read (fun b => 18*b^3) (fun _ _ h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)) BinaryRayDivisionWork.total data proof

end D5.S3.Geometry.AngularReadouts.RectangularFileCharges
