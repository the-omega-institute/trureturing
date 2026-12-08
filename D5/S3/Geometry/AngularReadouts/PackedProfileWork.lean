/- GID: D5/S3/Geometry/AngularReadouts/PackedProfileWork
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PackedProfileWork
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A metered computation of the depth-independent profile combines the arithmetic work of coordinate classification with adaptive corner divisions on successful and rejected walks. -/
import D5.S3.Geometry.AngularReadouts.PackedCoordinateStep
import D5.S3.Geometry.AngularReadouts.AdaptiveRayFileWork
import D5.S3.Geometry.AngularReadouts.ProjectiveProfileBounds

namespace D5.S3.Geometry.AngularReadouts.PackedProfileWork
open BlueprintRayAddress CanonicalRayTerminal ProjectiveRayTerminal QuotientRayWalk BinaryRayTrace
open BinaryDepthReader ProjectiveDepthProfile PackedCoordinateStep BinaryRayDivisionWork
set_option autoImplicit false

private def advance (m : Move) : Option (Batch × Ray) :=
  match m with
  | .child d q => some (if d=0 then ((0,0),q) else ((d,ones q),remainder q))
  | _ => none

private def ending (m : Move) (p : Ray) : Option Profile :=
  match m with
  | .diagonal => some ⟨[],0,p⟩
  | _ => none

private theorem agrees (p : Ray) :
    advance (reference p)=next p ∧ ending (reference p) p=base p := by
  by_cases pos : positive p
  · have eq := zero_spread p pos
    by_cases diag : balanced p
    · simp [reference,diag,advance,ending,base,next,eq.mpr diag]
    · cases h : peel p with
      | none => simp [reference,diag,advance,ending,base,next,eq.not.mpr diag,h]
      | some t =>
        obtain ⟨d,q⟩ := t
        simp [reference,diag,advance,ending,base,next,eq.not.mpr diag,h]
  · obtain ⟨x,y,z⟩ := p
    change ¬(0<x ∧ 0<y ∧ 0<z) at pos
    have zero : x=0 ∨ y=0 ∨ z=0 := by omega
    have off : ¬balanced (x,y,z) := by unfold balanced; dsimp; omega
    simp [reference,off,advance,ending,base,next,peel,zero]

private def pushWith (w : ℕ) (b : Batch) (v : Profile) : StateM ℕ Profile := do
  let n ← plus (w+1) b.2 1
  let span ← plus (w+1) n v.firstDepth
  return ⟨b::v.batches,span,v.ray⟩

private theorem push_spec (w : ℕ) (b : Batch) (v : Profile) (s : ℕ)
    (fit : b.2+1+v.firstDepth < 2^(w+1)) :
    (pushWith w b v).run s = (push b v,s+10*(w+1)) := by
  have a := plus_spec (w+1) b.2 1 s (by omega)
  have c := plus_spec (w+1) (b.2+1) v.firstDepth (s+5*(w+1)) fit
  simp only [StateT.run] at a c
  simp [pushWith,StateT.run,Bind.bind,StateT.bind,a,c,push,show s+5*(w+1)+5*(w+1)=s+10*(w+1) by omega]
  rfl

private def corner (w : ℕ) (q : Ray) (s : ℕ) : (ℕ × Ray) × ℕ :=
  let (a,z) := (sub w q.1 1).run s
  let (d,z) := (plus w q.2.1 q.2.2).run z
  let (u,r,g) := AdaptiveQuotientWork.divide (BitVec.ofNat w a.2) (BitVec.ofNat w d)
  let (x,z) := (plus w r.toNat 1).run (z+g)
  ((u.toNat,(x,q.2.1,q.2.2)),z)

private theorem corner_spec (w : ℕ) (q : Ray) (s : ℕ) (pos : positive q) (bound : mass q < 2^w) :
    corner w q s = ((ones q,remainder q),s+22*w+15*w*(ones q).size) := by
  have px := pos.1
  have py := pos.2.1
  unfold mass at bound
  have hx : q.1-1 < 2^w := by omega
  have hd : q.2.1+q.2.2 < 2^w := by omega
  have one : 1 < 2^w := by omega
  have divisor : 0 < BitVec.ofNat w (q.2.1+q.2.2) := by
    change 0 < (q.2.1+q.2.2) % 2^w; rw [Nat.mod_eq_of_lt hd]; omega
  have small := Nat.mod_lt (q.1-1) (show 0<q.2.1+q.2.2 by omega)
  simp only [corner,sub_spec w q.1 1 s (by omega) one,plus_spec w _ _ _ hd,
    AdaptiveQuotientWork.divide_spec _ _ divisor,BitVec.toNat_udiv,BitVec.toNat_umod,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hd,plus_spec w ((q.1-1)%(q.2.1+q.2.2)) 1 _ (by omega),ones,remainder]
  simp only [Prod.mk.injEq,true_and]; ring

private def attach (w : ℕ) (b : Batch) (s : ℕ) (tail : Option Profile × ℕ) :=
  match tail.1 with
  | none => (none,s+tail.2)
  | some u =>
    let (out,cost) := (pushWith w b u).run (s+tail.2)
    (some out,cost)

/-- Pure geometry consumes the profile budget once, independently of queried depth. -/
def preparePacked (w : ℕ) : ℕ → Ray → Option Profile × ℕ
  | 0,p =>
    let (m,c) := classify w p 0
    (ending m p,c)
  | f+1,p =>
    let (m,c) := classify w p 0
    match m with
    | .reject => (none,c)
    | .diagonal => (some ⟨[],0,p⟩,c)
    | .child d q =>
      let ((t,r),z) := if d=0 then ((0,q),c) else corner w q c
      attach w (d,t) z (preparePacked w f r)

def perBatch (w : ℕ) := 87*w+10*(w+1)

theorem packed_spec (w f : ℕ) (p : Ray) (bound : mass p < 2^w) :
    let result := preparePacked w f p
    result.1 = prepare f p ∧ result.2 ≤ perBatch w*(f+1)+(37*w)*potential p := by
  induction f generalizing p with
  | zero =>
    have value := classify_spec w p 0 bound
    change classify w p 0 = _ at value
    simp only [preparePacked,value,prepare,Nat.zero_add,(agrees p).2,perBatch,Nat.zero_add,Nat.mul_one]
    constructor
    · trivial
    · omega
  | succ f ih =>
    have value := classify_spec w p 0 bound
    change classify w p 0 = _ at value
    have ⟨go,term⟩ := agrees p
    rw [preparePacked,value,prepare,←go,←term]
    simp only [Nat.zero_add]
    have nextCase (b : Batch) (r : Ray) (c : ℕ) (step : next p = some (b,r))
        (spent : c+(37*w)*potential r ≤ 87*w+(37*w)*potential p) :
        let result := attach w b c (preparePacked w f r)
        result.1=(prepare f r).map (push b) ∧ result.2 ≤ perBatch w*(f+1+1)+(37*w)*potential p := by
      have small := (next_spec (mass p) p r b le_rfl step).2.2.1
      obtain ⟨eq,cost⟩ := ih r (small.trans_lt bound)
      have head := ProjectiveProfileBounds.batch_bound _ _ _ step
      have expand : perBatch w*(f+1+1)=perBatch w*(f+1)+(87*w+10*(w+1)) := Nat.mul_succ ..
      cases out : preparePacked w f r with
      | mk q g =>
        rw [out] at eq cost
        cases q with
        | none => simp only [←eq,attach,Option.map_none,expand,true_and]; omega
        | some v =>
          have depth := (ProjectiveProfileBounds.prepare_bound f r v eq.symm).1
          have fit : b.2+1+v.firstDepth < 2^(w+1) := by
            rw [pow_succ]; unfold SingleTerminalSlot.potential at head depth; omega
          simp only [attach,push_spec _ _ _ _ fit,←eq,Option.map_some,expand,true_and]
          omega
    have last : 87*w ≤ perBatch w*(f+1+1)+(37*w)*potential p := by
      have mono := Nat.mul_le_mul_left (perBatch w) (show 1 ≤ f+1+1 by omega)
      simp only [Nat.mul_one,perBatch] at mono ⊢; omega
    cases h : reference p with
    | reject => simpa [advance,ending] using last
    | diagonal => simpa [advance,ending] using last
    | child d q =>
      have hp : peel p=some (d,q) := by
        unfold reference at h
        split at h
        · contradiction
        · split at h <;> cases h; assumption
      by_cases center : d=0
      · subst d
        have step : next p=some ((0,0),q) := by rw [←go,h]; rfl
        have massEq := (central_change _ _ hp).1
        have spent : 87*w+37*w*potential q ≤ 87*w+37*w*potential p := by simp [potential,massEq]
        simpa [advance] using nextCase (0,0) q _ step spent
      · have step : next p=some ((d,ones q),remainder q) := by rw [←go,h]; simp [advance,center]
        have pay := Nat.mul_le_mul_left (37*w) (QuotientBitBudget.corner_budget _ _ _ hp center)
        rw [Nat.mul_add] at pay
        have quot := Nat.mul_le_mul_left (15*w) (Nat.size_le_size (Nat.le_succ (ones q)))
        have fixed := Nat.mul_le_mul_left (22*w) (Nat.size_pos.mpr (Nat.succ_pos (ones q)))
        have chargeLe : 22*w+15*w*(ones q).size ≤ (37*w)*(ones q+1).size := by
          nlinarith only [fixed,quot]
        have spent : 87*w+22*w+15*w*(ones q).size+37*w*potential (remainder q) ≤ 87*w+37*w*potential p := by omega
        simp only [center,ite_false,advance,corner_spec w q _ (peel_positive _ _ _ hp) ((peel_mass _ _ _ hp).trans_lt bound)]
        exact nextCase (d,ones q) (remainder q) _ step spent

def build (p : Ray) := preparePacked (mass p).size (budget p) p

theorem build_spec (p : Ray) :
    (build p).1=profile p ∧ (build p).2 ≤ 500*((mass p).size+1)^3 := by
  let w := (mass p).size
  obtain ⟨out,cost⟩ := packed_spec w (budget p) p (Nat.lt_size_self _)
  have pot : potential p ≤ 2*w := by
    apply Nat.size_le.mpr
    rw [Nat.mul_comm 2,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_size_self _) (by decide)
  refine ⟨out,cost.trans ?_⟩
  calc
    _ ≤ perBatch w*(budget p+1)+(37*w)*(2*w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ pot) _
    _ ≤ _ := by change (87*w+10*(w+1))*((2*w+1)*(w+1)+1)+(37*w)*(2*w) ≤ 500*(w+1)^3; ring_nf; omega

/-- The same prepared record can serve any sequence of requested depths. -/
def lookup (depth : ℕ) (v : Profile) : Option Observation × ℕ :=
  let w := max depth.size v.firstDepth.size
  let ((fit,n),g) := (sub w depth v.firstDepth).run 0
  (if fit then some ⟨v.batches,n,v.ray⟩ else none,g)

theorem lookup_spec (depth : ℕ) (v : Profile) :
    lookup depth v = (atDepth v depth,6*max depth.size v.firstDepth.size) := by
  simp only [lookup,sub_spec _ _ _ _ (Nat.size_le.mp (le_max_left ..)) (Nat.size_le.mp (le_max_right ..)),
    decide_eq_true_eq,Nat.zero_add,atDepth]

def readPacked (depth : ℕ) (p : Ray) :=
  let (v,c) := build p
  match v with
  | none => (none,c)
  | some core => let (out,t) := lookup depth core; (out,c+t)

theorem read_spec (depth : ℕ) (p : Ray) :
    (readPacked depth p).1 = ProjectiveBoxWitness.readProjective depth p ∧
    (readPacked depth p).2 ≤ 500*((mass p).size+1)^3+6*max depth.size ((mass p).size+1) := by
  obtain ⟨eq,cost⟩ := build_spec p
  cases h : build p with
  | mk v c =>
    rw [h] at eq cost
    cases v with
    | none => simp [readPacked,h,ProjectiveBoxWitness.readProjective,ProjectiveDepthProfile.read,←eq]; omega
    | some v =>
      have fit := ProjectiveProfileBounds.hit_width p v eq.symm
      simp only [readPacked,h,lookup_spec,ProjectiveBoxWitness.readProjective,ProjectiveDepthProfile.read,←eq,
        Option.bind_some,true_and]
      exact Nat.add_le_add cost (Nat.mul_le_mul_left _ (max_le_max_left _ fit))

/-- Field work and slot/window scanning are separate from this geometry counter. -/
def fileWork (data proof : List Bool) : Bool × ℕ :=
  match RectangularQueryFile.parse data,RectangularQueryFile.readTicket proof with
  | some q,some p =>
    if p≤q.box then
      let (o,c) := readPacked (3*q.frames) p
      let rs := o.bind (BinaryDepthWindows.gateRuns q.offset)
      ((rs.map (SparsePinnedRay.testRuns q.pins q.windows)).getD false,c)
    else (false,0)
  | _,_ => (false,0)

theorem all_files (data proof : List Bool) :
    (fileWork data proof).1 = RectangularQueryFile.verifyFile data proof ∧
      (fileWork data proof).2 ≤ 500*(data.length+3)^3+6*(data.length+3) := by
  simp only [fileWork,RectangularQueryFile.verifyFile]
  cases h : RectangularQueryFile.parse data with
  | none => simp
  | some q =>
    cases cert : RectangularQueryFile.readTicket proof with
    | none => simp
    | some p =>
      by_cases inside : p≤q.box
      · have eq := (RectangularQueryFile.parse_iff ..).mp h
        have cap := RectangularQueryFile.file_bound q
        rw [eq] at cap
        have axis : PackedRayBitBounds.axisBits q.box ≤ data.length := by unfold PackedRayBitBounds.axisBits; omega
        have bits := (PackedRayBitBounds.mass_bits p q.box inside).trans (Nat.add_le_add_right axis 2)
        have frames : (3*q.frames).size ≤ q.frames.size+2 := by
          apply Nat.size_le.mpr
          rw [pow_add]; have frame := Nat.lt_size_self q.frames; omega
        have bound := (read_spec (3*q.frames) p).2
        have a := Nat.pow_le_pow_left (show (mass p).size+1 ≤ data.length+3 by omega) 3
        have b : max (3*q.frames).size ((mass p).size+1) ≤ data.length+3 := max_le (by omega) (by omega)
        simp only [inside,ite_true,decide_true,Bool.true_and,(read_spec ..).1,ProjectiveBoxWitness.check]
        constructor
        · cases (ProjectiveBoxWitness.readProjective (3*q.frames) p).bind (BinaryDepthWindows.gateRuns q.offset) <;> rfl
        · exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ a) (Nat.mul_le_mul_left _ b))
      · simp [inside]

end D5.S3.Geometry.AngularReadouts.PackedProfileWork
