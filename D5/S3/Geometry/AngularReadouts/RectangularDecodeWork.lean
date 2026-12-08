/- GID: D5/S3/Geometry/AngularReadouts/RectangularDecodeWork
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RectangularDecodeWork
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: All raw header parses, including noncanonical or truncated strings, have polynomial digit-copy work; a huge window count cannot force missing records to be scanned. -/
import D5.S3.Geometry.AngularReadouts.RectangularQueryFile

namespace D5.S3.Geometry.AngularReadouts.RectangularDecodeWork
open RectangularQueryFile IntervalTape
set_option autoImplicit false

/-- Charge one per inspected input bit or terminal call, and v.size+1 for copying
    the binary value of v into a one-bit extension. Lists share unchanged tails. -/
def decode : List Bool → Option (List ℕ) × ℕ
  | [] => (some [],1)
  | [false] => (none,2)
  | true::xs => let (out,s) := decode xs; (out.map (0::·),s+1)
  | false::b::xs =>
    let (out,s) := decode xs
    match out with
    | some (v::vs) => if b=false ∧ v=0 then (none,s+2) else (some (Nat.bit b v::vs),s+2+(v.size+1))
    | _ => (none,s+2)

theorem field_bounds (xs : List Bool) (ns : List ℕ) (h : readFields xs=some ns) :
    ns.length≤xs.length ∧ ∀ v∈ns, v.size≤xs.length := by
  rw [← fields_inverse _ _ h,List.length_flatMap]
  simp only [field_length]
  constructor
  · clear h
    induction ns with
    | nil => rfl
    | cons v vs ih => simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
  · intro v mem
    have a := List.single_le_sum (by intro x _; exact Nat.zero_le x) _
      (List.mem_map_of_mem (f:=fun x : ℕ => 2*x.size+1) mem)
    omega

theorem decode_spec : ∀ xs : List Bool, (decode xs).1=readFields xs ∧ (decode xs).2≤(xs.length+1)^2
  | [] => by decide
  | [false] => by decide
  | true::xs => by
    obtain ⟨val,cost⟩ := decode_spec xs
    simp only [decode,readFields,List.length_cons]
    rw [val]; exact ⟨rfl,by ring_nf at cost ⊢; omega⟩
  | false::b::xs => by
    obtain ⟨val,cost⟩ := decode_spec xs
    cases e : decode xs with
    | mk o s =>
      rw [e] at val cost
      change o=readFields xs at val
      change s≤(xs.length+1)^2 at cost
      rw [decode,e,readFields,← val]
      cases o with
      | none => exact ⟨rfl,by simp only [List.length_cons]; ring_nf at cost ⊢; omega⟩
      | some vs =>
        cases vs with
        | nil => exact ⟨rfl,by simp only [List.length_cons]; ring_nf at cost ⊢; omega⟩
        | cons v vs =>
          have bits := (field_bounds _ _ val.symm).2 v List.mem_cons_self
          by_cases bad : b=false ∧ v=0 <;> simp [bad] <;> nlinarith

/-- Charge each triple inspected, including an invalid colour; missing data or a zero count
    costs just the terminal call, regardless of the value claimed by the header. -/
def windowProbes : ℕ → List ℕ → ℕ
  | k+1,_::_::c::xs => if c<3 then 1+windowProbes k xs else 1
  | _,_ => 1

theorem window_probes (k : ℕ) (xs : List ℕ) : 3*(windowProbes k xs-1)≤xs.length := by
  induction k generalizing xs with
  | zero => simp [windowProbes]
  | succ k ih =>
    match xs with
    | a::b::c::xs =>
      by_cases h : c<3
      · have := ih xs
        simp [windowProbes,h]; omega
      · simp [windowProbes,h]
    | [] | [_] | [_,_] => simp [windowProbes]

/-- An explicit equality scan for the final duplicate-pin rejection. It stops at the first hit. -/
private def contains {α : Type*} [DecidableEq α] (k : α) : List α → Bool × ℕ
  | [] => (false,0)
  | x::xs => if k=x then (true,1) else let (ok,s) := contains k xs; (ok,s+1)

private theorem contains_spec {α : Type*} [DecidableEq α] (k : α) (xs : List α) :
    (contains k xs).1=decide (k∈xs) ∧ (contains k xs).2≤xs.length := by
  induction xs with
  | nil => simp [contains]
  | cons x xs ih => by_cases h : k=x <;> simp [contains,h,ih.1]; omega

def distinct {α : Type*} [DecidableEq α] : List α → Bool × ℕ
  | [] => (true,0)
  | k::xs =>
    let (hit,s) := contains k xs
    if hit then (false,s) else let (ok,t) := distinct xs; (ok,s+t)

theorem distinct_spec {α : Type*} [DecidableEq α] (xs : List α) : (distinct xs).1=decide xs.Nodup ∧
    2*(distinct xs).2≤xs.length*(xs.length-1) := by
  induction xs with
  | nil => simp [distinct]
  | cons k xs ih =>
    obtain ⟨hit,hs⟩ := contains_spec k xs
    by_cases mem : k∈xs
    · simp [distinct,hit,mem]
      have pos := List.length_pos_of_mem mem
      exact (Nat.mul_le_mul_left 2 hs).trans (Nat.mul_le_mul_right _ (by omega))
    · simp [distinct,hit,mem,ih.1]
      have e : xs.length*(xs.length-1)+xs.length=xs.length*xs.length := by
        cases xs.length with
        | zero => simp
        | succ l => simp [Nat.mul_succ]
      nlinarith [ih.2]

/-- Replay the schema parser, counting key comparisons even on duplicate-key rejection. -/
def schema : List ℕ → Option Query × ℕ
  | n::x::y::z::c::w::ns =>
    if hc : c<3 then
      match readWindows w ns with
      | none => (none,0)
      | some (ws,rest) =>
        match readPins n rest with
        | none => (none,0)
        | some ps =>
          let result := distinct ps.keys
          if hp : result.1 then
            let h := of_decide_eq_true ((distinct_spec ps.keys).1.symm.trans hp)
            (some ⟨n,(x,y,z),⟨c,hc⟩,ws,⟨ps,h⟩⟩,result.2)
          else (none,result.2)
    else (none,0)
  | _ => (none,0)

theorem schema_spec (ns : List ℕ) : (schema ns).1=parseWords ns ∧
    2*(schema ns).2≤ns.length^2 := by
  match ns with
  | n::x::y::z::c::w::tail =>
    unfold schema parseWords
    by_cases hc : c<3
    · simp only [dite_eq_left hc]
      cases e : readWindows w tail with
      | none => simp
      | some pair =>
        obtain ⟨ws,rest⟩ := pair
        cases u : readPins n rest with
        | none => simp [u]
        | some ps =>
          have pinLen : 3*ps.length=rest.length := by
            rw [← pins_inverse _ _ u,List.length_flatMap]
            simp [pinFields,Nat.mul_comm]
          have tailLen : rest.length≤tail.length := by
            rw [← (windows_inverse _ _ _ _ e).2,List.length_append]; omega
          obtain ⟨dec,bits⟩ := distinct_spec ps.keys
          have h : ps.keys.length=ps.length := by simp [List.keys]
          rw [h] at bits
          have cap : ps.length≤tail.length+6 := by omega
          have bound := bits.trans (Nat.mul_le_mul cap ((Nat.sub_le ..).trans cap))
          by_cases nd : ps.keys.Nodup <;> simp [u,dec,nd,pow_two] <;> omega
    · simp [hc]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp [schema,parseWords]

end D5.S3.Geometry.AngularReadouts.RectangularDecodeWork
