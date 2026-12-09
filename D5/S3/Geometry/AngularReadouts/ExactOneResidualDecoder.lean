/- GID: D5/S3/Geometry/AngularReadouts/ExactOneResidualDecoder
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneResidualDecoder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fix arbitrary edge values and read the remaining chord coordinates. Binary cut recovery reconstructs each compatible perfect matching, and full validation rejects inconsistent data. -/
import D5.S3.Geometry.AngularReadouts.ExactOneChordRestriction
import D5.S3.Geometry.AngularReadouts.ExactOneChordDecoder

namespace D5.S3.Geometry.AngularReadouts.ExactOneResidualDecoder
open ExactOneChordRestriction ExactOneChordParity ExactOneMatchingSupport SignedMatchingIsolation
open ExactOneMatchingChordCode ExactOneChordTrace ExactOneChordDecoder ForestChordCode
set_option autoImplicit false
variable {n : ℕ}

def agrees (S : Finset (Cell n)) (fixed : Cell n → Bool) (q : Fin n → Fin n) : Prop :=
  ∀ e∈S, fixed e=decide (q e.2=e.1)

instance (S : Finset (Cell n)) (fixed : Cell n → Bool) (q : Fin n → Fin n) : Decidable (agrees S fixed q) :=
  inferInstanceAs (Decidable (∀ e∈S, fixed e=decide (q e.2=e.1)))

def boundaryBits (S : Finset (Cell n)) (fixed : Cell n → Bool) (e : Cell n) : FieldBit :=
  if e∈S ∧ fixed e=true then 1 else 0

def chordBit (chords : List (Cell n)) (b : Fin chords.length → Bool) (e : Cell n) : FieldBit :=
  let i := chords.idxOf e
  if h : i<chords.length then (if b ⟨i,h⟩ then 1 else 0) else 0

/-- Subtract the incidence of the fixed entries before running residual forest recovery. -/
def values (E : Edges n) (S : Finset (Cell n)) (fixed : Cell n → Bool) (b : Code (remainder E S)) :=
  let es := cells E
  let K := remainder E S
  let load (f : Vertex n → FieldBit) := (∑ i, f (.inl i))-(∑ j, f (.inr j))-pairing src dst es (boundaryBits S fixed) f
  recover src dst (cells K) load (chordBit (extra K) b)

theorem values_encode (E : Edges n) (S : Finset (Cell n)) (fixed : Cell n → Bool)
    (p : Perm n) (hp : Supported E p) (ok : agrees S fixed p) :
    values E S fixed (encode (remainder E S) p)=(cells (remainder E S)).map (weight (W:=FieldBit) p) := by
  let K := remainder E S
  let w := boundaryBits S fixed
  apply recover_exact
  · intro f
    have same (e) (he : e∈S) : (weight p e : FieldBit)=w e := by simp [w,boundaryBits,he,ok e he,weight]
    have eq := difference E S same f
    have zero : pairing src dst (cells K) w f=0 := by
      apply List.sum_eq_zero
      intro z hz
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
      simp [w,boundaryBits,((mem_remainder E S e).mp he).2]
    change _=pairing src dst (cells K) (weight p) f
    rw [←weighted_boundary E p hp f]
    change _=pairing src dst (cells K) (weight p) f-pairing src dst (cells K) w f at eq
    simpa only [zero,sub_zero] using eq
  · intro e he
    have h : (extra K).idxOf e<rank K := List.idxOf_lt_length_of_mem he
    change chordBit (extra K) (encode K p) e=_
    simp [chordBit,show (extra K).idxOf e<(extra K).length from h,encode,weight]

def candidate (E : Edges n) (S : Finset (Cell n)) (fixed : Cell n → Bool) (b : Code (remainder E S)) :=
  let es := cells (remainder E S)
  let zs := values E S fixed b
  rowMap (fun e => if e∈S then fixed e else markedAt es zs e)

theorem candidate_encode (E : Edges n) (S : Finset (Cell n)) (fixed : Cell n → Bool)
    (p : Perm n) (hp : Supported E p) (ok : agrees S fixed p) :
    candidate E S fixed (encode (remainder E S) p)=p := by
  unfold candidate
  rw [values_encode E S fixed p hp ok]
  apply rowMap_exact
  intro e
  by_cases he : e∈S
  · simpa only [he,ite_true] using ok e he
  · rw [ite_eq_right he]
    change markedAt _ ((cells (remainder E S)).map (fun d => if p d.2=d.1 then (1:FieldBit) else 0)) e=_
    rw [markedAt_exact]
    simp only [mem_remainder,he,not_false_eq_true,and_true]
    apply decide_eq_decide.mpr
    exact ⟨And.right,fun eq => ⟨(mem_cells ..).mpr (by simpa [eq] using hp e.2),eq⟩⟩

def decode (E : Edges n) (S : Finset (Cell n)) (fixed : Cell n → Bool) (b : Code (remainder E S)) :
    Option (Fin n → Fin n) :=
  let q := candidate E S fixed b
  if (∀ i j, q i=q j → i=j) ∧ (∀ j, E (q j) j=true) ∧ agrees S fixed q ∧ encode (remainder E S) q=b
    then some q else none

theorem decode_iff (E : Edges n) (S : Finset (Cell n)) (fixed : Cell n → Bool) (b : Code (remainder E S))
    (f : Fin n → Fin n) :
    decode E S fixed b=some f ↔ ∃ q : Perm n, Supported E q ∧ (q : Fin n → Fin n)=f ∧
      agrees S fixed q ∧ encode (remainder E S) q=b := by
  constructor
  · intro yes
    simp only [decode] at yes
    split at yes
    · rename_i h
      let p : Perm n := Equiv.ofBijective _ ⟨h.1,Finite.surjective_of_injective h.1⟩
      exact ⟨p,h.2.1,Option.some.inj yes,h.2.2⟩
    · contradiction
  · rintro ⟨q,hq,rfl,ok,rfl⟩
    simp [decode,candidate_encode _ _ _ q hq ok,q.injective.eq_iff,ok]
    exact hq

end D5.S3.Geometry.AngularReadouts.ExactOneResidualDecoder
