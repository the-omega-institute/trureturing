/- GID: D5/S3/Geometry/AngularReadouts/ExactOneChordDecoder
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneChordDecoder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer cuts recover a candidate matching from its chord bits; the executable decoder accepts exactly the encodings of supported perfect matchings and returns their column-to-row maps. -/
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingChordCode

namespace D5.S3.Geometry.AngularReadouts.ExactOneChordDecoder
open ExactOneMatchingChordCode ExactOneMatchingSupport SignedMatchingIsolation
set_option autoImplicit false
variable {n : ℕ}

private def guess (E : Edges n) (bits : Fin (rank E) → Bool) (e : Cell n) : ℤ :=
  let i := (extra E).idxOf e
  if h : i<rank E then (if bits ⟨i,h⟩ then 1 else 0) else 0

private def supply (f : Vertex n → ℤ) := (∑ i, f (.inl i))-(∑ j, f (.inr j))

def values (E : Edges n) (bits : Fin (rank E) → Bool) :=
  ForestChordCode.recover src dst (cells E) supply (guess E bits)

theorem values_encode (E : Edges n) (p : Perm n) (ok : Supported E p) :
    values E (encode E p)=(cells E).map (hit p) := by
  apply ForestChordCode.recover_exact
  · exact fun f => (boundary E p ok f).symm
  · intro e he
    have h : (extra E).idxOf e<rank E := List.idxOf_lt_length_of_mem he
    simp [guess,h,encode,hit]

/-- For each column read the row of a recovered entry equal to one. A final check validates the whole candidate. -/
def candidate (E : Edges n) (bits : Fin (rank E) → Bool) : Fin n → Fin n :=
  let es := cells E
  let zs := values E bits
  fun j => ((List.finRange n).find? fun i => (i,j)∈es && zs[es.idxOf (i,j)]?==some 1).getD j

theorem candidate_encode (E : Edges n) (p : Perm n) (ok : Supported E p) :
    candidate E (encode E p)=p := by
  funext j
  unfold candidate
  rw [values_encode E p ok]
  have test (i : Fin n) : (decide ((i,j)∈cells E) && ((List.map (hit p) (cells E))[(cells E).idxOf (i,j)]?==some 1))
      =decide (p j=i) := by
    by_cases mem : (i,j)∈cells E
    · have hi := List.idxOf_lt_length_of_mem mem
      by_cases eq : p j=i <;> simp [mem,eq,hit,List.getElem?_eq_getElem hi,List.getElem_idxOf hi]
    · have ne : p j≠i := by rintro rfl; exact mem ((mem_cells ..).mpr (ok j))
      simp [mem,ne]
  simp only [test]
  cases h : (List.finRange n).find? (fun i => decide (p j=i)) with
  | none =>
    have bad := List.find?_eq_none.mp h (p j) (List.mem_finRange _)
    simp at bad
  | some i =>
    have selected : decide (p j=i)=true := List.find?_some (p := fun i : Fin n => decide (p j=i)) h
    exact (of_decide_eq_true selected).symm

def decode (E : Edges n) (bits : Fin (rank E) → Bool) : Option (Fin n → Fin n) :=
  let f := candidate E bits
  if (∀ i j, f i=f j → i=j) ∧ (∀ j, E (f j) j=true) ∧ encode E f=bits then some f else none

theorem decode_iff (E : Edges n) (bits : Fin (rank E) → Bool) (f : Fin n → Fin n) :
    decode E bits=some f ↔ ∃ p : Perm n, Supported E p ∧ (p : Fin n → Fin n)=f ∧ encode E p=bits := by
  constructor
  · intro yes
    simp only [decode] at yes
    split at yes
    · rename_i ok
      have eq := Option.some.inj yes
      let p : Perm n := Equiv.ofBijective (candidate E bits) ⟨ok.1,Finite.surjective_of_injective ok.1⟩
      exact ⟨p,ok.2.1,eq,ok.2.2⟩
    · contradiction
  · rintro ⟨p,ok,rfl,rfl⟩
    simp [decode,candidate_encode E p ok,p.injective.eq_iff]
    exact ok

end D5.S3.Geometry.AngularReadouts.ExactOneChordDecoder
