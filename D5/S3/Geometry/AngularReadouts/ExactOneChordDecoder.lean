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

/-- Read the first marked row in each column; a final validation handles malformed columns. -/
def rowMap (marked : Cell n → Bool) (j : Fin n) : Fin n :=
  ((List.finRange n).find? fun i => marked (i,j)).getD j

theorem rowMap_exact (marked : Cell n → Bool) (q : Fin n → Fin n)
    (correct : ∀ e, marked e=decide (q e.2=e.1)) : rowMap marked=q := by
  funext j
  simp only [rowMap,correct]
  cases h : (List.finRange n).find? (fun i => decide (q j=i)) with
  | none =>
    have bad := List.find?_eq_none.mp h (q j) (List.mem_finRange _)
    simp at bad
  | some i =>
    have selected : decide (q j=i)=true := List.find?_some (p := fun i : Fin n => decide (q j=i)) h
    exact (of_decide_eq_true selected).symm

/-- Read a Boolean matching entry from the ordered edge list and its aligned values. -/
def markedAt {W : Type*} [One W] [BEq W] (es : List (Cell n)) (values : List W) (e : Cell n) : Bool :=
  e∈es && values[es.idxOf e]?==some 1

theorem markedAt_exact {W : Type*} [Semiring W] [Nontrivial W] [DecidableEq W] (es : List (Cell n))
    (q : Fin n → Fin n) (e : Cell n) :
    markedAt es (es.map fun d => (if q d.2=d.1 then (1:W) else 0)) e=decide (e∈es ∧ q e.2=e.1) := by
  by_cases he : e∈es
  · have hi := List.idxOf_lt_length_of_mem he
    by_cases eq : q e.2=e.1 <;> simp [markedAt,he,eq,List.getElem?_eq_getElem hi,List.getElem_idxOf hi]
  · simp [markedAt,he]

def candidate (E : Edges n) (bits : Fin (rank E) → Bool) : Fin n → Fin n :=
  rowMap (markedAt (cells E) (values E bits))

theorem candidate_encode (E : Edges n) (p : Perm n) (ok : Supported E p) :
    candidate E (encode E p)=p := by
  unfold candidate
  rw [values_encode E p ok]
  apply rowMap_exact
  intro e
  rw [show (cells E).map (hit p)=(cells E).map (fun d => if p d.2=d.1 then (1:ℤ) else 0) from rfl,markedAt_exact]
  apply decide_eq_decide.mpr
  exact ⟨And.right,fun eq => ⟨(mem_cells ..).mpr (by simpa [eq] using ok e.2),eq⟩⟩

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
