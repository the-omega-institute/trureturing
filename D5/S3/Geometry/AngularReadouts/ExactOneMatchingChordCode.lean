/- GID: D5/S3/Geometry/AngularReadouts/ExactOneMatchingChordCode
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneMatchingChordCode
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Recording the chosen cells on nonforest edges injects supported perfect matchings into bit strings of length equal to the cycle rank of the bipartite mask. -/
import D5.S3.Geometry.AngularReadouts.ForestChordCode
import D5.S3.Geometry.AngularReadouts.ExactOneMatchingEdges

namespace D5.S3.Geometry.AngularReadouts.ExactOneMatchingChordCode
open ExactOneMatchingSupport SignedMatchingIsolation Finset
set_option autoImplicit false
variable {n : ℕ}
abbrev Cell (n : ℕ) := Fin n × Fin n
abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n
def src (e : Cell n) : Vertex n := .inl e.1
def dst (e : Cell n) : Vertex n := .inr e.2

def cells (E : Edges n) := ((List.finRange n).product (List.finRange n)).filter (fun e => E e.1 e.2)

theorem mem_cells (E : Edges n) (e : Cell n) : e∈cells E ↔ E e.1 e.2=true := by
  obtain ⟨i,j⟩ := e
  simp [cells]

theorem nodup (E : Edges n) : (cells E).Nodup :=
  List.Nodup.filter _ ((List.nodup_finRange n).product (List.nodup_finRange n))

def extra (E : Edges n) := ForestChordCode.chords src dst (cells E)
def rank (E : Edges n) := (extra E).length

theorem rank_eq (E : Edges n) : rank E+2*n=(cells E).length+(ForestChordCode.roots src dst (cells E)).card := by
  simpa [rank,extra,Vertex,Fintype.card_sum,two_mul] using ForestChordCode.length_eq src dst (cells E)

def encode (E : Edges n) (q : Fin n → Fin n) (i : Fin (rank E)) : Bool :=
  let e := (extra E)[i.val]
  decide (q e.2=e.1)

def weight {W : Type*} [CommRing W] (q : Fin n → Fin n) (e : Cell n) : W := if q e.2=e.1 then 1 else 0

theorem weighted_boundary {W : Type*} [CommRing W] (E : Edges n) (q : Perm n) (ok : Supported E q) (f : Vertex n → W) :
    ForestChordCode.pairing src dst (cells E) (weight q) f=(∑ i, f (.inl i))-(∑ j, f (.inr j)) := by
  unfold ForestChordCode.pairing
  let term (e : Cell n) := weight q e * (f (src e)-f (dst e))
  rw [←List.sum_toFinset term (nodup E)]
  change (∑ e ∈ (cells E).toFinset, term e)=_
  have allCells : (∑ e ∈ (cells E).toFinset, term e)=∑ e, term e := by
    apply sum_subset (subset_univ _)
    rintro ⟨i,j⟩ _ outside
    have ne : q j≠i := by
      rintro rfl
      exact outside (List.mem_toFinset.mpr ((mem_cells E _).mpr (ok j)))
    simp [term,weight,ne]
  rw [allCells,Fintype.sum_prod_type,sum_comm]
  have row (j : Fin n) : ∑ i, term (i,j)=f (.inl (q j))-f (.inr j) := by
    simp [term,weight,src,dst,ite_mul]
  simp only [row,sum_sub_distrib,Equiv.sum_comp q (fun i => f (.inl i))]

def hit (q : Fin n → Fin n) (e : Cell n) : ℤ := if q e.2=e.1 then 1 else 0

theorem boundary (E : Edges n) (q : Perm n) (ok : Supported E q) (f : Vertex n → ℤ) :
    ForestChordCode.pairing src dst (cells E) (hit q) f=(∑ i, f (.inl i))-(∑ j, f (.inr j)) :=
  weighted_boundary E q ok f

theorem injective (E : Edges n) : Function.Injective (fun q : {q : Perm n // Supported E q} => encode E q.val) := by
  rintro ⟨p,hp⟩ ⟨q,hq⟩ same
  let w (e : Cell n) := hit p e-hit q e
  have zero (f : Vertex n → ℤ) : ForestChordCode.pairing src dst (cells E) w f=0 := by
    have sub : ForestChordCode.pairing src dst (cells E) w f =
        ForestChordCode.pairing src dst (cells E) (hit p) f-ForestChordCode.pairing src dst (cells E) (hit q) f := by
      simp only [ForestChordCode.pairing,←List.sum_toFinset _ (nodup E),w,sub_mul,sum_sub_distrib]
    rw [sub,boundary E p hp,boundary E q hq,sub_self]
  have agree (e) (he : e∈extra E) : w e=0 := by
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem he
    have bit := congrFun same (⟨i,hi⟩ : Fin (rank E))
    change decide (p (extra E)[i].2=(extra E)[i].1)=decide (q (extra E)[i].2=(extra E)[i].1) at bit
    rw [eq] at bit
    simp only [w,hit,decide_eq_decide.mp bit,sub_self]
  have full := ForestChordCode.determined src dst (cells E) w zero agree
  apply Subtype.ext
  apply Equiv.ext
  intro j
  have h := full (p j,j) ((mem_cells E _).mpr (hp j))
  by_contra ne
  simp [w,hit,Ne.symm ne] at h

theorem count (E : Edges n) :
    Nat.card {q : Perm n // Supported E q} ≤ 2^rank E := by
  classical
  let := Fintype.ofFinite {q : Perm n // Supported E q}
  simpa [Nat.card_eq_fintype_card,Fintype.card_fun] using Fintype.card_le_of_injective _ (injective E)

end D5.S3.Geometry.AngularReadouts.ExactOneMatchingChordCode
