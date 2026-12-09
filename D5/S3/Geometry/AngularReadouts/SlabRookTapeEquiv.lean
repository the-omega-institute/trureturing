/- GID: D5/S3/Geometry/AngularReadouts/SlabRookTapeEquiv
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlabRookTapeEquiv
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Row-major encoding is a bijection between permutations and accepted decoded symbol tapes. Reindexing the row-selection weights gives the permanent, including dimension zero. -/
import D5.S3.Geometry.AngularReadouts.SlabRookPathReadback

namespace D5.S3.Geometry.AngularReadouts.SlabRookTapeEquiv
open SlabRookWindowWiring SlabRookTransitions SlabRookPathReadback SlabRookIncidences SlabIncidenceTile
set_option autoImplicit false

abbrev Site (k : ℕ) := (Fin k × Fin k) × (Fin 2 × Fin 3)

def offset (k : ℕ) : Site k ≃ Fin (6*(k*k)) :=
  ((Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by ring))

theorem offset_index {k : ℕ} (p : Site k) :
    (offset k p).val=index k p.1.1 p.1.2 p.2.1 p.2.2 := by
  change p.2.2.val+3*p.2.1.val+(2*3)*(p.1.2.val+k*p.1.1.val)=_
  unfold index
  ring

def symbol {k : ℕ} (g : Grid k) (p : Site k) : Symbol :=
  let mode := if p.2.1=0 then g.1 p.1.1 p.1.2 else g.2 p.1.2 p.1.1
  (bitAt p.2.2 mode,mode)

def encode {k : ℕ} (g : Grid k) : List Symbol := List.ofFn fun t => symbol g ((offset k).symm t)

theorem encode_length {k : ℕ} (g : Grid k) : (encode g).length=6*(k*k) := List.length_ofFn

private theorem lookup {k : ℕ} (vs : List Symbol) (len : vs.length=6*(k*k)) (p : Site k) :
    atSite vs k p.1.1 p.1.2 p.2.1 p.2.2=vs[(offset k p).val]'(by rw [len]; exact (offset k p).isLt) := by
  unfold atSite
  rw [←offset_index p,List.getElem?_eq_getElem]
  rfl

theorem encode_site {k : ℕ} (g : Grid k) (p : Site k) :
    atSite (encode g) k p.1.1 p.1.2 p.2.1 p.2.2=symbol g p := by
  rw [lookup _ (encode_length g) p]
  simp [encode]

theorem encode_aligned {k : ℕ} (g : Grid k) : aligned (encode g) g := by
  intro i j a
  exact ⟨encode_site g ((i,j),0,a),encode_site g ((j,i),1,a)⟩

theorem recover {vs : List Symbol} {k : ℕ} {g : Grid k}
    (len : vs.length=6*(k*k)) (h : aligned vs g) : vs=encode g := by
  apply List.ext_getElem (len.trans (encode_length g).symm)
  intro t ht _
  obtain ⟨p,hp⟩ := (offset k).surjective (⟨t,by omega⟩ : Fin (6*(k*k)))
  have loc := congrArg Fin.val hp
  change (offset k p).val=t at loc
  subst t
  rw [←lookup vs len p,←lookup _ (encode_length g) p,encode_site]
  obtain ⟨⟨i,j⟩,s,a⟩ := p
  fin_cases s
  · exact (h i j a).1
  · exact (h j i a).2

def Accepted (k : ℕ) (vs : List Symbol) := vs.length=6*(k*k) ∧
  SlotCompletion.tests (tape vs) (windows k) ∧ roles vs k ∧ ends vs k

theorem encode_accepted {k : ℕ} (g : Grid k) (l : Legal g) : Accepted k (encode g) := by
  have a := encode_aligned g
  have we := (path_iff a).mpr l
  exact ⟨encode_length g,(window_iff _ _ (encode_length g)).mpr we.1,
    fun i j r => by rw [(a i j r).1,(a i j r).2]; exact ⟨rfl,rfl⟩,we.2⟩

noncomputable def gridEquiv (k : ℕ) : {g : Grid k // Legal g} ≃ {vs // Accepted k vs} :=
  Equiv.ofBijective (fun g => ⟨encode g.val,encode_accepted _ g.property⟩) (by
    constructor
    · intro g h eq
      have same : encode g.val=encode h.val := congrArg Subtype.val eq
      have a := encode_aligned g.val
      rw [same] at a
      obtain ⟨_,hp,unique⟩ := (grid_readback (encode h.val) k (encode_length h.val)).mp
        (encode_accepted h.val h.property).2
      exact Subtype.ext ((unique g.val ⟨g.property,a⟩).trans
        (unique h.val ⟨h.property,encode_aligned h.val⟩).symm)
    · rintro ⟨vs,len,ok⟩
      obtain ⟨g,⟨l,a⟩,_⟩ := (grid_readback vs k len).mp ok
      exact ⟨⟨g,l⟩,Subtype.ext (recover len a).symm⟩)

noncomputable def permEquiv (k : ℕ) : Equiv.Perm (Fin k) ≃ {vs // Accepted k vs} :=
  (completion k).trans (gridEquiv k)

noncomputable instance (k : ℕ) : Fintype {vs // Accepted k vs} :=
  Fintype.ofEquiv (Equiv.Perm (Fin k)) (permEquiv k)

open scoped BigOperators in
theorem weighted_tapes {k : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin k) (Fin k) R) :
    ∑ vs : {vs // Accepted k vs}, (∏ j, ∏ i, if (row vs.val i j 1).1 then A i j else 1)=A.permanent := by
  classical
  rw [←(gridEquiv k).sum_comp,←weighted A]
  apply Finset.sum_congr rfl
  intro g _
  change (∏ j, ∏ i, if (row (encode g.val) i j 1).1 then A i j else 1)=_
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  rw [((encode_aligned g.val) i j 1).1]
  change (if decide (g.val.1 i j=1) then _ else _) = _
  simp

end D5.S3.Geometry.AngularReadouts.SlabRookTapeEquiv
