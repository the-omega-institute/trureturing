/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantCertificateReadback
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantCertificateReadback
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Each exact-length physical-order certificate decodes to a unique geometric witness, with an explicit address for every bit including both auxiliary cells. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFrameProbe

namespace D5.S3.Geometry.AngularReadouts.KleinOctantCertificateReadback
set_option autoImplicit false

open KleinOctantBinaryGrid KleinOctantBinaryFrame KleinOctantPermissionReader
open KleinOctantUniformVerifier KleinOctantSynchronousRows KleinOctantSynchronousWeights
open TernarySupportTransfer
variable {m b : ℕ}

/-- In physical order, the bit index varies fastest within each cell. -/
def index : Cell m × Fin b ≃ Fin (witnessBits m b) :=
  ((Equiv.prodCongr cellIndex (Equiv.refl _)).trans finProdFinEquiv).trans
    (finCongr (by unfold witnessBits; exact Nat.mul_comm ..))

private theorem phys_len (w : Word m b) : (physicalBits w).length=(m+1)*107*b := by
  simp [physicalBits]

theorem bit_at (w : Word m b) (c : Cell m) (h : Fin b) :
    (certificate w)[(index (c,h)).val]?=some (finTwoEquiv (w h c)) := by
  rcases c with ⟨i,j⟩|aux
  · let k := position ((i,j),h)
    have address : (index (.inl (i,j),h)).val=k.val := rfl
    have inside : k.val<(physicalBits w).length := (phys_len w).symm ▸ k.isLt
    rw [address,certificate,List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
    simp only [physicalBits,List.getElem_map,List.getElem_finRange,Option.some.injEq]
    change finTwoEquiv (w (position.symm k).2 (physical (position.symm k).1.1 (position.symm k).1.2))=_
    rw [show position.symm k=((i,j),h) from position.symm_apply_apply _]
    rfl
  · let q := (m+1)*107*b
    have addr (v : Bool) : (index (.inr v,h) : Fin (witnessBits m b)).val=q+(if v then b else 0)+h.val := by
      cases v
      · change h.val+b*((m+1)*107+0)=_
        simp [q,Nat.mul_comm,Nat.add_comm]
      · change h.val+b*((m+1)*107+1)=_
        simp [q,Nat.mul_add,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm]
    rw [addr,certificate,List.getElem?_append_right (by rw [phys_len]; change q≤_; omega),phys_len]
    change (auxiliaryBits w)[q+(if aux then b else 0)+h.val-q]?=_
    rw [Nat.add_assoc,Nat.add_sub_cancel_left]
    cases aux <;> simp [auxiliaryBits,List.getElem?_append,h.isLt,zeroCell,tipCell]

def decode (v : Bits (witnessBits m b)) : Word m b :=
  fun h c => finTwoEquiv.symm (v (index (c,h)))

theorem encode_decode (v : Bits (witnessBits m b)) : certificate (decode v)=List.ofFn v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i<witnessBits m b
  · obtain ⟨⟨c,h⟩,eq⟩ := index.surjective (⟨i,hi⟩ : Fin (witnessBits m b))
    have addr := congrArg Fin.val eq
    have result := bit_at (decode v) c h
    simpa only [addr,decode,eq,Equiv.apply_symm_apply,List.getElem?_ofFn,hi,↓reduceDIte] using result
  · have out : (certificate (decode v)).length ≤ i := by rw [certificate_length]; omega
    simp [List.getElem?_eq_none out,hi]

theorem unique_word (xs : List Bool) : xs.length=witnessBits m b ↔ ∃! w : Word m b, certificate w=xs := by
  constructor
  · intro len
    let v : Bits (witnessBits m b) := fun i => xs[i.val]'(by rw [len]; exact i.isLt)
    have ofn : List.ofFn v=xs := by apply List.ext_getElem <;> simp [v,len]
    refine ⟨decode v,(encode_decode v).trans ofn,?_⟩
    intro w eq
    funext h c
    apply finTwoEquiv.injective
    have ha := bit_at w c h
    rw [eq,←ofn] at ha
    simp only [List.getElem?_ofFn,(index (c,h)).isLt,↓reduceDIte,Option.some.injEq] at ha
    simpa [decode] using ha.symm
  · rintro ⟨w,rfl,_⟩
    exact certificate_length w

/-- The binary framing test itself guarantees that each accepted certificate represents exactly one word of the declared dimensions. -/
theorem valid_iff (xs : Complexity.Word) : KleinOctantFrameProbe.valid xs ↔
    ∃ (a : File) (w : Word a.first a.second), xs=Complexity.pairWords (pack a) (certificate w) ∧
      0<readWord (den a) := by
  rw [KleinOctantFrameProbe.binary_iff]
  constructor
  · rintro ⟨a,cert,rfl,len,pos⟩
    obtain ⟨w,rfl,_⟩ := (unique_word cert).mp len
    exact ⟨a,w,rfl,pos⟩
  · rintro ⟨a,w,rfl,pos⟩
    exact ⟨a,certificate w,rfl,certificate_length w,pos⟩

/-- Address of any witness digit measured from the start of the original paired binary tape. -/
theorem packet_bit (a : File) (w : Word a.first a.second) (c : Cell a.first) (h : Fin a.second) :
    (Complexity.pairWords (pack a) (certificate w))[2*KleinOctantFrameProbe.fileLength a.first a.second+1+
      (index (c,h)).val]?=some (finTwoEquiv (w h c)) := by
  let pre := Complexity.SAT.writeNat (pack a).length ++ pack a
  have split : Complexity.pairWords (pack a) (certificate w)=pre++certificate w := by
    simp [pre,Complexity.pairWords,Complexity.StackParse.writeNat_eq,List.append_assoc]
  have len : pre.length=2*KleinOctantFrameProbe.fileLength a.first a.second+1 := by
    simp only [pre,List.length_append,Complexity.SATBounds.writeNat_length,length_pack,KleinOctantFrameProbe.fileLength]
    omega
  rw [split,List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left]
  exact bit_at w c h


end D5.S3.Geometry.AngularReadouts.KleinOctantCertificateReadback
