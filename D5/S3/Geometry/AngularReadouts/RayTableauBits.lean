/- GID: D5/S3/Geometry/AngularReadouts/RayTableauBits
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayTableauBits
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gate words, primitive coordinate fields and uniquely represented ternary carries fit a Boolean witness of explicit quadratic length. -/
import D5.S3.Geometry.AngularReadouts.BinaryLiftTrace
import D5.S3.Geometry.AngularReadouts.RectangularRayQueries

namespace D5.S3.Geometry.AngularReadouts.RayTableauBits
open BinaryLiftTrace IntervalSlotReader PrimitiveGateReduction
set_option autoImplicit false

def bits {w : ℕ} (a : Fin (2^w)) (i : Fin w) := a.val.testBit i.val

def pack {w : ℕ} (b : Fin w → Bool) : Fin (2^w) :=
  ((BitVec.ofBoolListLE (List.ofFn b)).cast List.length_ofFn).toFin

theorem unpacked {w : ℕ} (b : Fin w → Bool) : bits (pack b)=b := by
  funext i
  change ((BitVec.ofBoolListLE (List.ofFn b)).cast List.length_ofFn).getLsbD i.val=_
  simp only [BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD]
  simp

theorem packed {w : ℕ} (a : Fin (2^w)) : pack (bits a)=a := by
  have injective : Function.Injective (pack (w:=w)) := Function.LeftInverse.injective unpacked
  have surj := (Fintype.bijective_iff_injective_and_card (pack (w:=w))).mpr ⟨injective,by simp⟩
  obtain ⟨b,rfl⟩ := surj.2 a
  rw [unpacked]

abbrev StateBit (l : ℕ) := Fin (l+1) × Fin 3 × Fin (l+2)
abbrev CarryCell (l : ℕ) := Fin l × Fin 3 × Fin (l+4)
abbrev Index (n : ℕ) := (Fin n × Fin 6) ⊕ StateBit (3*n) ⊕ (CarryCell (3*n) × Fin 2)

def readGate {n : ℕ} (b : Index n → Bool) (i : Fin n) : Gate :=
  pack fun j => b (.inl (i,j))

def readState {n : ℕ} (b : Index n → Bool) : States (3*n) := fun i a =>
  pack fun j => b (.inr (.inl (i,a,j)))

private def field2 {n : ℕ} (b : Index n → Bool) (k : CarryCell (3*n)) : Fin 4 :=
  pack fun j => b (.inr (.inr (k,j)))

def readCarries {n : ℕ} (b : Index n → Bool) : CarriesAt (3*n) := fun i a j =>
  ⟨(field2 b (i,a,j)).val%3,Nat.mod_lt _ (by decide)⟩

def regular {n : ℕ} (b : Index n → Bool) := ∀ k : CarryCell (3*n), (field2 b k).val<3

def write {n : ℕ} (a : Fin n → Gate) (s : States (3*n)) (t : CarriesAt (3*n)) : Index n → Bool
  | .inl (i,j) => bits (w:=6) (a i) j
  | .inr (.inl (i,u,j)) => bits (s i u) j
  | .inr (.inr ((i,u,h),j)) => bits (w:=2) ⟨(t i u h).val,by have := (t i u h).isLt; omega⟩ j

theorem roundtrip {n : ℕ} (a : Fin n → Gate) (s : States (3*n)) (t : CarriesAt (3*n)) :
    readGate (write a s t)=a ∧ readState (write a s t)=s ∧
    readCarries (write a s t)=t ∧ regular (write a s t) := by
  have two (k : CarryCell (3*n)) :
      (field2 (write a s t) k).val=(t k.1 k.2.1 k.2.2).val := by
    obtain ⟨i,u,h⟩ := k
    change (pack (bits (w:=2) _)).val=_
    rw [packed]
  exact ⟨funext fun i => packed (w:=6) _,funext fun i => funext fun u => packed _,
    funext fun i => funext fun u => funext fun h => Fin.ext (by
      change (field2 (write a s t) (i,u,h)).val%3=_
      rw [two,Nat.mod_eq_of_lt (t i u h).isLt]),
    fun k => (two k) ▸ (t k.1 k.2.1 k.2.2).isLt⟩

theorem canonical_bits {n : ℕ} (b : Index n → Bool) (h : regular b) :
    write (readGate b) (readState b) (readCarries b)=b := by
  funext j
  rcases j with ⟨i,j⟩|⟨i,u,j⟩|⟨⟨i,u,k⟩,j⟩
  · exact congrFun (unpacked (fun j => b (.inl (i,j)))) j
  · exact congrFun (unpacked (fun j => b (.inr (.inl (i,u,j))))) j
  · have eq : (⟨(readCarries b i u k).val,by have := (readCarries b i u k).isLt; omega⟩ : Fin 4)=field2 b (i,u,k) :=
      Fin.ext (Nat.mod_eq_of_lt (h _))
    change bits (w:=2) _ j=_
    rw [eq]
    exact congrFun (unpacked _) j

theorem size (n : ℕ) : Fintype.card (Index n)=81*n^2+105*n+6 := by
  simp [Index,StateBit,CarryCell,Fintype.card_sum,Fintype.card_prod]
  ring

end D5.S3.Geometry.AngularReadouts.RayTableauBits
