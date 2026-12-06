/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondSeamQuotient
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondSeamQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local directed paths and closed tile classes preserve every literal sewn diamond cycle. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.DirectedColorClassTransport
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction

namespace DiamondLiteralPartition
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected
set_option maxRecDepth 100000
set_option maxHeartbeats 25000000
set_option maxSynthPendingDepth 8

def tileRoot : Fin 32 → Fin 24 → Fin 24 := ![![0,0,2,2,2,5,0,7,2,5,0,7,7,7,5,5,5,0,7,2,7,2,5,0],
![0,1,2,3,2,5,1,7,3,5,0,7,7,7,5,5,5,1,7,2,7,3,5,0],
![0,1,2,3,3,2,0,1,3,3,1,1,1,1,3,3,3,0,1,2,0,2,3,1],
![0,1,2,3,2,2,1,1,3,2,0,1,1,1,2,2,2,1,1,2,1,3,2,0],
![0,0,2,2,2,2,0,0,8,2,0,11,0,11,2,8,8,0,11,2,0,2,8,11],
![0,1,2,3,2,3,1,0,8,3,0,11,0,11,3,8,8,1,11,2,0,3,8,11],
![0,1,2,3,3,2,0,1,8,3,1,11,1,11,3,8,8,0,11,2,0,2,8,11],
![0,0,2,2,2,2,0,0,8,2,0,11,0,11,2,8,8,0,11,2,0,2,8,11],
![0,0,2,2,2,5,0,7,2,9,0,11,11,7,5,9,9,0,11,2,7,2,5,0],
![0,1,2,3,2,5,1,7,3,9,0,11,11,7,5,9,9,1,11,2,7,3,5,0],
![0,1,2,3,3,2,0,1,3,9,1,11,11,1,3,9,9,0,11,2,0,2,3,1],
![0,1,2,3,2,2,1,1,3,9,0,11,11,1,2,9,9,1,11,2,1,3,2,0],
![0,0,2,2,2,5,0,7,2,2,0,0,0,7,5,2,2,0,0,2,7,2,5,0],
![0,1,2,3,2,5,1,7,3,3,0,0,0,7,5,3,3,1,0,2,7,3,5,0],
![0,1,2,3,3,2,0,1,3,3,1,1,1,1,3,3,3,0,1,2,0,2,3,1],
![0,1,2,3,2,2,1,1,3,3,0,0,0,1,2,3,3,1,0,2,1,3,2,0],
![0,1,2,3,3,1,1,3,3,1,1,3,3,2,1,0,1,0,2,3,3,2,0,1],
![0,1,2,3,2,1,1,2,3,1,0,2,2,2,1,1,1,1,2,2,2,3,1,0],
![0,1,2,3,3,1,3,1,3,3,1,1,1,2,3,0,3,0,2,1,3,2,0,1],
![0,1,2,3,2,1,2,1,3,2,0,1,1,2,2,1,2,1,2,1,2,3,1,0],
![0,1,2,3,3,3,1,1,1,3,1,3,1,2,3,0,1,0,2,3,1,2,0,3],
![0,1,2,3,2,3,1,0,1,3,0,2,0,2,3,1,1,1,2,2,0,3,1,2],
![0,1,2,3,3,5,6,1,6,3,1,5,1,2,3,0,6,0,2,5,6,2,0,5],
![0,0,2,2,2,5,6,0,6,2,0,5,0,2,2,0,6,0,2,5,6,2,0,5],
![0,0,2,2,2,5,0,7,2,0,0,2,2,7,5,0,0,0,2,2,7,2,5,0],
![0,1,2,3,2,5,1,7,3,1,0,2,2,7,5,1,1,1,2,2,7,3,5,0],
![0,1,2,3,3,2,0,1,3,0,1,2,2,1,3,0,0,0,2,2,0,2,3,1],
![0,1,2,3,2,2,1,1,3,1,0,2,2,1,2,1,1,1,2,2,1,3,2,0],
![0,1,1,0,0,5,1,7,1,0,1,0,1,7,5,0,1,0,1,0,7,1,5,0],
![0,1,0,1,0,5,1,7,1,1,0,0,0,7,5,1,1,1,0,0,7,1,5,0],
![0,1,1,0,0,5,6,1,6,0,1,5,1,1,0,0,6,0,1,5,6,1,0,5],
![0,1,0,1,0,5,6,1,6,1,0,5,0,1,0,1,6,1,0,5,6,1,0,5]]
def tileDepth : Fin 32 → Fin 24 → Nat := ![![0,3,0,3,2,0,2,0,4,2,4,2,1,4,1,4,3,1,3,1,1,1,5,5],
![0,0,0,0,1,0,1,0,1,2,1,2,1,4,1,4,3,1,3,1,1,1,5,2],
![0,0,0,0,1,2,2,1,1,3,1,3,2,5,2,5,4,1,4,1,3,1,6,2],
![0,0,0,0,1,2,2,1,1,3,1,3,2,5,2,5,4,1,4,1,3,1,6,2],
![0,3,0,3,2,6,2,6,0,4,4,0,5,2,5,2,1,1,1,1,7,1,3,1],
![0,0,0,0,1,3,1,3,0,1,1,0,2,2,2,2,1,1,1,1,4,1,3,1],
![0,0,0,0,1,2,2,1,0,1,1,0,2,2,2,2,1,1,1,1,3,1,3,1],
![0,4,0,4,1,2,6,3,0,3,1,0,2,2,2,2,1,5,1,1,7,5,3,1],
![0,3,0,3,2,0,2,0,4,0,4,0,1,1,1,1,1,1,1,1,1,1,2,5],
![0,0,0,0,1,0,1,0,1,0,1,0,1,1,1,1,1,1,1,1,1,1,2,2],
![0,0,0,0,1,2,2,1,1,0,1,0,1,2,2,1,1,1,1,1,3,1,3,2],
![0,0,0,0,1,2,2,1,1,0,1,0,1,2,2,1,1,1,1,1,3,1,3,2],
![0,3,0,3,2,0,2,0,7,4,4,7,5,1,1,5,6,1,6,1,1,1,2,8],
![0,0,0,0,1,0,1,0,4,1,1,4,2,1,1,2,3,1,3,1,1,1,2,5],
![0,0,0,0,1,2,2,1,4,1,1,4,2,2,2,2,3,1,3,1,3,1,3,5],
![0,0,0,0,1,2,2,1,4,1,1,4,2,2,2,2,3,1,3,1,3,1,3,5],
![0,0,0,0,1,5,1,5,1,3,1,3,4,2,4,2,2,1,1,2,6,1,3,2],
![0,0,0,0,1,5,1,5,1,3,1,3,4,2,4,2,2,1,1,2,6,1,3,2],
![0,0,0,0,1,5,5,1,1,3,1,3,2,2,2,2,4,1,1,4,6,1,3,2],
![0,0,0,0,1,5,5,1,1,3,1,3,2,2,2,2,4,1,1,4,6,1,3,2],
![0,0,0,0,1,3,1,3,3,1,1,3,2,2,2,2,2,1,1,2,4,1,3,4],
![0,0,0,0,1,3,1,3,3,1,1,3,2,2,2,2,2,1,1,2,4,1,3,4],
![0,0,0,0,1,0,0,1,2,1,1,2,2,2,2,2,1,1,1,1,1,1,3,3],
![0,4,0,4,1,0,0,3,2,3,1,2,2,2,2,6,1,5,1,1,1,5,7,3],
![0,6,0,6,5,0,5,0,7,3,7,3,2,1,1,2,4,1,1,4,1,1,2,8],
![0,0,0,0,1,0,1,0,1,3,1,3,2,1,1,2,2,1,1,2,1,1,2,2],
![0,0,0,0,1,5,5,1,1,3,1,3,2,2,2,2,4,1,1,4,6,1,3,2],
![0,0,0,0,1,5,5,1,1,3,1,3,2,2,2,2,4,1,1,4,6,1,3,2],
![0,0,4,4,5,0,1,0,3,3,1,7,2,1,1,2,2,1,3,6,1,5,2,8],
![0,0,4,4,5,0,1,0,3,3,1,7,2,1,1,2,2,1,3,6,1,5,2,8],
![0,0,4,4,5,0,0,1,2,3,1,2,2,2,6,2,1,1,3,1,1,5,7,3],
![0,0,4,4,5,0,0,1,2,3,1,2,2,2,6,2,1,1,3,1,1,5,7,3]]
def tileParent : Fin 32 → Fin 24 → Fin 24 := ![![0,6,2,4,19,5,17,7,3,14,1,12,7,18,5,16,9,0,11,2,7,2,15,10],
![0,1,2,3,2,5,1,7,3,14,0,12,7,18,5,16,9,1,11,2,7,3,15,10],
![0,1,2,3,3,19,17,1,3,14,1,12,7,18,4,16,9,0,11,2,6,2,15,10],
![0,1,2,3,2,19,17,1,3,14,0,12,7,18,4,16,9,1,11,2,6,3,15,10],
![0,6,2,4,19,14,17,12,8,3,1,11,10,18,9,16,8,0,11,2,7,2,15,11],
![0,1,2,3,2,14,1,12,8,3,0,11,10,18,9,16,8,1,11,2,7,3,15,11],
![0,1,2,3,3,19,17,1,8,3,1,11,7,18,4,16,8,0,11,2,6,2,15,11],
![0,7,2,9,2,19,17,12,8,14,0,11,10,18,4,16,8,1,11,2,6,3,15,11],
![0,6,2,4,19,5,17,7,3,9,1,11,11,7,5,9,9,0,11,2,7,2,14,10],
![0,1,2,3,2,5,1,7,3,9,0,11,11,7,5,9,9,1,11,2,7,3,14,10],
![0,1,2,3,3,19,17,1,3,9,1,11,11,7,4,9,9,0,11,2,6,2,14,10],
![0,1,2,3,2,19,17,1,3,9,0,11,11,7,4,9,9,1,11,2,6,3,14,10],
![0,6,2,4,19,5,17,7,16,3,1,18,10,7,5,9,15,0,12,2,7,2,14,11],
![0,1,2,3,2,5,1,7,16,3,0,18,10,7,5,9,15,1,12,2,7,3,14,11],
![0,1,2,3,3,19,17,1,16,3,1,18,10,7,4,9,15,0,12,2,6,2,14,11],
![0,1,2,3,2,19,17,1,16,3,0,18,10,7,4,9,15,1,12,2,6,3,14,11],
![0,1,2,3,3,14,1,12,3,16,1,19,11,18,9,17,6,0,2,4,7,2,15,10],
![0,1,2,3,2,14,1,12,3,16,0,19,11,18,9,17,6,1,2,4,7,3,15,10],
![0,1,2,3,3,19,16,1,3,14,1,12,7,18,4,17,9,0,2,11,6,2,15,10],
![0,1,2,3,2,19,16,1,3,14,0,12,7,18,4,17,9,1,2,11,6,3,15,10],
![0,1,2,3,3,14,1,12,16,3,1,19,10,18,9,17,6,0,2,4,7,2,15,11],
![0,1,2,3,2,14,1,12,16,3,0,19,10,18,9,17,6,1,2,4,7,3,15,11],
![0,1,2,3,3,5,6,1,16,3,1,19,7,18,4,17,6,0,2,5,6,2,15,11],
![0,7,2,9,2,5,6,12,16,14,0,19,10,18,4,17,6,1,2,5,6,3,15,11],
![0,6,2,4,19,5,16,7,3,15,1,12,18,7,5,17,9,0,2,11,7,2,14,10],
![0,1,2,3,2,5,1,7,3,16,0,19,18,7,5,17,6,1,2,4,7,3,14,10],
![0,1,2,3,3,19,16,1,3,15,1,12,18,7,4,17,9,0,2,11,6,2,14,10],
![0,1,2,3,2,19,16,1,3,15,0,12,18,7,4,17,9,1,2,11,6,3,14,10],
![0,1,18,9,3,5,1,7,16,15,1,19,10,7,5,17,6,0,12,4,7,2,14,11],
![0,1,18,9,2,5,1,7,16,15,0,19,10,7,5,17,6,1,12,4,7,3,14,11],
![0,1,18,9,3,5,6,1,16,15,1,19,10,7,4,17,6,0,12,5,6,2,14,11],
![0,1,18,9,2,5,6,1,16,15,0,19,10,7,4,17,6,1,12,5,6,3,14,11]]

def advance (m : Fin 32) (i : Fin 20) : Fin 24 :=
  cornerChart ⟨(inside m i).val, by have := (inside m i).isLt; omega⟩

def arrow (m : Fin 32) (x y : Fin 24) : Prop :=
  if hx : x.val < 20 then y = advance m ⟨x.val,hx⟩ else False

instance (m : Fin 32) (x y : Fin 24) : Decidable (arrow m x y) := by
  unfold arrow
  split <;> infer_instance

def Root (m : Fin 32) := {x : Fin 24 // tileRoot m x = x}

/-- Certificate is based on the actual partial arrows from the frozen retained bands. -/
theorem advance_is_frozen_chart :
    ∀ (m : Fin 32) (i : Fin 20), advance m i = coordinates (corner (cutBand m (.inl i))) := by
  decide

private theorem root_idem : ∀ m x, tileRoot m (tileRoot m x) = tileRoot m x := by decide
private theorem step_ok :
    ∀ (m : Fin 32) (i : Fin 20),
      tileRoot m ⟨i.val, by have := i.isLt; omega⟩ = tileRoot m (advance m i) := by decide
private theorem parent_ok :
    ∀ m x, x = tileRoot m x ∨ (tileDepth m (tileParent m x) < tileDepth m x ∧
       (arrow m (tileParent m x) x ∨ arrow m x (tileParent m x))) := by decide

def certificate (m : Fin 32) : DirectedColorClass.Certificate (arrow m) (Root m) :=
  DirectedColorClass.byDescending
    (fun x => ⟨tileRoot m x, root_idem m x⟩) Subtype.val
    (fun x => Subtype.ext x.property)
    (by
      intro v w h
      unfold arrow at h
      split at h
      next hv => exact Subtype.ext (h ▸ step_ok m ⟨v.val,hv⟩)
      next => contradiction)
    (tileDepth m) (tileParent m) (parent_ok m)

/-- Exactly the connectivity tested by any two raw marks, within the open tile. -/
theorem open_same_component (m : Fin 32) (a b : Fin 24) :
    Relation.EqvGen (arrow m) a b ↔ tileRoot m a = tileRoot m b := by
  rw [DirectedColorClass.exact_classes (certificate m)]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

def port (i : Fin 4) : Fin 24 := ⟨20+i.val, by have := i.isLt; omega⟩
/-- Every boundary incoming flag begins in a different class and has exactly one exit. -/
theorem distinct_path_entries :
    ∀ (m : Fin 32) (i j : Fin 4),
      tileRoot m (cornerChart (port i)) = tileRoot m (cornerChart (port j)) → i = j := by decide

def ends (m : Fin 32) (i : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter (fun j => tileRoot m (cornerChart (port i)) = tileRoot m (port j))
theorem one_path_exit : ∀ (m : Fin 32) (i : Fin 4), (ends m i).card = 1 := by decide

theorem one_path_entry : ∀ (m : Fin 32) (j : Fin 4),
    (Finset.univ.filter (fun i => tileRoot m (cornerChart (port i)) = tileRoot m (port j))).card = 1 := by decide

#print axioms advance_is_frozen_chart
#print axioms certificate
#print axioms open_same_component
#print axioms distinct_path_entries
#print axioms one_path_exit
#print axioms one_path_entry
end DiamondLiteralPartition

namespace DiamondLiteralPartition

open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected
open DirectedColorClass Equiv
set_option linter.unusedSimpArgs false
variable {J : Type*}
abbrev Raw (J : Type*) := Σ _ : J, Fin 24
abbrev Wire (J : Type*) := J × (Fin 2 ⊕ Fin 2)

def localArrow (m : J → Fin 32) (a b : Raw J) : Prop :=
  ∃ j x y, a = ⟨j,x⟩ ∧ b = ⟨j,y⟩ ∧ arrow (m j) x y

def layerCertificate (m : J → Fin 32) :
    Certificate (localArrow m) (Σ j, Root (m j)) :=
  sigmaCertificate (fun j => certificate (m j))

def encodeFlags : Flags J ≃ Raw J := Equiv.sigmaCongrRight (fun _ => coordinates)

def wireStart : Wire J → Raw J
  | (j, .inl i) => ⟨j, coordinates (leftPort i)⟩
  | (j, .inr i) => ⟨j, coordinates (rightPort i)⟩

def wireEnd (next : J ≃ J) (twist : J → Bool) : Wire J → Raw J
  | (j, .inl i) =>
    ⟨next.symm j, coordinates (corner (rightPort (seam (twist (next.symm j)) i)))⟩
  | (j, .inr i) => ⟨next j, coordinates (corner (leftPort (seam (twist j) i)))⟩

def physicalStep (next : J ≃ J) (m : J → Fin 32) (twist : J → Bool) : Perm (Raw J) :=
  (encodeFlags : Flags J ≃ Raw J).permCongr (closedCorner * closedBand next m twist)

theorem physical_step_eq (next : J ≃ J) (m : J → Fin 32) (twist : J → Bool)
    (a b : Raw J) :
    withWire (localArrow m) wireStart (wireEnd next twist) a b ↔
      b = physicalStep next m twist a := by
  constructor
  · rintro (⟨j,x,y,rfl,rfl,h⟩ | ⟨⟨j,i | i⟩,rfl,rfl⟩)
    · unfold arrow at h
      split at h
      next hx =>
        subst y
        rw [advance_is_frozen_chart]
        have hcoord : coordinates (.inl (⟨x.val,hx⟩ : Fin 20)) = x := by
          apply Fin.ext
          rfl
        conv_rhs => rw [← hcoord]
        simp only [physicalStep, Equiv.permCongr_apply, Equiv.symm_symm, encodeFlags,
          Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_symm, Equiv.symm_apply_apply,
          Equiv.Perm.mul_apply]
        rfl
      next => contradiction
    · simp only [wireStart, wireEnd, physicalStep, Equiv.permCongr_apply, Equiv.symm_symm,
        encodeFlags, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_symm, Equiv.symm_apply_apply,
        Equiv.Perm.mul_apply]
      rfl
    · simp only [wireStart, wireEnd, physicalStep, Equiv.permCongr_apply, Equiv.symm_symm,
        encodeFlags, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_symm, Equiv.symm_apply_apply,
        Equiv.Perm.mul_apply]
      rfl
  · rintro rfl
    rcases a with ⟨j,x⟩
    let c := coordinates.symm x
    have hx : coordinates c = x := coordinates.apply_symm_apply _
    rw [← hx]
    rcases c with i | i
    · refine Or.inl ⟨j,coordinates (.inl i),advance (m j) i,rfl,?_,?_⟩
      · rw [advance_is_frozen_chart]
        simp only [physicalStep, Equiv.permCongr_apply, Equiv.symm_symm, encodeFlags,
          Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_symm, Equiv.symm_apply_apply,
          Equiv.Perm.mul_apply]
        rfl
      · have hii : (coordinates (.inl i)).val < 20 := i.isLt
        unfold arrow
        rw [dite_eq_left hii]
        rfl
    · rcases i with l | r
      · refine Or.inr ⟨(j, .inl l),rfl,?_⟩
        simp only [wireEnd, physicalStep, Equiv.permCongr_apply, Equiv.symm_symm,
          encodeFlags, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_symm, Equiv.symm_apply_apply,
          Equiv.Perm.mul_apply]
        rfl
      · refine Or.inr ⟨(j, .inr r),rfl,?_⟩
        simp only [wireEnd, physicalStep, Equiv.permCongr_apply, Equiv.symm_symm,
          encodeFlags, Equiv.sigmaCongrRight_apply, Equiv.sigmaCongrRight_symm, Equiv.symm_apply_apply,
          Equiv.Perm.mul_apply]
        rfl

theorem sameCycle_eqv {V : Type*} [Finite V] (p : Perm V) (x y : V) :
    p.SameCycle x y ↔ Relation.EqvGen (fun a b => b = p a) x y := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
    have reach (k : ℕ) : Relation.EqvGen (fun a b => b = p a) x ((p^k) x) := by
      induction k with
      | zero => exact .refl x
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact .trans _ _ _ ih (.rel _ _ rfl)
    rw [← hn]
    exact reach n
  · intro e
    induction e with
    | rel a b h => subst b; exact ((Equiv.Perm.SameCycle.refl p a).apply_left).symm
    | refl a => exact Equiv.Perm.SameCycle.refl p a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every pair of actual flags, including an owned raw mark, is in the same
    physical oriented cycle exactly when its open tile classes are joined. -/
theorem physical_cycle_via_seam [Finite J] (next : J ≃ J) (m : J → Fin 32) (twist : J → Bool)
    (a b : Raw J) :
    (physicalStep next m twist).SameCycle a b ↔
      Relation.EqvGen (imageWire (layerCertificate m).classOf wireStart (wireEnd next twist))
        ((layerCertificate m).classOf a) ((layerCertificate m).classOf b) := by
  rw [sameCycle_eqv, ← exact_sewn_relation (layerCertificate m) wireStart (wireEnd next twist) a b]
  constructor
  · exact Relation.EqvGen.mono (fun x y => (physical_step_eq next m twist x y).mpr) _ _
  · exact Relation.EqvGen.mono (fun x y => (physical_step_eq next m twist x y).mp) _ _


/-- Bijection of the physical cycles with the quotient of the wires on open classes.
    This preserves the whole cycle count, not only answers to individual probes. -/
def cycleQuotientEquiv [Finite J] (next : J ≃ J) (m : J → Fin 32)
    (twist : J → Bool) :
    Quotient (Perm.SameCycle.setoid (physicalStep next m twist)) ≃
      Quotient (Relation.EqvGen.setoid
        (imageWire (layerCertificate m).classOf wireStart (wireEnd next twist))) := by
  let p := layerCertificate m
  have exactRel := physical_cycle_via_seam next m twist
  have reprClass (v : Raw J) : (physicalStep next m twist).SameCycle (p.repr (p.classOf v)) v :=
    (exactRel _ _).mpr (by
      change Relation.EqvGen _ (p.classOf (p.repr (p.classOf v))) (p.classOf v)
      rw [p.section_eq]
      exact .refl _)
  refine ⟨Quotient.map p.classOf (fun {_ _} h => (exactRel _ _).mp h),
    Quotient.map p.repr (fun {a b} e => (exactRel _ _).mpr ?_), ?_, ?_⟩
  · change Relation.EqvGen _ (p.classOf (p.repr a)) (p.classOf (p.repr b))
    change Relation.EqvGen (imageWire p.classOf wireStart (wireEnd next twist)) a b at e
    simpa only [p.section_eq] using e
  · intro x
    induction x using Quotient.inductionOn with
    | _ v => exact Quotient.sound (reprClass v)
  · intro x
    induction x using Quotient.inductionOn with
    | _ c => exact congrArg (Quotient.mk _) (p.section_eq c)

#print axioms physical_step_eq
#print axioms physical_cycle_via_seam
#print axioms cycleQuotientEquiv
end DiamondLiteralPartition
