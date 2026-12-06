/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/MarkedDiamondContraction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/MarkedDiamondContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two directed seam channels compute exact binary probes of owned signed-ribbon marks. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.DirectedFlagColorContraction
import D5.S3.Combinatorics.FacialRandomEmbeddings.K4SignedRotation

/-! The directed color contraction on the literal signed K4-derived diamonds. -/
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
open Equiv
open RibbonBrauerTrace
open scoped BigOperators

namespace DiamondDirected
abbrev Cell := Fin 20 ⊕ (Fin 2 ⊕ Fin 2)
abbrev leftPort (i : Fin 2) : Cell := Sum.inr (.inl i)
abbrev rightPort (i : Fin 2) : Cell := Sum.inr (.inr i)
private def encode : Cell → Fin 24
  | .inl i => ⟨i.val,by omega⟩
  | .inr (.inl i) => ⟨20+i.val,by omega⟩
  | .inr (.inr i) => ⟨22+i.val,by omega⟩
private def decode (i : Fin 24) : Cell :=
  if h : i.val<20 then .inl ⟨i.val,h⟩
  else if h₂ : i.val<22 then leftPort ⟨i.val-20, by omega⟩
  else rightPort ⟨i.val-22,by omega⟩
def coordinates : Cell ≃ Fin 24 :=
  ⟨encode,decode,by decide,by decide⟩

private def makePerm {V : Type*} (f : V → V) (h : Function.Involutive f) : Perm V :=
  ⟨f,f,h,h⟩

def cornerChart (i : Fin 24) : Fin 24 :=
  ![21,4,17,10,1,20,19,14,23,12,3,16,9,22,7,18,11,2,15,6,5,0,13,8] i
def corner : Perm Cell :=
  coordinates.symm.permCongr (makePerm cornerChart (show ∀ i : Fin 24, cornerChart (cornerChart i) = i from by decide))

def inside (m : Fin 32) (i : Fin 20) : Fin 20 :=
  ⟨(i.val ^^^ (2 + (m.val / 2^(i.val/4)) % 2)) % 20, Nat.mod_lt _ (by decide)⟩
private theorem inside_invol : ∀ m : Fin 32, ∀ i : Fin 20, inside m (inside m i) = i := by decide

def cutBand (m : Fin 32) : Perm Cell :=
  Equiv.sumCongr (makePerm (inside m) (inside_invol m)) (Equiv.refl _)

/-- The local corner is frozen K4 rotation 0, with deleted edge moved last. -/
theorem chart_corner_frozen :
    ∀ i : Fin 24,
      D5.S3.Combinatorics.FacialRandomEmbeddings.K4SignedRotation.corner 0
        ⟨(i.val+4)%24,Nat.mod_lt _ (by decide)⟩ =
        ⟨((cornerChart i).val+4)%24,Nat.mod_lt _ (by decide)⟩ := by decide

/-- For retained bands, (m) is the complemented frozen sign convention. -/
theorem chart_inside_frozen :
    ∀ m : Fin 32, ∀ i : Fin 20,
      D5.S3.Combinatorics.FacialRandomEmbeddings.K4SignedRotation.band
        ⟨2*(31-m.val),by omega⟩ ⟨(i.val+4)%24,Nat.mod_lt _ (by decide)⟩ =
        ⟨((inside m i).val+4)%24,Nat.mod_lt _ (by decide)⟩ := by decide

def seam (b : Bool) : Perm (Fin 2) :=
  if b then Equiv.swap 0 1 else 1
private theorem seam_invol (b : Bool) (i : Fin 2) : seam b (seam b i) = i := by
  cases b <;> fin_cases i <;> decide

variable {J : Type*}
abbrev Flags (J : Type*) := Σ _ : J, Cell

def closedCorner : Perm (Flags J) := Equiv.sigmaCongrRight (fun _ => corner)
def closedBandFn (next : J ≃ J) (m : J → Fin 32) (twist : J → Bool) :
    Flags J → Flags J
  | ⟨j,.inl i⟩ => ⟨j,.inl (inside (m j) i)⟩
  | ⟨j,.inr (.inl i)⟩ =>
    ⟨next.symm j,rightPort (seam (twist (next.symm j)) i)⟩
  | ⟨j,.inr (.inr i)⟩ => ⟨next j,leftPort (seam (twist j) i)⟩

private theorem band_invol (next : J ≃ J) (m : J → Fin 32) (twist : J → Bool) :
    Function.Involutive (closedBandFn next m twist) := by
  rintro ⟨j,c⟩
  rcases c with i | i
  · simp [closedBandFn,inside_invol]
  · rcases i with i | i
    · have h := next.apply_symm_apply j
      simp [closedBandFn,h,seam_invol]
    · have h := next.symm_apply_apply j
      simp [closedBandFn,h,seam_invol]

def closedBand (next : J ≃ J) (m : J → Fin 32) (twist : J → Bool) : Perm (Flags J) :=
  makePerm (closedBandFn next m twist) (band_invol next m twist)

def L (_ : J) : Fin 2 → Cell := leftPort
def R (twist : J → Bool) (j : J) (i : Fin 2) : Cell := rightPort (seam (twist j) i)
def localCorner (_ : J) : Cell → Cell := corner
def localBand (m : J → Fin 32) (j : J) : Cell → Cell := cutBand (m j)

private theorem actualWiring (next : J ≃ J) (m : J → Fin 32) (twist : J → Bool) :
    OrientedWiring (fun _ : J => Cell) next L (R twist) localCorner (localBand m)
       closedCorner (closedBand next m twist) where
  corner := fun j x => rfl
  leftSeam := fun j i => rfl
  rightSeam j i := by
    change (⟨next j,leftPort (seam (twist j) (seam (twist j) i))⟩ : Flags J) =
      ⟨next j,leftPort i⟩
    rw [seam_invol]
  localBand j x hL hR := by
    rcases x with i | i
    · rfl
    · rcases i with i | i
      · exact (hL ⟨i,rfl⟩).elim
      · exact (hR ⟨seam (twist j) i, by simp [R,seam_invol]⟩).elim

/-- Internal bands have their initial flag at 4e; the outgoing seam
    has its initial flag at the raw right-port zero (unrelabelled). -/
def origin (e : Fin 6) : Cell :=
  if h : e.val < 5 then .inl ⟨4*e.val, by omega⟩ else rightPort 0
def mate (e : Fin 6) : Cell :=
  if h : e.val < 5 then .inl ⟨4*e.val+1, by omega⟩ else rightPort 1

theorem ribbon_mark_tensor [Fintype J] [DecidableEq J]
    (next : J ≃ J) (m : J → Fin 32) (twist : J → Bool) (j₀ : J) (e : Fin 6) :
    (closedCorner * closedBand next m twist).SameCycle
      ⟨j₀,corner (origin e)⟩ ⟨j₀,mate e⟩ ↔
    (∑ z : (J → Fin 2 → Bool) × (J → Fin 2 → Bool),
      ∏ j, Nat.card {u : Cell → Bool //
        OrientedLocal (fun _ : J => Cell) L (R twist) localCorner (localBand m) j
          (z.2 (next.symm j)) (z.2 j) (z.1 j) (z.1 (next.symm j)) u ∧
        (∀ h : j₀ = j, u (Eq.rec (motive := fun _ _ => Cell) (corner (origin e)) h) = false ∧ u (Eq.rec (motive := fun _ _ => Cell) (mate e) h) = true)}) = 0 := by
  classical
  exact
    (marked_contraction (fun _ : J => Cell) next L (R twist) localCorner (localBand m)
       closedCorner (closedBand next m twist) (actualWiring next m twist) j₀
       (corner (origin e)) (mate e))

#print axioms chart_corner_frozen
#print axioms chart_inside_frozen
#print axioms actualWiring
#print axioms ribbon_mark_tensor
end DiamondDirected

end D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction
