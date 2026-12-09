/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantIndexedOutput
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantIndexedOutput
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An indexed writer enumerates every target permission from the raw row-major CNF payload. The resulting binary file is the original compiler output on every input, including malformed files. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIndexedPins
import D5.S3.Geometry.AngularReadouts.KleinOctantPermissionPayload

namespace D5.S3.Geometry.AngularReadouts.KleinOctantIndexedOutput
set_option autoImplicit false

open Complexity KleinOctantBinaryFrame KleinOctantBinaryCNF KleinOctantBinaryGrid KleinOctantPermissionPayload
open KleinOctantMixedClausePairs KleinOctantIndexedPins KleinOctantPrefixStack KleinOctantClauseLayout
variable {c n : ℕ}

def readAt (a : Source) (z : ℕ) : Bool := if e : z<a.first*a.second*2 then a.data ⟨z,e⟩ else false

private theorem readAt_spec (a : Source) (i : Fin a.first) (j : Fin a.second) (p : Bool) :
    readAt a (i.val*(2*a.second)+(2*j.val+p.toNat))=matrix a i j p := by
  have addr : (index ((i,j),p)).val=i.val*(2*a.second)+(2*j.val+p.toNat) := by
    cases p
    · change 0+2*(j.val+a.second*i.val)=i.val*(2*a.second)+(2*j.val+0); ring
    · change 1+2*(j.val+a.second*i.val)=i.val*(2*a.second)+(2*j.val+1); ring
  have lim := (index ((i,j),p)).isLt
  rw [addr] at lim
  simp only [readAt,lim,dite_true,matrix]
  exact congrArg a.data (Fin.ext addr.symm)

def tableBits (a : Source) := permissionBits (m:=a.first+a.second*2) (b:=width (a.first+a.second*2) (a.second*2+1))
  (fun r x h v => bit a.first a.second (readAt a) r.val x.val h.val (decide (v.val=1)))

theorem tableBits_eq (a : Source) : tableBits a=payload (matrix a) := by
  unfold tableBits payload
  apply congrArg permissionBits
  funext r x h v
  exact bit_spec _ _ (readAt_spec a) r x h v

def writeFile (xs : List Bool) : List Bool :=
  if KleinOctantSourceGuard.guard xs then
    match parse (fun c n => c*n*2) xs with
    | none => []
    | some a => filePrefix a.first a.second ++ tableBits a
  else []

theorem writeFile_eq (xs : List Bool) : writeFile xs=KleinOctantBinaryCNF.compile xs := by
  rw [←factor]
  unfold writeFile payloadFile
  cases p : parse (fun c n => c*n*2) xs with
  | none => simp [replacePrefix,SAT.readNat]
  | some a =>
    cases e : KleinOctantSourceGuard.guard xs <;>
      simp [replacePrefix,SAT.readNat,tableBits_eq]

theorem language_iff (xs : List Bool) : sourceLanguage xs ↔ KleinOctantBinaryGrid.language (writeFile xs) := by
  rw [writeFile_eq]
  exact KleinOctantBinaryCNF.correct xs


end D5.S3.Geometry.AngularReadouts.KleinOctantIndexedOutput
