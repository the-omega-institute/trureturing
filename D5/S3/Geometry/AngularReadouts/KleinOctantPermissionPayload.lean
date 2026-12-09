/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantPermissionPayload
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantPermissionPayload
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The serialized grid is its machine-written prefix followed by the permission bits in physical row, coordinate, bit and candidate-digit order. The factorization holds for every input file. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPrefixStack
import D5.S3.Geometry.AngularReadouts.KleinOctantCompilerGuard
import D5.S0.Computability.BinaryMachine.Composition

namespace D5.S3.Geometry.AngularReadouts.KleinOctantPermissionPayload
set_option autoImplicit false

open Complexity KleinOctantPrefixStack KleinOctantBinaryFrame KleinOctantBinaryGrid KleinOctantBinaryCNF
open KleinOctantDenseClauseVerifier KleinOctantClauseLayout KleinOctantClauseReduction KleinOctantMixedClausePairs
open KleinOctantUnrestrictedSum KleinOctantUniformVerifier TernarySupportTransfer
variable {c n m b : ℕ}

def permissionBits (P : Permit m b) : List Bool := List.ofFn fun k =>
  let a : Addr m b := permIndex.symm k
  P a.1.1.1 a.1.1.2 a.1.2 a.2

theorem pack_grid (d : Fin b → Digit) (P : Permit m b) :
    pack (grid d P)=SAT.writeNat m ++ (SAT.writeNat b ++ ((List.ofFn fun h => finTwoEquiv (d h)) ++ permissionBits P)) := by
  unfold pack
  congr 2
  change List.ofFn (α:=Bool) (n:=b+((m+1)*107*b*2)) (grid d P).data=_
  rw [List.ofFn_add (n:=b) (m:=(m+1)*107*b*2) (f:=(grid d P).data)]
  congr 1
  · apply congrArg List.ofFn
    funext h
    have eq := congrArg finTwoEquiv (congrFun (den_grid d P) h)
    simp only [den,Equiv.apply_symm_apply] at eq
    exact eq
  · apply congrArg List.ofFn
    funext k
    obtain ⟨⟨⟨⟨i,j⟩,h⟩,x⟩,rfl⟩ := permIndex.surjective k
    simp only [Equiv.symm_apply_apply]
    exact congrFun (congrFun (congrFun (congrFun (permit_grid d P) i) j) h) x

theorem denominator_word (m n : ℕ) :
    (List.ofFn fun h => finTwoEquiv (denBits m n h))=List.replicate (height m n) false ++ [true,true] := by
  apply List.ext_getElem
  · simp [width,height]
  · intro i hi hj
    rw [List.getElem_ofFn]
    change finTwoEquiv (if (3*scale m n).testBit i then 1 else 0)=_
    rw [←power,Nat.testBit_mul_two_pow]
    by_cases h : i<height m n
    · simp [Nat.not_le_of_lt h,h]; rfl
    · have limit : i<height m n+2 := by simpa using hj
      rcases (show i=height m n ∨ i=height m n+1 by omega) with rfl|rfl <;>
        simp <;> rfl

def payload (f : Matrix c n) := permissionBits (permission (clauseSet f) (signs c n))

theorem emit_target (f : Matrix c n) :
    replacePrefix (SAT.writeNat c ++ (SAT.writeNat n ++ payload f))=pack (target f) := by
  rw [target,pack_grid,denominator_word]
  simp only [replacePrefix,SAT.readNat_writeNat,Id.run,pure]
  simp only [filePrefix,List.append_assoc]
  change SAT.writeNat (c+2*n) ++ (SAT.writeNat (2*c+6*n+8) ++ (List.replicate (2*c+6*n+6) false ++ true::true::payload f)) =
    SAT.writeNat (c+n*2) ++ (SAT.writeNat (width (c+n*2) (n*2+1)) ++ (List.replicate (height (c+n*2) (n*2+1)) false ++ true::true::payload f))
  rw [show 2*n=n*2 by omega,show 2*c+6*n+8=width (c+n*2) (n*2+1) by unfold width; omega,
    show 2*c+6*n+6=height (c+n*2) (n*2+1) by unfold height; omega]

/-- Frame the permission table for the prefix transducer. A rejected input gets the empty word. -/
def payloadFile (xs : List Bool) : List Bool :=
  match parse (fun c n => c*n*2) xs with
  | none => []
  | some a => if KleinOctantSourceGuard.guard xs then
      SAT.writeNat a.first ++ (SAT.writeNat a.second ++ payload (matrix a)) else []

theorem factor (xs : List Bool) : replacePrefix (payloadFile xs)=KleinOctantBinaryCNF.compile xs := by
  cases hp : parse (fun c n => c*n*2) xs with
  | none => simp [payloadFile,KleinOctantBinaryCNF.compile,hp,replacePrefix,SAT.readNat]
  | some a =>
    simp only [payloadFile,KleinOctantBinaryCNF.compile,hp]
    have ok := KleinOctantCompilerGuard.pack_guard a
    rw [←canonical hp] at ok
    by_cases h : KleinOctantSourceGuard.guard xs=true
    · simp only [h,ite_true,emit_target,compileMatrix,ite_eq_left (ok.1 h)]
    · simp only [ite_eq_right h,compileMatrix,ite_eq_right (fun e => h (ok.2 e))]
      rfl

theorem reduction_of_payload (writer : PolyTime payloadFile) :
    PolyRed sourceLanguage KleinOctantBinaryGrid.language := by
  refine ⟨KleinOctantBinaryCNF.compile,?_,KleinOctantBinaryCNF.correct⟩
  simpa only [factor] using polyTime_comp KleinOctantPrefixStack.polytime writer


end D5.S3.Geometry.AngularReadouts.KleinOctantPermissionPayload
