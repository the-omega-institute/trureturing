/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBinaryCNF
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBinaryCNF
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A total computable map sends arbitrary binary dense-CNF files to geometric grid files, preserves satisfiability on every input, and has quadratic output length including both headers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantBinaryGrid
import D5.S3.Geometry.AngularReadouts.KleinOctantMixedClausePairs

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBinaryCNF
set_option autoImplicit false

open KleinOctantBinaryFrame KleinOctantBinaryGrid KleinOctantDenseClauseVerifier KleinOctantMixedClausePairs
open KleinOctantClauseWeights KleinOctantClauseLayout KleinOctantClauseBits KleinOctantUniformVerifier
open KleinOctantUnrestrictedSum TernarySupportTransfer
abbrev Source := Frame (fun c n => c*n*2)
variable {c n : ℕ}

def index : (Fin c × Fin n) × Bool ≃ Fin (c*n*2) :=
  (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv

def source (f : Matrix c n) : Source := ⟨c,n,fun k => let j := index.symm k; f j.1.1 j.1.2 j.2⟩
def matrix (a : Source) : Matrix a.first a.second := fun i j p => a.data (index ((i,j),p))

theorem matrix_source (f : Matrix c n) : matrix (source f)=f := by
  funext i j p
  exact congrArg (fun z : (Fin c × Fin n) × Bool => f z.1.1 z.1.2 z.2) (index.symm_apply_apply ((i,j),p))

def sourceLanguage (xs : List Bool) := ∃ (a : Source) (x : Fin a.second → Bool), xs=pack a ∧ models (matrix a) x

def target (f : Matrix c n) := grid (denBits (c+n*2) (n*2+1)) (permission (clauseSet f) (signs c n))

def compileMatrix (f : Matrix c n) : List Bool :=
  if ∀ r, 0<full (clauseSet f r) then pack (target f) else []

def compile (xs : List Bool) : List Bool :=
  match parse (fun c n => c*n*2) xs with
  | none => []
  | some a => compileMatrix (matrix a)

private theorem gridFits {m b : ℕ} (d : Fin b → Digit) (P : Permit m b) (w : KleinOctantSynchronousWeights.Word m b) :
    fitsFile (grid d P) w ↔ 0<readWord d ∧ KleinOctantGridReadback.admissible d w ∧
      ∀ i j h, P i j h (w h (KleinOctantSynchronousRows.physical i j))=true := by
  change (0<readWord (den (grid d P)) ∧ KleinOctantGridReadback.admissible (den (grid d P)) w ∧
    ∀ (i : Fin (m+1)) (j : Fin 107) (h : Fin b), permit (grid d P) i j h (w h (KleinOctantSynchronousRows.physical i j))=true) ↔ _
  rw [den_grid,permit_grid]
  exact Iff.rfl

theorem semantic (f : Matrix c n) :
    (∃ x, models f x) ↔ KleinOctantBinaryGrid.language (compileMatrix f) := by
  let s := clauseSet f
  let p := signs c n
  let d := denBits (c+n*2) (n*2+1)
  let P := permission s p
  by_cases ne : ∀ r, 0<full (s r)
  · rw [compileMatrix,ite_eq_left ne,pack_language]
    have hd : 0<readWord d := by dsimp only [d]; rw [denBits_eq]; exact denom_pos
    have equiv := solutionEquiv f
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨w,hw,hp⟩ := (word_reduction s p ne).1 ⟨equiv ⟨x,h⟩⟩
      exact ⟨w,(gridFits d P w).2 ⟨hd,hw,hp⟩⟩
    · rintro ⟨w,hw⟩
      obtain ⟨_,pr,hp⟩ := (gridFits d P w).1 hw
      have good := (word_reduction s p ne).2 ⟨w,pr,hp⟩
      obtain ⟨x⟩ := good
      exact ⟨(equiv.symm x).val,(equiv.symm x).property⟩
  · rw [compileMatrix,ite_eq_right ne]
    exact ⟨fun ⟨_,h⟩ => (ne (inhabited_rows h)).elim,fun h => (empty_rejected h).elim⟩

theorem correct (xs : List Bool) : sourceLanguage xs ↔ KleinOctantBinaryGrid.language (compile xs) := by
  cases h : parse (fun c n => c*n*2) xs with
  | none =>
    simp only [compile,h]
    refine ⟨?_,fun bad => (empty_rejected bad).elim⟩
    rintro ⟨a,x,rfl,_⟩
    rw [parse_pack] at h
    contradiction
  | some a =>
    simp only [compile,h,←semantic]
    constructor
    · rintro ⟨a',x,rfl,ok⟩
      rw [parse_pack] at h
      obtain rfl := Option.some.inj h
      exact ⟨x,ok⟩
    · rintro ⟨x,ok⟩
      exact ⟨a,x,canonical h,ok⟩

theorem target_length (f : Matrix c n) :
    (pack (target f)).length=(c+2*n)+width (c+2*n) (2*n+1)+2+
      denseInputBits (c+2*n) (width (c+2*n) (2*n+1)) := by
  rw [length_pack]
  simp only [target,grid,Nat.mul_comm n 2]

theorem output_bound (xs : List Bool) : (compile xs).length≤9000*(xs.length+1)^2 := by
  cases hp : parse (fun c n => c*n*2) xs with
  | none => simp [compile,hp]
  | some a =>
    simp only [compile,hp]
    have len := congrArg List.length (canonical hp)
    rw [length_pack] at len
    unfold compileMatrix
    split
    · rw [target_length,len]
      unfold denseInputBits width
      ring_nf
      omega
    · simp


end D5.S3.Geometry.AngularReadouts.KleinOctantBinaryCNF
