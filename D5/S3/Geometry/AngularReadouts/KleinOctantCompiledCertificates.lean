/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantCompiledCertificates
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantCompiledCertificates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For the actual dense-CNF compiler every satisfying assignment on its declared slots yields exactly one physical-order certificate of the compiled binary grid, also when an empty clause is rejected. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantLiteralListReduction
import D5.S3.Geometry.AngularReadouts.KleinOctantCertificateReadback

namespace D5.S3.Geometry.AngularReadouts.KleinOctantCompiledCertificates
set_option autoImplicit false

open KleinOctantBinaryCNF KleinOctantBinaryFrame KleinOctantBinaryGrid KleinOctantMixedClausePairs
open KleinOctantGridReadback KleinOctantDenseClauseVerifier KleinOctantClauseWeights
open KleinOctantClauseReduction KleinOctantClauseBits KleinOctantUnrestrictedSum
open KleinOctantSynchronousWeights KleinOctantPermissionReader KleinOctantCertificateReadback
open TernarySupportTransfer KleinOctantLiteralListReduction
variable {c n : ℕ}

abbrev Models (f : Matrix c n) := {x : Fin n → Bool // models f x}
abbrev Certificates (xs : List Bool) := {cert : List Bool // ∃ (a : File) (w : Word a.first a.second),
  xs=pack a ∧ cert=certificate w ∧ fitsFile a w}

private noncomputable def serialize (a : File) :
    {w // fitsFile a w} ≃ Certificates (pack a) := by
  let send (w : {w // fitsFile a w}) : Certificates (pack a) :=
    ⟨certificate w.val,a,w.val,rfl,rfl,w.property⟩
  apply Equiv.ofBijective send
  constructor
  · intro x y eq
    have same : certificate x.val=certificate y.val := congrArg Subtype.val eq
    obtain ⟨_,_,uniq⟩ := (unique_word (certificate x.val)).1 (certificate_length x.val)
    exact Subtype.ext ((uniq _ rfl).trans (uniq _ same.symm).symm)
  · rintro ⟨cert,a',w,eq,rfl,hw⟩
    have same := congrArg (parse KleinOctantUniformVerifier.denseInputBits) eq
    simp only [parse_pack,Option.some.injEq] at same
    subst a'
    exact ⟨⟨w,hw⟩,rfl⟩

private noncomputable def targetArrays (f : Matrix c n) :
    {w // fitsFile (target f) w} ≃ Arrays (clauseSet f) (signs c n) := by
  let s := clauseSet f
  let p := signs c n
  let d := denominator (c+n*2) (n*2+1)
  have typed (w : Word (c+n*2) (KleinOctantClauseLayout.width (c+n*2) (n*2+1))) : fitsFile (target f) w ↔ admissible d w ∧ keeps s p (phys d w) := by
    refine (gridFits (denBits (c+n*2) (n*2+1)) (permission s p) w).trans ?_
    rw [denBits_eq,and_iff_right denom_pos]
    exact and_congr_right (fun hw => word_kept s p w hw)
  let forward (w : {w // fitsFile (target f) w}) : Arrays s p :=
    ⟨phys d w.val,((typed _).1 w.property).2⟩
  refine Equiv.ofBijective forward ⟨fun x y eq => ?_,?_⟩
  · exact Subtype.ext (faithful denom_pos ((typed _).1 x.property).1.2 ((typed _).1 y.property).1.2
      (congrArg Subtype.val eq))
  · intro a
    obtain ⟨g,hg,grid,read,_⟩ := a.property
    have ok : on (readWord d) a.val := by
      rw [show readWord d=3*scale (c+n*2) (n*2+1) from denom_value]
      exact ⟨g,hg,grid,read⟩
    obtain ⟨w,hw,e⟩ := represented denom_pos _ ok
    exact ⟨⟨w,(typed _).2 ⟨hw,e ▸ a.property⟩⟩,Subtype.ext e⟩

noncomputable def compiled (f : Matrix c n) : Models f ≃ Certificates (compileMatrix f) := by
  classical
  by_cases ne : ∀ r, 0<full (clauseSet f r)
  · rw [compileMatrix,ite_eq_left ne]
    exact (solutionEquiv f).trans ((correspond _ _ ne).trans ((targetArrays f).symm.trans (serialize _)))
  · rw [compileMatrix,ite_eq_right ne]
    exact ⟨fun x => (ne (inhabited_rows x.property)).elim,fun cert => by
      exfalso
      obtain ⟨a,w,eq,_,ok⟩ := cert.property
      exact (empty_rejected ⟨a,w,eq,ok⟩).elim,
      fun x => (ne (inhabited_rows x.property)).elim,fun cert => by
        obtain ⟨a,w,eq,_,ok⟩ := cert.property
        exact (empty_rejected ⟨a,w,eq,ok⟩).elim⟩

/-- The two transducers used in the public SAT reduction on a canonical source word. -/
theorem compiler_on_formula (f : Complexity.SAT.CNF) :
    compile (toDense (Complexity.SAT.encode f))=compileMatrix (incidence f) := by
  simp [toDense,table,compile,parse_pack,matrix_source]
  rfl

noncomputable def fromFormula (f : Complexity.SAT.CNF) :
    Models (incidence f) ≃ Certificates (compile (toDense (Complexity.SAT.encode f))) :=
  compiler_on_formula f ▸ compiled (incidence f)


end D5.S3.Geometry.AngularReadouts.KleinOctantCompiledCertificates
