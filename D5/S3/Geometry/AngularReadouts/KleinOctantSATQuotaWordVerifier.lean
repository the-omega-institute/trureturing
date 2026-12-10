/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATQuotaWordVerifier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATQuotaWordVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A binary instance carries three unary header fields and an ordinary face file. The verifier compares the two public blocks against their reference colours directly in the two-bit certificate and checks the selected-cardinality threshold. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATQuotaFileBoundary
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFileVerifier

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATQuotaWordVerifier
open Complexity KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
open KleinOctantSATQuotaFileBoundary (Bound left right ref offset)
open KleinOctantSATPathGraphFiles (endpoints target)
open KleinOctantSATPathIndependentEncoding (Independent)
open KleinOctantSATPathIndependentQuota (size)
set_option autoImplicit false

def pack (n p k : ℕ) (body : Word) := SAT.writeNat n ++ (SAT.writeNat p ++ (SAT.writeNat k ++ body))
def colour (cs : Word) (i : ℕ) := (KleinOctantSATAxisWordLookup.lookup (SAT.writeNat i) cs).map Prod.fst

private theorem colour_at {v : ℕ} (a : Fin v → Axis) (i : Fin v) :
    colour (emit axisBits a) i.val=some (a i) := by
  have h := KleinOctantSATAxisWordLookup.lookup_encoded a i []
  simpa [colour,List.append_nil] using congrArg (Option.map Prod.fst) h

def boundary (n p k : ℕ) (cs : Word) : Bool :=
  let col := colour cs
  let c₀ := col p
  let c₁ := col (p+1)
  decide (2*n≤p ∧ 2*(p+3)≤cs.length ∧ c₀≠c₁ ∧
    (∀ i : Fin n, col i.val≠c₀ ∧ col (n+i.val)≠c₁) ∧
    k ≤ size (fun i : Fin n => decide (col i.val=c₁)))

def verify (input cs : Word) := KleinOctantSATAxisFileVerifier.header input (fun n s =>
  KleinOctantSATAxisFileVerifier.header s (fun p t => KleinOctantSATAxisFileVerifier.header t (fun k body =>
    KleinOctantSATAxisFileVerifier.raw body cs && boundary n p k cs)))

theorem packed (n p k : ℕ) (w cs : Word) : verify (pack n p k w) cs =
    (KleinOctantSATAxisTableWords.verify w cs && boundary n p k cs) := by
  simp [verify,pack,KleinOctantSATAxisFileVerifier.header,KleinOctantSATAxisFileVerifier.raw_exact]

variable (T : Table 2) (k : ℕ)
def instanceWord := pack T.vertices (offset T) k (file (target T))

private theorem boundary_iff (z : KleinOctantSATAxisFacePropagation.Solution (target T).atIndex) :
    boundary T.vertices (offset T) k (emit axisBits z.val)=true ↔ Bound T k z.val := by
  let a := z.val
  have hl (i : Fin T.vertices) : colour (emit axisBits a) i.val=some (a (left T i)) := colour_at a (left T i)
  have hr (i : Fin T.vertices) : colour (emit axisBits a) (T.vertices+i.val)=some (a (right T i)) := colour_at a (right T i)
  have h₀ : colour (emit axisBits a) (offset T)=some (a (ref T 0)) := colour_at a (ref T 0)
  have h₁ : colour (emit axisBits a) (offset T+1)=some (a (ref T 1)) := colour_at a (ref T 1)
  have hi := (ref T 2).isLt
  change offset T+2 < (target T).vertices at hi
  have range₁ : 2*T.vertices ≤ offset T := by unfold offset; omega
  have range₂ : 2*(offset T+3) ≤ 2*(target T).vertices := by omega
  let d := KleinOctantSATPathIndependentEncoding.ends (endpoints T)
  let iso : KleinOctantSATSharedPathProduct.Model d KleinOctantSATPathIndependentEncoding.orient ≃ KleinOctantSATAxisFacePropagation.Solution (target T).atIndex :=
    KleinOctantSATBipyramidNumbering.assignments _ _ _
  have distinct : a (ref T 0)≠a (ref T 1) := by
    obtain ⟨u,hu⟩ := iso.surjective z
    obtain ⟨⟨π,s,b⟩,rfl⟩ := (KleinOctantSATSharedPathProduct.encode d _).surjective u
    have col (c : Axis) : a (ref T c)=π c := by
      change z.val (ref T c)=_
      rw [←hu]
      change (KleinOctantSATSharedPathProduct.encode d _ _).val ((KleinOctantSATQuotaFileBoundary.idx T).symm ((KleinOctantSATQuotaFileBoundary.idx T) _))=_
      rw [Equiv.symm_apply_apply]; rfl
    rw [col,col]; exact π.injective.ne (by decide)
  change boundary T.vertices (offset T) k (emit axisBits a)=true ↔ Bound T k a
  simp only [boundary,decide_eq_true_eq,certificate_length,range₁,range₂,h₀,h₁,hl,hr,ne_eq,
    Option.some.injEq,distinct,not_false_eq_true,true_and,Bound]

theorem certificate (cs : Word) :
    verify (instanceWord T k) cs=true ↔ ∃ z : KleinOctantSATAxisFacePropagation.Solution (target T).atIndex,
      cs=emit axisBits z.val ∧ Bound T k z.val := by
  rw [instanceWord,packed,Bool.and_eq_true]
  constructor
  · rintro ⟨face,extra⟩
    obtain ⟨S,a,eq,rfl,ok⟩ := (verify_iff ..).mp face
    have eqS : target T=S := Option.some.inj (((parse_iff _ (target T)).mpr rfl).symm.trans ((parse_iff _ S).mpr eq))
    subst S
    exact ⟨⟨a,ok⟩,rfl,(boundary_iff T k ⟨a,ok⟩).mp extra⟩
  · rintro ⟨z,rfl,h⟩
    exact ⟨(verify_iff ..).mpr ⟨_,_,rfl,rfl,z.property⟩,(boundary_iff T k z).mpr h⟩

theorem reduction : (∃ cs,verify (instanceWord T k) cs=true) ↔ ∃ a,Independent (endpoints T) a ∧ k ≤ size a := by
  rw [←KleinOctantSATQuotaFileBoundary.large]
  exact ⟨fun ⟨cs,h⟩ => by obtain ⟨z,_,ok⟩ := (certificate T k cs).mp h; exact ⟨z,ok⟩,
    fun ⟨z,h⟩ => ⟨_,(certificate T k _).mpr ⟨z,rfl,h⟩⟩⟩

theorem witness_length {cs : Word} (h : verify (instanceWord T k) cs=true) :
    cs.length=2*(target T).vertices := by
  obtain ⟨z,rfl,_⟩ := (certificate T k cs).mp h
  exact certificate_length _

theorem instance_length : (instanceWord T k).length ≤
    T.vertices+offset T+k+3+24000*((file T).length+1)^2 := by
  have h := KleinOctantSATPathGraphFiles.bit_length T
  change (file (target T)).length≤_ at h
  simp only [instanceWord,pack,List.length_append,Complexity.SATBounds.writeNat_length]
  omega

end D5.S3.Geometry.AngularReadouts.KleinOctantSATQuotaWordVerifier
