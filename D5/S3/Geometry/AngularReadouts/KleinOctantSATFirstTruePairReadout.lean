/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTruePairReadout
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTruePairReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Interpret a serialized mesh together with its signed directory without consulting the formula. Evaluation at arbitrary rational source weights recovers the model sum. Record the exact remaining mesh-writer premise for a word reduction. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTapeReadout
import D5.S0.Computability.BinaryMachine.TransducerPair

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePairReadout
open Complexity MvPolynomial
open SAT (CNF encode writeValues writeNat)
open KleinOctantSATAxisTableWords (Table parse)
open KleinOctantSATFirstTrueSignedFile (word mesh polynomial replacement)
open KleinOctantSATFirstTrueProjectionDirectory (directory entries code admissible)
open KleinOctantSATFirstTrueCircuit (Label modelSum)
open KleinOctantSATFirstTrueBijection (Sat)
open KleinOctantSATFirstTrueTotalProjection (output)
open scoped Classical
set_option autoImplicit false

abbrev Weights := ℕ → Bool → ℚ
def value (x : Weights) (k : ℕ) : ℚ :=
  if k=0 then 0 else if k=1 then 1 else if k=2 then -1 else x ((k-3)/2) (decide ((k-3)%2=1))

/-- The mesh header fixes the number of unary fields; trailing and truncated directories fail. -/
noncomputable def interpret (x : Weights) (input : Word) : Option ℚ := do
  let (faces,weights) ← StackPair.decodePair input
  let t ← parse 3 faces
  let (ks,tail) ← SAT.readMany SAT.readNat (t.vertices*3) weights
  if tail.isEmpty then
    return MvPolynomial.eval (fun p => value x (ks[(finProdFinEquiv p).val]?.getD 0)) (polynomial t)
  else none

private theorem value_code (f : CNF) (x : Weights) (s : Label f ⊕ ℚ) (h : admissible s) :
    value x (code f s)=MvPolynomial.eval (fun v : Label f => x v.1.val v.2) (OmegaMatching.leaf s) := by
  rcases s with ⟨v,b⟩ | q
  · simp only [code,OmegaMatching.leaf,Sum.elim_inl,eval_X]
    have large : 3≤3+2*v.val+b.toNat := by omega
    simp only [value,show 3+2*v.val+b.toNat≠0 by omega,show 3+2*v.val+b.toNat≠1 by omega,
      show 3+2*v.val+b.toNat≠2 by omega,ite_false]
    congr 1
    · cases b <;> simp
      omega
    · cases b <;> simp
      omega
  · rcases h with h|h|h <;> subst q <;> norm_num [code,value,OmegaMatching.leaf]

theorem evaluated (f : CNF) (x : Weights) :
    interpret x (pairWords (word f) (directory f))=some (MvPolynomial.eval
      (fun v : Label f => x v.1.val v.2) (modelSum f)) := by
  let x' := fun v : Label f => x v.1.val v.2
  have read := SAT.readMany_writeValues SAT.readNat writeNat SAT.readNat_writeNat (entries f) []
  simp only [List.append_nil] at read
  rw [show (entries f).length=(mesh f).vertices*3 from List.length_ofFn] at read
  change SAT.readMany SAT.readNat ((mesh f).vertices*3) (directory f)=_ at read
  have phys (p : KleinOctantSATFirstTrueSignedFile.Address (mesh f)) :
      value x (((entries f)[(finProdFinEquiv p).val]?).getD 0)=
        MvPolynomial.eval x' (OmegaMatching.leaf (replacement f p)) := by
    have bound : (finProdFinEquiv p).val < (entries f).length := by
      rw [entries,List.length_ofFn]; exact (finProdFinEquiv p).isLt
    rw [List.getElem?_eq_getElem bound,Option.getD_some]
    simp only [entries,List.getElem_ofFn]
    change value x (code f (replacement f (finProdFinEquiv.symm (finProdFinEquiv p))))=_
    rw [Equiv.symm_apply_apply]
    exact value_code f x _ (KleinOctantSATFirstTrueProjectionDirectory.allowed f p)
  unfold interpret
  simp [StackPair.decodePair_pairWords,(KleinOctantSATFirstTrueSignedFile.file_spec f).1,read]
  rw [←KleinOctantSATFirstTrueSignedFile.projection]
  exact (congrArg (fun g => MvPolynomial.eval g (polynomial (mesh f))) (funext phys)).trans
    (MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℚ) x' (OmegaMatching.leaf ∘ replacement f) (polynomial (mesh f))).symm

def faces (w : Word) := ((SAT.decode w).map word).getD []
def pair (w : Word) := pairWords (faces w) (output w)
def positive (input : Word) : Prop := ∃ q, interpret (fun _ _ => 1) input=some q ∧ 0<q

theorem count (f : CNF) :
    interpret (fun _ _ => 1) (pair (encode f))=some (Fintype.card (Sat f) : ℚ) := by
  simp only [pair,faces,SAT.decode_encode,Option.map_some,Option.getD_some,
    KleinOctantSATFirstTrueTapeReadout.valid_output,evaluated,KleinOctantSATFirstTrueTapeReadout.count_at_one]

theorem correct (w : Word) : SAT.SAT w ↔ positive (pair w) := by
  cases h : SAT.decode w with
  | none =>
    have bad : ¬SAT.SAT w := by rintro ⟨f,rfl,_⟩; simp at h
    have no : output w=[] := (KleinOctantSATFirstTrueTapeReadout.empty_iff w).mpr h
    simp [bad,positive,pair,faces,h,no,interpret,KleinOctantSATAxisTableWords.parse,SAT.readNat]
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    have iff : SAT.SAT (encode f) ↔ SAT.Satisfiable f := by
      constructor
      · rintro ⟨g,eq,hg⟩
        have same : g=f := by simpa only [SAT.decode_encode,Option.some.injEq] using congrArg SAT.decode eq
        exact same ▸ hg
      · exact fun hf => ⟨_,rfl,hf⟩
    rw [iff,positive,count,←KleinOctantSATFirstTrueTapeReadout.models_nonempty,←Fintype.card_pos_iff]
    simp

theorem pair_bits (w : Word) : (pair w).length ≤ 938000*(w.length+1)^4 := by
  cases h : SAT.decode w with
  | none =>
    have no := (KleinOctantSATFirstTrueTapeReadout.empty_iff w).mpr h
    simp only [pair,faces,h,no,Option.map_none,Option.getD_none,pairWords_length,List.length_nil]
    have h₁ : 0<(w.length+1)^4 := by positivity
    omega
  | some f =>
    obtain rfl := KleinOctantListCodec.decode_iff.mp h
    have meshSize := KleinOctantSATFirstTrueSignedFile.bit_length f
    have weightSize := KleinOctantSATFirstTrueIndexedDirectory.directory_length f
    simp only [pair,faces,SAT.decode_encode,Option.map_some,Option.getD_some,pairWords_length,
      KleinOctantSATFirstTrueTapeReadout.valid_output]
    let L := (encode f).length
    have powers := Nat.pow_le_pow_right (show 0<L+1 by omega) (show 2≤4 by decide)
    have nz : 0<(L+1)^4 := by positivity
    change (word f).length≤468000*(L+1)^4 at meshSize
    change (directory f).length≤1760*(L+1)^2 at weightSize
    change _≤938000*(L+1)^4
    omega

theorem reduction_of_faces (hf : PolyTime faces) : PolyRed SAT.SAT positive :=
  ⟨pair,TransducerPair.polyTime_pair hf KleinOctantSATFirstTrueTotalProjection.polyTime,correct⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTruePairReadout
