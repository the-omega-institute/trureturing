/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantFormulaSignals
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantFormulaSignals
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One common Boolean value travels around each copy ring and every clause has exactly one occupied literal. Root readout and encoding are mutual inverses even for unused variables or repeated arguments. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFormulaPorts

namespace D5.S3.Geometry.AngularReadouts.KleinOctantFormulaSignals
open ExactOneRookBlocks KleinOctantFormulaPorts KleinOctantExactOne KleinOctantCopyChart
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)

abbrev Signals := Bool → Node F → Word
def mode : Node F → Bool := Sum.elim (fun _ => false) (fun _ => true)
def atPort (b : Signals F) (neg : Bool) (p : Live F) := (b neg).uncurry (address F p)

def Admits (b : Signals F) :=
  (∀ n i, accepts (mode F i) (b n i)) ∧ (∀ n c, b n (.inl c) spare=false) ∧
    ∀ p, atPort F b false p=atPort F b true (partner F p)

def clauseWord (g : Fin 3 → Bool) : Word
  | (false,false) => g 0 | (false,true) => g 1 | (true,false) => g 2 | (true,true) => false

theorem clause_slots (g : Fin 3 → Bool) (j : Fin 3) : clauseWord g (slots j)=g j := by fin_cases j <;> rfl
theorem clause_ok (g : Fin 3 → Bool) : count (clauseWord g)=1 ↔ ∃! t, g t=true := by
  unfold ExistsUnique
  revert g
  decide +kernel

def encode (a : Fin v → Bool) : Signals F := fun _ node =>
  match node with
  | .inl c => clauseWord (a ∘ F c)
  | .inr s => fun _ => a s.1

def read (b : Signals F) (x : Fin v) := b false (.inr ⟨x,0⟩) (false,false)

private theorem tap_owner (s : Σ x, Fin (degree F x)) :
    F (occurrence F s).1 (occurrence F s).2=s.1 := by
  simpa using (owner F (occurrence F s)).symm

theorem encode_ok (a : Fin v → Bool) (h : Satisfies F a) : Admits F (encode F a) := by
  refine ⟨?_,fun _ _ => rfl,?_⟩
  · rintro n (c|s)
    · exact (clause_ok _).mpr (h c)
    · exact fun _ => rfl
  · intro p
    cases p with
    | clause o => simpa [atPort,address,Function.uncurry,partner,encode,clause_slots] using congrArg a (owner F o).symm
    | tap s => simpa [atPort,address,Function.uncurry,partner,encode,clause_slots] using congrArg a (tap_owner F s).symm
    | root x => rfl
    | through x k r => rfl

theorem recover {b : Signals F} (h : Admits F b) : Satisfies F (read F b) ∧ encode F (read F b)=b := by
  obtain ⟨ok,pin,wire⟩ := h
  let val := fun n x (k : Fin (degree F x+1)) => b n (.inr ⟨x,k⟩) (false,false)
  have constant (n x k i) : b n (.inr ⟨x,k⟩) i=val n x k := ok n (.inr ⟨x,k⟩) i
  have join (x k r) : val false x k=val true x (shift F x r k) := by
    have w := wire (.through x k r)
    change b false (.inr ⟨x,k⟩) (tracks r)=b true (.inr ⟨x,shift F x r k⟩) (tracks r) at w
    rwa [constant,constant] at w
  have same (x k) : val false x k=val true x k := join x k 0
  have ringVal (x k) : val false x k=read F b x := by
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have w := join x k.castSucc 2
      change val false x k.castSucc=val true x (finRotate _ k.castSucc) at w
      have step : finRotate _ k.castSucc=k.succ := finRotate_of_lt k.isLt
      rw [step] at w
      exact ((same x k.succ).trans w.symm).trans ih
  have allVal (n x k i) : b n (.inr ⟨x,k⟩) i=read F b x := by
    rw [constant]
    cases n
    · exact ringVal x k
    · exact (same x k).symm.trans (ringVal x k)
  have lit (n : Bool) (c t) : b n (.inl c) (slots t)=read F b (F c t) := by
    let s := (occurrence F).symm (c,t)
    have hs : s.1=F c t := owner F (c,t)
    cases n
    · have w := wire (.clause (c,t))
      change b false (.inl c) (slots t)=b true (.inr ⟨s.1,s.2.succ⟩) _ at w
      exact (w.trans (allVal ..)).trans (congrArg (read F b) hs)
    · have w := wire (.tap s)
      change b false (.inr ⟨s.1,s.2.succ⟩) _=b true (.inl (occurrence F s).1) (slots (occurrence F s).2) at w
      have back : occurrence F s=(c,t) := (occurrence F).apply_symm_apply _
      rw [back] at w
      exact (w.symm.trans (allVal ..)).trans (congrArg (read F b) hs)
  have cw (n c) : clauseWord (read F b ∘ F c)=b n (.inl c) := by
    funext ⟨x,y⟩
    cases x <;> cases y
    · exact (lit n c 0).symm
    · exact (lit n c 1).symm
    · exact (lit n c 2).symm
    · exact (pin n c).symm
  refine ⟨fun c => (clause_ok (read F b ∘ F c)).mp ((congrArg count (cw false c)).trans (ok false (.inl c))),?_⟩
  funext n node
  rcases node with c|⟨x,k⟩
  · exact cw n c
  · exact funext (fun i => (allVal n x k i).symm)

def solutions : {a // Satisfies F a} ≃ {b // Admits F b} where
  toFun a := ⟨encode F a.val,encode_ok F a.val a.property⟩
  invFun b := ⟨read F b.val,(recover F b.property).1⟩
  left_inv _ := rfl
  right_inv b := Subtype.ext (recover F b.property).2

end D5.S3.Geometry.AngularReadouts.KleinOctantFormulaSignals
