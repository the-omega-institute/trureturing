/- GID: D5/S3/Combinatorics/Probability/Topology/CrossPolytopeSignedWord
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CrossPolytopeSignedWord
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Signed permutation words, determinant orientation, and actual doubled cyclic signed vertex encoding. -/
import D5.S3.Combinatorics.Probability.Topology.SimplexParityFlagColoring
import Mathlib.Tactic

open scoped BigOperators
open Equiv Equiv.Perm
namespace D5.S3.Combinatorics.Probability.Topology.CrossPolytopeSignedWord
noncomputable section
set_option autoImplicit false
variable {d : ℕ}

abbrev SignedVertex (d : ℕ) := Fin d × Bool
abbrev SignedWord (d : ℕ) := Perm (Fin d) × (Fin d→Bool)

def vertex (w : SignedWord d) (i : Fin d) : SignedVertex d := (w.1 i,w.2 i)

def flipVertex (v : SignedVertex d) : SignedVertex d := (v.1,!v.2)

def signUnit (b : Bool) : ℤˣ := if b then -1 else 1

theorem signUnit_not (b : Bool) : signUnit (!b) = -signUnit b := by
  cases b <;> decide

def orientation (w : SignedWord d) : ℤˣ := sign w.1 * ∏ i,signUnit (w.2 i)

def reindex (w : SignedWord d) (p : Perm (Fin d)) : SignedWord d :=
  (w.1*p,w.2 ∘ p)

theorem reindex_vertex (w : SignedWord d) (p : Perm (Fin d)) (i : Fin d) :
    vertex (reindex w p) i=vertex w (p i) := rfl

theorem reindex_orientation (w : SignedWord d) (p : Perm (Fin d)) :
    orientation (reindex w p)=orientation w * sign p := by
  unfold orientation reindex
  simp only [Perm.sign_mul,Function.comp_apply]
  have he : (∏ i,signUnit (w.2 (p i)))=∏ i,signUnit (w.2 i) :=
    Fintype.prod_equiv p _ _ (fun i=>rfl)
  rw [he]
  ac_rfl

theorem reindex_reindex (w : SignedWord d) (p q : Perm (Fin d)) :
    reindex (reindex w p) q=reindex w (p*q) := by
  apply Prod.ext
  · simp [reindex,mul_assoc]
  · rfl

def flipAt (w : SignedWord d) (i : Fin d) : SignedWord d :=
  (w.1,fun j=>if j=i then !(w.2 j) else w.2 j)

theorem flip_at_vertex (w : SignedWord d) (i : Fin d) :
    vertex (flipAt w i) i=flipVertex (vertex w i) := by simp [flipAt,vertex,flipVertex]

theorem flip_away_vertex (w : SignedWord d) (i j : Fin d) (h : j≠i) :
    vertex (flipAt w i) j=vertex w j := by simp [flipAt,vertex,h]

theorem flip_orientation (w : SignedWord d) (i : Fin d) :
    orientation (flipAt w i)= -orientation w := by
  unfold orientation flipAt
  have he : (∏ j,signUnit (if j=i then !(w.2 j) else w.2 j))=
      ∏ j,(if j=i then (-1 : ℤˣ) else 1)*signUnit (w.2 j) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j=i
    · simp [hj,signUnit_not]
    · simp [hj]
  rw [he,Finset.prod_mul_distrib]
  simp

def phaseEquiv (d : ℕ) : Sum (Fin d) (Fin d) ≃ SignedVertex d where
  toFun s:=match s with | .inl i=>(i,false) | .inr i=>(i,true)
  invFun x:=if x.2 then .inr x.1 else .inl x.1
  left_inv s:=by cases s <;> rfl
  right_inv x:=by rcases x with ⟨i,b⟩; cases b <;> rfl

def wordAction (w : SignedWord d) : SignedVertex d ≃ SignedVertex d where
  toFun x:=(w.1 x.1,x.2 ^^ w.2 x.1)
  invFun x:=(w.1.symm x.1,x.2 ^^ w.2 (w.1.symm x.1))
  left_inv x:=by
    rcases x with ⟨i,b⟩
    simp only [Equiv.symm_apply_apply]
    cases w.2 i <;> cases b <;> rfl
  right_inv x:=by
    rcases x with ⟨i,b⟩
    simp only [Equiv.apply_symm_apply]
    cases w.2 (w.1.symm i) <;> cases b <;> rfl

/-- Actual extended signed sequence: first d entries are the signed word,
second d entries the coordinate-wise opposite signed vertices. -/
def extendedWord (w : SignedWord d) : Fin (d+d) ≃ SignedVertex d :=
  finSumFinEquiv.symm.trans ((phaseEquiv d).trans (wordAction w))

theorem extended_first (w : SignedWord d) (i : Fin d) :
    extendedWord w (i.castAdd d)=vertex w i := by
  simp [extendedWord,phaseEquiv,wordAction,vertex]

theorem extended_second (w : SignedWord d) (i : Fin d) :
    extendedWord w (Fin.natAdd d i)=flipVertex (vertex w i) := by
  unfold extendedWord
  simp only [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
  change (w.1 i,true ^^ w.2 i)=(w.1 i,!w.2 i)
  cases w.2 i <;> rfl

theorem vertex_injective_word {w v : SignedWord d}
    (h : ∀ i,vertex w i=vertex v i) : w=v := by
  apply Prod.ext
  · ext i
    exact congrArg Fin.val (congrArg Prod.fst (h i))
  · funext i
    exact congrArg Prod.snd (h i)

theorem extended_word_injective : Function.Injective (extendedWord (d:=d)) := by
  intro w v h
  apply vertex_injective_word
  intro i
  rw [←extended_first,←extended_first,h]

variable {n : ℕ}

def negaStep (w : SignedWord (n+1)) : SignedWord (n+1) :=
  flipAt (reindex w (finRotate (n+1))) (Fin.last n)

theorem nega_step_orientation (w : SignedWord (n+1)) :
    orientation (negaStep w)=orientation w * (-1)^(n+1) := by
  rw [negaStep,flip_orientation,reindex_orientation,sign_finRotate]
  simp [pow_succ]

theorem flip_vertex_involution (v : SignedVertex d) : flipVertex (flipVertex v)=v := by
  rcases v with ⟨i,b⟩
  cases b <;> rfl

theorem nega_step_vertex_last (w : SignedWord (n+1)) :
    vertex (negaStep w) (Fin.last n)=flipVertex (vertex w 0) := by
  rw [negaStep,flip_at_vertex,reindex_vertex,finRotate_last]

theorem nega_step_vertex_away (w : SignedWord (n+1)) (i : Fin (n+1)) (hi : i≠Fin.last n) :
    vertex (negaStep w) i=vertex w (finRotate (n+1) i) := by
  rw [negaStep,flip_away_vertex _ _ _ hi,reindex_vertex]

theorem first_shift_away (i : Fin (n+1)) (hi : i≠Fin.last n) :
    i.castAdd (n+1)+1=(finRotate (n+1) i).castAdd (n+1) := by
  apply Fin.ext
  have hlt : (i.castAdd (n+1)) < Fin.last (n+1+n) := by
    change i.val < n+1+n
    omega
  rw [Fin.val_add_one_of_lt hlt,Fin.val_castAdd,Fin.val_castAdd,coe_finRotate_of_ne_last hi]

theorem first_shift_last :
    (Fin.last n).castAdd (n+1)+1=Fin.natAdd (n+1) (0 : Fin (n+1)) := by
  apply Fin.ext
  have hlt : (Fin.last n).castAdd (n+1) < Fin.last (n+1+n) := by
    change n < n+1+n
    omega
  rw [Fin.val_add_one_of_lt hlt]
  simp

theorem second_shift_away (i : Fin (n+1)) (hi : i≠Fin.last n) :
    Fin.natAdd (n+1) i+1=Fin.natAdd (n+1) (finRotate (n+1) i) := by
  apply Fin.ext
  have hi' := Fin.val_lt_last hi
  have hlt : Fin.natAdd (n+1) i < Fin.last (n+1+n) := by
    change n+1+i.val < n+1+n
    omega
  rw [Fin.val_add_one_of_lt hlt,Fin.val_natAdd,Fin.val_natAdd,coe_finRotate_of_ne_last hi]
  omega

theorem second_shift_last :
    Fin.natAdd (n+1) (Fin.last n)+1=(0 : Fin (n+1)).castAdd (n+1) := by
  have he : Fin.natAdd (n+1) (Fin.last n)=Fin.last (n+1+n) := by
    apply Fin.ext
    simp
  rw [he,Fin.last_add_one]
  rfl

/-- One negacyclic step on the signed word is precisely one ordinary cyclic
shift of the full doubled signed-vertex sequence. -/
theorem nega_step_extended (w : SignedWord (n+1)) (i : Fin ((n+1)+(n+1))) :
    extendedWord (negaStep w) i=extendedWord w (i+1) := by
  obtain ⟨s,rfl⟩ := finSumFinEquiv.surjective i
  rcases s with j|j
  · rw [finSumFinEquiv_apply_left,extended_first]
    by_cases hj:j=Fin.last n
    · subst j; rw [first_shift_last,extended_second,nega_step_vertex_last]
    · rw [first_shift_away j hj,extended_first,nega_step_vertex_away w j hj]
  · rw [finSumFinEquiv_apply_right,extended_second]
    by_cases hj:j=Fin.last n
    · subst j
      rw [second_shift_last,extended_first,nega_step_vertex_last,flip_vertex_involution]
    · rw [second_shift_away j hj,extended_second,nega_step_vertex_away w j hj]

theorem nega_iterate_extended (w : SignedWord (n+1)) (k : ℕ)
    (i : Fin ((n+1)+(n+1))) :
    extendedWord ((negaStep^[k]) w) i=extendedWord w (i+Fin.ofNat _ k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',nega_step_extended,ih]
    have he : i+1+Fin.ofNat ((n+1)+(n+1)) k=i+Fin.ofNat _ (k+1) := by
      have hc : Fin.ofNat ((n+1)+(n+1)) (k+1)=Fin.ofNat _ k+1 := by
        rw [Fin.ofNat_add]
        have h1 : (1 : Fin ((n+1)+(n+1))).val=1 := by
          change 1 % ((n+1)+(n+1))=1
          exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
      rw [hc]
      abel
    rw [he]

def negaRotate (w : SignedWord (n+1)) (a : Fin ((n+1)+(n+1))) : SignedWord (n+1) :=
  (negaStep^[a.val]) w

theorem nega_rotate_extended (w : SignedWord (n+1)) (a i : Fin ((n+1)+(n+1))) :
    extendedWord (negaRotate w a) i=extendedWord w (i+a) := by
  simp [negaRotate,nega_iterate_extended]

theorem nega_rotate_zero (w : SignedWord (n+1)) : negaRotate w 0=w := by
  apply extended_word_injective
  apply Equiv.ext
  intro i
  rw [nega_rotate_extended,add_zero]

theorem nega_rotate_add (w : SignedWord (n+1)) (a b : Fin ((n+1)+(n+1))) :
    negaRotate (negaRotate w a) b=negaRotate w (a+b) := by
  apply extended_word_injective
  apply Equiv.ext
  intro i
  rw [nega_rotate_extended,nega_rotate_extended,nega_rotate_extended]
  congr 1
  abel

theorem nega_rotate_injective (w : SignedWord (n+1)) :
    Function.Injective (negaRotate w) := by
  intro a b h
  have he:=congrArg (fun v=>extendedWord v 0) h
  simp [nega_rotate_extended] at he
  exact he

theorem nega_iterate_orientation (w : SignedWord (n+1)) (k : ℕ) :
    orientation ((negaStep^[k]) w)=orientation w * ((-1 : ℤˣ)^(n+1))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',nega_step_orientation,ih,mul_assoc]
    rw [show ((-1 : ℤˣ)^(n+1))^(k+1)=((-1 : ℤˣ)^(n+1))^k*((-1 : ℤˣ)^(n+1)) from pow_succ _ _]

theorem nega_rotate_orientation (w : SignedWord (n+1)) (a : Fin ((n+1)+(n+1))) :
    orientation (negaRotate w a)=orientation w*((-1 : ℤˣ)^(n+1))^a.val :=
  nega_iterate_orientation w a.val

def canonical (w : SignedWord (n+1)) : SignedWord (n+1) :=
  negaRotate w ((extendedWord w).symm (0,false))

theorem canonical_first (w : SignedWord (n+1)) : vertex (canonical w) 0=(0,false) := by
  rw [←extended_first]
  change extendedWord (canonical w) 0=(0,false)
  simp [canonical,nega_rotate_extended]

theorem canonical_rotate (w : SignedWord (n+1)) (a : Fin ((n+1)+(n+1))) :
    canonical (negaRotate w a)=canonical w := by
  have he : (extendedWord (negaRotate w a)).symm (0,false)=(extendedWord w).symm (0,false)-a := by
    apply (extendedWord (negaRotate w a)).injective
    simp [nega_rotate_extended,sub_add_cancel]
  rw [canonical,he,nega_rotate_add]
  have hh : a+((extendedWord w).symm (0,false)-a)=(extendedWord w).symm (0,false) := by abel
  rw [hh]
  rfl

theorem rotate_canonical (w : SignedWord (n+1)) :
    negaRotate (canonical w) (-((extendedWord w).symm (0,false)))=w := by
  rw [canonical,nega_rotate_add,add_neg_cancel,nega_rotate_zero]


section Cardinality
abbrev CanonicalWord (n : ℕ) := {w : SignedWord (n+1) // vertex w 0=(0,false)}
abbrev CanonicalSign (n : ℕ) (e : ℤˣ) := {w : CanonicalWord n // orientation w.val=e}

def unsignedFixedEquiv (n : ℕ) : {p : Perm (Fin (n+1)) // p 0=0} ≃ Perm (Fin n) where
  toFun p:=(decomposeFin p.val).2
  invFun p:=⟨decomposeFin.symm (0,p),decomposeFin_symm_apply_zero 0 p⟩
  left_inv p:=by
    apply Subtype.ext
    have he:=decomposeFin.symm_apply_apply p.val
    have h0:=congrArg (fun q : Perm (Fin (n+1))=>q 0) he
    have hfst : (decomposeFin p.val).1=0 := by
      conv at h0 => lhs; rw [←Prod.mk.eta (p := decomposeFin p.val),decomposeFin_symm_apply_zero]
      exact h0.trans p.property
    have hh : decomposeFin p.val=(0,(decomposeFin p.val).2) := Prod.ext hfst rfl
    exact (congrArg decomposeFin.symm hh.symm).trans he
  right_inv p:=congrArg Prod.snd (decomposeFin.apply_symm_apply (0,p))

def phaseFixedEquiv (n : ℕ) : {b : Fin (n+1)→Bool // b 0=false} ≃ (Fin n→Bool) where
  toFun b:=fun i=>b.val i.succ
  invFun b:=⟨Fin.cases false b,by simp⟩
  left_inv b:=by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa using b.property.symm
    · simp
  right_inv b:=by funext i; simp

def canonicalWordEquiv (n : ℕ) : CanonicalWord n ≃ Perm (Fin n) × (Fin n→Bool) :=
  (show CanonicalWord n ≃ ({p : Perm (Fin (n+1)) // p 0=0} ×
      {b : Fin (n+1)→Bool // b 0=false}) from {
    toFun w:= (⟨w.val.1,congrArg Prod.fst w.property⟩,⟨w.val.2,congrArg Prod.snd w.property⟩)
    invFun w:= ⟨(w.1.val,w.2.val),Prod.ext w.1.property w.2.property⟩
    left_inv _:=rfl
    right_inv _:=rfl }).trans (Equiv.prodCongr (unsignedFixedEquiv n) (phaseFixedEquiv n))

theorem canonical_word_card (n : ℕ) :
    Fintype.card (CanonicalWord n)=2^n*n.factorial := by
  rw [Fintype.card_congr (canonicalWordEquiv n)]
  simp [Fintype.card_perm,Nat.mul_comm]

theorem flip_at_involution (w : SignedWord d) (i : Fin d) : flipAt (flipAt w i) i=w := by
  apply Prod.ext
  · rfl
  · funext j
    by_cases h:j=i <;> simp [flipAt,h]

def canonicalFlipEquiv (n : ℕ) (hn : 1≤n) :
    CanonicalSign n (-1) ≃ CanonicalSign n 1 := by
  have hlast : (0 : Fin (n+1))≠Fin.last n := by intro he; have hv:=congrArg Fin.val he; simp at hv; omega
  let f : CanonicalWord n→CanonicalWord n := fun w=>⟨flipAt w.val (Fin.last n),by
    rw [flip_away_vertex _ _ _ hlast]; exact w.property⟩
  have hf : Function.Involutive f := by intro w; apply Subtype.ext; exact flip_at_involution _ _
  refine ⟨fun w=>⟨f w.val,by change orientation (flipAt w.val.val (Fin.last n))=1
                             rw [flip_orientation,w.property]; decide⟩,
    fun w=>⟨f w.val,by change orientation (flipAt w.val.val (Fin.last n))= -1
                       rw [flip_orientation,w.property]⟩,
    fun w=>Subtype.ext (hf w.val),fun w=>Subtype.ext (hf w.val)⟩

def canonicalComplementEquiv (n : ℕ) :
    {w : CanonicalWord n // orientation w.val≠1} ≃ CanonicalSign n (-1) where
  toFun w:=⟨w.val,(Int.units_eq_one_or (orientation w.val.val)).resolve_left w.property⟩
  invFun w:=⟨w.val,by rw [w.property]; decide⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem canonical_sign_card (n : ℕ) (hn : 1≤n) (e : ℤˣ) :
    Fintype.card (CanonicalSign n e)=2^(n-1)*n.factorial := by
  have hc:=Fintype.card_congr (Equiv.sumCompl (fun w : CanonicalWord n=>orientation w.val=1))
  rw [Fintype.card_sum,Fintype.card_congr (canonicalComplementEquiv n),
    Fintype.card_congr (canonicalFlipEquiv n hn),canonical_word_card] at hc
  have he : 2^n*n.factorial=2*(2^(n-1)*n.factorial) := by
    have hh : 2^n=2^(n-1)*2 := by
      conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
    rw [hh]
    ring
  rw [he] at hc
  change Fintype.card (CanonicalSign n 1)+Fintype.card (CanonicalSign n 1)=2*(2^(n-1)*n.factorial) at hc
  rcases Int.units_eq_one_or e with rfl|rfl
  · omega
  · rw [Fintype.card_congr (canonicalFlipEquiv n hn)]
    omega

theorem total_word_card (d : ℕ) : Fintype.card (SignedWord d)=2^d*d.factorial := by
  simp [SignedWord,Fintype.card_perm,Nat.mul_comm]

def signFlipEquiv (n : ℕ) :
    {w : SignedWord (n+1) // orientation w=(-1 : ℤˣ)} ≃
    {w : SignedWord (n+1) // orientation w=(1 : ℤˣ)} where
  toFun w:=⟨flipAt w.val 0,by rw [flip_orientation,w.property]; decide⟩
  invFun w:=⟨flipAt w.val 0,by rw [flip_orientation,w.property]⟩
  left_inv w:=Subtype.ext (flip_at_involution w.val 0)
  right_inv w:=Subtype.ext (flip_at_involution w.val 0)

def signComplementEquiv (n : ℕ) :
    {w : SignedWord (n+1) // orientation w≠1} ≃
      {w : SignedWord (n+1) // orientation w=(-1 : ℤˣ)} where
  toFun w:=⟨w.val,(Int.units_eq_one_or (orientation w.val)).resolve_left w.property⟩
  invFun w:=⟨w.val,by rw [w.property]; decide⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem orientation_word_card (n : ℕ) (e : ℤˣ) :
    Fintype.card {w : SignedWord (n+1) // orientation w=e}=2^n*(n+1).factorial := by
  have hc:=Fintype.card_congr (Equiv.sumCompl (fun w : SignedWord (n+1)=>orientation w=1))
  rw [Fintype.card_sum,Fintype.card_congr (signComplementEquiv n),
    Fintype.card_congr (signFlipEquiv n),total_word_card,pow_succ] at hc
  have he : 2^n*2*(n+1).factorial=2*(2^n*(n+1).factorial) := by ring
  rw [he] at hc
  rcases Int.units_eq_one_or e with rfl|rfl
  · omega
  · rw [Fintype.card_congr (signFlipEquiv n)]
    omega

end Cardinality

end
end D5.S3.Combinatorics.Probability.Topology.CrossPolytopeSignedWord
