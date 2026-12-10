/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSignedBranchScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSignedBranchScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Read two axis bits and three unary weight fields per vertex. The finite control keeps only a saturated field length and a running sign. Count the primitive stack instructions used to scan a complete directory. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedFaceMajority
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceNP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchScan
open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantSATFirstTruePairReadout (value)
set_option autoImplicit false

/-- Zero, positive, and negative, in that order. -/
abbrev Sign := Fin 3

def signedValue (s : Sign) : ℚ := if s=0 then 0 else if s=1 then 1 else -1
def clip (n : ℕ) : Fin 4 := ⟨min n 3,by omega⟩
def update (s : Sign) (k : Fin 4) : Sign :=
  if k=0 then 0 else if k=2 then (if s=0 then 0 else if s=1 then 2 else 1) else s

theorem update_value (s : Sign) (n : ℕ) :
    signedValue (update s (clip n))=signedValue s * value (fun _ _ => 1) n := by
  rcases n with _|⟨_|⟨_|n⟩⟩ <;> fin_cases s <;> simp [signedValue,update,clip,value]

def bits (j : Fin 4) : Word := ![[false,false],[false,true],[true,false],[true,true]] j
def digit (a b : Bool) : Fin 4 := if a then (if b then 3 else 2) else (if b then 1 else 0)
def vote (s : Sign) (tie : Bool) := if s=0 then tie else decide (s=1)

abbrev Label := Sign ⊕ (Sign × Bool) ⊕ (Sign × Fin 4 × Fin 3 × Fin 4) ⊕ Sign ⊕ Bool
def first (s : Sign) : Label := .inl s
def second (s : Sign) (b : Bool) : Label := .inr (.inl (s,b))
def field (s : Sign) (j : Fin 4) (c : Fin 3) (k : Fin 4) : Label := .inr (.inr (.inl (s,j,c,k)))
def eof (s : Sign) : Label := .inr (.inr (.inr (.inl s)))
def stop (b : Bool) : Label := .inr (.inr (.inr (.inr b)))

def afterField (s : Sign) (j : Fin 4) (c : Fin 3) (k : Fin 4) : Label :=
  let next := if j.val=c.val then update s k else s
  match c with
  | 0 => field next j 1 0
  | 1 => field next j 2 0
  | _ => first next

def program (tie : Bool) : Program 1 Label where
  start := first 1
  code q := match q with
    | .inl s => .pop 0 (eof s) (second s false) (second s true)
    | .inr (.inl (s,b)) => .pop 0 (stop tie)
        (field s (digit b false) 0 0)
        (field (if b then 0 else s) (digit b true) 0 0)
    | .inr (.inr (.inl (s,j,c,k))) => .pop 1 (stop tie) (afterField s j c k)
        (field s j c (clip (k.val+1)))
    | .inr (.inr (.inr (.inl s))) => .pop 1 (stop (vote s tie)) (stop tie) (stop tie)
    | .inr (.inr (.inr (.inr b))) => .halt b

def encoding : Encoding Label :=
  let sign := Encoding.fin 2
  let digits := Encoding.fin 3
  sign.sum ((sign.prod Encoding.bool).sum
    ((sign.prod (digits.prod (sign.prod digits))).sum (sign.sum Encoding.bool)))

def state (cs ws : Word) : Registers 1 := fun i => if i=0 then cs else ws
private theorem cert_set (cs ws x : Word) : set (state cs ws) 0 x=state x ws := by
  funext i; fin_cases i <;> rfl
private theorem dir_set (cs ws x : Word) : set (state cs ws) 1 x=state cs x := by
  funext i; fin_cases i <;> rfl

theorem read_field (tie : Bool) (s : Sign) (j : Fin 4) (c : Fin 3) (n k : ℕ)
    (cs rest : Word) {t : ℕ} {out : Bool × Registers 1}
    (tail : Exec (program tie) (afterField s j c (clip (k+n))) (state cs rest) t out) :
    Exec (program tie) (field s j c (clip k)) (state cs (SAT.writeNat n++rest)) (t+n+1) out := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.add_zero] at *
    exact .next (congrArg (fun r => Sum.inr (afterField s j c (clip k),r)) (dir_set cs _ rest)) tail
  | succ n ih =>
    have hk : clip ((clip k).val+1)=clip (k+1) := by
      apply Fin.ext; change min (min k 3+1) 3=min (k+1) 3; omega
    have step₁ : step (program tie) (field s j c (clip k))
        (state cs (SAT.writeNat (n+1)++rest))=.inr (field s j c (clip (k+1)),state cs (SAT.writeNat n++rest)) := by
      rw [←hk]
      exact congrArg (fun r => Sum.inr (_,r)) (dir_set cs _ _)
    rw [show k+(n+1)=k+1+n by omega] at tail
    exact .next step₁ (ih (k+1) tail)

abbrev Row := Fin 3 → ℕ
def rowBits (r : Row) := SAT.writeNat (r 0) ++ (SAT.writeNat (r 1) ++ SAT.writeNat (r 2))
def selected (s : Sign) (j : Fin 4) (r : Row) : Sign :=
  if h : j.val<3 then update s (clip (r ⟨j.val,h⟩)) else 0

theorem read_digit (tie : Bool) (s : Sign) (j : Fin 4) (cs ws : Word)
    {t : ℕ} {out : Bool × Registers 1}
    (rest : Exec (program tie) (field (if j=3 then 0 else s) j 0 0) (state cs ws) t out) :
    Exec (program tie) (first s) (state (bits j++cs) ws) (t+2) out := by
  fin_cases j <;>
    exact .next (congrArg (fun x => Sum.inr (_,x)) (cert_set _ ws _))
      (.next (congrArg (fun x => Sum.inr (_,x)) (cert_set _ ws cs)) rest)

theorem one_row (tie : Bool) (s : Sign) (j : Fin 4) (r : Row)
    (cs ws : Word) {t : ℕ} {out : Bool × Registers 1}
    (tail : Exec (program tie) (first (selected s j r)) (state cs ws) t out) :
    Exec (program tie) (first s) (state (bits j++cs) (rowBits r++ws))
      (t+(rowBits r).length+2) out := by
  let init := if j=3 then (0 : Sign) else s
  let s₁ := if j.val=0 then update init (clip (r 0)) else init
  let s₂ := if j.val=1 then update s₁ (clip (r 1)) else s₁
  have last : afterField s₂ j 2 (clip (0+r 2))=first (selected s j r) := by
    fin_cases j <;> simp [afterField,selected,s₂,s₁,init]
  rw [←last] at tail
  have two := read_field tie s₂ j 2 (r 2) 0 cs ws tail
  have middle : afterField s₁ j 1 (clip (0+r 1))=field s₂ j 2 (clip 0) := by
    simp only [Nat.zero_add]
    fin_cases j <;> rfl
  rw [←middle] at two
  have one := read_field tie s₁ j 1 (r 1) 0 cs _ two
  have left : afterField init j 0 (clip (0+r 0))=field s₁ j 1 (clip 0) := by
    simp only [Nat.zero_add]
    fin_cases j <;> rfl
  rw [←left] at one
  have zero := read_field tie init j 0 (r 0) 0 cs _ one
  let ws' := rowBits r++ws
  have form : SAT.writeNat (r 0)++(SAT.writeNat (r 1)++(SAT.writeNat (r 2)++ws))=ws' := by
    simp only [ws',rowBits,List.append_assoc]
  rw [form] at zero
  have cost : t+(rowBits r).length+2= t+r 2+1+r 1+1+r 0+1+1+1 := by
    simp only [rowBits,List.length_append,SATBounds.writeNat_length]; omega
  rw [cost]
  exact read_digit tie s j cs ws' zero

def result (s : Sign) : List (Fin 4 × Row) → Sign
  | [] => s
  | (j,r)::rows => result (selected s j r) rows

theorem scan_rows (tie : Bool) (s : Sign) (rows : List (Fin 4 × Row)) :
    let cs := rows.flatMap (bits ∘ Prod.fst)
    let ws := rows.flatMap (rowBits ∘ Prod.snd)
    Exec (program tie) (first s) (state cs ws) (2*rows.length+ws.length+3)
      (vote (result s rows) tie,state [] []) := by
  induction rows generalizing s with
  | nil =>
    exact .next (congrArg (fun r => Sum.inr (eof s,r)) (cert_set [] [] []))
      (.next (congrArg (fun r => Sum.inr (stop (vote s tie),r)) (dir_set [] [] [])) (.halt rfl))
  | cons h rows ih =>
    obtain ⟨j,r⟩ := h
    have run := one_row tie s j r _ _ (ih (selected s j r))
    simpa only [List.flatMap_cons,Function.comp_apply,List.length_cons,List.length_append,result,
      Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATSignedBranchScan
