/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFairPrefixScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFairPrefixScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Scan the unary vertex header while consuming up to two fair bits for each vertex. Keep the face file and weights in separate registers and bound every path, including short random words and unterminated headers. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFairWordTrial

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFairPrefixScan
open Complexity StackProgram
open StackMachine (Registers set)
set_option autoImplicit false

/-- The first seven registers form the face-checker workspace. Register seven holds coins and eight the directory. -/
def bank (faces acc header coins weights : Word) : Registers 8 :=
  ![faces,acc,header,[],[],[],[],coins,weights]

def reader : Program 8 (Fin 9) where
  start := 0
  code q := match q with
    | 0 => .pop 2 8 7 1
    | 1 => .pop 7 0 2 3
    | 2 => .push 1 false 4
    | 3 => .push 1 true 4
    | 4 => .pop 7 0 5 6
    | 5 => .push 1 false 0
    | 6 => .push 1 true 0
    | 7 => .halt true
    | _ => .halt false

private theorem top (f a h r w x : Word) : set (bank f a h r w) 2 x=bank f a x r w := by
  funext j; fin_cases j <;> rfl
private theorem rand (f a h r w x : Word) : set (bank f a h r w) 7 x=bank f a h x w := by
  funext j; fin_cases j <;> rfl
private theorem save (f a h r w x : Word) : set (bank f a h r w) 1 x=bank f x h r w := by
  funext j; fin_cases j <;> rfl

private theorem consuming (v : ℕ) (f a h r w : Word) {t : ℕ} {out : Bool × Registers 8}
    (rest : Exec reader 0 (bank f ((r.take (2*v)).reverse++a) h (r.drop (2*v)) w) t out) :
    ∃ u,u≤5*v ∧ Exec reader 0 (bank f a (List.replicate v true++h) r w) (t+u) out := by
  induction v generalizing r a with
  | zero => exact ⟨0,by omega,by simpa using rest⟩
  | succ v ih =>
    let rem := List.replicate v true++h
    have head : step reader 0 (bank f a (List.replicate (v+1) true++h) r w)=.inr (1,bank f a rem r w) := by
      rw [List.replicate_succ]; exact congrArg (fun s => Sum.inr ((1:Fin 9),s)) (top _ _ _ _ _ _)
    have sz : 2*(v+1)=2*v+2 := by omega
    rw [sz] at rest
    cases r with
    | nil =>
      obtain ⟨u,hu,tail⟩ := ih a [] (by simpa using rest)
      exact ⟨u+2,by omega,by simpa only [Nat.add_assoc] using (Exec.next head (Exec.next (congrArg (fun s => Sum.inr ((0:Fin 9),s)) (rand f a rem [] w [])) tail))⟩
    | cons b xs =>
      have take₁ : step reader 1 (bank f a rem (b::xs) w)=.inr (if b then 3 else 2,bank f a rem xs w) := by
        cases b <;> exact congrArg (fun s => Sum.inr (_,s)) (rand _ _ _ _ _ _)
      have save₁ : step reader (if b then 3 else 2) (bank f a rem xs w)=.inr (4,bank f (b::a) rem xs w) := by
        cases b <;> exact congrArg (fun s => Sum.inr (_,s)) (save _ _ _ _ _ _)
      cases xs with
      | nil =>
        obtain ⟨u,hu,tail⟩ := ih (b::a) [] (by simpa using rest)
        exact ⟨u+4,by omega,by simpa only [Nat.add_assoc] using Exec.next head (.next take₁ (.next save₁
          (.next (congrArg (fun s => Sum.inr ((0:Fin 9),s)) (rand f (b::a) rem [] w [])) tail)))⟩
      | cons c xs =>
        obtain ⟨u,hu,tail⟩ := ih (c::b::a) xs (by simpa [List.append_assoc] using rest)
        have take₂ : step reader 4 (bank f (b::a) rem (c::xs) w)=.inr (if c then 6 else 5,bank f (b::a) rem xs w) := by
          cases c <;> exact congrArg (fun s => Sum.inr (_,s)) (rand _ _ _ _ _ _)
        have save₂ : step reader (if c then 6 else 5) (bank f (b::a) rem xs w)=.inr (0,bank f (c::b::a) rem xs w) := by
          cases c <;> exact congrArg (fun s => Sum.inr (_,s)) (save _ _ _ _ _ _)
        exact ⟨u+5,by omega,by simpa only [Nat.add_assoc] using (Exec.next head (.next take₁ (.next save₁ (.next take₂ (.next save₂ tail)))))⟩

theorem runs (f r w : Word) :
    ∃ u R,u≤5*f.length+2 ∧ Exec reader reader.start (bank f [] f r w) u ((SAT.readNat f).isSome,R) ∧
      ∀ v h,SAT.readNat f=some (v,h) →
        R=bank f (r.take (2*v)).reverse h (r.drop (2*v)) w := by
  cases parse : SAT.readNat f with
  | none =>
    let a := (r.take (2*f.length)).reverse
    let q := r.drop (2*f.length)
    have last : Exec reader 0 (bank f (a++[]) [] q w) 2 (false,bank f a [] q w) := by
      simp only [List.append_nil]
      exact .next (congrArg (fun s => Sum.inr ((8:Fin 9),s)) (top _ _ _ _ _ _)) (.halt rfl)
    obtain ⟨u,hu,run⟩ := consuming f.length f [] [] r w last
    rw [List.append_nil,←StackParse.readNat_none_eq parse] at run
    exact ⟨_,_,by omega,run,by simp⟩
  | some p =>
    obtain ⟨v,h⟩ := p
    let a := (r.take (2*v)).reverse
    let q := r.drop (2*v)
    have last : Exec reader 0 (bank f (a++[]) (false::h) q w) 2 (true,bank f a h q w) := by
      simp only [List.append_nil]
      exact .next (congrArg (fun s => Sum.inr ((7:Fin 9),s)) (top _ _ _ _ _ _)) (.halt rfl)
    obtain ⟨u,hu,run⟩ := consuming v f [] (false::h) r w last
    have unary (n : ℕ) : SAT.writeNat n=List.replicate n true++[false] := by
      induction n with
      | zero => rfl
      | succ n ih => simp [SAT.writeNat,ih,List.replicate_succ]
    have form := SAT.readNat_eq_some parse
    rw [unary,List.append_assoc] at form
    change f=List.replicate v true++false::h at form
    rw [←form] at run
    have len := congrArg List.length form
    simp only [List.length_append,List.length_replicate,List.length_cons] at len
    exact ⟨_,_,by omega,run,by intro x y eq; obtain ⟨rfl,rfl⟩ := Option.some.inj eq; rfl⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFairPrefixScan
