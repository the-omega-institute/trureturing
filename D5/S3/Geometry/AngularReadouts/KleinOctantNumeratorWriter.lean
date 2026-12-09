/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantNumeratorWriter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantNumeratorWriter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A counted seven-stack writer serializes physical certificate bits into the delimited numerals of the fixed residue machine and leaves the auxiliary cells out of its output. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPinnedVerifier
import D5.S0.Computability.BinaryMachine.StackPower

namespace D5.S3.Geometry.AngularReadouts.KleinOctantNumeratorWriter
set_option autoImplicit false

open Complexity StackProgram
open StackMachine (Registers set)
open KleinOctantPermissionReader KleinOctantNumeratorTape

private abbrev unary (n : ℕ) := List.replicate n true

/-- Total semantics on short certificates. The independent framing test rejects short inputs. -/
def field : ℕ → Word → Word
  | 0,_ => []
  | n+1,xs => false :: xs.headD false :: field n xs.tail

def stream : ℕ → ℕ → Word → Word
  | 0,_,_ => []
  | n+1,b,xs => field b xs ++ true :: stream n b (xs.drop b)

theorem field_length (b : ℕ) (xs : Word) : (field b xs).length=2*b := by
  induction b generalizing xs with
  | zero => rfl
  | succ b ih => simp [field,ih]; omega

theorem stream_length (n b : ℕ) (xs : Word) : (stream n b xs).length=n*(2*b+1) := by
  induction n generalizing xs with
  | zero => simp [stream]
  | succ n ih => simp [stream,field_length,ih,Nat.succ_mul]; omega

private theorem field_append (xs rest : Word) :
    field xs.length (xs++rest)=xs.flatMap (fun v => [false,v]) := by
  induction xs <;> simp_all [field]

private theorem of_words (ws : List Word) (b : ℕ) (same : ∀ x∈ws, x.length=b) (rest : Word) :
    stream ws.length b (ws.flatten++rest)=ws.flatMap numeral := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons,List.append_assoc,List.length_cons,stream,
      ←same x (by simp),field_append,List.drop_left,same x (by simp),
      ih (fun v h => same v (by simp [h]))]
    simp [numeral]

theorem physical_stream (a : KleinOctantBinaryGrid.File) (w : KleinOctantPinQueries.Witness a) :
    stream ((a.first+1)*107) a.second (certificate w)=input w := by
  have cnt : (words w).length=(a.first+1)*107 := by
    simp only [words,List.length_flatMap,List.length_ofFn,List.map_const',List.length_finRange,List.sum_replicate_nat]
  rw [certificate,physical_numerators,←cnt]
  apply of_words
  intro x mem
  obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hit
  exact List.length_ofFn

def state (file cert : Word) (b cells : ℕ) (out : Word) (left : ℕ) : Registers 6 :=
  ![file,cert,unary b,unary cells,out,unary left,[]]

private theorem set1 (file cert cert' : Word) (b cells : ℕ) (out : Word) (left : ℕ) :
    set (state file cert b cells out left) 1 cert'=state file cert' b cells out left := by
  funext j; fin_cases j <;> rfl
theorem set3 (file cert : Word) (b cells cells' : ℕ) (out : Word) (left : ℕ) :
    set (state file cert b cells out left) 3 (unary cells')=state file cert b cells' out left := by
  funext j; fin_cases j <;> rfl
private theorem set4 (file cert : Word) (b cells : ℕ) (out out' : Word) (left : ℕ) :
    set (state file cert b cells out left) 4 out'=state file cert b cells out' left := by
  funext j; fin_cases j <;> rfl
private theorem set5 (file cert : Word) (b cells : ℕ) (out : Word) (left left' : ℕ) :
    set (state file cert b cells out left) 5 (unary left')=state file cert b cells out left' := by
  funext j; fin_cases j <;> rfl

private def digit : Program 6 (Fin 6) where
  start := 0
  code q := if q=0 then .pop 1 1 1 2 else if q=1 then .push 4 false 3 else if q=2 then .push 4 false 4
    else if q=3 then .push 4 false 5 else if q=4 then .push 4 true 5 else .halt true

private theorem write_digit (file xs : Word) (b cells : ℕ) (out : Word) (left : ℕ) :
    Exec digit digit.start (state file xs b cells out left) 4
      (true,state file xs.tail b cells (xs.headD false::false::out) left) := by
  have pop : step digit digit.start (state file xs b cells out left)=
      .inr (if xs.headD false then 2 else 1,state file xs.tail b cells out left) := by
    cases xs with
    | nil => exact congrArg (fun r => Sum.inr (_,r)) (set1 ..)
    | cons v vs => cases v <;> exact congrArg (fun r => Sum.inr (_,r)) (set1 ..)
  apply Exec.next pop
  cases h : xs.headD false <;>
    exact .next (congrArg (fun r => Sum.inr (_,r)) (set4 _ _ _ _ _ (false::out) _))
      (.next (congrArg (fun r => Sum.inr ((5 : Fin 6),r)) (set4 ..)) (.halt rfl))

private def digitsLoop := whileCounter (k:=6) 5 digit

private theorem write_field (file xs : Word) (b cells n : ℕ) (out : Word) :
    Exec digitsLoop digitsLoop.start (state file xs b cells out n) (5*n+2)
      (true,state file (xs.drop n) b cells ((field n xs).reverse++out) 0) := by
  induction n generalizing xs out with
  | zero => exact exec_whileCounter_done 5 digit _ rfl
  | succ n ih =>
    have e := exec_whileCounter_next (k:=6) 5 digit (r:=state file xs b cells out (n+1))
      (b:=true) (tail:=unary n) (by apply List.replicate_succ)
      (by rw [set5]; exact write_digit file xs b cells out n)
      (ih xs.tail (xs.headD false::false::out))
    simpa only [digitsLoop,whileCounter,field,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,
      List.drop_tail,show 5*(n+1)+2=4+(5*n+2)+1 by omega] using e

private def numeralProgram := seq (StackWords.copy (k:=6) 2 5 6) (seq digitsLoop (push 4 true))
private def numbers := whileCounter (k:=6) 3 numeralProgram

private theorem write_numeral (file xs : Word) (b cells : ℕ) (out : Word) :
    Exec numeralProgram numeralProgram.start (state file xs b cells out 0) (10*b+10)
      (true,state file (xs.drop b) b cells (true::((field b xs).reverse++out)) 0) := by
  have copy := StackWords.exec_copy (k:=6) 2 5 6 (by decide) (by decide) (by decide)
    (state file xs b cells out 0) rfl
  change Exec _ _ _ (0+5*(unary b).length+6) (true,set _ 5 (unary b)) at copy
  rw [set5,List.length_replicate] at copy
  have bitRun := write_field file xs b cells b out
  have finish := exec_push (k:=6) 4 true (state file (xs.drop b) b cells ((field b xs).reverse++out) 0)
  rw [set4] at finish
  have e := exec_seq _ _ copy (exec_seq _ _ bitRun finish)
  rwa [show 0+5*b+6+(5*b+2+2)=10*b+10 by omega] at e

private theorem write_numbers (file xs : Word) (b n : ℕ) (out : Word) :
    Exec numbers numbers.start (state file xs b n out 0) (n*(10*b+11)+2)
      (true,state file (xs.drop (n*b)) b 0 ((stream n b xs).reverse++out) 0) := by
  induction n generalizing xs out with
  | zero =>
    simpa only [numbers,whileCounter,Nat.zero_mul,Nat.zero_add,List.drop_zero,stream,List.reverse_nil,List.nil_append] using
      exec_whileCounter_done 3 numeralProgram (state file xs b 0 out 0) rfl
  | succ n ih =>
    have e := exec_whileCounter_next (k:=6) 3 numeralProgram (r:=state file xs b (n+1) out 0)
      (b:=true) (tail:=unary n) (by apply List.replicate_succ)
      (by rw [set3]; exact write_numeral file xs b n out)
      (ih (xs.drop b) (true::((field b xs).reverse++out)))
    have ticks : (n+1)*(10*b+11)+2=10*b+10+(n*(10*b+11)+2)+1 := by ring
    rw [ticks,stream,List.reverse_append,List.reverse_cons,List.append_assoc,List.append_assoc,List.singleton_append,
      show (n+1)*b=n*b+b by ring]
    simpa only [numbers,whileCounter,List.drop_drop,Nat.add_comm b (n*b),List.cons_append] using e

def writer := seq numbers (seq (StackWords.clear 0) (StackWords.transfer (k:=6) 4 0))
def encoding := (Encoding.bool.sum (StackWords.copyMapEncoding.sum
  ((Encoding.bool.sum (Encoding.fin 5)).sum Encoding.bool))).sum (Encoding.bool.sum (Encoding.fin 3))

def ticks (len b n : ℕ) := n*(10*b+11)+2+(len+2+(2*(n*(2*b+1))+2))

theorem writer_run (file cert : Word) (b n : ℕ) :
    ∃ out, Exec writer writer.start (state file cert b n [] 0) (ticks file.length b n) (true,out) ∧
      out 0=stream n b cert := by
  have e := write_numbers file cert b n []
  rw [List.append_nil] at e
  let r := state file (cert.drop (n*b)) b 0 (stream n b cert).reverse 0
  have clear := StackWords.exec_clear (k:=6) 0 r
  let s := set r 0 []
  have transfer := StackWords.exec_transfer (k:=6) 4 0 (by decide) s
  have done := exec_seq _ _ e (exec_seq _ _ clear transfer)
  have hout : (s 4).reverse++(s 0)=stream n b cert := by
    change (stream n b cert).reverse.reverse++[]=_
    simp
  refine ⟨set (set s 4 []) 0 ((s 4).reverse++s 0),?_,by simpa using hout⟩
  have len : (s 4).length=n*(2*b+1) := by change (stream n b cert).reverse.length=_; simp [stream_length]
  change Exec _ _ _ (n*(10*b+11)+2+(file.length+2+(2*(s 4).length+2))) _ at done
  rwa [len] at done


end D5.S3.Geometry.AngularReadouts.KleinOctantNumeratorWriter
