/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisEdgeSweep
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisEdgeSweep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Iterate the checked raw edge writer, replenish its vertex counter and require exact exhaustion of the declared rows and file payload. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeRowWriter
import D5.S0.Computability.BinaryMachine.StackCompare

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeSweep
open Complexity StackProgram KleinOctantSATAxisGraphWriter
open KleinOctantSATAxisCycleWriter (unary)
open StackMachine (Registers set)
set_option autoImplicit false

def state (w out : Word) (k x y z n v : ℕ) : Registers 8 :=
  KleinOctantSATAxisEdgeRowWriter.state w out k x y z (fun j => if j=6 then unary n else unary v)

def body := seq (StackWords.copy (k:=8) 7 8 2) KleinOctantSATAxisEdgeRowWriter.writer
def loop := whileCounter 6 body
def writer := seq loop (StackCompare.check (k:=8) 0 2)
def encoding := (Encoding.bool.sum (StackWords.copyMapEncoding.sum KleinOctantSATAxisEdgeRowWriter.encoding)).sum (Encoding.fin 3)

private theorem reload (w out : Word) (k x y z n v : ℕ) :
    Exec (StackWords.copy (k:=8) 7 8 2) (.inl false) (state w out k x y z n v)
      (z+5*v+6) (true,state w out k x y v n v) := by
  have e := StackWords.exec_copy (k:=8) 7 8 2 (by decide) (by decide) (by decide) (state w out k x y z n v) rfl
  have update : set (state w out k x y z n v) 8 (state w out k x y z n v 7)=state w out k x y v n v := by
    funext q; fin_cases q <;> rfl
  rw [show ((state w out k x y z n v) 8).length=z from List.length_replicate,
    show ((state w out k x y z n v) 7).length=v from List.length_replicate,update] at e
  exact e

private def pair (w : Word) : Option (ℕ × ℕ × Word) := do
  let (a,s) ← SAT.readNat w
  let (b,t) ← SAT.readNat s
  return (a,b,t)

private theorem pair_some (a b : ℕ) (t : Word) :
    pair (SAT.writeNat a++(SAT.writeNat b++t))=some (a,b,t) := by simp [pair]

private theorem row_spec (w out : Word) (k x y z n v B : ℕ)
    (hw : w.length≤B) (hk : k≤B) (hx : x≤B) (hy : y≤B) (hz : z≤B) (hv : v≤B) :
    ∃ t result, t≤30*B+36 ∧ Exec body body.start (state w out k x y z n v) t result ∧
      match pair w with
      | none => result.1=false
      | some (a,b,rest) =>
        if a<v ∧ b<v ∧ a≠b then ∃ x' y' z', x'≤B ∧ y'≤B ∧ z'≤B ∧
          result=(true,state rest ((triple a b k).reverse++out) (k+1) x' y' z' n v)
        else result.1=false := by
  have copy := reload w out k x y z n v
  let frame : Registers 8 := fun j => if j=6 then unary n else unary v
  cases h₁ : SAT.readNat w with
  | none =>
    have words := StackParse.readNat_none_eq h₁
    have e := KleinOctantSATAxisEdgeRowWriter.first_truncated w.length x y k v out frame
    change Exec _ _ (state (List.replicate w.length true) out k x y v n v) _ _ at e
    rw [← words] at e
    exact ⟨_,_,by omega,exec_seq _ _ copy e,by simp [pair,h₁]⟩
  | some p =>
    obtain ⟨a,s⟩ := p
    have words := SAT.readNat_eq_some h₁
    have lengths := congrArg List.length words
    simp only [List.length_append,SATBounds.writeNat_length] at lengths
    cases h₂ : SAT.readNat s with
    | none =>
      have tail := StackParse.readNat_none_eq h₂
      have e := KleinOctantSATAxisEdgeRowWriter.second_truncated a s.length x y k v out frame
      change Exec _ _ (state (SAT.writeNat a++List.replicate s.length true) out k x y v n v) _ _ at e
      rw [← tail,← words] at e
      exact ⟨_,_,by omega,exec_seq _ _ copy e,by simp [pair,h₁,h₂]⟩
    | some p =>
      obtain ⟨b,rest⟩ := p
      have tail := SAT.readNat_eq_some h₂
      have lengths' := congrArg List.length tail
      simp only [List.length_append,SATBounds.writeNat_length] at lengths'
      obtain ⟨t,c,d,f,ht,hc,hd,hf,e⟩ := KleinOctantSATAxisEdgeRowWriter.row_run a b v k x y rest out frame
      change Exec _ _ (state (SAT.writeNat a++(SAT.writeNat b++rest)) out k x y v n v) _ _ at e
      rw [← tail,← words] at e
      refine ⟨_,_,by omega,exec_seq _ _ copy e,?_⟩
      by_cases ok : a<v ∧ b<v ∧ a≠b
      · have hp : pair w=some (a,b,rest) := by rw [words,tail]; exact pair_some ..
        rw [hp]
        simp only [ite_eq_left ok,decide_eq_true ok]
        exact ⟨c,d,f,by omega,by omega,by omega,rfl⟩
      · simp [pair,h₁,h₂,ok]

private def collect (v : ℕ) : ℕ → ℕ → Word → Option (Word × Word)
  | 0,_,w => some ([],w)
  | n+1,k,w => do
    let (a,b,rest) ← pair w
    if a<v ∧ b<v ∧ a≠b then
      let (bits,tail) ← collect v n (k+1) rest
      return (triple a b k++bits,tail)
    else none

private def agrees (v n k : ℕ) (w out : Word) (result : Bool × Registers 8) : Prop :=
  match collect v n k w with
  | none => result.1=false
  | some (bits,tail) => ∃ x y z, result=(true,state tail (bits.reverse++out) (k+n) x y z 0 v)

private theorem pair_tail {w : Word} {a b : ℕ} {rest : Word} (h : pair w=some (a,b,rest)) :
    rest.length≤w.length := by
  obtain ⟨⟨a',s⟩,h₁,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b',t⟩,h₂,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [SAT.readNat_eq_some h₁,SAT.readNat_eq_some h₂,List.length_append,List.length_append]
  omega

private theorem loop_run (v n B k x y z : ℕ) (w out : Word) (hw : w.length≤B)
    (hk : k+n≤B) (hx : x≤B) (hy : y≤B) (hz : z≤B) (hv : v≤B) :
    ∃ t result, t≤n*(30*B+37)+2 ∧ Exec loop loop.start (state w out k x y z n v) t result ∧
      agrees v n k w out result := by
  induction n generalizing k x y z w out with
  | zero =>
    refine ⟨2,_,by simp,exec_whileCounter_done 6 body _ rfl,?_⟩
    exact ⟨x,y,z,by simp⟩
  | succ n ih =>
    have count : state w out k x y z (n+1) v 6=true::unary n := List.replicate_succ ..
    have pop : set (state w out k x y z (n+1) v) 6 (unary n)=state w out k x y z n v := by
      funext j; fin_cases j <;> rfl
    obtain ⟨t,⟨b,rs⟩,ht,run,spec⟩ := row_spec w out k x y z n v B hw (by omega) hx hy hz hv
    rw [← pop] at run
    have failure (hf : b=false) (no : collect v (n+1) k w=none) :
        ∃ t result, t≤(n+1)*(30*B+37)+2 ∧ Exec loop loop.start (state w out k x y z (n+1) v) t result ∧
          agrees v (n+1) k w out result := by
      subst b
      refine ⟨t+1,_,?_,exec_whileCounter_failure 6 body count run,by simp [agrees,no]⟩
      rw [Nat.add_mul]; omega
    cases h : pair w with
    | none => exact failure (by simpa only [h] using spec) (by simp [collect,h])
    | some parsed =>
      obtain ⟨a,b',tail⟩ := parsed
      by_cases ok : a<v ∧ b'<v ∧ a≠b'
      · simp only [h,ite_eq_left ok] at spec
        obtain ⟨xx,yy,zz,hx',hy',hz',eq⟩ := spec
        cases eq
        obtain ⟨s,res,hs,rest,match'⟩ := ih (k+1) xx yy zz tail ((triple a b' k).reverse++out)
          ((pair_tail h).trans hw) (by omega) hx' hy' hz'
        refine ⟨t+s+1,res,?_,exec_whileCounter_next 6 body count run rest,?_⟩
        · rw [Nat.add_mul]; omega
        · cases ch : collect v n (k+1) tail with
          | none => simpa [agrees,collect,h,ok,ch] using (show res.1=false by simpa [agrees,ch] using match')
          | some p =>
            obtain ⟨bits,u⟩ := p
            simpa [agrees,collect,h,ok,ch,List.reverse_append,List.append_assoc,show k+1+n=k+(n+1) by omega]
              using (show ∃ xx yy zz, res=(true,state u (bits.reverse++((triple a b' k).reverse++out))
                (k+1+n) xx yy zz 0 v) by simpa only [agrees,ch] using match')
      · exact failure (by simpa only [h,ite_eq_right ok] using spec) (by simp [collect,h,ok])

private def finished (p : Option (Word × Word)) : Option Word := do
  let (bits,rest) ← p
  if rest.isEmpty then some bits else none

private theorem collect_edges (v n k : ℕ) (w : Word) : finished (collect v n k w)=edges v n k w := by
  induction n generalizing k w with
  | zero => simp [collect,edges,finished]
  | succ n ih =>
    cases h : SAT.readNat w with
    | none => simp [collect,pair,edges,h,finished]
    | some p =>
      obtain ⟨a,s⟩ := p
      cases h' : SAT.readNat s with
      | none => simp [collect,pair,edges,h,h',finished]
      | some p =>
        obtain ⟨b,t⟩ := p
        by_cases ok : a<v ∧ b<v ∧ a≠b
        · have sub := (ih (k+1) t).symm
          cases hc : collect v n (k+1) t with
          | none => simp [collect,pair,edges,h,h',ok,sub,hc,finished]
          | some p =>
            obtain ⟨bits,rest⟩ := p
            cases rest <;> simp [collect,pair,edges,h,h',ok,sub,hc,finished]
        · simp [collect,pair,edges,h,h',finished,ok]

private theorem eof (tail out : Word) (k x y z v : ℕ) :
    ∃ t r, t≤3 ∧ Exec (StackCompare.check (k:=8) 0 2) (StackCompare.check (k:=8) 0 2).start
      (state tail out k x y z 0 v) t (tail.isEmpty,r) ∧ (tail=[] → r=state tail out k x y z 0 v) := by
  cases tail with
  | nil =>
    let r := state [] out k x y z 0 v
    have same : set r 0 []=r := StackWords.set_unchanged r 0
    refine ⟨2,r,by decide,?_,by intros; rfl⟩
    exact .next (q':=2) (r':=r) (by change Sum.inr (_,set r 0 [])=_; rw [same]; rfl) (.halt rfl)
  | cons b rest =>
    let r := state (b::rest) out k x y z 0 v
    let r₁ := set r 0 rest
    let r₂ := set r₁ 2 []
    refine ⟨3,r₂,le_rfl,?_,by simp⟩
    apply Exec.next (q':=1) (r':=r₁)
    · cases b <;> rfl
    · exact .next (q':=3) (r':=r₂) rfl (.halt rfl)

/-- The time bound holds on arbitrary payloads, including early failures and extra tail bits. -/
theorem sweep_run (v n B k x y z : ℕ) (w out : Word) (hw : w.length≤B)
    (hk : k+n≤B) (hx : x≤B) (hy : y≤B) (hz : z≤B) (hv : v≤B) :
    ∃ t result, t≤n*(30*B+37)+5 ∧ Exec writer writer.start (state w out k x y z n v) t result ∧
      match edges v n k w with
      | none => result.1=false
      | some bits => ∃ c d f, result=(true,state [] (bits.reverse++out) (k+n) c d f 0 v) := by
  obtain ⟨t,⟨ok,rs⟩,ht,run,spec⟩ := loop_run v n B k x y z w out hw hk hx hy hz hv
  rw [← collect_edges v n k w]
  cases hc : collect v n k w with
  | none =>
    have no : ok=false := by simpa [agrees,hc] using spec
    subst ok
    exact ⟨t,_,by omega,exec_seq_failure _ _ run,rfl⟩
  | some p =>
    obtain ⟨bits,tail⟩ := p
    obtain ⟨c,d,f,eq⟩ := (show ∃ c d f, (ok,rs)=(true,state tail (bits.reverse++out) (k+n) c d f 0 v)
      by simpa only [agrees,hc] using spec)
    cases eq
    obtain ⟨s,r,hs,done,frame⟩ := eof tail (bits.reverse++out) (k+n) c d f v
    refine ⟨t+s,_,by omega,exec_seq _ _ run done,?_⟩
    cases tail with
    | nil => exact ⟨c,d,f,by rw [frame rfl]; rfl⟩
    | cons b rest => rfl

/-- Start the old-edge section with the first fresh index at three times the vertex count.
    Bound all source and intermediate counters using the payload length and the two headers. -/
theorem compiled_edges (v n : ℕ) (w out : Word) :
    ∃ t result, t≤n*(30*(w.length+3*v+n)+37)+5 ∧
      StackMachine.run (compile writer encoding) t ⟨encoding.encode writer.start,state w out (3*v) 0 0 0 n v⟩=some result ∧
      match edges v n (3*v) w with
      | none => result.1=false
      | some bits => ∃ c d f, result=(true,state [] (bits.reverse++out) (3*v+n) c d f 0 v) := by
  obtain ⟨t,result,ht,run,spec⟩ := sweep_run v n (w.length+3*v+n) (3*v) 0 0 0 w out
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨t,result,ht,compile_exec encoding run,spec⟩

/-- Measure the bound in raw bits, including the two terminated unary header fields. -/
theorem edge_time_in_bits (v n : ℕ) (w : Word) :
    n*(30*(w.length+3*v+n)+37)+5 ≤
      90*(SAT.writeNat v++SAT.writeNat n++w).length^2+37*(SAT.writeNat v++SAT.writeNat n++w).length+5 := by
  simp only [List.length_append,SATBounds.writeNat_length]
  let L := v+1+(n+1)+w.length
  have hn : n≤L := by dsimp [L]; omega
  have hb : 30*(w.length+3*v+n)+37≤90*L+37 := by dsimp [L]; omega
  have bound := Nat.mul_le_mul hn hb
  change _ ≤ 90*L^2+37*L+5
  nlinarith only [bound]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisEdgeSweep
