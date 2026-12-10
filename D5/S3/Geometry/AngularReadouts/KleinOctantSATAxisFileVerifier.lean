/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisFileVerifier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisFileVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full finite stack verifier parses both unary headers, checks every certificate entry, checks every declared face and rejects trailing data. Its result equals the independent incidence-file verifier. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisCertificateMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFileVerifier
open Complexity StackProgram KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
  KleinOctantSATAxisWordLookup KleinOctantSATAxisFaceRowMachine KleinOctantSATAxisFaceBodyMachine
  KleinOctantSATAxisCertificateMachine
open StackMachine (Registers)
set_option autoImplicit false

def header (w : Word) (cont : ℕ → Word → Bool) :=
  (SAT.readNat w).any (fun p => cont p.1 p.2)

def raw (w cs : Word) : Bool := header w (fun n s => valid n cs &&
  header s (fun m t => body m t cs == some []))

private theorem header_iff (w : Word) (f : ℕ → Word → Bool) : header w f=true ↔
    ∃ n s, w=SAT.writeNat n++s ∧ f n s=true := by
  constructor
  · intro h
    cases e : SAT.readNat w with
    | none => simp [header,e] at h
    | some p => exact ⟨p.1,p.2,SAT.readNat_eq_some e,by simpa [header,e] using h⟩
  · rintro ⟨n,s,rfl,yes⟩
    simpa [header] using yes

theorem raw_exact (w cs : Word) : raw w cs=verify w cs := by
  apply Bool.eq_iff_iff.mpr
  rw [verify_iff,raw,header_iff]
  constructor
  · rintro ⟨v,s,rfl,ok⟩
    simp only [Bool.and_eq_true] at ok
    obtain ⟨cert,rows⟩ := ok
    obtain ⟨a,rfl⟩ := (valid_iff ..).mp cert
    obtain ⟨m,t,rfl,content⟩ := (header_iff ..).mp rows
    have hb : body m t (emit axisBits a)=some [] := by simpa using content
    obtain ⟨rs,hr,legal⟩ := (body_some ..).mp hb
    exact ⟨⟨v,m,rs⟩,a,by simp [file,hr,List.append_assoc],rfl,legal⟩
  · rintro ⟨T,a,rfl,rfl,ok⟩
    let t := emit (emit (fun i : Fin T.vertices => SAT.writeNat i.val)) T.atIndex
    refine ⟨T.vertices,SAT.writeNat T.rows++t,by simp [file,t,List.append_assoc],?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨(valid_iff ..).mpr ⟨a,rfl⟩,(header_iff ..).mpr ⟨T.rows,t,rfl,?_⟩⟩
    have hb := (body_some a T.rows t []).mpr ⟨T.atIndex,by simp [t],ok⟩
    simp [hb]

def readCount := StackParse.readUnary (k:=6) 0 4
def finish := seq bodyProgram (emptyTest 0)
def rows := seq readCount finish
def program := seq readCount (seq KleinOctantSATAxisCertificateMachine.guard rows)
def encoding := StackParse.readUnaryEncoding.sum (KleinOctantSATAxisCertificateMachine.encoding.sum
  (StackParse.readUnaryEncoding.sum (bodyEncoding.sum (Encoding.fin 2))))

private theorem header_ok (w cs : Word) (r : Registers 6) (n : ℕ) (s : Word)
    (h : SAT.readNat w=some (n,s)) :
    Exec readCount readCount.start (state w cs [] 0 r) (2*n+4) (true,state s cs [] n r) := by
  have run := StackParse.exec_readUnary_encoded (k:=6) 0 4 (by decide) n s (state w cs [] 0 r) (SAT.readNat_eq_some h)
  change Exec _ _ _ (0+2*n+4) (true,StackMachine.set (StackMachine.set (state w cs [] 0 r) 0 s) 4 (List.replicate n true)) at run
  change Exec (StackParse.readUnary 0 4) (.inl false) _ _ _
  simpa only [state,Nat.zero_add,set_file,set_count] using run

private theorem header_fail (w cs : Word) (r : Registers 6) (h : SAT.readNat w=none) :
    ∃ R,Exec readCount readCount.start (state w cs [] 0 r) (2*w.length+4) (false,R) := by
  have run := StackParse.exec_readUnary_malformed (k:=6) 0 4 (by decide) w.length (state w cs [] 0 r) (StackParse.readNat_none_eq h)
  change Exec _ _ _ (0+2*w.length+4) _ at run
  change ∃ R, Exec (StackParse.readUnary 0 4) (.inl false) _ _ (false,R)
  simp only [Nat.zero_add] at run
  exact ⟨_,run⟩

private theorem finish_run (m : ℕ) (w cs : Word) (r : Registers 6) : ∃ t R, t≤9*w.length+14*m+4 ∧
    Exec finish finish.start (state w cs [] m r) t (body m w cs == some [],R) := by
  obtain ⟨t,⟨b,R⟩,lim,run,ok⟩ := body_run m w cs [] r
  cases h : body m w cs with
  | none =>
    rw [h] at ok lim
    change b=false at ok
    subst b
    exact ⟨t,R,by omega,exec_seq_failure _ _ run⟩
  | some tail =>
    rw [h] at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
    have eof := empty_run 0 (state tail cs [] 0 r)
    cases tail <;> exact ⟨t+2,_,by omega,exec_seq _ _ run eof⟩

private theorem rows_run (w cs : Word) (r : Registers 6) : ∃ t R, t≤16*w.length+8 ∧
    Exec rows rows.start (state w cs [] 0 r) t (header w (fun m s => body m s cs == some []),R) := by
  cases h : SAT.readNat w with
  | none =>
    obtain ⟨R,run⟩ := header_fail w cs r h
    exact ⟨2*w.length+4,R,by omega,by simpa [rows,seq,header,h] using exec_seq_failure _ finish run⟩
  | some p =>
    obtain ⟨m,s⟩ := p
    obtain ⟨t,R,lim,run⟩ := finish_run m s cs r
    have len := congrArg List.length (SAT.readNat_eq_some h)
    simp only [List.length_append,SATBounds.writeNat_length] at len
    exact ⟨2*m+4+t,R,by omega,by simpa [rows,seq,header,h] using exec_seq readCount finish (header_ok w cs r m s h) run⟩

theorem verifier_run (w cs : Word) (r : Registers 6) : ∃ t R, t≤16*w.length+2*cs.length+18 ∧
    Exec program program.start (state w cs [] 0 r) t (verify w cs,R) := by
  rw [←raw_exact]
  cases h : SAT.readNat w with
  | none =>
    obtain ⟨R,run⟩ := header_fail w cs r h
    exact ⟨2*w.length+4,R,by omega,by simpa [program,seq,raw,header,h] using (exec_seq_failure readCount (seq KleinOctantSATAxisCertificateMachine.guard rows) run)⟩
  | some p =>
    obtain ⟨n,s⟩ := p
    obtain ⟨t,R,lim,run,restored⟩ := guard_run n s cs r
    have len := congrArg List.length (SAT.readNat_eq_some h)
    simp only [List.length_append,SATBounds.writeNat_length] at len
    cases ok : valid n cs with
    | false =>
      rw [ok] at run
      exact ⟨2*n+4+t,_,by omega,by simpa [program,seq,raw,header,h,ok] using (exec_seq _ _ (header_ok w cs r n s h) (exec_seq_failure _ rows run))⟩
    | true =>
      have hr := restored ok
      subst R
      rw [ok] at run
      obtain ⟨u,U,lim',afterRows⟩ := rows_run s cs r
      exact ⟨2*n+4+(t+u),_,by omega,by simpa [program,seq,raw,header,h,ok] using (exec_seq _ _ (header_ok w cs r n s h) (exec_seq _ rows run afterRows))⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFileVerifier
