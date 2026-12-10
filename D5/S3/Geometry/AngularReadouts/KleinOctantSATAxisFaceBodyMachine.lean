/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisFaceBodyMachine
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisFaceBodyMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A counted loop checks all face rows, preserving the certificate and charging the raw incidence body once. On valid axis certificates it accepts exactly the corresponding legal table bodies. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceRowMachine

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceBodyMachine
open Complexity StackProgram KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
  KleinOctantSATAxisWordLookup KleinOctantSATAxisFaceRowMachine
open StackMachine (Registers set)
set_option autoImplicit false

def body : ℕ → Word → Word → Option Word
  | 0,xs,_ => some xs
  | n+1,xs,cs => (readRow xs cs).bind (fun ys => body n ys cs)

def frame (n : ℕ) (r : Registers 6) := set r 4 (List.replicate n true)
def bodyProgram := whileCounter (k:=6) 4 row
def bodyEncoding := Encoding.bool.sum KleinOctantSATAxisFaceRowMachine.encoding

private theorem set_count (xs cs s out : Word) (r : Registers 6) (n m : ℕ) :
    set (bank xs cs s out (frame n r)) 4 (List.replicate m true)=bank xs cs s out (frame m r) := by
  funext j; fin_cases j <;> rfl

theorem body_run (n : ℕ) (xs cs out : Word) (r : Registers 6) : ∃ t res,
    t+9*remaining (body n xs cs)≤9*xs.length+14*n+2 ∧
    Exec bodyProgram bodyProgram.start (bank xs cs [] out (frame n r)) t res ∧
    agreesRow (body n xs cs) cs out (frame 0 r) res := by
  induction n generalizing xs with
  | zero =>
    exact ⟨2,_,by simp [body,remaining]; omega,exec_whileCounter_done 4 row _ rfl,rfl⟩
  | succ n ih =>
    have count : bank xs cs [] out (frame (n+1) r) 4 = true::List.replicate n true := List.replicate_succ
    obtain ⟨t,⟨b,R⟩,lim,run,ok⟩ := row_run xs cs out (frame n r)
    cases h : readRow xs cs with
    | none =>
      rw [h] at ok lim
      change b=false at ok
      subst b
      have fail := exec_whileCounter_failure 4 row count (by rw [set_count]; exact run)
      refine ⟨_,_,?_,fail,?_⟩
      · simp [body,h,remaining] at lim ⊢; omega
      · simp [body,h,agreesRow]
    | some ys =>
      rw [h] at ok lim
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ok
      obtain ⟨s,res,bound,rest,accept⟩ := ih ys
      have next := exec_whileCounter_next 4 row count (by rw [set_count]; exact run) rest
      refine ⟨_,_,?_,next,?_⟩
      · simp [body,h,remaining] at lim ⊢
        simp [remaining] at bound
        omega
      · simpa [body,h] using accept

theorem body_some {v : ℕ} (a : Fin v → Axis) (n : ℕ) (xs ys : Word) :
    body n xs (emit axisBits a)=some ys ↔ ∃ rows : Fin n → Face (Fin v),
      xs=emit (emit (fun i => SAT.writeNat i.val)) rows++ys ∧ ∀ i,Legal (rows i) a := by
  induction n generalizing xs with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0,by simpa [body,emit] using h,fun i => Fin.elim0 i⟩
    · rintro ⟨f,h,_⟩
      simpa [body,emit] using h
  | succ n ih =>
    let rowBits : Face (Fin v) → Word := emit (fun i : Fin v => SAT.writeNat i.val)
    have split (f : Fin (n+1) → Face (Fin v)) :
        emit rowBits f=rowBits (f 0)++emit rowBits (Fin.tail f) := by
      simp [emit,List.ofFn_succ,Fin.tail_def]
    constructor
    · intro h
      obtain ⟨z,hz,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨f,hf,good⟩ := (row_some a xs z).mp hz
      obtain ⟨rs,hr,valid⟩ := (ih z).mp rest
      refine ⟨Fin.cons f rs,?_,Fin.forall_fin_succ.mpr ⟨good,valid⟩⟩
      change xs=emit rowBits (Fin.cons f rs)++ys
      rw [split]
      simp [hf,hr,rowBits,List.append_assoc]
    · rintro ⟨rs,h,ok⟩
      change xs=emit rowBits rs++ys at h
      rw [split,List.append_assoc] at h
      apply Option.bind_eq_some_iff.mpr
      refine ⟨_,(row_some ..).mpr ⟨rs 0,h,ok 0⟩,?_⟩
      exact (ih _).mpr ⟨Fin.tail rs,rfl,fun i => ok i.succ⟩

theorem compiled_body (n : ℕ) (xs cs out : Word) (r : Registers 6) : ∃ res,
    StackMachine.run (compile bodyProgram bodyEncoding) (9*xs.length+14*n+2)
      ⟨(compile bodyProgram bodyEncoding).start,bank xs cs [] out (frame n r)⟩=some res ∧
    agreesRow (body n xs cs) cs out (frame 0 r) res := by
  obtain ⟨t,res,lim,run,ok⟩ := body_run n xs cs out r
  refine ⟨res,?_,ok⟩
  apply StackMachine.run_mono _ (by omega : t≤9*xs.length+14*n+2)
  exact compile_exec bodyEncoding run

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisFaceBodyMachine
