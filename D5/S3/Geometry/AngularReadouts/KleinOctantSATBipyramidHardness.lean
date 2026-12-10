/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidHardness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidHardness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A single-tape polynomial reduction sends every binary input to an edge-paired triangle table, retaining NP-hardness under that promise. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidFileWriter

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidHardness
open Complexity StackProgram
open KleinOctantSATAxisTableWords (Table file parse parse_iff)
open KleinOctantSATAxisColorReduction (selectGraph SimpleRows clique)
open KleinOctantSATAxisGraphWriter (attempt attempt_iff)
open KleinOctantSATBipyramidFiles (reduce table)
open StackMachine (Registers set)
set_option autoImplicit false

private def guardSlot (j : Fin 9) : Fin 18 := ⟨9+j.val,by omega⟩
private def workSlot (j : Fin 9) : Fin 18 := ⟨j.val,by omega⟩
private def test := seq (StackWords.copy (k:=17) 0 9 1) (StackFrame.lift guardSlot KleinOctantSATAxisGraphTransducer.main)
private def testEncoding := StackWords.copyMapEncoding.sum KleinOctantSATAxisGraphTransducer.mainEncoding
private def fallback := file clique
private def reset := seq (StackWords.clear (k:=17) 0) (StackControl.write 0 fallback)
private def yes := StackControl.widenLeft (B:=Sum Bool (StackControl.WriteLabel fallback)) (stop 17 true)
private def no := StackControl.widenRight (A:=Unit) reset
private def normalize := StackControl.choose test yes no
def withSelected {A : Type} (p : Program 8 A) := seq normalize (StackFrame.lift workSlot p)
def selectedEncoding {A : Type} (enc : Encoding A) := (StackControl.chooseEncoding testEncoding
  (Encoding.unit.sum (Encoding.bool.sum (StackControl.writeEncoding fallback)))).sum enc
def writer := withSelected KleinOctantSATBipyramidFileWriter.writer
def encoding := selectedEncoding KleinOctantSATBipyramidFileWriter.encoding

private def orig (w : Word) : Registers 17 := fun j => if j=0 then w else []

private theorem selected (w : Word) : match attempt w with
    | some _ => w=file (selectGraph w)
    | none => selectGraph w=clique := by
  cases h : attempt w with
  | some o =>
    obtain ⟨G,hw,hs,_⟩ := (attempt_iff ..).mp h
    unfold selectGraph
    simp only [(parse_iff ..).mpr hw,ite_eq_left hs]
    exact hw
  | none =>
    unfold selectGraph
    cases hp : parse 2 w with
    | none => rfl
    | some G =>
      have bad : ¬SimpleRows G := by
        intro good
        have valid := (attempt_iff w _).mpr ⟨G,(parse_iff ..).mp hp,good,rfl⟩
        simp [h] at valid
      simp [bad]

private theorem normalize_run (w : Word) :
    ∃ t≤2000*(w.length+1)^2+6*w.length+100, ∃ r, Exec normalize normalize.start (orig w) t (true,r) ∧
      StackFrame.pull workSlot r=KleinOctantSATBipyramidFileWriter.initial (file (selectGraph w)) ∧
      ((file (selectGraph w)).length=w.length ∨ (file (selectGraph w)).length=42) := by
  let saved := set (orig w) 9 w
  have copy := StackWords.exec_copy (k:=17) 0 9 1 (by decide) (by decide) (by decide) (orig w) rfl
  change Exec _ _ _ (0+5*w.length+6) (true,saved) at copy
  obtain ⟨t,⟨ok,rs⟩,lim,g,spec⟩ := KleinOctantSATAxisGraphTransducer.main_run w
  change t≤2000*(w.length+1)^2 at lim
  have start : StackFrame.pull guardSlot saved=KleinOctantSATAxisHeaderWriter.initial w := by
    funext j; fin_cases j <;> rfl
  obtain ⟨mid,h,_,keep⟩ := StackFrame.exec_lift guardSlot (by decide +revert) _ g saved start
  have work : StackFrame.pull workSlot mid=KleinOctantSATBipyramidFileWriter.initial w := by
    funext j
    change mid (workSlot j)=_
    rw [keep _ (by intro i eq; have := congrArg Fin.val eq; change j.val=9+i.val at this; omega)]
    fin_cases j <;> rfl
  have source : mid (0 : Fin 18)=w := congrFun work 0
  have pre := exec_seq _ _ copy h
  have selection := selected w
  cases att : attempt w with
  | some bits =>
    rw [att] at spec selection
    obtain ⟨rfl,_⟩ := spec
    have run := StackControl.exec_choose test yes no pre (StackControl.exec_widenLeft _ (exec_stop 17 true mid))
    exact ⟨_,by omega,_,run,work.trans (congrArg _ selection),Or.inl (congrArg List.length selection.symm)⟩
  | none =>
    rw [att] at spec selection
    change ok=false at spec
    subst ok
    let clean := set mid 0 []
    have c := StackWords.exec_clear (k:=17) 0 mid
    have put := StackControl.exec_write (k:=17) 0 fallback clean
    have both := exec_seq _ _ c put
    have run := StackControl.exec_choose test yes no pre (StackControl.exec_widenRight _ both)
    have size : fallback.length=42 := by decide +kernel
    have final : StackFrame.pull workSlot (set clean 0 (fallback++clean 0))=
        KleinOctantSATBipyramidFileWriter.initial fallback := by
      funext j
      have old := congrFun work j
      fin_cases j <;> first | exact old | exact List.append_nil _
    rw [selection]
    refine ⟨_,?_,_,run,final,Or.inr size⟩
    change 0+5*w.length+6+t+((mid (0 : Fin 18)).length+2+(2*fallback.length+1))≤_
    rw [source,size]; omega

private theorem compiled_input {A : Type} (p : Program 17 A) (enc : Encoding A) (w : Word)
    {t : ℕ} {rs : Registers 17} (h : Exec p p.start (orig w) t (true,rs)) :
    StackMachine.runInput (compile p enc) t w=some (true,rs) := compile_exec enc h

/-- The same graph selection and malformed-input fallback feed both graph writers. -/
theorem selected_run {A : Type} (p : Program 8 A) (enc : Encoding A) (w : Word)
    {c : ℕ} {out : Word} (valid : ∃ s≤c*((file (selectGraph w)).length+1)^2, ∃ r,
      Exec p p.start (KleinOctantSATBipyramidFileWriter.initial (file (selectGraph w))) s (true,r) ∧ r 0=out) :
    ∃ t s r, t≤2000*(w.length+1)^2+6*w.length+100 ∧
      (s≤c*(w.length+1)^2 ∨ s≤c*43^2) ∧
      StackMachine.runInput (compile (withSelected p) (selectedEncoding enc)) (t+s) w=some (true,r) ∧ r 0=out := by
  obtain ⟨t,ht,mid,norm,ready,size⟩ := normalize_run w
  obtain ⟨s,hs,r,h,value⟩ := valid
  obtain ⟨last,body,pull,_⟩ := StackFrame.exec_lift workSlot (by decide +revert) _ h mid ready
  have run := exec_seq normalize (StackFrame.lift workSlot p) norm body
  refine ⟨t,s,last,ht,?_,compiled_input (withSelected p) (selectedEncoding enc) w run,(congrFun pull 0).trans value⟩
  rcases size with same|fallback
  · exact Or.inl (same ▸ hs)
  · rw [fallback] at hs
    exact Or.inr hs

theorem transducer_run (w : Word) : ∃ t r, t≤4000*(w.length+1)^2+3330000 ∧
    StackMachine.runInput (compile writer encoding) t w=some (true,r) ∧ r 0=reduce w := by
  obtain ⟨t,s,r,ht,hs,run,out⟩ := selected_run _ KleinOctantSATBipyramidFileWriter.encoding w
    (KleinOctantSATBipyramidFileWriter.valid_run (selectGraph w))
  refine ⟨t+s,r,?_,run,out⟩
  rcases hs with hs|hs <;> nlinarith only [ht,hs,Nat.zero_le w.length,Nat.zero_le (w.length^2)]

theorem reduce_polytime : PolyTime reduce := by
  apply StackCompile.polyTime_of_stack (compile writer encoding) (fun L => 4000*(L+1)^2+3330000)
    ((PolynomialBound.power 4000 2).add (PolynomialBound.constant 3330000))
  exact transducer_run

/-- Ordinary word language obtained by requiring the pairing predicate as part of acceptance. -/
def PairedLanguage (w : Word) := KleinOctantSATAxisFaceNP.faces w ∧ ∃ T, parse 3 w=some T ∧ KleinOctantSATAxisClosedEdges.Paired T.atIndex

theorem sat_to_paired : PolyRed SAT.SAT PairedLanguage := by
  refine ⟨fun w => reduce (KleinOctantSATFormulaGraphWords.reduce w),polyTime_comp reduce_polytime
    KleinOctantSATFaceCompleteness.reduce_polytime,fun w => ?_⟩
  constructor
  · intro h
    exact ⟨(KleinOctantSATBipyramidFiles.sat_iff w).mp h,KleinOctantSATBipyramidFiles.paired_output _⟩
  · intro h; exact (KleinOctantSATBipyramidFiles.sat_iff w).mpr h.1

theorem np_hard : NPHard PairedLanguage := sat_np_hard.of_reduction sat_to_paired

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidHardness
