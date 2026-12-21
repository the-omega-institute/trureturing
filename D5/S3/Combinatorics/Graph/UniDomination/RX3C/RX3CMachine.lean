import D5.S3.Combinatorics.Graph.UniDomination.RX3C.RX3CSmall

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Foucaud45946.Machine
open Complexity StackProgram GraphDomination45946 GraphDomination45946.MachinePadding CellBlock
open Complexity.StackMachine (set)

def largeTest : CellBlock :=
  writeWord 8 (Unary 8) >>>₁
    choose (compareSub false 6 8 9)
      (clear 8 >>>₁ CellBlock.halt true) (clear 8 >>>₁ CellBlock.halt false)

theorem run_largeTest (p : Nat) (data : Word) :
    Run largeTest (sourceFrame p data) (decide (8 ≤ p)) (sourceFrame p data) 100 := by
  let r := sourceFrame p data
  let s := set r 8 (Unary 8)
  have e₁ : Run (writeWord 8 (Unary 8)) r true s 17 := by
    simpa [r,s,sourceFrame,initial] using run_writeWord r 8 (Unary 8)
  have e₂ : Run (compareSub false 6 8 9) s (decide (8 ≤ p)) s (8*min p 8+8) := by
    simpa using run_compareSub false 6 8 9 (by decide) (by decide) (by decide) s p 8
      (by simp [s,r,sourceFrame]) (by simp [s]) (by simp [s,r,sourceFrame,initial])
  have h : set s 8 [] = r := by
    have hr : r 8 = [] := rfl
    rw [show set s 8 [] = set r 8 [] by simp [s], ← hr]
    exact StackWords.set_unchanged _ _
  have e₃ : Run (clear 8) s true r 10 := by simpa [s,h] using run_clear 8 s
  have e₄ : Run (if decide (8 ≤ p) then clear 8 >>>₁ CellBlock.halt true
      else clear 8 >>>₁ CellBlock.halt false) s (decide (8 ≤ p)) r 11 := by
    generalize decide (8 ≤ p) = b
    cases b <;> exact e₃.then (run_halt _ r)
  exact (e₁.then (e₂.branch e₄)).weaken (by have := Nat.min_le_right p 8; omega)

def largeOutput : CellBlock := prepareArithmetic >>>₁ emitRX3C

theorem run_largeOutput (p : Nat) (data : Word) (hp : 8 ≤ p)
    (hlen : data.length = (3*p)*(3*p)) :
    ∃ out, Run largeOutput (sourceFrame p data) true out
      (arithmeticCost p + emissionCost p 0) ∧
      out 0 = (sourceMatrix (payloadBits p data) hp).encode := by
  let r := sourceFrame p data
  let frame := set (set r 7 (Unary (p*p))) 14 (parameters p)
  have hw : WorkEmpty r := by intro j hj; fin_cases j <;> simp_all [r,sourceFrame,initial,cellWork]
  have hf : WorkEmpty frame := by
    intro j hj
    fin_cases j <;> simp_all [frame,r,sourceFrame,initial,cellWork]
  have e := run_prepareArithmetic r p hp hw (by simp [r,sourceFrame]) (by simp [r,sourceFrame,initial])
    (by simp [r,sourceFrame,initial]) (by simp [r,sourceFrame,initial])
  obtain ⟨out, he, ho⟩ := run_emitRX3C p hp data frame hf (by simp [frame])
    (by simp [frame,r,sourceFrame]) (by simp [frame,r,sourceFrame]) (by simp [frame]) hlen
  have h₀ : frame 0 = [] := rfl
  have h₁₂ : frame 12 = [] := rfl
  rw [h₀,List.length_nil] at he
  change Run prepareArithmetic r true (cellState frame 0 ((p*p)*(p*p)) (frame 12)) _ at e
  rw [h₁₂] at e
  exact ⟨out,e.then he,ho⟩

/-- The missing subprogram checks the three row/column/distinctness conditions
on an already sized large incidence matrix and restores the input frame. -/
def LargeIncidenceValidation : Prop :=
  ∃ (validator : CellBlock) (cost : Nat → Nat), PolynomialBound cost ∧
    ∀ (p : Nat) (data : Word), 8 ≤ p → data.length = (3*p)*(3*p) →
      Run validator (sourceFrame p data) (decide (IncidenceValid (payloadBits p data)))
        (sourceFrame p data) (cost (p+1+data.length))

def reduceProgram (validator : CellBlock) : CellBlock :=
  choose parser
    (choose largeTest
      (choose validator largeOutput (constantOutput noWord))
      smallOutput)
    (constantOutput noWord)

theorem run_reduceProgram (validator : CellBlock) (cost : Nat → Nat)
    (hval : ∀ (p : Nat) (data : Word), 8 ≤ p → data.length = (3*p)*(3*p) →
      Run validator (sourceFrame p data) (decide (IncidenceValid (payloadBits p data)))
        (sourceFrame p data) (cost (p+1+data.length)))
    (word : Word) :
    ∃ out, Run (reduceProgram validator) (initial word) true out
      (2*parserCost word.length + word.length + 4300 + cost word.length +
        arithmeticCost word.length + emissionCost word.length word.length) ∧
      out 0 = rx3cToPacking word := by
  let no := constantOutput noWord
  let yes := choose largeTest (choose validator largeOutput no) smallOutput
  have hn : noWord.length = 3 := by
    unfold noWord edgelessWord
    rw [AdjacencyMatrix.encode_length]
  obtain ⟨r,e,hr⟩ := run_parser word
  cases h : parsedLayout word with
  | none =>
    have e₀ : Run parser (initial word) false r (parserCost word.length) := by simpa [h] using e
    have hd : Instance.decode word = none := by
      cases hs : Instance.decode word with
      | none => rfl
      | some pair =>
        obtain ⟨p,I⟩ := pair
        obtain ⟨data,ha,_⟩ := decode_layout hs
        simp [h] at ha
    have e₁ := run_constantOutput r noWord
    have hl : (r 0).length ≤ word.length+parserCost word.length := by
      obtain ⟨t,ht,he⟩ := e₀
      have hl := StackMachine.runInput_length_le _ _ word _ (compile_exec parser.encoding he) 0
      change (r 0).length ≤ word.length+t at hl
      omega
    refine ⟨_, (Run.onFalse (yes := yes) e₀ e₁).weaken (by rw [hn]; omega), ?_⟩
    simp [rx3cToPacking,hd]
  | some pair =>
    obtain ⟨p,data⟩ := pair
    have hs : readOrder word = some (p,data) ∧ data.length = (3*p)*(3*p) := by
      unfold parsedLayout at h
      cases h₀ : readOrder word with
      | none => simp [h₀] at h
      | some pair =>
        obtain ⟨q,body⟩ := pair
        by_cases hl : body.length = (3*q)*(3*q)
        · have he : (q,body) = (p,data) := by simpa [h₀,hl] using h
          cases he
          exact ⟨rfl,hl⟩
        · simp [h₀,hl] at h
    have hlen : word.length = p+1+data.length := by
      rw [readOrder_spec hs.1]
      simp only [List.length_append,List.length_cons,List.length_replicate]
      omega
    have hpw : p ≤ word.length := by omega
    have e₁ : Run parser (initial word) true (sourceFrame p data) (parserCost word.length) :=
      by simpa [hr p data h, h] using e
    have e₂ := run_largeTest p data
    by_cases hp : 8 ≤ p
    · have e₂' : Run largeTest (sourceFrame p data) true (sourceFrame p data) 100 :=
        by simpa [hp] using e₂
      have e₃ := hval p data hp hs.2
      rw [← hlen] at e₃
      by_cases hv : IncidenceValid (payloadBits p data)
      · have e₃' : Run validator (sourceFrame p data) true (sourceFrame p data) (cost word.length) :=
          by simpa [hv] using e₃
        obtain ⟨out,e₄,ho⟩ := run_largeOutput p data hp hs.2
        have hd : Instance.decode word = some ⟨p, ⟨payloadBits p data,hv⟩⟩ := by
          simp [Instance.decode,hs.1,hs.2,hv]
        have ha : arithmeticCost p ≤ arithmeticCost word.length := by
          unfold arithmeticCost
          apply Nat.add_le_add_right
          apply Nat.add_le_add
          · apply Nat.add_le_add
            · exact Nat.add_le_add (squareCost_mono hpw) (squareCost_mono (Nat.mul_le_mul hpw hpw))
            · gcongr
          · exact hpw
        have hb : emissionCost p 0 ≤ emissionCost word.length word.length := by
          unfold emissionCost emissionBound cellCost
          gcongr
          omega
        have ex := Run.onTrue (no := no) e₁ (Run.onTrue (no := smallOutput) e₂'
          (Run.onTrue (no := no) e₃' e₄))
        exact ⟨out,ex.weaken (by omega), by simpa [rx3cToPacking,hd,hp] using ho⟩
      · have e₃' : Run validator (sourceFrame p data) false (sourceFrame p data) (cost word.length) :=
          by simpa [hv] using e₃
        have hd : Instance.decode word = none := by simp [Instance.decode,hs.1,hs.2,hv]
        have e₄ := run_constantOutput (sourceFrame p data) noWord
        have ex := Run.onTrue (no := no) e₁ (Run.onTrue (no := smallOutput) e₂'
          (Run.onFalse (yes := largeOutput) e₃' e₄))
        exact ⟨_,ex.weaken (by rw [hn]; have : (sourceFrame p data) 0 = [] := rfl; rw [this]; simp; omega),
          by simp [rx3cToPacking,hd]⟩
    · have e₂' : Run largeTest (sourceFrame p data) false (sourceFrame p data) 100 :=
        by simpa [hp] using e₂
      obtain ⟨out,e₃,ho⟩ := run_smallOutput word p data h (by omega)
      have ex := Run.onTrue (no := no) e₁ (Run.onFalse (yes := choose validator largeOutput no) e₂' e₃)
      exact ⟨out,ex.weaken (by omega),ho⟩

theorem rx3cToPacking_polyTime_of_validation (h : LargeIncidenceValidation) :
    PolyTime rx3cToPacking := by
  obtain ⟨validator,cost,hbound,hval⟩ := h
  let b := fun n => 2*parserCost n+n+4300+cost n+arithmeticCost n+emissionCost n n
  have hp : PolynomialBound b :=
    ((((((PolynomialBound.constant 2).mul parserCost_polynomial).add PolynomialBound.identity).add
      (PolynomialBound.constant 4300)).add hbound).add arithmeticCost_polynomial).add
      (emissionCost_polynomial _ PolynomialBound.identity)
  let program := reduceProgram validator
  apply StackCompile.polyTime_of_stack (compile program.program program.encoding) b hp
  intro word
  obtain ⟨out, ⟨t,ht,he⟩, ho⟩ := run_reduceProgram validator cost hval word
  refine ⟨t,out,ht,?_,ho⟩
  exact compile_exec (p := program.program) program.encoding he

theorem rx3cToPacking_polyRed_of_validation (h : LargeIncidenceValidation) :
    PolyRed rx3cLanguage (thresholdLanguage 4 1) :=
  rx3cToPacking_polyRed_of_polyTime (rx3cToPacking_polyTime_of_validation h)

theorem packing_nphard_of_validation_and_rx3c (hval : LargeIncidenceValidation)
    (hsource : PositiveRX3CNPSource) : NPHard (thresholdLanguage 4 1) :=
  NPHard.of_reduction hsource (rx3cToPacking_polyRed_of_validation hval)

#print LargeIncidenceValidation
#check run_reduceProgram
#check rx3cToPacking_polyRed_of_validation
#check packing_nphard_of_validation_and_rx3c
#print axioms rx3cToPacking_polyRed_of_validation
#print axioms packing_nphard_of_validation_and_rx3c
end Foucaud45946.Machine
