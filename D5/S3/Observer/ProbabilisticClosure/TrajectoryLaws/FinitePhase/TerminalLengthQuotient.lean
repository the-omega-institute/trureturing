/- GID: D5/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient
   generality: G
   mirror-B: D5/B/S3/Observer/ProbabilisticClosure/TrajectoryLaws/FinitePhase/TerminalLengthQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite remaining-read window loses precisely the three terminal obligations' two difference directions. -/
import D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TwoPhaseLengthWindow
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

open TwoPhaseLengthWindow

abbrev ActiveMass (n : ℕ) := Weights n × Weights n
abbrev TerminalMass := ℝ × ℝ × ℝ
abbrev ResponseMass (n : ℕ) := ActiveMass n × TerminalMass

/-- The signed, unmarked window stores the active read rows and only the
sum of the terminal masses at length zero. -/
def collapsedWindow {n : ℕ} (r : Weights n) :
    ResponseMass n →ₗ[ℝ] (ActiveMass n × ℝ) where
  toFun x := (window r x.1, x.2.1 + x.2.2.1 + x.2.2.2)
  map_add' x y := by
    apply Prod.ext
    · exact (windowLinear r).map_add x.1 y.1
    · simp only [Prod.snd_add, Prod.fst_add]; ring
  map_smul' a x := by
    apply Prod.ext
    · exact (windowLinear r).map_smul a x.1
    · simp only [Prod.smul_snd, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
      ring

/-- Exact fiber, including the signed terminal zero-total plane. -/
theorem collapsedWindow_eq_iff {n : ℕ} (r : Weights n)
    (hi : Function.Injective r) (hlo : ∀ i, 1/3 ≤ r i) (hup : ∀ i, r i ≤ 2/5)
    (x y : ResponseMass n) :
    collapsedWindow r x = collapsedWindow r y ↔
      x.1 = y.1 ∧ x.2.1 + x.2.2.1 + x.2.2.2 =
        y.2.1 + y.2.2.1 + y.2.2.2 := by
  constructor
  · intro h
    have hactive : window r x.1 = window r y.1 := congrArg Prod.fst h
    exact ⟨window_injective r hi hlo hup hactive, congrArg Prod.snd h⟩
  · rintro ⟨ha,ht⟩
    exact Prod.ext (congrArg (window r) ha) ht

/-- The two lost terminal directions are the differences from delivered.
The expression is exact even for arbitrary signed terminal mass. -/
theorem kernel_exact {n : ℕ} (r : Weights n)
    (hi : Function.Injective r) (hlo : ∀ i, 1/3 ≤ r i) (hup : ∀ i, r i ≤ 2/5)
    (x : ResponseMass n) :
    collapsedWindow r x = 0 ↔ ∃ a b : ℝ,
      x = ((0 : ActiveMass n), (a,b,-a-b)) := by
  rw [← (collapsedWindow r).map_zero, collapsedWindow_eq_iff r hi hlo hup]
  constructor
  · rintro ⟨ha,ht⟩
    refine ⟨x.2.1,x.2.2.1,Prod.ext ha ?_⟩
    change x.2 = (x.2.1,x.2.2.1,-x.2.1-x.2.2.1)
    change x.2.1 + x.2.2.1 + x.2.2.2 = 0 + 0 + 0 at ht
    have hh : x.2.2.2 = -x.2.1-x.2.2.1 := by linarith
    exact Prod.ext rfl (Prod.ext rfl hh)
  · rintro ⟨a,b,rfl⟩
    constructor
    · rfl
    · change a+b+(-a-b)=0+0+0
      ring

/-- The collapsed signed window is onto all active and length-zero
coordinates; it is not a claim about preparing arbitrary signed states. -/
theorem collapsedWindow_surjective {n : ℕ} (r : Weights n)
    (hi : Function.Injective r) (hlo : ∀ i, 1/3 ≤ r i) (hup : ∀ i, r i ≤ 2/5) :
    Function.Surjective (collapsedWindow r) := by
  intro y
  let e := windowLinearEquiv r hi hlo hup
  refine ⟨(e.symm y.1,(0,0,y.2)), Prod.ext ?_ ?_⟩
  · exact e.apply_symm_apply y.1
  · simp [collapsedWindow]

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws
open FourthSegmentStoppedLaw NativeAcquiredPrefixState NativeAcquiredPrefixCylinder
open NativeConditionalControl.DepthLaw NativeConditionalControl.Stopping
open NativeConditionalControl.Control
open FourthSegmentLawRecovery.Boundary FourthSegmentLawRecovery.Residual

/-- The original terminal transcript contains the actual pending label and
its unique legal Stop, or no future event for an already delivered cut. -/
def terminalTranscript (tag : Option Letter) : Transcript :=
  fun n => match tag, n with
    | some b, 0 => some ([],.fourth (.pending b))
    | some b, 1 => some ([.stop b],.fourth .delivered)
    | none, 0 => some ([],.fourth .delivered)
    | _, _ => none

def terminalControl (tag : Option Letter) : NativeControl :=
  .fourth (match tag with | some b => .pending b | none => .delivered)

theorem terminal_transcript_injective : Function.Injective terminalTranscript := by
  intro a b h
  have he := congrFun h 0
  cases a <;> cases b <;> simp [terminalTranscript] at he ⊢
  all_goals exact he

/-- All three terminal responses use zero paid reads, although their
original transcripts remain distinct. This equality is for every stream. -/
theorem terminal_native_transcript (c : AcquiredNativeState) (tag : Option Letter)
    (hc : c.source.finiteFields.control = terminalControl tag) (ω : Stream) :
    transcript c ω = terminalTranscript tag := by
  funext n
  cases tag with
  | none =>
    have hdel : c.source.finiteFields.control = .fourth .delivered := hc
    cases n with
    | zero => simp [transcript, visible, nativeDrive, terminalTranscript, hdel]
    | succ n => simp [transcript, visible, delivered_positive_none c hdel ω n, terminalTranscript]
  | some b =>
    have hp : c.source.finiteFields.control = .fourth (.pending b) := hc
    have H := pending_permissions c b hp ω
    cases n with
    | zero => simp [transcript, visible, H.1, terminalTranscript, hp]
    | succ n =>
      cases n with
      | zero => simp [transcript, visible, H.2.1, delivered, terminalTranscript]
      | succ n => simp [transcript, visible, H.2.2.1 n, terminalTranscript, Nat.add_assoc]

/-- The actual response-count map, not a new terminal operation, sends the
three different terminal transcripts to a common zero-read outcome. -/
theorem terminal_transcript_count (tag : Option Letter) :
    transcriptCount (terminalTranscript tag) = some 0 := by
  classical
  cases tag with
  | none =>
    have h : complete (terminalTranscript none) :=
      ⟨0, [], rfl⟩
    have hn : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h (show deliveredAt (terminalTranscript none) 0 from ⟨[],rfl⟩))
    simp [transcriptCount, h, hn, terminalTranscript, readLetters]
  | some b =>
    have h : complete (terminalTranscript (some b)) :=
      ⟨1,[.stop b],rfl⟩
    have hnle : Nat.find h ≤ 1 := Nat.find_min' h (show deliveredAt (terminalTranscript (some b)) 1 from ⟨[.stop b],rfl⟩)
    have hnne : Nat.find h ≠ 0 := by
      intro he
      have H := Nat.find_spec h
      rw [he] at H
      rcases H with ⟨ops, ho⟩
      simp [terminalTranscript] at ho
    have hn : Nat.find h = 1 := by omega
    simp [transcriptCount, h, hn, terminalTranscript, readLetters]

/-- A legal terminal history's original conditional law is a Dirac mass at
its own actual terminal transcript, independently of depth posterior. -/
theorem terminal_transcript_law (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) (hc : run h = some c)
    (tag : Option Letter) (ht : c.source.finiteFields.control = terminalControl tag) :
    transcriptLaw μ h c = Measure.dirac (terminalTranscript tag) := by
  unfold transcriptLaw
  have he : (fun z : Depth × Stream => transcript c (rawTail z.2 (readLetters h).length)) =
      fun _ => terminalTranscript tag := funext fun z => terminal_native_transcript c tag ht _
  rw [he, Measure.map_const]
  have hpos : jointLaw μ (nativeEvent h c) ≠ 0 := by
    rw [history_mass μ h c hc]
    exact ne_of_gt (normalizer_bounds μ h c hc).1
  rw [ProbabilityTheory.cond_apply' MeasurableSet.univ]
  have hfin : jointLaw μ (nativeEvent h c) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (by
    rw [history_mass μ h c hc]; exact (normalizer_bounds μ h c hc).2)
  simp only [Set.inter_univ, ENNReal.inv_mul_cancel hpos hfin, one_smul]

/-- Actual remaining-read observation is the pushforward of the original
transcript law, including on terminal cuts. -/
def unmarkedLengthLaw (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) : Measure (Option ℕ) :=
  (transcriptLaw μ h c).map transcriptCount

theorem terminal_length_law (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) (hc : run h = some c)
    (tag : Option Letter) (ht : c.source.finiteFields.control = terminalControl tag) :
    unmarkedLengthLaw μ h c = Measure.dirac (some 0) := by
  rw [unmarkedLengthLaw, terminal_transcript_law μ h c hc tag ht,
    Measure.map_dirac' transcript_count_measurable, terminal_transcript_count]

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws
open FourthSegmentStoppedLaw NativeAcquiredPrefixState NativeAcquiredPrefixCylinder
open FourthSegmentLawRecovery.Residual FourthSegmentLawRecovery.Length
open NativeConditionalControl.DepthLaw NativeConditionalControl.Stopping

private theorem stopped_not_empty (s : ActivePhase) (ω : Stream) :
    stoppedReadWord s ω ≠ some [] := by
  intro h
  obtain ⟨_,b,hf⟩ := (stopped_word_fiber s ω []).mp h
  cases s with
  | p =>
    obtain ⟨j,hj⟩ := hf
    have hlen := congrArg List.length hj
    rw [p_word_length] at hlen
    split_ifs at hlen
  | beta =>
    rcases hf with ⟨_,he⟩ | ⟨_,he⟩ <;> simp at he

theorem active_length_zero_absent (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) (hc : run h = some c)
    (s : ActivePhase) (hs : c.source.finiteFields.control = .fourth (.active s)) :
    unmarkedLengthLaw μ h c {some 0} = 0 := by
  rw [unmarkedLengthLaw, transcript_read_projection μ h c hc s hs]
  unfold lengthLaw
  have hm : Measurable (fun z : Depth × Stream =>
      lengthProjection (stoppedReadWord s (rawTail z.2 (readLetters h).length))) :=
    (measurable_of_countable lengthProjection).comp
      ((measurable_stopped_read_word s).comp (by unfold rawTail; fun_prop))
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  have he : (fun z : Depth × Stream =>
      lengthProjection (stoppedReadWord s (rawTail z.2 (readLetters h).length))) ⁻¹'
        {some 0} = ∅ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    cases hword : stoppedReadWord s (rawTail z.2 (readLetters h).length) with
    | none => simp [lengthProjection]
    | some w =>
      simp only [lengthProjection, Option.map_some, Option.some.injEq, iff_false]
      intro hw
      have hn := List.length_eq_zero_iff.mp hw
      subst w
      exact stopped_not_empty s _ hword
  rw [he, measure_empty]

/-- The actual law fibers on fourth-segment cuts: no active information is
lost, terminal rows collapse together, and the two categories never collide.
Finite support is not required for this qualitative statement. -/
theorem actual_terminal_fibers (μ ρ : PMF Depth) (h g : List Operation)
    (c d : AcquiredNativeState) (hc : run h = some c) (hd : run g = some d)
    (x y : FourthControl)
    (hx : c.source.finiteFields.control = .fourth x)
    (hy : d.source.finiteFields.control = .fourth y) :
    (unmarkedLengthLaw μ h c = unmarkedLengthLaw ρ g d ↔
      transcriptLaw μ h c = transcriptLaw ρ g d ∨
        ((∀ s : ActivePhase, x ≠ .active s) ∧
         (∀ t : ActivePhase, y ≠ .active t))) := by
  have term (tag : Option Letter) : (∀ s : ActivePhase,
      (match tag with | some b => FourthControl.pending b | none => .delivered) ≠ .active s) := by
    cases tag <;> simp
  have notmix (M N : Measure (Option ℕ))
      (hM : M {some 0} = 0) (hN : N = Measure.dirac (some 0)) : M ≠ N := by
    intro he
    rw [he,hN] at hM
    simp at hM
  have forward (he : transcriptLaw μ h c = transcriptLaw ρ g d) :
      unmarkedLengthLaw μ h c = unmarkedLengthLaw ρ g d := congrArg
        (fun m : Measure _ => m.map transcriptCount) he
  constructor
  · intro he
    cases x with
    | active s =>
      cases y with
      | active t =>
        left
        rw [unmarkedLengthLaw, unmarkedLengthLaw,
          transcript_read_projection μ h c hc s hx,
          transcript_read_projection ρ g d hd t hy] at he
        exact (FourthSegmentLawRecovery.complete_original_recovery μ ρ h g c d hc hd s t hx hy).2.1.mp he
      | pending b =>
        exact False.elim (notmix _ _ (active_length_zero_absent μ h c hc s hx)
          (terminal_length_law ρ g d hd (some b) hy) he)
      | delivered =>
        exact False.elim (notmix _ _ (active_length_zero_absent μ h c hc s hx)
          (terminal_length_law ρ g d hd none hy) he)
    | pending b =>
      cases y with
      | active t =>
        exact False.elim (notmix _ _ (active_length_zero_absent ρ g d hd t hy)
          (terminal_length_law μ h c hc (some b) hx) he.symm)
      | pending a => exact Or.inr ⟨term (some b),term (some a)⟩
      | delivered => exact Or.inr ⟨term (some b),term none⟩
    | delivered =>
      cases y with
      | active t =>
        exact False.elim (notmix _ _ (active_length_zero_absent ρ g d hd t hy)
          (terminal_length_law μ h c hc none hx) he.symm)
      | pending a => exact Or.inr ⟨term none,term (some a)⟩
      | delivered => exact Or.inr ⟨term none,term none⟩
  · rintro (he | ⟨hnx,hny⟩)
    · exact forward he
    · cases x with
      | active s => exact False.elim (hnx s rfl)
      | pending b =>
        rw [terminal_length_law μ h c hc (some b) hx]
        cases y with
        | active t => exact False.elim (hny t rfl)
        | pending a => rw [terminal_length_law ρ g d hd (some a) hy]
        | delivered => rw [terminal_length_law ρ g d hd none hy]
      | delivered =>
        rw [terminal_length_law μ h c hc none hx]
        cases y with
        | active t => exact False.elim (hny t rfl)
        | pending a => rw [terminal_length_law ρ g d hd (some a) hy]
        | delivered => rw [terminal_length_law ρ g d hd none hy]

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws
open FourthSegmentStoppedLaw NativeAcquiredPrefixState NativeAcquiredPrefixCylinder
open FourthSegmentLawRecovery.Residual
open NativeConditionalControl.DepthLaw NativeConditionalControl.Stopping
open NativeConditionalControl.Control

/-- Actual legal histories attain each terminal response from the same
reachable third-latched active cut. No new operation is installed. -/
theorem terminal_histories_reachable (h : List Operation) (r : Registers) (S : ℕ) (C : Counts)
    (h0 : run h = some (atPhase 3 r S C .p)) (tag : Option Letter) :
    ∃ g : List Operation, ∃ c : AcquiredNativeState,
      run g = some c ∧ c.source.finiteFields.control = terminalControl tag := by
  have he (b : Letter) : run (h ++ reads (pWord 0 b)) = some (pPending r S C 0 b) := by
    unfold run
    rw [execute_append]
    change execute initial h = some (atPhase 3 r S C .p) at h0
    rw [h0]
    simp only [Option.bind_some]
    fin_cases b <;> simp [pWord,loopWord,reads,pPending,atPhase,execute,nativeStep,
      nativeRead,finiteRead,payloadRead,payloadControl,completionControl,isReturn,countRead]
  cases tag with
  | some b => exact ⟨h ++ reads (pWord 0 b),pPending r S C 0 b,he b,rfl⟩
  | none =>
    refine ⟨(h ++ reads (pWord 0 0)) ++ [.stop 0],delivered (pPending r S C 0 0),?_,rfl⟩
    unfold run
    rw [execute_append]
    have hh := he 0
    unfold run at hh
    rw [hh]
    simp [execute,nativeStep,nativeStop,finiteStop,pPending,delivered]

theorem terminal_laws_eq_iff_tag (μ ρ : PMF Depth) (h g : List Operation)
    (c d : AcquiredNativeState) (hc : run h = some c) (hd : run g = some d)
    (a b : Option Letter)
    (ha : c.source.finiteFields.control = terminalControl a)
    (hb : d.source.finiteFields.control = terminalControl b) :
    transcriptLaw μ h c = transcriptLaw ρ g d ↔ a=b := by
  rw [terminal_transcript_law μ h c hc a ha,terminal_transcript_law ρ g d hd b hb,
    dirac_eq_dirac_iff]
  exact ⟨fun h => terminal_transcript_injective h,fun h => congrArg terminalTranscript h⟩

/-- The same zero-read length law does not determine the original native
permission to Stop0. This is the actual partial operation, not a free
terminal probe. -/
theorem zero_length_does_not_determine_stop0 (μ : PMF Depth) (h : List Operation)
    (r : Registers) (S : ℕ) (C : Counts)
    (h0 : run h = some (atPhase 3 r S C .p)) :
    ∃ (g₀ g₁ : List Operation) (c₀ c₁ : AcquiredNativeState),
      run g₀ = some c₀ ∧ run g₁ = some c₁ ∧
      unmarkedLengthLaw μ g₀ c₀ = unmarkedLengthLaw μ g₁ c₁ ∧
      (nativeStop c₀ 0).isSome = true ∧ nativeStop c₁ 0 = none := by
  obtain ⟨g₀,c₀,hg₀,hc₀⟩ := terminal_histories_reachable h r S C h0 (some 0)
  obtain ⟨g₁,c₁,hg₁,hc₁⟩ := terminal_histories_reachable h r S C h0 (some 1)
  refine ⟨g₀,g₁,c₀,c₁,hg₀,hg₁,?_,?_,?_⟩
  · rw [terminal_length_law μ g₀ c₀ hg₀ (some 0) hc₀,
      terminal_length_law μ g₁ c₁ hg₁ (some 1) hc₁]
  · simp [nativeStop,finiteStop,show c₀.source.finiteFields.control = .fourth (.pending 0) from hc₀]
  · simp [nativeStop,finiteStop,show c₁.source.finiteFields.control = .fourth (.pending 1) from hc₁]

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open TwoPhaseLengthWindow

/-- The signed window has rank 2n+1; this is an algebraic statement,
separate from attainment by a fixed installed prior. -/
theorem signed_window_rank {n : ℕ} (r : Weights n)
    (hi : Function.Injective r) (hlo : ∀ i, 1/3 ≤ r i) (hup : ∀ i, r i ≤ 2/5) :
    Module.finrank ℝ (LinearMap.range (collapsedWindow r)) = 2*n+1 := by
  rw [LinearMap.range_eq_top.mpr (collapsedWindow_surjective r hi hlo hup), finrank_top]
  simp [ActiveMass, Weights, Module.finrank_prod, two_mul]

private theorem append_terminal_independent {ι W : Type} [Fintype ι]
    [AddCommGroup W] [Module ℝ W] (v : ι → W)
    (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (Sum.elim (fun i => (v i,0)) (fun _ : Unit => (0,(1:ℝ)))) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  have hleft := congrArg Prod.fst hg
  have hright := congrArg Prod.snd hg
  have hx : ∑ i : ι, g (.inl i) • v i = 0 := by
    simpa [Prod.fst_sum] using hleft
  have hy : g (.inr ()) = 0 := by
    simpa [Prod.snd_sum] using hright
  intro i
  cases i with
  | inl j => exact hv _ hx j
  | inr u => cases u; exact hy

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws
open FourthSegmentStoppedLaw NativeAcquiredPrefixState NativeAcquiredPrefixCylinder
open FourthSegmentLawRecovery.Residual FourthSegmentLawRecovery.Length
open FourthSegmentLawRecovery.Rates FourthSegmentLawRecovery.RealAtoms
open NativeConditionalControl.DepthLaw NativeConditionalControl.Stopping
open TwoPhaseLengthWindow

/-- Original finite length observations, including the zero-length mass. -/
def actualLengthWindow {n : ℕ} (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) : ActiveMass n × ℝ :=
  let D := unmarkedLengthLaw μ h c
  ((fun j => (D {some (2*(j:ℕ)+1)}).toReal,
    fun j => (D {some (2*(j:ℕ)+2)}).toReal), (D {some 0}).toReal)

private theorem active_readout_eq {n : ℕ} (e : Fin n ↪ Depth)
    (μ : PMF Depth) (h : List Operation) (c : AcquiredNativeState)
    (hc : run h = some c) (s : ActivePhase)
    (hs : c.source.finiteFields.control = .fourth (.active s))
    (hμ : Supported e μ) :
    actualLengthWindow (n := n) μ h c =
      (window (indexedRates e) (indexedMass e (posterior μ h c hc) s),0) := by
  have hν : Supported e (posterior μ h c hc) := by
    intro k hk
    simp [posterior_apply,hμ k hk]
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change (unmarkedLengthLaw μ h c {some (2*(j:ℕ)+1)}).toReal = _
      rw [unmarkedLengthLaw,transcript_read_projection μ h c hc s hs,posterior_length_law μ h c hc]
      exact (actual_mixture_window e _ hν s j).1
    · funext j
      change (unmarkedLengthLaw μ h c {some (2*(j:ℕ)+2)}).toReal = _
      rw [unmarkedLengthLaw,transcript_read_projection μ h c hc s hs,posterior_length_law μ h c hc]
      exact (actual_mixture_window e _ hν s j).2
  · change (unmarkedLengthLaw μ h c {some 0}).toReal = 0
    rw [active_length_zero_absent μ h c hc s hs]
    rfl

private theorem terminal_readout_eq {n : ℕ} (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) (hc : run h = some c) (tag : Option Letter)
    (ht : c.source.finiteFields.control = terminalControl tag) :
    actualLengthWindow (n := n) μ h c = (0,1) := by
  unfold actualLengthWindow
  rw [terminal_length_law μ h c hc tag ht]
  apply Prod.ext
  · apply Prod.ext <;> funext j
    · have hn : (2*(j:ℕ)+1) ≠ 0 := by omega
      simp [Measure.dirac_apply',measurableSet_singleton,hn,Ne.symm hn]
    · have hn : (2*(j:ℕ)+2) ≠ 0 := by omega
      simp [Measure.dirac_apply',measurableSet_singleton,hn,Ne.symm hn]
  · simp [Measure.dirac_apply',measurableSet_singleton]

/-- Every fixed linear decoder for the actual length window on the native
survival rows and one attained terminal row needs at least 2n+1 coordinates. -/
theorem actual_length_decoder_lower_bound {n k : ℕ}
    (e : Fin n ↪ Depth) (μ : PMF Depth) (h : List Operation)
    (r : Registers) (S : ℕ) (C : Counts)
    (h0 : run h = some (atPhase 3 r S C .p))
    (hpos : ∀ i, μ (e i) ≠ 0) (hμ : Supported e μ)
    (g : List Operation) (d : AcquiredNativeState) (hd : run g = some d)
    (tag : Option Letter) (ht : d.source.finiteFields.control = terminalControl tag)
    (features : Sum (Sum (Fin n) (Fin n)) Unit → Fin k → ℝ)
    (decode : (Fin k → ℝ) →ₗ[ℝ] (ActiveMass n × ℝ))
    (hp : ∀ j : Fin n, decode (features (.inl (.inl j))) =
      actualLengthWindow μ (survivalHistory h j .p) (survivalState r S C j .p))
    (hb : ∀ j : Fin n, decode (features (.inl (.inr j))) =
      actualLengthWindow μ (survivalHistory h j .beta) (survivalState r S C j .beta))
    (hT : decode (features (.inr ())) = actualLengthWindow μ g d) :
    2*n+1 ≤ k := by
  let v : Sum (Fin n) (Fin n) → ActiveMass n :=
    Sum.elim
      (fun j : Fin n => indexedMass e
        (posterior μ (survivalHistory h j .p) (survivalState r S C j .p)
          (survival_history_legal h r S C h0 j .p)) .p)
      (fun j : Fin n => indexedMass e
        (posterior μ (survivalHistory h j .beta) (survivalState r S C j .beta)
          (survival_history_legal h r S C h0 j .beta)) .beta)
  have hi : LinearIndependent ℝ v := actual_survival_family_independent e μ h r S C h0 hpos
  let E := windowLinearEquiv (indexedRates e) (rate_injective.comp e.injective)
    (fun i => (rate_bounds (e i)).1) (fun i => (rate_bounds (e i)).2)
  let w : Sum (Fin n) (Fin n) → ActiveMass n := E ∘ v
  have hw : LinearIndependent ℝ w := hi.map' E.toLinearMap (LinearMap.ker_eq_bot_of_injective E.injective)
  have hc : decode ∘ features = Sum.elim (fun i => (w i,0)) (fun _ : Unit => (0,1)) := by
    funext i
    rcases i with i | u
    · rcases i with j | j
      · change decode (features (.inl (.inl j))) = (w (.inl j),0)
        rw [hp j,active_readout_eq e μ _ _ (survival_history_legal h r S C h0 j .p) .p rfl hμ]
        rfl
      · change decode (features (.inl (.inr j))) = (w (.inr j),0)
        rw [hb j,active_readout_eq e μ _ _ (survival_history_legal h r S C h0 j .beta) .beta rfl hμ]
        rfl
    · cases u
      change decode (features (.inr ())) = (0,1)
      rw [hT,terminal_readout_eq μ g d hd tag ht]
  have hLI : LinearIndependent ℝ features := LinearIndependent.of_comp decode
    (by rw [hc]; exact append_terminal_independent w hw)
  have hcard := hLI.fintype_card_le_finrank
  simpa [Module.finrank_pi,Fintype.card_sum,two_mul] using hcard

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws
open FourthSegmentStoppedLaw NativeAcquiredPrefixState NativeAcquiredPrefixCylinder
open FourthSegmentLawRecovery.Residual FourthSegmentLawRecovery.Length
open FourthSegmentLawRecovery.Rates FourthSegmentLawRecovery.RealAtoms
open NativeConditionalControl.DepthLaw NativeConditionalControl.Stopping
open NativeConditionalControl.Control
open TwoPhaseLengthWindow

/-- Terminal mark is the measurable event of an original visible terminal
control at the initial transcript index, not a new paid read. -/
def terminalMarkEvent (tag : Option Letter) : Set Transcript :=
  {t | t 0 = some ([],terminalControl tag)}

private theorem terminal_mark_measurable (tag : Option Letter) :
    MeasurableSet (terminalMarkEvent tag) :=
  (measurableSet_singleton (some ([],terminalControl tag) : Visible)).preimage
    (measurable_pi_apply 0)

private theorem terminal_control_injective :
    Function.Injective terminalControl := by
  intro x y h
  cases x <;> cases y <;> simp [terminalControl] at h ⊢
  all_goals exact h

/-- The initial mark distribution is exactly the three standard basis
rows for the respective terminal controls and zero for the active rows. -/
def actualMarks (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) : Option Letter → ℝ :=
  fun tag => (transcriptLaw μ h c (terminalMarkEvent tag)).toReal

private theorem active_marks_zero (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) (s : ActivePhase)
    (hs : c.source.finiteFields.control = .fourth (.active s)) :
    actualMarks μ h c = 0 := by
  funext tag
  unfold actualMarks transcriptLaw
  have hm : Measurable (fun z : Depth × Stream =>
      transcript c (rawTail z.2 (readLetters h).length)) :=
    (transcript_measurable c).comp (by unfold rawTail; fun_prop)
  rw [Measure.map_apply hm (terminal_mark_measurable tag)]
  have he : (fun z : Depth × Stream =>
      transcript c (rawTail z.2 (readLetters h).length)) ⁻¹' (terminalMarkEvent tag) = ∅ := by
    ext z
    cases tag <;> simp [terminalMarkEvent, transcript, visible, nativeDrive, hs, terminalControl]
  rw [he, measure_empty]
  rfl

private theorem terminal_marks_basis (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) (hc : run h = some c) (tag : Option Letter)
    (ht : c.source.finiteFields.control = terminalControl tag) :
    actualMarks μ h c = Pi.single tag 1 := by
  funext a
  unfold actualMarks
  rw [terminal_transcript_law μ h c hc tag ht, Measure.dirac_apply' _ (terminal_mark_measurable a)]
  have he : terminalTranscript tag ∈ terminalMarkEvent a ↔ tag = a := by
    change terminalTranscript tag 0 = some ([],terminalControl a) ↔ tag = a
    have ht0 : terminalTranscript tag 0 = some ([],terminalControl tag) := by
      cases tag <;> rfl
    rw [ht0]
    simp only [Option.some.injEq, Prod.mk.injEq, true_and]
    exact ⟨fun h => terminal_control_injective h,fun h => congrArg terminalControl h⟩
  by_cases hx : tag = a
  · subst a
    simp [Set.indicator_of_mem (he.mpr rfl), Pi.single]
  · simp [Set.indicator_of_notMem (fun h => hx (he.mp h)),Pi.single,hx,Ne.symm hx]

/-- A finite original-response readout: the positive length probabilities
and the three initial terminal-control events. -/
def actualMarkedWindow {n : ℕ} (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) : ActiveMass n × (Option Letter → ℝ) :=
  ((actualLengthWindow (n := n) μ h c).1,actualMarks μ h c)

private theorem marked_active_eq {n : ℕ} (e : Fin n ↪ Depth)
    (μ : PMF Depth) (h : List Operation) (c : AcquiredNativeState)
    (hc : run h = some c) (s : ActivePhase)
    (hs : c.source.finiteFields.control = .fourth (.active s)) (hμ : Supported e μ) :
    actualMarkedWindow (n := n) μ h c =
      (window (indexedRates e) (indexedMass e (posterior μ h c hc) s),0) := by
  unfold actualMarkedWindow
  rw [active_readout_eq e μ h c hc s hs hμ,active_marks_zero μ h c s hs]

private theorem marked_terminal_eq {n : ℕ} (μ : PMF Depth) (h : List Operation)
    (c : AcquiredNativeState) (hc : run h = some c) (tag : Option Letter)
    (ht : c.source.finiteFields.control = terminalControl tag) :
    actualMarkedWindow (n := n) μ h c = (0,Pi.single tag 1) := by
  unfold actualMarkedWindow
  rw [terminal_readout_eq μ h c hc tag ht,terminal_marks_basis μ h c hc tag ht]

private theorem marked_blocks_independent {ι W : Type} [Fintype ι]
    [AddCommGroup W] [Module ℝ W] (v : ι → W)
    (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (Sum.elim (fun i => (v i,0))
      (fun a : Option Letter => (0,Pi.single a (1:ℝ)))) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  have hl := congrArg Prod.fst hg
  have hr := congrArg Prod.snd hg
  have hx : ∑ i : ι, g (.inl i) • v i = 0 := by
    simpa [Prod.fst_sum] using hl
  have hy : ∑ a : Option Letter, g (.inr a) • Pi.single a (1:ℝ) = 0 := by
    simpa [Prod.snd_sum] using hr
  have hi := (Fintype.linearIndependent_iff.mp (Pi.linearIndependent_single_one (Option Letter) ℝ))
    (fun a => g (.inr a)) hy
  intro i
  cases i with
  | inl j => exact hv _ hx j
  | inr a => exact hi a

/-- Any fixed linear decoder which recovers the actual marked finite
responses for the reachable histories needs at least 2n+3 coordinates.
The three terminal directions are genuine native response rows. -/
theorem actual_marked_decoder_lower_bound {n k : ℕ}
    (e : Fin n ↪ Depth) (μ : PMF Depth) (h : List Operation)
    (r : Registers) (S : ℕ) (C : Counts)
    (h0 : run h = some (atPhase 3 r S C .p))
    (hpos : ∀ i, μ (e i) ≠ 0) (hμ : Supported e μ)
    (g : Option Letter → List Operation) (d : Option Letter → AcquiredNativeState)
    (hd : ∀ a, run (g a) = some (d a))
    (ht : ∀ a, (d a).source.finiteFields.control = terminalControl a)
    (features : Sum (Sum (Fin n) (Fin n)) (Option Letter) → Fin k → ℝ)
    (decode : (Fin k → ℝ) →ₗ[ℝ] (ActiveMass n × (Option Letter → ℝ)))
    (hp : ∀ j : Fin n, decode (features (.inl (.inl j))) =
      actualMarkedWindow μ (survivalHistory h j .p) (survivalState r S C j .p))
    (hb : ∀ j : Fin n, decode (features (.inl (.inr j))) =
      actualMarkedWindow μ (survivalHistory h j .beta) (survivalState r S C j .beta))
    (hT : ∀ a, decode (features (.inr a)) = actualMarkedWindow μ (g a) (d a)) :
    2*n+3 ≤ k := by
  let v : Sum (Fin n) (Fin n) → ActiveMass n :=
    Sum.elim
      (fun j : Fin n => indexedMass e
        (posterior μ (survivalHistory h j .p) (survivalState r S C j .p)
          (survival_history_legal h r S C h0 j .p)) .p)
      (fun j : Fin n => indexedMass e
        (posterior μ (survivalHistory h j .beta) (survivalState r S C j .beta)
          (survival_history_legal h r S C h0 j .beta)) .beta)
  have hi : LinearIndependent ℝ v := actual_survival_family_independent e μ h r S C h0 hpos
  let E := windowLinearEquiv (indexedRates e) (rate_injective.comp e.injective)
    (fun i => (rate_bounds (e i)).1) (fun i => (rate_bounds (e i)).2)
  let w : Sum (Fin n) (Fin n) → ActiveMass n := E ∘ v
  have hw : LinearIndependent ℝ w := hi.map' E.toLinearMap (LinearMap.ker_eq_bot_of_injective E.injective)
  have hc : decode ∘ features = Sum.elim (fun i => (w i,0))
      (fun a : Option Letter => (0,Pi.single a (1:ℝ))) := by
    funext i
    rcases i with i | a
    · rcases i with j | j
      · change decode (features (.inl (.inl j))) = (w (.inl j),0)
        rw [hp j,marked_active_eq e μ _ _ (survival_history_legal h r S C h0 j .p) .p rfl hμ]
        rfl
      · change decode (features (.inl (.inr j))) = (w (.inr j),0)
        rw [hb j,marked_active_eq e μ _ _ (survival_history_legal h r S C h0 j .beta) .beta rfl hμ]
        rfl
    · change decode (features (.inr a)) = (0,Pi.single a 1)
      rw [hT a,marked_terminal_eq μ (g a) (d a) (hd a) a (ht a)]
  have hLI : LinearIndependent ℝ features := LinearIndependent.of_comp decode
    (by rw [hc]; exact marked_blocks_independent w hw)
  have hcard := hLI.fintype_card_le_finrank
  simpa [Module.finrank_pi,Fintype.card_sum,two_mul] using hcard

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

namespace D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
open D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws
open FourthSegmentStoppedLaw NativeAcquiredPrefixState NativeAcquiredPrefixCylinder
open FourthSegmentLawRecovery.Residual FourthSegmentLawRecovery.Length
open NativeConditionalControl.DepthLaw NativeConditionalControl.Stopping
open NativeConditionalControl.Control
open TwoPhaseLengthWindow

private theorem active_window_residual {n : ℕ} (e : Fin n ↪ Depth)
    (μ ρ : PMF Depth) (h g : List Operation)
    (c d : AcquiredNativeState) (hc : run h = some c) (hd : run g = some d)
    (s t : ActivePhase)
    (hs : c.source.finiteFields.control = .fourth (.active s))
    (ht : d.source.finiteFields.control = .fourth (.active t))
    (hμ : Supported e μ) (hρ : Supported e ρ)
    (he : (actualLengthWindow (n := n) μ h c).1 =
      (actualLengthWindow (n := n) ρ g d).1) :
    transcriptLaw μ h c = transcriptLaw ρ g d := by
  apply (native_length_window_iff_residual e μ ρ h g c d hc hd s t hs ht hμ hρ).mp
  constructor
  · intro j
    have hh := congrFun (congrArg Prod.fst he) j
    change (unmarkedLengthLaw μ h c {some (2*(j:ℕ)+1)}).toReal =
      (unmarkedLengthLaw ρ g d {some (2*(j:ℕ)+1)}).toReal at hh
    rwa [unmarkedLengthLaw,unmarkedLengthLaw,transcript_read_projection μ h c hc s hs,
      transcript_read_projection ρ g d hd t ht] at hh
  · intro j
    have hh := congrFun (congrArg Prod.snd he) j
    change (unmarkedLengthLaw μ h c {some (2*(j:ℕ)+2)}).toReal =
      (unmarkedLengthLaw ρ g d {some (2*(j:ℕ)+2)}).toReal at hh
    rwa [unmarkedLengthLaw,unmarkedLengthLaw,transcript_read_projection μ h c hc s hs,
      transcript_read_projection ρ g d hd t ht] at hh

/-- The 2n+1 finite unmarked readings exactly recover the entire remaining
read-length law on the actual fourth-segment domain for known finite support. -/
theorem actual_finite_window_iff_length_law {n : ℕ} (e : Fin n ↪ Depth)
    (μ ρ : PMF Depth) (h g : List Operation)
    (c d : AcquiredNativeState) (hc : run h = some c) (hd : run g = some d)
    (x y : FourthControl)
    (hx : c.source.finiteFields.control = .fourth x)
    (hy : d.source.finiteFields.control = .fourth y)
    (hμ : Supported e μ) (hρ : Supported e ρ) :
    actualLengthWindow (n := n) μ h c = actualLengthWindow (n := n) ρ g d ↔
      unmarkedLengthLaw μ h c = unmarkedLengthLaw ρ g d := by
  constructor
  · intro he
    have hzero := congrArg Prod.snd he
    change (unmarkedLengthLaw μ h c {some 0}).toReal =
      (unmarkedLengthLaw ρ g d {some 0}).toReal at hzero
    cases x with
    | active s =>
      cases y with
      | active t =>
        exact congrArg (fun m : Measure Transcript => m.map transcriptCount)
          (active_window_residual e μ ρ h g c d hc hd s t hx hy hμ hρ (congrArg Prod.fst he))
      | pending b =>
        rw [active_length_zero_absent μ h c hc s hx,
          terminal_length_law ρ g d hd (some b) hy] at hzero
        simp at hzero
      | delivered =>
        rw [active_length_zero_absent μ h c hc s hx,
          terminal_length_law ρ g d hd none hy] at hzero
        simp at hzero
    | pending b =>
      cases y with
      | active t =>
        rw [terminal_length_law μ h c hc (some b) hx,
          active_length_zero_absent ρ g d hd t hy] at hzero
        simp at hzero
      | pending a => rw [terminal_length_law μ h c hc (some b) hx,
          terminal_length_law ρ g d hd (some a) hy]
      | delivered => rw [terminal_length_law μ h c hc (some b) hx,
          terminal_length_law ρ g d hd none hy]
    | delivered =>
      cases y with
      | active t =>
        rw [terminal_length_law μ h c hc none hx,
          active_length_zero_absent ρ g d hd t hy] at hzero
        simp at hzero
      | pending a => rw [terminal_length_law μ h c hc none hx,
          terminal_length_law ρ g d hd (some a) hy]
      | delivered => rw [terminal_length_law μ h c hc none hx,
          terminal_length_law ρ g d hd none hy]
  · intro he
    unfold actualLengthWindow
    rw [he]

private theorem marks_cannot_match {a : Option Letter} :
    (0 : Option Letter → ℝ) ≠ Pi.single a 1 := by
  intro h
  have he := congrFun h a
  simp at he

private theorem single_mark_injective :
    Function.Injective (fun a : Option Letter => Pi.single a (1:ℝ)) := by
  intro a b h
  by_contra hab
  have he := congrFun h a
  simp [Pi.single,hab,Ne.symm hab] at he

/-- The 2n+3 marked finite readings are equivalent to the whole original
residual transcript law. Only actual visible terminal labels are added. -/
theorem actual_marked_window_iff_transcript {n : ℕ} (e : Fin n ↪ Depth)
    (μ ρ : PMF Depth) (h g : List Operation)
    (c d : AcquiredNativeState) (hc : run h = some c) (hd : run g = some d)
    (x y : FourthControl)
    (hx : c.source.finiteFields.control = .fourth x)
    (hy : d.source.finiteFields.control = .fourth y)
    (hμ : Supported e μ) (hρ : Supported e ρ) :
    actualMarkedWindow (n := n) μ h c = actualMarkedWindow (n := n) ρ g d ↔
      transcriptLaw μ h c = transcriptLaw ρ g d := by
  constructor
  · intro he
    have hm : actualMarks μ h c = actualMarks ρ g d := congrArg Prod.snd he
    have hw : (actualLengthWindow (n := n) μ h c).1 =
        (actualLengthWindow (n := n) ρ g d).1 :=
      congrArg (fun a : ActiveMass n × (Option Letter → ℝ) => a.1) he
    cases x with
    | active s =>
      cases y with
      | active t => exact active_window_residual e μ ρ h g c d hc hd s t hx hy hμ hρ hw
      | pending b =>
        rw [active_marks_zero μ h c s hx,terminal_marks_basis ρ g d hd (some b) hy] at hm
        exact False.elim (marks_cannot_match hm)
      | delivered =>
        rw [active_marks_zero μ h c s hx,terminal_marks_basis ρ g d hd none hy] at hm
        exact False.elim (marks_cannot_match hm)
    | pending b =>
      cases y with
      | active t =>
        rw [terminal_marks_basis μ h c hc (some b) hx,active_marks_zero ρ g d t hy] at hm
        exact False.elim (marks_cannot_match hm.symm)
      | pending a =>
        rw [terminal_marks_basis μ h c hc (some b) hx,terminal_marks_basis ρ g d hd (some a) hy] at hm
        exact (terminal_laws_eq_iff_tag μ ρ h g c d hc hd (some b) (some a) hx hy).mpr
          (single_mark_injective hm)
      | delivered =>
        rw [terminal_marks_basis μ h c hc (some b) hx,terminal_marks_basis ρ g d hd none hy] at hm
        exact (terminal_laws_eq_iff_tag μ ρ h g c d hc hd (some b) none hx hy).mpr
          (single_mark_injective hm)
    | delivered =>
      cases y with
      | active t =>
        rw [terminal_marks_basis μ h c hc none hx,active_marks_zero ρ g d t hy] at hm
        exact False.elim (marks_cannot_match hm.symm)
      | pending a =>
        rw [terminal_marks_basis μ h c hc none hx,terminal_marks_basis ρ g d hd (some a) hy] at hm
        exact (terminal_laws_eq_iff_tag μ ρ h g c d hc hd none (some a) hx hy).mpr
          (single_mark_injective hm)
      | delivered => exact (terminal_laws_eq_iff_tag μ ρ h g c d hc hd none none hx hy).mpr rfl
  · intro he
    have hD := congrArg (fun m : Measure Transcript => m.map transcriptCount) he
    change unmarkedLengthLaw μ h c = unmarkedLengthLaw ρ g d at hD
    unfold actualMarkedWindow actualLengthWindow actualMarks
    rw [hD,he]

end D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient

#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.collapsedWindow_eq_iff
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.kernel_exact
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.collapsedWindow_surjective
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.terminal_transcript_injective
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.terminal_native_transcript
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.terminal_transcript_count
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.terminal_transcript_law
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.terminal_length_law
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.active_length_zero_absent
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.actual_terminal_fibers
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.terminal_histories_reachable
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.terminal_laws_eq_iff_tag
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.zero_length_does_not_determine_stop0
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.signed_window_rank
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.actual_length_decoder_lower_bound
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.actual_marked_decoder_lower_bound
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.actual_finite_window_iff_length_law
#print axioms D5.S3.Observer.ProbabilisticClosure.TrajectoryLaws.FinitePhase.TerminalLengthQuotient.actual_marked_window_iff_transcript
