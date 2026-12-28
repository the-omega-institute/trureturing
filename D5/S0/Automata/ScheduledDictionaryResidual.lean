/- GID: D5/S0/Automata/ScheduledDictionaryResidual
   generality: G
   mirror-B: D5/B/S0/Automata/ScheduledDictionaryResidual
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Pigeonhole, mathlib/module/Mathlib.Data.Fintype.Pi, mathlib/module/Mathlib.Data.Fintype.Sigma]
   utility: none
   digest: For every finite binary-pattern dictionary with arbitrary absolute-time label-set schedules, effective full-window ultimate periodicity characterizes finite exact Mealy reporting; explicit residual signatures give the attained minimum state count even with an infinite label universe. -/



import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Scheduled dictionary reporting and exact residual minimization

Research #477 and Requests #4301 concern one nonempty pattern and a purely
periodic output table. The numerical pure-periodic state formula belongs to
the separate preregistered #47788 and is not reproduced here.

The repository's `FiniteKernelDFAO` uses the same left-to-right list-fold
transition carrier; `DFAOStateLowerBound` supplies a Moore output interface.
Transition outputs are needed here (and are not attached to old states),
so we use a local Mealy carrier and prove equivalence to explicit emitted
traces. No unrestricted DFA separator bound is asserted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Automata.ScheduledDictionaryResidual

/-- The last at most `D` input bits in chronological order. -/
def suffix (D : ℕ) (h : List Bool) : List Bool :=
  h.drop (h.length - D)

theorem suffix_append (D : ℕ) (h u : List Bool) (hu : D ≤ u.length) :
    suffix D (h ++ u) = suffix D u := by
  unfold suffix
  rw [List.length_append, List.drop_append]
  have he : h.length + u.length - D = h.length + (u.length - D) := by omega
  rw [he, List.drop_eq_nil_of_le (by omega), List.nil_append]
  congr 1
  omega

theorem suffix_length (D : ℕ) (h : List Bool) (hh : D ≤ h.length) :
    (suffix D h).length = D := by
  simp [suffix]
  omega

theorem suffix_of_full (D : ℕ) (u : List Bool) (hu : u.length = D) :
    suffix D u = u := by simp [suffix, hu]

/-- A target satisfying the window law; outside the full-window regime its
values are unconstrained. The effective table is only observed on D-bit words. -/
structure WindowReporter (D : ℕ) (Output : Type) where
  target : List Bool → Output
  effective : ℕ → List Bool → Output
  long : ∀ h, D ≤ h.length → target h = effective h.length (suffix D h)

/-- Future terminal-output residuals use nonempty continuations: the last
output already produced by the history is not part of a future Mealy trace. -/
def residual {D : ℕ} {Output : Type} (R : WindowReporter D Output)
    (h : List Bool) : {u : List Bool // u ≠ []} → Output :=
  fun u => R.target (h ++ u.1)

/-- Equality of these signatures exactly equals equality of future residuals. -/
def shortTable {D : ℕ} {Output : Type} (R : WindowReporter D Output)
    (h : List Bool) : (i : Fin D) → (Fin i.val → Bool) → Option Output :=
  fun i bits => if i.val = 0 then none else some (R.target (h ++ List.ofFn bits))

def longTail {D : ℕ} {Output : Type} (R : WindowReporter D Output)
    (h : List Bool) : ℕ → (Fin D → Bool) → Output :=
  fun k bits => R.effective (h.length + D + k) (List.ofFn bits)

theorem residual_eq_iff_signature {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (hD : 0 < D) (h g : List Bool) :
    residual R h = residual R g ↔
      shortTable R h = shortTable R g ∧ longTail R h = longTail R g := by
  constructor
  · intro he
    constructor
    · funext i bits
      by_cases hi : i.val = 0
      · simp [shortTable, hi]
      · have hne : List.ofFn bits ≠ [] := by
          intro hn
          have := congrArg List.length hn
          simp at this
          exact hi this
        have hh := congrFun he ⟨List.ofFn bits, hne⟩
        simpa [shortTable, hi, residual] using congrArg some hh
    · funext k bits
      let w := List.replicate k false ++ List.ofFn bits
      have hw : w.length = k + D := by simp [w]
      have hne : w ≠ [] := by
        intro hz
        have := congrArg List.length hz
        simp [hw] at this
        omega
      have hh := congrFun he ⟨w, hne⟩
      change R.target (h ++ w) = R.target (g ++ w) at hh
      rw [R.long _ (by simp [hw]; omega), R.long _ (by simp [hw]; omega),
        suffix_append D h w (by omega), suffix_append D g w (by omega)] at hh
      have hws : suffix D w = List.ofFn bits := by
        rw [show w = List.replicate k false ++ List.ofFn bits by rfl,
          suffix_append D _ _ (by simp), suffix_of_full D _ (by simp)]
      rw [hws] at hh
      simpa only [longTail, List.length_append, hw, Nat.add_assoc, Nat.add_comm D k] using hh
  · rintro ⟨hs, hl⟩
    funext u
    rcases u with ⟨u, hu⟩
    change R.target (h ++ u) = R.target (g ++ u)
    by_cases hshort : u.length < D
    · have hpos : u.length ≠ 0 := fun hz => hu (List.eq_nil_iff_length_eq_zero.mpr hz)
      let i : Fin D := ⟨u.length, hshort⟩
      let bits : Fin i.val → Bool := fun j => u[j.val]
      have hbits : List.ofFn bits = u := List.ofFn_getElem
      have hh := congrFun (congrFun hs i) bits
      simpa [shortTable, i, hpos, hbits] using hh
    · have huD : D ≤ u.length := by omega
      let k := u.length - D
      let v := suffix D u
      have hv : v.length = D := suffix_length D u huD
      let bits : Fin D → Bool := fun j => v[j.val]'(by omega)
      have hbits : List.ofFn bits = v := by
        apply List.ext_get (by simp [hv])
        intro n hn hm
        simp [bits]
      have hh := congrFun (congrFun hl k) bits
      change R.effective (h.length + D + k) (List.ofFn bits) =
        R.effective (g.length + D + k) (List.ofFn bits) at hh
      rw [hbits] at hh
      rw [R.long _ (by simp; omega), R.long _ (by simp; omega),
        suffix_append D h u huD, suffix_append D g u huD]
      rw [show h.length + D + k = h.length + u.length by omega,
        show g.length + D + k = g.length + u.length by omega] at hh
      simpa [v, List.length_append] using hh

/-- The literal reporting rule: union all scheduled labels of matching
nonempty patterns, allowing overlaps, repeated labels and blank sets. -/
def dictionaryReport {Label : Type} [DecidableEq Label]
    (patterns : Finset (List Bool)) (A : ℕ → List Bool → Finset Label)
    (t : ℕ) (h : List Bool) : Finset Label :=
  (patterns.filter (fun p => p <:+ h)).biUnion (A t)

theorem suffix_matches_iff (D : ℕ) (p h : List Bool) (hp : p.length ≤ D) :
    p <:+ h ↔ p <:+ suffix D h := by
  constructor
  · intro hm
    rw [List.suffix_iff_eq_drop] at hm
    rw [hm]
    exact List.drop_suffix_drop_left _ (by omega)
  · intro hm
    exact hm.trans (List.drop_suffix _ _)

/-- No semantic assumption on the pattern schedules is needed for the
window law. In particular, raw aperiodic schedules may be masked by unions. -/
def dictionaryWindow {Label : Type} [DecidableEq Label]
    (D : ℕ) (patterns : Finset (List Bool))
    (hpatterns : ∀ p ∈ patterns, 0 < p.length ∧ p.length ≤ D)
    (A : ℕ → List Bool → Finset Label) : WindowReporter D (Finset Label) where
  target h := dictionaryReport patterns A h.length h
  effective t h := dictionaryReport patterns A t h
  long h _ := by
    unfold dictionaryReport
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hm⟩
      exact ⟨hp, (suffix_matches_iff D p h (hpatterns p hp).2).mp hm⟩
    · rintro ⟨hp, hm⟩
      exact ⟨hp, (suffix_matches_iff D p h (hpatterns p hp).2).mpr hm⟩

/-- The same left-to-right list-fold transition convention as the
repository's output automata, with the output emitted on transitions. -/
structure Mealy (State Output : Type) where
  start : State
  step : State → Bool → State
  report : State → Bool → Output

def Mealy.run {State Output : Type} (M : Mealy State Output)
    (h : List Bool) : State := h.foldl M.step M.start

def Mealy.Correct {D : ℕ} {State Output : Type} (M : Mealy State Output)
    (R : WindowReporter D Output) : Prop :=
  ∀ h b, M.report (M.run h) b = R.target (h ++ [b])

theorem state_eq_imp_residual_eq {D : ℕ} {State Output : Type}
    (R : WindowReporter D Output) (M : Mealy State Output)
    (hm : M.Correct R) (h g : List Bool)
    (he : M.run h = M.run g) : residual R h = residual R g := by
  funext u
  obtain ⟨u, hu⟩ := u
  rcases List.eq_nil_or_concat u with hn | ⟨v,b,rfl⟩
  · contradiction
  · have hv : M.run (h ++ v) = M.run (g ++ v) := by
      simp only [Mealy.run, List.foldl_append] at he ⊢
      rw [he]
    simp only [residual, List.concat_eq_append]
    rw [← List.append_assoc, ← List.append_assoc, ← hm, ← hm, hv]

/-- Right congruence is for future residuals: one bit's immediate output
and the residual after the bit are both determined. -/
theorem residual_step {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (h g : List Bool)
    (he : residual R h = residual R g) (b : Bool) :
    residual R (h ++ [b]) = residual R (g ++ [b]) := by
  funext u
  have hh := congrFun he ⟨[b] ++ u.val, by simp⟩
  simpa only [residual, List.append_assoc] using hh

theorem residual_report {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (h g : List Bool)
    (he : residual R h = residual R g) (b : Bool) :
    R.target (h ++ [b]) = R.target (g ++ [b]) :=
  congrFun he ⟨[b], by simp⟩

def ResidualState {D : ℕ} {Output : Type} (R : WindowReporter D Output) :=
  ↥(Set.range (residual R))

def reached {D : ℕ} {Output : Type} (R : WindowReporter D Output)
    (h : List Bool) : ResidualState R := ⟨residual R h, h, rfl⟩

noncomputable def representative {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (s : ResidualState R) : List Bool :=
  Classical.choose s.property

theorem representative_spec {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (s : ResidualState R) :
    residual R (representative R s) = s.val :=
  Classical.choose_spec s.property

/-- The exact canonical quotient, whose states are reached residuals. -/
noncomputable def canonical {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) : Mealy (ResidualState R) Output where
  start := reached R []
  step s b := reached R (representative R s ++ [b])
  report s b := R.target (representative R s ++ [b])

theorem canonical_run {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (h : List Bool) :
    (canonical R).run h = reached R h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h b ih =>
    rw [Mealy.run, List.foldl_append]
    change (canonical R).step ((canonical R).run h) b = reached R (h ++ [b])
    rw [ih]
    apply Subtype.ext
    apply residual_step
    exact representative_spec R (reached R h)

theorem canonical_correct {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) : (canonical R).Correct R := by
  intro h b
  rw [canonical_run]
  apply residual_report
  exact representative_spec R (reached R h)

/-- Every correct reporter has at least as many states as the reached
residual quotient, without requiring all its own states to be reachable. -/
theorem canonical_card_le {D : ℕ} {State Output : Type} [Finite State]
    (R : WindowReporter D Output) (M : Mealy State Output) (hm : M.Correct R) :
    Nat.card (ResidualState R) ≤ Nat.card State := by
  apply Nat.card_le_card_of_injective (fun s => M.run (representative R s))
  intro a b hab
  apply Subtype.ext
  rw [← representative_spec R a, ← representative_spec R b]
  exact state_eq_imp_residual_eq R M hm _ _ hab

def HasFiniteReporter {D : ℕ} {Output : Type} (R : WindowReporter D Output) : Prop :=
  ∃ State : Type, ∃ _ : Finite State, ∃ M : Mealy State Output, M.Correct R

theorem finiteReporter_iff_finite_residual {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) :
    HasFiniteReporter R ↔ Finite (ResidualState R) := by
  constructor
  · rintro ⟨State, hfinite, M, hm⟩
    let := hfinite
    apply Finite.of_injective (fun s => M.run (representative R s))
    intro a b hab
    apply Subtype.ext
    rw [← representative_spec R a, ← representative_spec R b]
    exact state_eq_imp_residual_eq R M hm _ _ hab
  · intro hf
    exact ⟨ResidualState R, hf, canonical R, canonical_correct R⟩

/-- Only the effective tables on full windows are tested. The time origin
is immaterial to ultimate periodicity but the startup remains in signatures. -/
def UltimatelyPeriodic {D : ℕ} {Output : Type} (R : WindowReporter D Output) : Prop :=
  ∃ N q : ℕ, 0 < q ∧ ∀ t, N ≤ t → ∀ bits : Fin D → Bool,
    R.effective (t + q) (List.ofFn bits) = R.effective t (List.ofFn bits)

theorem ultimatelyPeriodic_of_finiteReporter {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (hD : 0 < D)
    (hf : HasFiniteReporter R) : UltimatelyPeriodic R := by
  obtain ⟨State,hfin,M,hm⟩ := hf
  let := hfin
  let s : ℕ → State := fun t => M.run (List.replicate t false)
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite s
  have aux (i j : ℕ) (hij : i < j) (he : s i = s j) : UltimatelyPeriodic R := by
    have hres := state_eq_imp_residual_eq R M hm _ _ he
    have ht := ((residual_eq_iff_signature R hD _ _).mp hres).2
    refine ⟨i + D, j - i, by omega, ?_⟩
    intro t ht0 bits
    have hh := congrFun (congrFun ht (t - (i + D))) bits
    simp only [longTail, List.length_replicate] at hh
    rw [show i + D + (t - (i + D)) = t by omega,
      show j + D + (t - (i + D)) = t + (j-i) by omega] at hh
    exact hh.symm
  by_cases h : i < j
  · exact aux i j h he
  · exact aux j i (by omega) he.symm

/-- Repeated application of a positive eventual period. -/
theorem periodic_multiple {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (N q : ℕ)
    (hp : ∀ t, N ≤ t → ∀ bits : Fin D → Bool,
      R.effective (t + q) (List.ofFn bits) = R.effective t (List.ofFn bits))
    (t : ℕ) (ht : N ≤ t) (m : ℕ) (bits : Fin D → Bool) :
    R.effective (t + q*m) (List.ofFn bits) = R.effective t (List.ofFn bits) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hp _ (by omega), ih]

def tailFrom {D : ℕ} {Output : Type} (R : WindowReporter D Output)
    (t : ℕ) : ℕ → (Fin D → Bool) → Output :=
  fun k bits => R.effective (t+k) (List.ofFn bits)

theorem finite_tail_range_of_periodic {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (hp : UltimatelyPeriodic R) :
    Finite ↥(Set.range (tailFrom R)) := by
  obtain ⟨N,q,hq,hp⟩ := hp
  have hfin : (Set.range (fun t : Fin (N+q) => tailFrom R t.val)).Finite :=
    Set.finite_range _
  rw [Set.finite_coe_iff]
  apply hfin.subset
  rintro f ⟨t,rfl⟩
  by_cases ht : t < N
  · exact ⟨⟨t,by omega⟩,rfl⟩
  · let a := N + ((t-N)%q)
    have ha : a < N+q := by
      have := Nat.mod_lt (t-N) hq
      omega
    refine ⟨⟨a,ha⟩,?_⟩
    funext k bits
    change R.effective (a+k) (List.ofFn bits) = R.effective (t+k) (List.ofFn bits)
    have hsum : t = a + q*((t-N)/q) := by
      have := Nat.mod_add_div (t-N) q
      dsimp [a]
      omega
    have hh := periodic_multiple R N q hp (a+k) (by dsimp [a]; omega) ((t-N)/q) bits
    rw [show a + k + q*((t-N)/q) = t+k by omega] at hh
    exact hh.symm

/-- Truncating an old history before appending new input does not alter the
resulting suffix. This is the finite-memory reduction used below. -/
theorem suffix_append_stable (D : ℕ) (h u : List Bool) (hh : D ≤ h.length) :
    suffix D (suffix D h ++ u) = suffix D (h ++ u) := by
  by_cases hu : D ≤ u.length
  · rw [suffix_append D _ _ hu, suffix_append D _ _ hu]
  · unfold suffix
    have hs : (h.drop (h.length - D)).length = D := by
      rw [List.length_drop]
      omega
    rw [List.length_append, hs,
      show D + u.length - D = u.length by omega,
      List.drop_append_of_le_length (by omega),
      List.drop_drop, List.length_append,
      List.drop_append_of_le_length (by omega)]
    congr 1
    congr 1
    omega

def BoundedWord (D : ℕ) := {w : List Bool // w.length ≤ D}

def encodeBounded (D : ℕ) (w : BoundedWord D) :
    Σ n : Fin (D+1), (Fin n.val → Bool) :=
  ⟨⟨w.val.length, by have := w.property; omega⟩, fun i => w.val[i.val]⟩

theorem encodeBounded_injective (D : ℕ) : Function.Injective (encodeBounded D) := by
  intro a b he
  have hd := congrArg (fun p : Σ n : Fin (D+1), (Fin n.val → Bool) =>
    List.ofFn p.2) he
  change List.ofFn (fun i : Fin a.val.length => a.val[i.val]) =
    List.ofFn (fun i : Fin b.val.length => b.val[i.val]) at hd
  apply Subtype.ext
  simpa using hd

theorem finite_boundedWord (D : ℕ) : Finite (BoundedWord D) :=
  Finite.of_injective (encodeBounded D) (encodeBounded_injective D)

def boundedSuffix (D : ℕ) (h : List Bool) : BoundedWord D :=
  ⟨suffix D h, by simp [suffix]; omega⟩

/-- Same bounded memory and same effective tail (starting now) imply
future-residual equality even for infinite output-label universes. -/
theorem residual_eq_of_memory_and_tail {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (h g : List Bool)
    (hs : suffix D h = suffix D g)
    (ht : tailFrom R h.length = tailFrom R g.length) :
    residual R h = residual R g := by
  by_cases hh : h.length < D
  · have hl : (suffix D h).length < D := by
      simp [suffix]
      omega
    have hg : g.length < D := by
      by_contra hn
      rw [hs, suffix_length D g (by omega)] at hl
      omega
    have he : h = g := by
      simpa [suffix, show h.length - D = 0 by omega,
        show g.length-D=0 by omega] using hs
    rw [he]
  · have hg : D ≤ g.length := by
      by_contra hn
      have hlen := congrArg List.length hs
      rw [suffix_length D h (by omega)] at hlen
      simp [suffix] at hlen
      omega
    funext u
    change R.target (h ++ u.val) = R.target (g ++ u.val)
    have hwindow : suffix D (h ++ u.val) = suffix D (g ++ u.val) := by
      rw [← suffix_append_stable D h u.val (by omega),
        ← suffix_append_stable D g u.val hg, hs]
    let v := suffix D (h ++ u.val)
    have hv : v.length = D := suffix_length D _ (by simp; omega)
    let bits : Fin D → Bool := fun i => v[i.val]'(by omega)
    have hbits : List.ofFn bits = v := by
      apply List.ext_get (by simp [hv])
      intro n hn hm
      simp [bits]
    have he := congrFun (congrFun ht u.val.length) bits
    change R.effective (h.length+u.val.length) (List.ofFn bits) =
      R.effective (g.length+u.val.length) (List.ofFn bits) at he
    rw [hbits] at he
    rw [R.long _ (by simp; omega), R.long _ (by simp; omega), ← hwindow]
    simpa [v] using he

/-- In fact no finiteness assumption on the output type is necessary.
There are finitely many bounded suffix memories, and an ultimately
periodic effective clock has finitely many tails. -/
theorem finiteReporter_of_ultimatelyPeriodic {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (hp : UltimatelyPeriodic R) :
    HasFiniteReporter R := by
  classical
  rw [finiteReporter_iff_finite_residual]
  let : Finite ↥(Set.range (tailFrom R)) := finite_tail_range_of_periodic R hp
  let : Finite (BoundedWord D) := finite_boundedWord D
  let code : ResidualState R →
      BoundedWord D × ↥(Set.range (tailFrom R)) :=
    fun s => (boundedSuffix D (representative R s),
      ⟨tailFrom R (representative R s).length, (representative R s).length, rfl⟩)
  apply Finite.of_injective code
  intro a b he
  have hs := congrArg (fun x => x.1.val) he
  have ht := congrArg (fun x => x.2.val) he
  change suffix D (representative R a) = suffix D (representative R b) at hs
  change tailFrom R (representative R a).length = tailFrom R (representative R b).length at ht
  apply Subtype.ext
  rw [← representative_spec R a, ← representative_spec R b]
  exact residual_eq_of_memory_and_tail R _ _ hs ht

theorem finiteReporter_iff_ultimatelyPeriodic {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (hD : 0 < D) :
    HasFiniteReporter R ↔ UltimatelyPeriodic R :=
  ⟨ultimatelyPeriodic_of_finiteReporter R hD,
    finiteReporter_of_ultimatelyPeriodic R⟩

/-- Literal dictionary specialization, without any finite-label assumption. -/
theorem dictionary_finite_iff_effective_periodic {Label : Type} [DecidableEq Label]
    (D : ℕ) (hD : 0 < D) (patterns : Finset (List Bool))
    (hpatterns : ∀ p ∈ patterns, 0 < p.length ∧ p.length ≤ D)
    (A : ℕ → List Bool → Finset Label) :
    HasFiniteReporter (dictionaryWindow D patterns hpatterns A) ↔
      ∃ N q : ℕ, 0 < q ∧ ∀ t, N ≤ t → ∀ bits : Fin D → Bool,
        dictionaryReport patterns A (t+q) (List.ofFn bits) =
        dictionaryReport patterns A t (List.ofFn bits) :=
  finiteReporter_iff_ultimatelyPeriodic _ hD

/-- Every future input bit produces exactly one output. This explicit
trace includes all successive nonempty prefix reports, not the old report. -/
def futureTrace {D : ℕ} {Output : Type} (R : WindowReporter D Output)
    (h : List Bool) : List Bool → List Output
  | [] => []
  | b :: u => R.target (h ++ [b]) :: futureTrace R (h ++ [b]) u

theorem futureTrace_of_residual_eq {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (h g : List Bool)
    (he : residual R h = residual R g) (u : List Bool) :
    futureTrace R h u = futureTrace R g u := by
  induction u generalizing h g with
  | nil => rfl
  | cons b u ih =>
    simp only [futureTrace]
    rw [residual_report R h g he b, ih _ _ (residual_step R h g he b)]

theorem futureTrace_terminal {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (h u : List Bool) (b : Bool) :
    futureTrace R h (u ++ [b]) = futureTrace R h u ++ [R.target ((h ++ u) ++ [b])] := by
  induction u generalizing h with
  | nil => simp [futureTrace]
  | cons c u ih =>
    simp only [List.cons_append, futureTrace, ih]
    congr 2
    simp [List.append_assoc]

theorem residual_eq_iff_futureTrace {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (h g : List Bool) :
    residual R h = residual R g ↔ ∀ u, futureTrace R h u = futureTrace R g u := by
  constructor
  · exact futureTrace_of_residual_eq R h g
  · intro he
    funext u
    obtain ⟨u,hu⟩ := u
    rcases List.eq_nil_or_concat u with hn | ⟨v,b,rfl⟩
    · contradiction
    · have hh := he (v ++ [b])
      rw [futureTrace_terminal, futureTrace_terminal, he v] at hh
      have hl := List.append_cancel_left hh
      simpa only [residual, List.concat_eq_append, List.append_assoc,
        List.cons.injEq, and_true] using hl

def SignatureState {D : ℕ} {Output : Type} (R : WindowReporter D Output) :=
  ↥(Set.range (fun h => (shortTable R h, longTail R h)))

/-- The signature classes and the canonical reachable states coincide
bijectively. This gives the exact finite state count when a reporter exists. -/
noncomputable def residualSignatureEquiv {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (hD : 0 < D) : ResidualState R ≃ SignatureState R :=
  Equiv.ofBijective
    (fun s => ⟨(shortTable R (representative R s), longTail R (representative R s)), _, rfl⟩)
    (by
      constructor
      · intro a b he
        have hp := Subtype.ext_iff.mp he
        apply Subtype.ext
        rw [← representative_spec R a, ← representative_spec R b]
        exact (residual_eq_iff_signature R hD _ _).mpr
          ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      · intro s
        obtain ⟨h,hh⟩ := s.property
        refine ⟨reached R h, ?_⟩
        apply Subtype.ext
        have he := (residual_eq_iff_signature R hD _ _).mp
          (representative_spec R (reached R h))
        change (shortTable R (representative R (reached R h)),
          longTail R (representative R (reached R h))) = s.val
        rw [he.1, he.2]
        exact hh)

theorem signature_card_le_every_reporter {D : ℕ} {State Output : Type} [Finite State]
    (R : WindowReporter D Output) (hD : 0 < D)
    (M : Mealy State Output) (hm : M.Correct R) :
    Nat.card (SignatureState R) ≤ Nat.card State := by
  rw [← Nat.card_congr (residualSignatureEquiv R hD)]
  exact canonical_card_le R M hm

/-- The lower bound is attained whenever the effective schedule is ultimately
periodic, so the number of distinct signatures is exactly the minimum. -/
theorem exists_exact_signature_card {D : ℕ} {Output : Type}
    (R : WindowReporter D Output) (hD : 0 < D) (hp : UltimatelyPeriodic R) :
    ∃ State : Type, ∃ _ : Finite State, ∃ M : Mealy State Output,
      M.Correct R ∧ Nat.card State = Nat.card (SignatureState R) := by
  have hf := (finiteReporter_iff_finite_residual R).mp
    (finiteReporter_of_ultimatelyPeriodic R hp)
  exact ⟨ResidualState R, hf, canonical R, canonical_correct R,
    Nat.card_congr (residualSignatureEquiv R hD)⟩

/-- One scheduled singleton label on pattern 0 masks every scheduled
occurrence of the same label on pattern 10. -/
def redundantPatterns : Finset (List Bool) := {[false], [true,false]}

def redundantSchedule (B : ℕ → Bool) (t : ℕ) (p : List Bool) : Finset Unit :=
  if p = [false] then {()} else if p = [true,false] ∧ B t = true then {()} else ∅

theorem redundant_schedule_hidden (B : ℕ → Bool) (t : ℕ) (h : List Bool) :
    dictionaryReport redundantPatterns (redundantSchedule B) t h =
      if [false] <:+ h then {()} else ∅ := by
  classical
  ext u
  cases u
  simp only [dictionaryReport, Finset.mem_biUnion, Finset.mem_filter]
  by_cases hm : [false] <:+ h
  · simp only [hm, ↓reduceIte, Finset.mem_singleton]
    constructor
    · intro _; trivial
    · intro _
      exact ⟨[false], by simp [redundantPatterns, hm], by simp [redundantSchedule]⟩
  · simp only [hm, ↓reduceIte, Finset.notMem_empty, iff_false]
    rintro ⟨p, ⟨hp,hs⟩, _⟩
    have hcases : p = [false] ∨ p = [true,false] := by
      simpa [redundantPatterns] using hp
    rcases hcases with rfl | rfl
    · exact hm hs
    · exact hm ((show [false] <:+ [true,false] by decide).trans hs)

theorem redundant_schedule_raw_recovers (B : ℕ → Bool) (t : ℕ) :
    (() : Unit) ∈ redundantSchedule B t [true,false] ↔ B t = true := by
  by_cases h : B t = true <;> simp [redundantSchedule, h]

/-- Arbitrary hidden raw schedule bits do not obstruct a finite reporter.
The full effective schedule is constant in time, even if those bits are
not ultimately periodic. -/
theorem redundant_schedule_finite (B : ℕ → Bool) :
    HasFiniteReporter (dictionaryWindow 2 redundantPatterns
      (by intro p hp; simp [redundantPatterns] at hp; rcases hp with rfl | rfl <;> decide)
      (redundantSchedule B)) := by
  apply (dictionary_finite_iff_effective_periodic 2 (by decide) _ _ _).mpr
  refine ⟨0,1,by decide,?_⟩
  intro t _ bits
  rw [redundant_schedule_hidden, redundant_schedule_hidden]

/-- Actual machine trace, with one report per transition. -/
def Mealy.traceFrom {State Output : Type} (M : Mealy State Output)
    (s : State) : List Bool → List Output
  | [] => []
  | b :: u => M.report s b :: M.traceFrom (M.step s b) u

theorem Mealy.run_snoc {State Output : Type} (M : Mealy State Output)
    (h : List Bool) (b : Bool) : M.run (h ++ [b]) = M.step (M.run h) b := by
  simp [Mealy.run, List.foldl_append]

theorem Mealy.traceFrom_append {State Output : Type} (M : Mealy State Output)
    (s : State) (h u : List Bool) :
    M.traceFrom s (h ++ u) = M.traceFrom s h ++ M.traceFrom (h.foldl M.step s) u := by
  induction h generalizing s with
  | nil => rfl
  | cons b h ih =>
    simp [Mealy.traceFrom, ih]

theorem machine_trace_of_correct {D : ℕ} {State Output : Type}
    (R : WindowReporter D Output) (M : Mealy State Output)
    (hm : M.Correct R) (h u : List Bool) :
    M.traceFrom (M.run h) u = futureTrace R h u := by
  induction u generalizing h with
  | nil => rfl
  | cons b u ih =>
    simp only [Mealy.traceFrom, futureTrace]
    rw [hm h b, ← M.run_snoc, ih]

/-- Local transition correctness is equivalent to equality of every actual
emitted trace from the fixed initial state. -/
theorem correct_iff_actual_trace {D : ℕ} {State Output : Type}
    (R : WindowReporter D Output) (M : Mealy State Output) :
    M.Correct R ↔ ∀ h, M.traceFrom M.start h = futureTrace R [] h := by
  constructor
  · intro hm h
    exact machine_trace_of_correct R M hm [] h
  · intro he h b
    have hh := he (h ++ [b])
    rw [M.traceFrom_append, futureTrace_terminal, ← he h] at hh
    have hh' := List.append_cancel_left hh
    simpa [Mealy.traceFrom, Mealy.run] using hh'

#print axioms suffix_append
#print axioms suffix_length
#print axioms suffix_of_full
#print axioms residual_eq_iff_signature
#print axioms suffix_matches_iff
#print axioms state_eq_imp_residual_eq
#print axioms residual_step
#print axioms residual_report
#print axioms representative_spec
#print axioms canonical_run
#print axioms canonical_correct
#print axioms canonical_card_le
#print axioms finiteReporter_iff_finite_residual
#print axioms ultimatelyPeriodic_of_finiteReporter
#print axioms periodic_multiple
#print axioms finite_tail_range_of_periodic
#print axioms suffix_append_stable
#print axioms encodeBounded_injective
#print axioms finite_boundedWord
#print axioms residual_eq_of_memory_and_tail
#print axioms finiteReporter_of_ultimatelyPeriodic
#print axioms finiteReporter_iff_ultimatelyPeriodic
#print axioms dictionary_finite_iff_effective_periodic
#print axioms futureTrace_of_residual_eq
#print axioms futureTrace_terminal
#print axioms residual_eq_iff_futureTrace
#print axioms signature_card_le_every_reporter
#print axioms exists_exact_signature_card
#print axioms redundant_schedule_hidden
#print axioms redundant_schedule_raw_recovers
#print axioms redundant_schedule_finite
#print axioms Mealy.run_snoc
#print axioms Mealy.traceFrom_append
#print axioms machine_trace_of_correct
#print axioms correct_iff_actual_trace

end D5.S0.Automata.ScheduledDictionaryResidual
