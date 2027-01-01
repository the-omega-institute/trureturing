/- GID: D5/S0/Computability/HalfDuplex/Protocol
   generality: I
   mirror-B: D5/B/S0/Computability/HalfDuplex/Protocol
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One sender at every reached pair of views characterizes classical communication at any depth. -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-!
# Adversarial half-duplex communication: Protocol

One sender at every reached pair of views characterizes classical communication at any depth.

Kuptsov, arXiv:2612.08850v1, Problem 2. See trureturing-research#272
and trureturing-requests#2940. Protocol semantics follow Lean4Human 9F5D.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Apache-2.0. Lean4Human 9F5D, 01b5350600f43e42418d683886994dd5eb583612, lean/targets/proposition/Target.lean. Adapted definitions, imports, namespace and proof organization. -/

namespace D5.S0.Computability.HalfDuplex

/-- An action of one player in one round of a half-duplex protocol: send a bit, or receive. -/
inductive HalfDuplexAction
  | send (b : Bool)
  | receive

/-- What a player records in one round: the bit it sent, or the bit it received. These are the
edge labels s0, s1, r0 and r1 of the protocol trees of Hoover, Impagliazzo, Mihajlin and Smal. -/
inductive HalfDuplexEvent
  | sent (b : Bool)
  | received (b : Bool)

/-- A half-duplex protocol with a fixed number of rounds, given by the strategies of Alice, who
holds `x : X`, and Bob, who holds `y : Y`. A player's action in a round depends on its own input
and on the list of its own earlier events, which is its position in its protocol tree. Its output
depends only on its final list of events, which is the leaf label of its protocol tree. -/
structure HalfDuplexProtocol (X Y Z : Type) where
  aliceAct : List HalfDuplexEvent → X → HalfDuplexAction
  bobAct : List HalfDuplexEvent → Y → HalfDuplexAction
  aliceOut : List HalfDuplexEvent → Z
  bobOut : List HalfDuplexEvent → Z

/-- The events of one round for Alice and for Bob, given their actions and the pair of bits that
the malicious adversary delivers to Alice and to Bob when the round is silent. If one player sends
and the other receives, the receiver records the bit sent. If both send, the round is spent and
each records only its own bit. If both receive, each records the bit the adversary gives it. -/
def halfDuplexRound : HalfDuplexAction → HalfDuplexAction → Bool × Bool →
    HalfDuplexEvent × HalfDuplexEvent
  | .send i, .receive, _ => (.sent i, .received i)
  | .receive, .send j, _ => (.received j, .sent j)
  | .send i, .send j, _ => (.sent i, .sent j)
  | .receive, .receive, (a, b) => (.received a, .received b)

/-- The event lists of Alice and of Bob after `t` rounds on inputs `x` and `y`, when the adversary
delivers the pair `adv k` in round `k` whenever that round is silent. -/
def halfDuplexRun {X Y Z : Type} (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y)
    (adv : ℕ → Bool × Bool) : ℕ → List HalfDuplexEvent × List HalfDuplexEvent
  | 0 => ([], [])
  | t + 1 =>
    let views := halfDuplexRun P x y adv t
    let events := halfDuplexRound (P.aliceAct views.1 x) (P.bobAct views.2 y) (adv t)
    (views.1 ++ [events.1], views.2 ++ [events.2])

/-- `HalfDuplexComputes f h`: some half-duplex protocol with `h` rounds computes `f` against the
malicious adversary, so that for all inputs and all bits delivered in silent rounds both players
output `f x y` after round `h`. -/
def HalfDuplexComputes {X Y Z : Type} (f : X → Y → Z) (h : ℕ) : Prop :=
  ∃ P : HalfDuplexProtocol X Y Z, ∀ (x : X) (y : Y) (adv : ℕ → Bool × Bool),
    P.aliceOut (halfDuplexRun P x y adv h).1 = f x y ∧
      P.bobOut (halfDuplexRun P x y adv h).2 = f x y

/-- The adversarial half-duplex communication complexity of `f`: the least number of rounds of a
half-duplex protocol that computes `f` against the malicious adversary. If no round count is feasible, the natural infimum is zero and supplies no witness. -/
noncomputable def halfDuplexComplexity {X Y Z : Type} (f : X → Y → Z) : ℕ :=
  sInf {h | HalfDuplexComputes f h}

/-- A classical deterministic protocol tree in the model of Yao. A leaf carries an output. At an
inner node Alice or Bob sends one bit computed from her or his own input, and the protocol goes on
in the subtree for that bit. -/
inductive ClassicalProtocol (X Y Z : Type)
  | leaf (z : Z)
  | alice (send : X → Bool) (next : Bool → ClassicalProtocol X Y Z)
  | bob (send : Y → Bool) (next : Bool → ClassicalProtocol X Y Z)

/-- The depth of a classical protocol tree. -/
def ClassicalProtocol.depth {X Y Z : Type} : ClassicalProtocol X Y Z → ℕ
  | .leaf _ => 0
  | .alice _ next => max (next false).depth (next true).depth + 1
  | .bob _ next => max (next false).depth (next true).depth + 1

/-- The output of a classical protocol tree on inputs `x` and `y`. -/
def ClassicalProtocol.eval {X Y Z : Type} : ClassicalProtocol X Y Z → X → Y → Z
  | .leaf z, _, _ => z
  | .alice send next, x, y => (next (send x)).eval x y
  | .bob send next, x, y => (next (send y)).eval x y

/-- `ClassicalComputes f h`: some classical protocol tree of depth at most `h` computes `f`. -/
def ClassicalComputes {X Y Z : Type} (f : X → Y → Z) (h : ℕ) : Prop :=
  ∃ p : ClassicalProtocol X Y Z, p.depth ≤ h ∧ ∀ (x : X) (y : Y), p.eval x y = f x y

/-- The classical deterministic communication complexity of `f`: the least depth of a classical
protocol tree computing `f`. If no depth is feasible the natural infimum is zero and supplies no witness. -/
noncomputable def classicalComplexity {X Y Z : Type} (f : X → Y → Z) : ℕ :=
  sInf {h | ClassicalComputes f h}

end D5.S0.Computability.HalfDuplex

/- Apache-2.0. Lean4Human 9F5D, chronoai-shining cad67552730c0fe66172224d46c6b58268d21c94, lean/research/depth-three-first-actions/ProtocolSimulation.lean. Adapted definitions, imports, namespace and proof organization. -/

namespace D5.S0.Computability.HalfDuplex

variable {X Y Z : Type}

/-- Classify the local action independently of the message carried. -/
def sends : HalfDuplexAction → Bool
  | .send _ => true
  | .receive => false

/-- Exactly one sender at each reachable pair of local histories before the last cut. -/
def OneSenderThrough (P : HalfDuplexProtocol X Y Z) (h : ℕ) : Prop :=
  ∀ (x : X) (y : Y) (adv : ℕ → Bool × Bool) (k : ℕ), k < h →
    sends (P.aliceAct (halfDuplexRun P x y adv k).1 x) ≠
      sends (P.bobAct (halfDuplexRun P x y adv k).2 y)

/-- Compute a total function against every adversary using one sender per round. -/
def WithOneSender (f : X → Y → Z) (h : ℕ) : Prop :=
  ∃ P : HalfDuplexProtocol X Y Z, OneSenderThrough P h ∧
    ∀ (x : X) (y : Y) (adv : ℕ → Bool × Bool),
      P.aliceOut (halfDuplexRun P x y adv h).1 = f x y ∧
        P.bobOut (halfDuplexRun P x y adv h).2 = f x y

/-- Forget the direction of a local event, retaining the bit carried. -/
def bit : HalfDuplexEvent → Bool
  | .sent b => b
  | .received b => b

private def step : ClassicalProtocol X Y Z → Bool → ClassicalProtocol X Y Z
  | .leaf z, _ => .leaf z
  | .alice _ next, b => next b
  | .bob _ next, b => next b

private def read (P : ClassicalProtocol X Y Z) (events : List HalfDuplexEvent) :
    ClassicalProtocol X Y Z := events.foldl (fun S e => step S (bit e)) P

private def value : ClassicalProtocol X Y Z → Z
  | .leaf z => z
  | .alice _ next => value (next false)
  | .bob _ next => value (next false)

private def sendChoiceA (P : ClassicalProtocol X Y Z) (x : X) : HalfDuplexAction :=
  match P with
  | .leaf _ => .send false
  | .alice send _ => .send (send x)
  | .bob _ _ => .receive

private def sendChoiceB (P : ClassicalProtocol X Y Z) (y : Y) : HalfDuplexAction :=
  match P with
  | .leaf _ => .receive
  | .alice _ _ => .receive
  | .bob send _ => .send (send y)

private def simulate (P : ClassicalProtocol X Y Z) : HalfDuplexProtocol X Y Z where
  aliceAct events x := sendChoiceA (read P events) x
  bobAct events y := sendChoiceB (read P events) y
  aliceOut events := value (read P events)
  bobOut events := value (read P events)

private theorem simulate_aliceAct (P : ClassicalProtocol X Y Z) (events) (x : X) :
    (simulate P).aliceAct events x = sendChoiceA (read P events) x := rfl

private theorem simulate_bobAct (P : ClassicalProtocol X Y Z) (events) (y : Y) :
    (simulate P).bobAct events y = sendChoiceB (read P events) y := rfl

private def sendBit (P : ClassicalProtocol X Y Z) (x : X) (y : Y) : Bool :=
  match P with
  | .leaf _ => false
  | .alice send _ => send x
  | .bob send _ => send y

private def progressed (x : X) (y : Y) (P : ClassicalProtocol X Y Z) : ℕ → ClassicalProtocol X Y Z
  | 0 => P
  | k+1 => step (progressed x y P k) (sendBit (progressed x y P k) x y)

private theorem read_append (P : ClassicalProtocol X Y Z) (events : List HalfDuplexEvent)
    (e : HalfDuplexEvent) : read P (events++[e]) = step (read P events) (bit e) := by
  simp [read,List.foldl_append]

private theorem simulated_views (P : ClassicalProtocol X Y Z) (x : X) (y : Y)
    (adv : ℕ → Bool × Bool) (k : ℕ) :
    read P (halfDuplexRun (simulate P) x y adv k).1 = progressed x y P k ∧
    read P (halfDuplexRun (simulate P) x y adv k).2 = progressed x y P k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    simp only [halfDuplexRun,read_append,simulate_aliceAct,simulate_bobAct,ih.1,ih.2,progressed]
    cases progressed x y P k <;> simp [halfDuplexRound,bit,sendBit,step,sendChoiceA,sendChoiceB]

private theorem progressed_value (P : ClassicalProtocol X Y Z) (x : X) (y : Y)
    (k : ℕ) (hk : P.depth ≤ k) : value (progressed x y P k) = P.eval x y := by
  induction k generalizing P with
  | zero =>
    cases P <;> simp_all [ClassicalProtocol.depth,value,progressed,ClassicalProtocol.eval]
  | succ k ih =>
    have hshift (P' : ClassicalProtocol X Y Z) (i : ℕ) :
        progressed x y P' (i+1) = progressed x y (step P' (sendBit P' x y)) i := by
      induction i with
      | zero => rfl
      | succ i hi =>
        change step (progressed x y P' (i+1)) (sendBit (progressed x y P' (i+1)) x y) =
          step (progressed x y (step P' (sendBit P' x y)) i)
            (sendBit (progressed x y (step P' (sendBit P' x y)) i) x y)
        rw [hi]
    rw [hshift]
    cases P with
    | leaf z =>
      simpa only [step,ClassicalProtocol.eval,value] using
        ih (.leaf z) (by simp [ClassicalProtocol.depth])
    | alice send next =>
      have hmax : max (next false).depth (next true).depth ≤ k := by
        simpa [ClassicalProtocol.depth] using hk
      have hh : (next (send x)).depth ≤ k := by
        cases send x
        · exact (le_max_left _ _).trans hmax
        · exact (le_max_right _ _).trans hmax
      exact ih (next (send x)) hh
    | bob send next =>
      have hmax : max (next false).depth (next true).depth ≤ k := by
        simpa [ClassicalProtocol.depth] using hk
      have hh : (next (send y)).depth ≤ k := by
        cases send y
        · exact (le_max_left _ _).trans hmax
        · exact (le_max_right _ _).trans hmax
      exact ih (next (send y)) hh

private theorem simulate_one_sender (P : ClassicalProtocol X Y Z) (h : ℕ) :
    OneSenderThrough (simulate P) h := by
  intro x y adv k _
  have hs := simulated_views P x y adv k
  rw [simulate_aliceAct, simulate_bobAct, hs.1, hs.2]
  cases progressed x y P k <;> simp [sendChoiceA, sendChoiceB, sends]

private theorem simulate_correct {f : X → Y → Z} {h : ℕ}
    (hc : ClassicalComputes f h) : WithOneSender f h := by
  obtain ⟨P,hP,hf⟩ := hc
  refine ⟨simulate P,simulate_one_sender P h,fun x y adv => ?_⟩
  have hs := simulated_views P x y adv h
  have hv := (progressed_value P x y h hP).trans (hf x y)
  constructor
  · change value (read P (halfDuplexRun (simulate P) x y adv h).1) = f x y
    exact (congrArg value hs.1).trans hv
  · change value (read P (halfDuplexRun (simulate P) x y adv h).2) = f x y
    exact (congrArg value hs.2).trans hv

/- Converse by recursion on the remaining rounds. -/

private def payload : HalfDuplexAction → Bool
  | .send b => b
  | .receive => false

private theorem receive_of_idle (a : HalfDuplexAction) (h : sends a = false) :
    a = .receive := by
  cases a <;> simp_all [sends]

private theorem send_of_active (a : HalfDuplexAction) (h : sends a = true) :
    a = .send (payload a) := by
  cases a <;> simp_all [sends, payload]

/-- On a nonempty rectangle a single local witness pins the speaker for
all pairs. The actual bit may still depend on the sender's input. -/
private theorem uniform_speaker (A : X → HalfDuplexAction) (B : Y → HalfDuplexAction)
    (U : X → Prop) (V : Y → Prop) (hu : ∃ x, U x) (hv : ∃ y, V y)
    (h : ∀ x y, U x → V y → sends (A x) ≠ sends (B y)) :
    ((∀ x, U x → A x = .send (payload (A x))) ∧ (∀ y, V y → B y = .receive)) ∨
    ((∀ x, U x → A x = .receive) ∧ (∀ y, V y → B y = .send (payload (B y)))) := by
  obtain ⟨x₀, hx₀⟩ := hu
  obtain ⟨y₀, hy₀⟩ := hv
  have force (u v : Bool) (h : u ≠ v) : u = !v := by
    cases u <;> cases v <;> first | rfl | exact (h rfl).elim
  have leftRole (x : X) (hx : U x) : sends (A x) = sends (A x₀) :=
    (force _ _ (h x y₀ hx hy₀)).trans (force _ _ (h x₀ y₀ hx₀ hy₀)).symm
  have rightRole (y : Y) (hy : V y) : sends (B y) = !(sends (A x₀)) :=
    force _ _ (h x₀ y hx₀ hy).symm
  cases ha : sends (A x₀) with
  | true =>
    left
    exact ⟨fun x hx => send_of_active _ ((leftRole x hx).trans ha),
      fun y hy => receive_of_idle _ (by simp only [rightRole y hy, ha, Bool.not_true, Bool.not_false])⟩
  | false =>
    right
    exact ⟨fun x hx => receive_of_idle _ ((leftRole x hx).trans ha),
      fun y hy => send_of_active _ (by simp only [rightRole y hy, ha, Bool.not_true, Bool.not_false])⟩

/-- A pair of fixed private histories is enough to select a subtree.
Only the current rectangle has to be classified correctly. -/
private theorem tree_from_views {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    {h : ℕ} (role : OneSenderThrough P h)
    (correct : ∀ x y, P.aliceOut (halfDuplexRun P x y (fun _ => (false,false)) h).1 = f x y)
    (m k : ℕ) (hk : k + m = h)
    (a b : List HalfDuplexEvent) (U : X → Prop) (V : Y → Prop)
    (reach : ∀ x y, U x → V y → halfDuplexRun P x y (fun _ => (false,false)) k = (a,b)) :
    ∃ T : ClassicalProtocol X Y Z, T.depth ≤ m ∧
      ∀ x y, U x → V y → T.eval x y = f x y := by
  induction m generalizing k a b U V with
  | zero =>
    refine ⟨.leaf (P.aliceOut a), le_rfl, ?_⟩
    intro x y hx hy
    have he := correct x y
    rw [← hk, Nat.add_zero, reach x y hx hy] at he
    exact he
  | succ m ih =>
    by_cases hu : ∃ x, U x
    case neg => exact ⟨.leaf (P.aliceOut a), Nat.zero_le _, fun x _ hx _ => (hu ⟨x,hx⟩).elim⟩
    by_cases hv : ∃ y, V y
    case neg => exact ⟨.leaf (P.aliceOut a), Nat.zero_le _, fun _ y _ hy => (hv ⟨y,hy⟩).elim⟩
    have diff (x : X) (y : Y) (hx : U x) (hy : V y) :
        sends (P.aliceAct a x) ≠ sends (P.bobAct b y) := by
      have hd := role x y (fun _ => (false,false)) k (by omega)
      rw [reach x y hx hy] at hd
      exact hd
    rcases uniform_speaker _ _ _ _ hu hv diff with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · let bitA (x : X) := payload (P.aliceAct a x)
      have children (d : Bool) : ∃ T : ClassicalProtocol X Y Z, T.depth ≤ m ∧
          ∀ x y, (U x ∧ bitA x = d) → V y → T.eval x y = f x y := by
        apply ih (k+1) (by omega) (a ++ [.sent d]) (b ++ [.received d])
        rintro x y ⟨hx,hd⟩ hy
        have he : P.aliceAct a x = .send d := (ha x hx).trans (congrArg HalfDuplexAction.send hd)
        simp only [halfDuplexRun, reach x y hx hy, he, hb y hy, halfDuplexRound]
      choose child bound eval using children
      refine ⟨.alice bitA child, ?_, fun x y hx hy => eval (bitA x) x y ⟨hx,rfl⟩ hy⟩
      exact Nat.succ_le_succ (max_le (bound false) (bound true))
    · let bitB (y : Y) := payload (P.bobAct b y)
      have children (d : Bool) : ∃ T : ClassicalProtocol X Y Z, T.depth ≤ m ∧
          ∀ x y, U x → (V y ∧ bitB y = d) → T.eval x y = f x y := by
        apply ih (k+1) (by omega) (a ++ [.received d]) (b ++ [.sent d])
        rintro x y hx ⟨hy,hd⟩
        have he : P.bobAct b y = .send d := (hb y hy).trans (congrArg HalfDuplexAction.send hd)
        simp only [halfDuplexRun, reach x y hx hy, ha x hx, he, halfDuplexRound]
      choose child bound eval using children
      refine ⟨.bob bitB child, ?_, fun x y hx hy => eval (bitB y) x y hx ⟨hy,rfl⟩⟩
      exact Nat.succ_le_succ (max_le (bound false) (bound true))

/-- The sender can depend on the local histories. No additional schedule
is part of the hypothesis, and there is no depth or cardinality limit. -/
theorem classical_iff_one_sender (f : X → Y → Z) (h : ℕ) :
    ClassicalComputes f h ↔ WithOneSender f h := by
  refine ⟨simulate_correct, ?_⟩
  rintro ⟨P, role, correct⟩
  have ca (x : X) (y : Y) := (correct x y (fun _ => (false,false))).1
  obtain ⟨T, bound, valueAt⟩ :=
    tree_from_views role ca h 0 (Nat.zero_add h) [] []
      (fun _ => True) (fun _ => True) (fun _ _ _ _ => rfl)
  exact ⟨T, bound, fun x y => valueAt x y trivial trivial⟩

/-- The same simulation is legal in the unrestricted adversarial model. -/
theorem classical_translates_halfDuplex {f : X → Y → Z} {h : ℕ}
    (hc : ClassicalComputes f h) : HalfDuplexComputes f h := by
  obtain ⟨P, _, correct⟩ := (classical_iff_one_sender f h).mp hc
  exact ⟨P, correct⟩

end D5.S0.Computability.HalfDuplex
