/- GID: D5/S0/Computability/HalfDuplex/Compatibility
   generality: I
   mirror-B: D5/B/S0/Computability/HalfDuplex/Compatibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Characterize three rounds by agreement on reachable pairs of first views. -/

import D5.S0.Computability.HalfDuplex.FirstActions

/-!
# Adversarial half-duplex communication: Compatibility

A first view is an input paired with the player's first event. The two remaining rounds
give a local plan. A send hides the incoming bit, so the continuation must ignore it.
These equations characterize exact realization at one prescribed first event.

Two first views need compatible answers precisely when they can occur in one run.
Both directions below use the original history-only output maps. Realizing single plans
separately does not by itself produce a shared output map for a family of plans.

Kuptsov, arXiv:2612.08850v1, Problem 2. See trureturing-research#272
and trureturing-requests#2940. The protocol definitions and first-action results use
Lean4Human 9F5D and chronoai-shining's Apache-2.0 work at cad67552730c0fe66172224d46c6b58268d21c94
through FirstActions. This module develops the subsequent compatibility argument.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Computability.HalfDuplex.Three

variable {X Y Z : Type}

/-- A continuation, indexed by the two remaining incoming bits. -/
structure Plan (Z : Type) where
  action : HalfDuplexAction
  last : Bool → HalfDuplexAction
  answer : Bool → Bool → Z

/-- A local send may not reveal an incoming bit to later decisions. -/
def Valid (a : Plan Z) : Prop :=
  (∀ b, a.action = .send b → ∀ i j, a.last i = a.last j ∧ a.answer i = a.answer j) ∧
  (∀ i b, a.last i = .send b → ∀ j k, a.answer i j = a.answer i k)

/-- For all remaining adversary choices both players must return the given label. -/
def Edge (a b : Plan Z) (z : Z) : Prop :=
  ∀ r s t u : Bool,
    let i := wire b.action r
    let j := wire a.action s
    a.answer i (wire (b.last j) t) = z ∧
    b.answer j (wire (a.last i) u) = z

/-- Require edge agreement only on the specified relation. -/
def Sound (R : X → Y → Prop) (f : X → Y → Z)
    (A : X → Plan Z) (B : Y → Plan Z) : Prop :=
  ∀ x y, R x y → Edge (A x) (B y) (f x y)

def actualLocalPlan
    (act : List HalfDuplexEvent → HalfDuplexAction)
    (out : List HalfDuplexEvent → Z)
    (e : HalfDuplexEvent) : Plan Z where
  action := act [e]
  last := fun (i : Bool) => act [e, localEvent (act [e]) i]
  answer := fun (i j : Bool) =>
    out [e, localEvent (act [e]) i,
      localEvent (act [e, localEvent (act [e]) i]) j]

namespace FirstViewGraph

/-- A private input and the first event observed by the player. -/
abbrev FirstView (T : Type) := T × HalfDuplexEvent

/-- Two first views are adjacent exactly when one original first round realizes them. -/
def ReachableEdge (P : HalfDuplexProtocol X Y Z)
    (a : FirstView X) (b : FirstView Y) : Prop :=
  ∃ u : Bool × Bool,
    halfDuplexRound (P.aliceAct [] a.1) (P.bobAct [] b.1) u =
      (a.2, b.2)

/-- First-view copies retain the original function value. -/
def label (f : X → Y → Z) (a : FirstView X) (b : FirstView Y) : Z :=
  f a.1 b.1

end FirstViewGraph
open FirstViewGraph

/-- Alice’s actual continuation at a first view. -/
def planA (P : HalfDuplexProtocol X Y Z) (x : FirstView X) : Plan Z :=
  actualLocalPlan (fun events => P.aliceAct events x.1) P.aliceOut x.2

/-- Bob’s actual continuation at a first view. -/
def planB (P : HalfDuplexProtocol X Y Z) (y : FirstView Y) : Plan Z :=
  actualLocalPlan (fun events => P.bobAct events y.1) P.bobOut y.2

private theorem actualLocalPlan_valid
    (act : List HalfDuplexEvent → HalfDuplexAction)
    (out : List HalfDuplexEvent → Z)
    (e : HalfDuplexEvent) :
    Valid (actualLocalPlan act out e) := by
  constructor
  · intro b hb i j
    change act [e] = .send b at hb
    dsimp only [actualLocalPlan]
    rw [hb]
    exact ⟨rfl, rfl⟩
  · intro i b hb j k
    change act [e, localEvent (act [e]) i] = .send b at hb
    change
      out [e, localEvent (act [e]) i,
        localEvent (act [e, localEvent (act [e]) i]) j] =
      out [e, localEvent (act [e]) i,
        localEvent (act [e, localEvent (act [e]) i]) k]
    rw [hb]
    rfl

private def history (a : Plan Z) (e : HalfDuplexEvent) (i j : Bool) :
    List HalfDuplexEvent :=
  [e, localEvent a.action i, localEvent (a.last i) j]

private def canonicalAct (a : Plan Z) :
    List HalfDuplexEvent → HalfDuplexAction
  | [_] => a.action
  | [_, d] => a.last (bit d)
  | _ => .receive

private theorem remembered (a : Plan Z) (hv : Valid a) (i : Bool) :
    a.last (bit (localEvent a.action i)) = a.last i ∧
      a.answer (bit (localEvent a.action i)) = a.answer i := by
  cases h : a.action with
  | send b => exact hv.1 b h b i
  | receive => exact ⟨rfl, rfl⟩

private theorem canonical_last (a : Plan Z) (hv : Valid a)
    (e : HalfDuplexEvent) (i : Bool) :
    canonicalAct a [e, localEvent a.action i] = a.last i :=
  (remembered a hv i).1

private def canonicalOut (a : Plan Z) : List HalfDuplexEvent → Z
  | [_, d, d'] => a.answer (bit d) (bit d')
  | _ => a.answer false false

private theorem canonical_decode (a : Plan Z) (hv : Valid a)
    (e : HalfDuplexEvent) (i j : Bool) :
    canonicalOut a (history a e i j) = a.answer i j := by
  change a.answer (bit (localEvent a.action i))
    (bit (localEvent (a.last i) j)) = a.answer i j
  rw [(remembered a hv i).2]
  cases hl : a.last i with
  | send b => exact hv.2 i b hl b j
  | receive => rfl

private theorem realizePlan (a : Plan Z) (hv : Valid a)
    (e : HalfDuplexEvent) (out : List HalfDuplexEvent → Z)
    (hout : ∀ (i j : Bool), out (history a e i j) = a.answer i j) :
    actualLocalPlan (canonicalAct a) out e = a := by
  change Plan.mk a.action _ _ = Plan.mk a.action a.last a.answer
  apply congrArg₂ (Plan.mk a.action)
  · funext i
    exact canonical_last a hv e i
  · funext i j
    change out [e, localEvent a.action i,
      localEvent (canonicalAct a [e, localEvent a.action i]) j] =
        a.answer i j
    rw [canonical_last a hv e i]
    exact hout i j

/-- At one prescribed first event, validity suffices even for exact off-run answers. -/
theorem valid_iff_realizable (a : Plan Z) (e : HalfDuplexEvent) :
    Valid a ↔
      ∃ (act : List HalfDuplexEvent → HalfDuplexAction)
        (out : List HalfDuplexEvent → Z), actualLocalPlan act out e = a := by
  constructor
  · intro hv
    exact ⟨canonicalAct a, canonicalOut a,
      realizePlan a hv e (canonicalOut a) (canonical_decode a hv e)⟩
  · rintro ⟨act, out, h⟩
    rw [← h]
    exact actualLocalPlan_valid act out e

private theorem actualPlans_edge
    (P : HalfDuplexProtocol X Y Z) (f : X → Y → Z)
    (hc : CorrectAt P f 3)
    (x : X) (y : Y) (ea eb : HalfDuplexEvent)
    (hfirst : ∃ q : Bool × Bool,
      halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) q = (ea, eb)) :
    Edge (planA P (x, ea)) (planB P (y, eb)) (f x y) := by
  obtain ⟨q, hq⟩ := hfirst
  intro r s t u
  let A : Plan Z := planA P (x, ea)
  let B : Plan Z := planB P (y, eb)
  let i : Bool := wire B.action r
  let j : Bool := wire A.action s
  let adv : ℕ → Bool × Bool
    | 0 => q
    | 1 => (r, s)
    | _ => (t, u)
  have hr₁ :
      halfDuplexRun P x y adv 1 = ([ea], [eb]) := by
    change
      ([(halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) q).1],
        [(halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) q).2]) =
      ([ea], [eb])
    rw [hq]
  have hr₂ :
      halfDuplexRun P x y adv 2 =
        ([ea, localEvent A.action i], [eb, localEvent B.action j]) := by
    exact run_next_views P x y adv 1 hr₁
  have hr₃ :
      halfDuplexRun P x y adv 3 =
        ([ea, localEvent A.action i,
            localEvent (A.last i) (wire (B.last j) t)],
          [eb, localEvent B.action j,
            localEvent (B.last j) (wire (A.last i) u)]) := by
    exact run_next_views P x y adv 2 hr₂
  change
    A.answer i (wire (B.last j) t) = f x y ∧
      B.answer j (wire (A.last i) u) = f x y
  have result := hc x y adv
  rw [hr₃] at result
  exact result

/-- Extract jointly sound continuations and both pointwise validity conditions. -/
theorem sound_actual {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : CorrectAt P f 3) :
    Sound (ReachableEdge P) (label f) (planA P) (planB P) ∧
      (∀ x, Valid (planA P x)) ∧ (∀ y, Valid (planB P y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact actualPlans_edge P f h x.1 y.1 x.2 y.2 hxy
  · intro x
    exact (valid_iff_realizable (planA P x) x.2).mpr
      ⟨fun events => P.aliceAct events x.1, P.aliceOut, rfl⟩
  · intro y
    exact (valid_iff_realizable (planB P y) y.2).mpr
      ⟨fun events => P.bobAct events y.1, P.bobOut, rfl⟩

/-- Transpose the relation and swap the two local plans. -/
theorem sound_flip {R : X → Y → Prop} {f : X → Y → Z}
    {A : X → Plan Z} {B : Y → Plan Z} (h : Sound R f A B) :
    Sound (fun y x => R x y) (fun y x => f x y) B A := by
  intro y x hyx r s t u
  exact (h x y hyx s r u t).symm

/-- Testing all reachable pairs of first views is equivalent to full three-round correctness. -/
theorem correctAt_iff_sound_actual
    {P : HalfDuplexProtocol X Y Z}
    {f : X → Y → Z} :
    CorrectAt P f 3 ↔
      Sound (FirstViewGraph.ReachableEdge P)
        (FirstViewGraph.label f) (planA P) (planB P) := by
  constructor
  · intro h
    exact (sound_actual h).1
  · intro h x y adv
    let e : HalfDuplexEvent × HalfDuplexEvent :=
      halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) (adv 0)
    let A : Plan Z := planA P (x, e.1)
    let B : Plan Z := planB P (y, e.2)
    let i : Bool := wire B.action (adv 1).1
    let j : Bool := wire A.action (adv 1).2
    have hfirst :
        FirstViewGraph.ReachableEdge P (x, e.1) (y, e.2) := by
      change ∃ q : Bool × Bool,
        halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) q =
          (e.1, e.2)
      exact ⟨adv 0, rfl⟩
    -- Decode one player's own history. Swapping the graph then gives Bob's
    -- history using precisely the same argument, with the two noises exchanged.
    have decode {U V : Type} {R : U → V → Prop} {g : U → V → Z}
        {L : U → Plan Z} {M : V → Plan Z} (hs : Sound R g L M)
        (a : U) (b : V) (hab : R a b) (ev : HalfDuplexEvent)
        (act : List HalfDuplexEvent → HalfDuplexAction)
        (out : List HalfDuplexEvent → Z)
        (hp : L a = actualLocalPlan act out ev) (r s t : Bool) :
        out (history (L a) ev (wire (M b).action r)
          (wire ((M b).last (wire (L a).action s)) t)) = g a b := by
      have ha := (hs a b hab r s t false).1
      rw [hp] at ha ⊢
      exact ha
    have hr₁ :
        halfDuplexRun P x y adv 1 = ([e.1], [e.2]) := by
      rfl
    have hr₂ :
        halfDuplexRun P x y adv 2 =
          ([e.1, localEvent A.action i],
            [e.2, localEvent B.action j]) := by
      exact run_next_views P x y adv 1 hr₁
    have hr₃ :
        halfDuplexRun P x y adv 3 =
          ([e.1, localEvent A.action i,
              localEvent (A.last i) (wire (B.last j) (adv 2).1)],
            [e.2, localEvent B.action j,
              localEvent (B.last j) (wire (A.last i) (adv 2).2)]) := by
      exact run_next_views P x y adv 2 hr₂
    rw [hr₃]
    constructor
    · exact decode h (x, e.1) (y, e.2) hfirst e.1
        (fun events => P.aliceAct events x) P.aliceOut rfl
        (adv 1).1 (adv 1).2 (adv 2).1
    · exact decode (sound_flip h) (y, e.2) (x, e.1) hfirst e.2
        (fun events => P.bobAct events y) P.bobOut rfl
        (adv 1).2 (adv 1).1 (adv 2).2

end D5.S0.Computability.HalfDuplex.Three
