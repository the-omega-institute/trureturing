/- GID: D5/S0/Computability/HalfDuplex/TwoRounds
   generality: I
   mirror-B: D5/B/S0/Computability/HalfDuplex/TwoRounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two rounds with initial silence iff one coordinate suffices and 1–3 values occur. -/

import D5.S0.Computability.HalfDuplex.Protocol

/-!
# Adversarial half-duplex communication: Two Rounds

A correct two-round protocol can start with both players listening on some input
exactly when the function depends on at most one coordinate and attains one to three values.

Kuptsov, arXiv:2612.08850v1, Problem 2. See trureturing-research#272
and trureturing-requests#2940, #4673. Protocol semantics follow Lean4Human 9F5D.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Apache-2.0. Lean4Human 9F5D, chronoai-shining cad67552730c0fe66172224d46c6b58268d21c94,
lean/research/depth-three-first-actions/TwoRoundViews.lean.
Adapted imports, namespace and selection. -/

namespace D5.S0.Computability.HalfDuplex

variable {X Y Z : Type}

def localEvent (a : HalfDuplexAction) (input : Bool) : HalfDuplexEvent :=
  match a with
  | .send b => .sent b
  | .receive => .received input

def wire (a : HalfDuplexAction) (defaultBit : Bool) : Bool :=
  match a with
  | .send b => b
  | .receive => defaultBit

private theorem round_local (a b : HalfDuplexAction) (u : Bool × Bool) :
    halfDuplexRound a b u = (localEvent a (wire b u.1),localEvent b (wire a u.2)) := by
  cases a <;> cases b <;> cases u <;> rfl

def initialA (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y) (u : Bool × Bool) :
    HalfDuplexEvent :=
  localEvent (P.aliceAct [] x) (wire (P.bobAct [] y) u.1)

def initialB (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y) (u : Bool × Bool) :
    HalfDuplexEvent :=
  localEvent (P.bobAct [] y) (wire (P.aliceAct [] x) u.2)

def nextA (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y) (u v : Bool × Bool) :
    HalfDuplexEvent :=
  localEvent (P.aliceAct [initialA P x y u] x)
    (wire (P.bobAct [initialB P x y u] y) v.1)

def nextB (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y) (u v : Bool × Bool) :
    HalfDuplexEvent :=
  localEvent (P.bobAct [initialB P x y u] y)
    (wire (P.aliceAct [initialA P x y u] x) v.2)

def TwoCorrect (P : HalfDuplexProtocol X Y Z) (f : X → Y → Z) : Prop :=
  ∀ x y u v,
    P.aliceOut [initialA P x y u, nextA P x y u v] = f x y ∧
    P.bobOut [initialB P x y u, nextB P x y u v] = f x y

private theorem twoCorrect_of_runs {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (hc : ∀ x y adv, P.aliceOut (halfDuplexRun P x y adv 2).1 = f x y ∧
      P.bobOut (halfDuplexRun P x y adv 2).2 = f x y) : TwoCorrect P f := by
  intro x y u v
  have h := hc x y (fun k => if k = 0 then u else v)
  simpa [halfDuplexRun,round_local,initialA,initialB,nextA,nextB] using h

def flip (P : HalfDuplexProtocol X Y Z) : HalfDuplexProtocol Y X Z where
  aliceAct := P.bobAct
  bobAct := P.aliceAct
  aliceOut := P.bobOut
  bobOut := P.aliceOut

private theorem TwoCorrect.flip {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) : TwoCorrect (flip P) (fun y x => f x y) := by
  intro y x u v
  simpa [D5.S0.Computability.HalfDuplex.flip,initialA,initialB,nextA,nextB] using
    And.comm.mp (h x y (u.2,u.1) (v.2,v.1))

private theorem row_constant_of_two_sends {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) {x : X} {a b : Bool}
    (ha : P.aliceAct [] x = .send a) (hb : P.aliceAct [.sent a] x = .send b) :
    ∀ y z, f x y = f x z := by
  have hh (y : Y) : P.aliceOut [.sent a,.sent b] = f x y := by
    simpa [initialA,nextA,ha,hb,localEvent] using (h x y (false,false) (false,false)).1
  exact fun y z => (hh y).symm.trans (hh z)

/- The replay argument and sharp classification follow the 01a2705a research proof. -/

def Rows (f : X → Y → Z) : Prop := ∀ x y z, f x y = f x z
def SmallRange (f : X → Y → Z) : Prop :=
  ∃ z u v : Z, (∃ x y, f x y = z) ∧ ∀ x y, f x y = z ∨ f x y = u ∨ f x y = v

private def InitialSilence (f : X → Y → Z) : Prop :=
  ∃ (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y),
    TwoCorrect P f ∧ P.aliceAct [] x = .receive ∧ P.bobAct [] y = .receive

private theorem extend_rows {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) {x₀ : X} (hx₀ : P.aliceAct [] x₀ = .receive)
    (hr : ∀ x : X, P.aliceAct [] x = .receive →
      ∀ y z : Y, f x y = f x z) : Rows f := by
  classical
  intro x
  cases ha : P.aliceAct [] x with
  | receive =>
      exact hr x ha
  | send a =>
      cases hb : P.aliceAct [.sent a] x with
      | send b =>
          exact row_constant_of_two_sends h ha hb
      | receive =>
          have hA (y : Y) (u v : Bool × Bool) :
              P.aliceOut
                [.sent a,
                  .received (wire (P.bobAct [initialB P x y u] y) v.1)] =
                f x y := by
            simpa only [initialA, nextA, ha, hb, localEvent] using
              (h x y u v).1
          by_cases heq :
              P.aliceOut [.sent a, .received false] =
                P.aliceOut [.sent a, .received true]
          · have hout (y : Y) :
                P.aliceOut [.sent a, .received false] = f x y := by
              have hy := hA y (false, false) (false, false)
              cases hw :
                  wire (P.bobAct [initialB P x y (false, false)] y) false with
              | false =>
                  simpa only [hw] using hy
              | true =>
                  exact heq.trans (by simpa only [hw] using hy)
            intro y z
            exact (hout y).symm.trans (hout z)
          · have hmatch (y : Y) : f x y = f x₀ y := by
              cases hs : P.bobAct [initialB P x y (false, a)] y with
              | receive =>
                  have hfalse :
                      P.aliceOut [.sent a, .received false] = f x y := by
                    simpa only [hs, wire] using
                      hA y (false, a) (false, false)
                  have htrue :
                      P.aliceOut [.sent a, .received true] = f x y := by
                    simpa only [hs, wire] using
                      hA y (false, a) (true, false)
                  exact (heq (hfalse.trans htrue.symm)).elim
              | send b =>
                  have hi :
                      initialB P x₀ y (false, a) =
                        initialB P x y (false, a) := by
                    simp only [initialB, hx₀, ha, wire]
                  have hy :
                      P.bobOut [initialB P x y (false, a), .sent b] =
                        f x y := by
                    simpa only [nextB, hs, localEvent] using
                      (h x y (false, a) (false, false)).2
                  have hy₀ :
                      P.bobOut [initialB P x y (false, a), .sent b] =
                        f x₀ y := by
                    simpa only [nextB, hi, hs, localEvent] using
                      (h x₀ y (false, a) (false, false)).2
                  exact hy.symm.trans hy₀
            intro y z
            exact (hmatch y).trans
              ((hr x₀ hx₀ y z).trans (hmatch z).symm)

private theorem replay_rows {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) {y₀ : Y} {b : Bool}
    (hy₀ : P.bobAct [] y₀ = .receive)
    (hb : P.bobAct [.received b] y₀ = .receive) :
    ∀ x, P.aliceAct [] x = .receive → ∀ y z, f x y = f x z := by
  intro x hx y z
  have replay (w : Y) : f x w = f x y₀ := by
    let a : Bool := wire (P.bobAct [] w) false
    let c : Bool :=
      wire (P.bobAct [initialB P x w (false, false)] w) false
    have hw :
        P.aliceOut
          [.received a, localEvent (P.aliceAct [.received a] x) c] =
          f x w := by
      simpa only [nextA, initialA, hx, localEvent] using
        (h x w (false, false) (false, false)).1
    have h₀ :
        P.aliceOut
          [.received a, localEvent (P.aliceAct [.received a] x) c] =
          f x y₀ := by
      simpa only [nextA, initialA, initialB, hx, hy₀, hb, localEvent, wire] using
        (h x y₀ (a, b) (c, false)).1
    exact hw.symm.trans h₀
  exact (replay y).trans (replay z).symm

private theorem initial_dichotomy {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) {x₀ : X} {y₀ : Y}
    (hx₀ : P.aliceAct [] x₀ = .receive)
    (hy₀ : P.bobAct [] y₀ = .receive) :
    Rows f ∨ Rows (fun y x => f x y) := by
  classical
  by_cases he : ∃ (y : Y) (b : Bool),
      P.bobAct [] y = .receive ∧
      P.bobAct [.received b] y = .receive
  · obtain ⟨y, b, hy, hb⟩ := he
    exact Or.inl (extend_rows h hx₀ (replay_rows h hy hb))
  · right
    refine extend_rows (P := flip P)
      (f := fun (y : Y) (x : X) => f x y)
      (x₀ := y₀) h.flip hy₀ ?_
    intro y hy x₁ x₂
    change P.bobAct [] y = .receive at hy
    have hc : ∀ (x : X), f x y = f x₀ y := by
      intro x
      let b : Bool := wire (P.aliceAct [] x) false
      cases hs : P.bobAct [.received b] y with
      | send c =>
          have hi : initialB P x y (false, false) = .received b := by
            simp only [initialB, hy, localEvent, b]
          have hi₀ : initialB P x₀ y (false, b) = .received b := by
            simp only [initialB, hy, hx₀, localEvent, wire]
          have ho : P.bobOut [.received b, .sent c] = f x y := by
            simpa only [nextB, hi, hs, localEvent] using
              (h x y (false, false) (false, false)).2
          have ho₀ : P.bobOut [.received b, .sent c] = f x₀ y := by
            simpa only [nextB, hi₀, hs, localEvent] using
              (h x₀ y (false, b) (false, false)).2
          exact ho.symm.trans ho₀
      | receive =>
          exact (he ⟨y, b, hy, hs⟩).elim
    exact (hc x₁).trans (hc x₂).symm

private theorem range_of_rows {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : TwoCorrect P f) {x₀ : X} {y₀ : Y}
    (hx₀ : P.aliceAct [] x₀ = .receive) (hy₀ : P.bobAct [] y₀ = .receive)
    (hr : Rows f) : SmallRange f := by
  let out (b d : Bool) : Z :=
    P.bobOut [.received b, localEvent (P.bobAct [.received b] y₀) d]
  let c : Bool := wire (P.aliceAct [.received false] x₀) false
  have anchor (b : Bool) : out b c = f x₀ y₀ := by
    simpa only [out, c, nextB, initialA, initialB, hx₀, hy₀,
      localEvent, wire] using
      (h x₀ y₀ (false, b) (false, false)).2
  have realize (x : X) :
      out (wire (P.aliceAct [] x) false)
        (wire (P.aliceAct [initialA P x y₀ (false, false)] x) false) =
          f x y₀ := by
    simpa only [out, nextB, initialB, hy₀, localEvent] using
      (h x y₀ (false, false) (false, false)).2
  have bit_cases (a d : Bool) : d = a ∨ d = !a := by
    cases a <;> cases d
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have cover (b d : Bool) :
      out b d = f x₀ y₀ ∨
        out b d = out false (!c) ∨ out b d = out true (!c) := by
    rcases bit_cases c d with hd | hd
    · exact Or.inl ((congrArg (out b) hd).trans (anchor b))
    · cases b
      · exact Or.inr (Or.inl (congrArg (out false) hd))
      · exact Or.inr (Or.inr (congrArg (out true) hd))
  refine ⟨f x₀ y₀, out false (!c), out true (!c), ⟨x₀, y₀, rfl⟩, ?_⟩
  intro x y
  let b : Bool := wire (P.aliceAct [] x) false
  let d : Bool :=
    wire (P.aliceAct [initialA P x y₀ (false, false)] x) false
  have hxy : f x y = out b d :=
    (hr x y y₀).trans (realize x).symm
  rcases cover b d with hz | hu | hv
  · exact Or.inl (hxy.trans hz)
  · exact Or.inr (Or.inl (hxy.trans hu))
  · exact Or.inr (Or.inr (hxy.trans hv))

private theorem silent_of_rows {f : X → Y → Z} (hr : Rows f) (hs : SmallRange f) :
    InitialSilence f := by
  classical
  obtain ⟨z, u, v, ⟨x₀, y₀, h₀⟩, hcover⟩ := hs
  let g : X → Z := fun x => f x y₀
  let decode : Bool → Bool → Z := fun a b =>
    match b with
    | false => z
    | true =>
      match a with
      | false => u
      | true => v
  let P : HalfDuplexProtocol X Y Z :=
    { aliceAct := fun history x =>
        match history with
        | [] =>
          if g x = z then .receive
          else .send (if g x = u then false else true)
        | _ :: _ => .send (if g x = z then false else true)
      bobAct := fun _ _ => .receive
      aliceOut := fun history =>
        match history with
        | [.sent a, .sent b] => decode a b
        | _ => z
      bobOut := fun history =>
        match history with
        | [.received a, .received b] => decode a b
        | _ => z }
  refine ⟨P, x₀, y₀, ?_, ?_, ?_⟩
  · intro x y a b
    have hxy : f x y = g x := hr x y y₀
    by_cases hz : g x = z
    · have hval : z = f x y := hz.symm.trans hxy.symm
      simpa only [nextA, nextB, initialA, initialB, P, decode,
        ite_eq_left hz, localEvent, wire] using (And.intro hval hval)
    · by_cases hu : g x = u
      · have hval : u = f x y := hu.symm.trans hxy.symm
        simpa only [nextA, nextB, initialA, initialB, P, decode,
          ite_eq_right hz, ite_eq_left hu, localEvent, wire] using
          (And.intro hval hval)
      · have hv : g x = v := by
          rcases hcover x y₀ with he | he | he
          · exact (hz he).elim
          · exact (hu he).elim
          · exact he
        have hval : v = f x y := hv.symm.trans hxy.symm
        simpa only [nextA, nextB, initialA, initialB, P, decode,
          ite_eq_right hz, ite_eq_right hu, localEvent, wire] using
          (And.intro hval hval)
  · have hz₀ : g x₀ = z := h₀
    simp only [P, ite_eq_left hz₀]
  · rfl

private theorem smallRange_swap {f : X → Y → Z} (hs : SmallRange f) :
    SmallRange (fun (y : Y) (x : X) => f x y) := by
  rcases hs with ⟨z, u, v, ⟨x, y, hxy⟩, hcover⟩
  exact ⟨z, u, v, ⟨y, x, hxy⟩,
    fun (y : Y) (x : X) => hcover x y⟩

private theorem silent_iff {f : X → Y → Z} :
    InitialSilence f ↔
      (Rows f ∨ Rows (fun y x => f x y)) ∧ SmallRange f := by
  constructor
  · rintro ⟨P, x₀, y₀, h, hx₀, hy₀⟩
    have hd : Rows f ∨ Rows (fun (y : Y) (x : X) => f x y) :=
      initial_dichotomy h hx₀ hy₀
    refine ⟨hd, ?_⟩
    rcases hd with hr | hc
    · exact range_of_rows h hx₀ hy₀ hr
    · have hs : SmallRange (fun (y : Y) (x : X) => f x y) :=
        range_of_rows h.flip hy₀ hx₀ hc
      exact smallRange_swap hs
  · rintro ⟨hd, hs⟩
    rcases hd with hr | hc
    · exact silent_of_rows hr hs
    · rcases silent_of_rows hc (smallRange_swap hs) with
        ⟨P, y₀, x₀, h, hy₀, hx₀⟩
      exact ⟨flip P, x₀, y₀, h.flip, hx₀, hy₀⟩

def SilentRuns (f : X → Y → Z) : Prop :=
  ∃ (P : HalfDuplexProtocol X Y Z) (x₀ : X) (y₀ : Y),
    (∀ x y adv, P.aliceOut (halfDuplexRun P x y adv 2).1 = f x y ∧
       P.bobOut (halfDuplexRun P x y adv 2).2 = f x y) ∧
    P.aliceAct [] x₀ = .receive ∧ P.bobAct [] y₀ = .receive

theorem silent_runs_iff {f : X → Y → Z} :
    SilentRuns f ↔ (Rows f ∨ Rows (fun y x => f x y)) ∧ SmallRange f := by
  rw [← silent_iff]
  constructor
  · rintro ⟨P,x,y,h,hx,hy⟩
    exact ⟨P,x,y,twoCorrect_of_runs h,hx,hy⟩
  · rintro ⟨P,x,y,h,hx,hy⟩
    refine ⟨P,x,y,?_,hx,hy⟩
    intro u v adv
    simpa [halfDuplexRun,round_local,initialA,initialB,nextA,nextB] using
      h u v (adv 0) (adv 1)

end D5.S0.Computability.HalfDuplex
