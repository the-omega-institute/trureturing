/- GID: D5/S0/Computability/HalfDuplex/FirstActions
   generality: I
   mirror-B: D5/B/S0/Computability/HalfDuplex/FirstActions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Classify classical computation through depth three by the first move. -/

import D5.S0.Computability.HalfDuplex.TwoRounds
import Mathlib.Tactic.ByContra

/-!
# Adversarial half-duplex communication: First Actions

Classical computation through depth three is characterized by a restriction at the first move.

Kuptsov, arXiv:2612.08850v1, Problem 2. See trureturing-research#272
and trureturing-requests#2940. Protocol semantics follow Lean4Human 9F5D.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Apache-2.0. Lean4Human 9F5D, chronoai-shining cad67552730c0fe66172224d46c6b58268d21c94,
lean/research/depth-three-first-actions/OneRoundLocal.lean.
Adapted the imports, namespace, proof structure and hypotheses. -/

namespace D5.S0.Computability.HalfDuplex

variable {X Y Z : Type}

private theorem classical_of_local_one_round [Nonempty Z]
    (a : X → HalfDuplexAction) (b : Y → HalfDuplexAction)
    (A : X → HalfDuplexEvent → Z) (B : Y → HalfDuplexEvent → Z)
    (f : X → Y → Z)
    (h : ∀ (x : X) (y : Y) (u v : Bool),
      A x (localEvent (a x) (wire (b y) u)) = f x y ∧
      B y (localEvent (b y) (wire (a x) v)) = f x y) :
    ClassicalComputes f 1 := by
  classical
  by_cases ha : ∃ x : X, a x = .receive
  · obtain ⟨x₀, hx₀⟩ := ha
    refine ⟨.bob
      (fun (y : Y) => wire (b y) false)
      (fun (i : Bool) => .leaf (A x₀ (.received i))),
      by simp [ClassicalProtocol.depth], ?_⟩
    intro x y
    change A x₀ (.received (wire (b y) false)) = f x y
    have hA :
        A x₀ (.received (wire (b y) false)) = f x₀ y := by
      simpa only [hx₀, localEvent] using (h x₀ y false false).1
    have hB :
        B y (localEvent (b y) (wire (a x) false)) = f x₀ y := by
      simpa only [hx₀, wire] using
        (h x₀ y false (wire (a x) false)).2
    exact hA.trans (hB.symm.trans (h x y false false).2)
  · by_cases hY : Nonempty Y
    · let y₀ : Y := Classical.choice hY
      refine ⟨.alice
        (fun (x : X) => wire (a x) false)
        (fun (i : Bool) => .leaf (B y₀ (localEvent (b y₀) i))),
        by simp [ClassicalProtocol.depth], ?_⟩
      intro x y
      change B y₀ (localEvent (b y₀) (wire (a x) false)) = f x y
      have hrow : f x y₀ = f x y := by
        have h₀ := (h x y₀ false false).1
        have h₁ := (h x y false false).1
        cases hx : a x with
        | send i =>
            simp only [hx, localEvent] at h₀ h₁
            exact h₀.symm.trans h₁
        | receive =>
            exact (ha ⟨x, hx⟩).elim
      exact (h x y₀ false false).2.trans hrow
    · -- Retain the output inhabitant for empty input domains.
      refine ⟨.leaf (Classical.choice inferInstance),
        by simp [ClassicalProtocol.depth], ?_⟩
      intro x y
      exact (hY ⟨y⟩).elim

end D5.S0.Computability.HalfDuplex

/- Apache-2.0. Lean4Human 9F5D, chronoai-shining cad67552730c0fe66172224d46c6b58268d21c94,
lean/research/depth-three-first-actions/TwoRoundThreshold.lean.
Adapted the imports, namespace, proof structure and hypotheses. -/

namespace D5.S0.Computability.HalfDuplex

variable {X Y Z : Type}

private def extendAlice (p : X → Prop) [DecidablePred p] :
    ClassicalProtocol {x // p x} Y Z → ClassicalProtocol X Y Z
  | .leaf z => .leaf z
  | .alice send next =>
    .alice (fun x => if h : p x then send ⟨x,h⟩ else false) (fun b => extendAlice p (next b))
  | .bob send next => .bob send (fun b => extendAlice p (next b))

private theorem extendAlice_depth (p : X → Prop) [DecidablePred p]
    (P : ClassicalProtocol {x // p x} Y Z) :
    (extendAlice p P).depth = P.depth := by
  induction P <;> simp [extendAlice,ClassicalProtocol.depth, *]

private theorem extendAlice_eval (p : X → Prop) [DecidablePred p]
    (P : ClassicalProtocol {x // p x} Y Z) (x : {x // p x}) (y : Y) :
    (extendAlice p P).eval x.val y = P.eval x y := by
  induction P <;> simp [extendAlice,ClassicalProtocol.eval,x.property, *]

/-- The two subsets may overlap. The root chooses one that contains the input. -/
theorem classical_split {f : X → Y → Z} {n : ℕ} (root : X → Bool)
    (p : Bool → X → Prop) (cover : ∀ x, p (root x) x)
    (pieces : ∀ b, ClassicalComputes (fun (x : {x // p b x}) y => f x.val y) n) :
    ClassicalComputes f (n + 1) := by
  classical
  choose Q bound eval using pieces
  let R (b : Bool) := extendAlice (p b) (Q b)
  have hR (b : Bool) : (R b).depth ≤ n := by
    simpa only [R, extendAlice_depth] using bound b
  refine ⟨.alice root R, Nat.succ_le_succ (max_le (hR false) (hR true)), ?_⟩
  intro x y
  let u : {z // p (root x) z} := ⟨x, cover x⟩
  exact (extendAlice_eval _ (Q (root x)) u y).trans (eval (root x) u y)

private def flipTree : ClassicalProtocol X Y Z → ClassicalProtocol Y X Z
  | .leaf z => .leaf z
  | .alice send next => .bob send (fun b => flipTree (next b))
  | .bob send next => .alice send (fun b => flipTree (next b))

private theorem flipTree_depth (P : ClassicalProtocol X Y Z) : (flipTree P).depth = P.depth := by
  induction P <;> simp [flipTree,ClassicalProtocol.depth, *]

private theorem flipTree_eval (P : ClassicalProtocol X Y Z) (x : X) (y : Y) :
    (flipTree P).eval y x = P.eval x y := by
  induction P <;> simp [flipTree,ClassicalProtocol.eval, *]

theorem classicalComputes_flip {f : X → Y → Z} {h : ℕ} (hc : ClassicalComputes f h) :
    ClassicalComputes (fun y x => f x y) h := by
  obtain ⟨P,hP,hf⟩ := hc
  refine ⟨flipTree P,?_,fun y x => (flipTree_eval P x y).trans (hf x y)⟩
  rwa [flipTree_depth]

def eventAction : HalfDuplexEvent → HalfDuplexAction
  | .sent b => .send b
  | .received _ => .receive

theorem eventAction_round (a b : HalfDuplexAction) (u : Bool × Bool) :
    eventAction (halfDuplexRound a b u).1 = a ∧
      eventAction (halfDuplexRound a b u).2 = b := by
  cases a <;> cases b <;> cases u <;> exact ⟨rfl, rfl⟩

private theorem halfDuplexRound_swap
    (a b : HalfDuplexAction) (u : Bool × Bool) :
    halfDuplexRound b a u.swap = (halfDuplexRound a b u).swap := by
  cases a <;> cases b <;> cases u <;> rfl

private theorem flipRun (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y)
    (adv : ℕ → Bool × Bool) (n : ℕ) :
    halfDuplexRun (flip P) y x (fun k => (adv k).swap) n =
      (halfDuplexRun P x y adv n).swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [halfDuplexRun, halfDuplexRun, ih]
      let t := halfDuplexRun P x y adv n
      exact congrArg
        (fun e : HalfDuplexEvent × HalfDuplexEvent =>
          (t.2 ++ [e.1], t.1 ++ [e.2]))
        (halfDuplexRound_swap
          (P.aliceAct t.1 x) (P.bobAct t.2 y) (adv n))

def CorrectAt (P : HalfDuplexProtocol X Y Z) (f : X → Y → Z) (n : ℕ) : Prop :=
  ∀ x y adv, P.aliceOut (halfDuplexRun P x y adv n).1 = f x y ∧
    P.bobOut (halfDuplexRun P x y adv n).2 = f x y

theorem CorrectAt.flip {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} {n : ℕ}
    (h : CorrectAt P f n) :
    CorrectAt (D5.S0.Computability.HalfDuplex.flip P) (fun y x => f x y) n := by
  intro y x adv
  have hr := flipRun P x y (fun k => (adv k).swap) n
  simp only [Prod.swap_swap] at hr
  rw [hr]
  exact (h x y (fun k => (adv k).swap)).symm


/-- Extend any realized pair of histories by a single simultaneous move. -/
theorem run_next_views (P : HalfDuplexProtocol X Y Z) (x : X) (y : Y)
    (adv : ℕ → Bool × Bool) (n : ℕ) {A B : List HalfDuplexEvent}
    (h : halfDuplexRun P x y adv n = (A, B)) :
    halfDuplexRun P x y adv (n + 1) =
      (A ++ [localEvent (P.aliceAct A x) (wire (P.bobAct B y) (adv n).1)],
       B ++ [localEvent (P.bobAct B y) (wire (P.aliceAct A x) (adv n).2)]) := by
  rw [halfDuplexRun, h]
  dsimp only
  cases P.aliceAct A x <;> cases P.bobAct B y <;> cases adv n <;> rfl

private theorem halfDuplex_one_classical {f : X → Y → Z}
    (hh : HalfDuplexComputes f 1) : ClassicalComputes f 1 := by
  obtain ⟨P, hP⟩ := hh
  letI : Nonempty Z := ⟨P.aliceOut []⟩
  apply classical_of_local_one_round (P.aliceAct []) (P.bobAct [])
    (fun _ e => P.aliceOut [e]) (fun _ e => P.bobOut [e])
  intro x y u v
  let adv : ℕ → Bool × Bool := fun _ => (u, v)
  have result := hP x y adv
  have start : halfDuplexRun P x y adv 0 = ([], []) := rfl
  rw [run_next_views P x y adv 0 start] at result
  exact result

private abbrev slice (P : HalfDuplexProtocol X Y Z) (a : Bool) :=
  {x : X // P.aliceAct [] x = .send a}

private theorem classical_two_alice_speaks
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 2)
    (hs : ∀ x, ∃ a, P.aliceAct [] x = .send a) :
    ClassicalComputes f 2 := by
  classical
  letI : Nonempty Z := ⟨P.aliceOut []⟩
  have hslices (a : Bool) : ClassicalComputes (fun (x : slice P a) y => f x.val y) 1 := by
    let firstB (y : Y) := localEvent (P.bobAct [] y) a
    apply classical_of_local_one_round
      (a := fun (x : slice P a) => P.aliceAct [.sent a] x.val)
      (b := fun y => P.bobAct [firstB y] y)
      (A := fun _ e => P.aliceOut [.sent a,e])
      (B := fun y e => P.bobOut [firstB y,e])
    intro x y u v
    have he : P.aliceAct [] x.val = .send a := x.property
    let adv : ℕ → Bool × Bool := fun n => if n = 0 then (false,false) else (u,v)
    have hr : halfDuplexRun P x.val y adv 1 = ([.sent a], [firstB y]) := by
      have hzero : halfDuplexRun P x.val y adv 0 = ([], []) := rfl
      simpa [he, firstB, localEvent, wire] using run_next_views P x.val y adv 0 hzero
    have result := h x.val y adv
    rw [run_next_views P x.val y adv 1 hr] at result
    exact result
  let bitOf (x : X) := wire (P.aliceAct [] x) false
  have hb (x : X) : P.aliceAct [] x = .send (bitOf x) := by
    obtain ⟨b,he⟩ := hs x
    simp [bitOf,he,wire]
  exact classical_split (n := 1) bitOf (fun a x => P.aliceAct [] x = .send a) hb hslices

private theorem classical_two_of_rows_smallRange
    {X Y Z : Type} {f : X → Y → Z}
    (hr : Rows f) (hs : SmallRange f) :
    ClassicalComputes f 2 := by
  classical
  -- SmallRange supplies the anchor; no Nonempty instances are needed.
  obtain ⟨z, u, v, ⟨_, y₀, _⟩, hcover⟩ := hs
  refine ⟨.alice
      (fun (x : X) => decide (f x y₀ = z))
      (fun (b : Bool) =>
        if b then .leaf z
        else .alice
          (fun (x : X) => decide (f x y₀ = u))
          (fun (c : Bool) => if c then .leaf u else .leaf v)),
    ?_, ?_⟩
  · simp [ClassicalProtocol.depth]
  · intro x y
    rw [hr x y y₀]
    by_cases hz : f x y₀ = z
    · simp [ClassicalProtocol.eval, hz]
    · by_cases hu : f x y₀ = u
      · have hne : u ≠ z := fun he => hz (hu.trans he)
        simp [ClassicalProtocol.eval, hu, hne]
      · have hv : f x y₀ = v :=
          ((hcover x y₀).resolve_left hz).resolve_left hu
        simpa [ClassicalProtocol.eval, hz, hu] using hv.symm

private theorem classical_two_of_silent_runs
    {X Y Z : Type} {f : X → Y → Z}
    (hsilent : SilentRuns f) : ClassicalComputes f 2 := by
  obtain ⟨hcoord, hs⟩ := silent_runs_iff.mp hsilent
  rcases hcoord with hr | hc
  · exact classical_two_of_rows_smallRange hr hs
  · have ht : SmallRange (fun (y : Y) (x : X) => f x y) := by
      obtain ⟨z, u, v, ⟨x₀, y₀, h₀⟩, hcover⟩ := hs
      exact ⟨z, u, v, ⟨y₀, x₀, h₀⟩,
        fun (y : Y) (x : X) => hcover x y⟩
    exact classicalComputes_flip
      (classical_two_of_rows_smallRange
        (f := fun (y : Y) (x : X) => f x y) hc ht)

private theorem halfDuplex_two_classical {f : X → Y → Z}
    (hh : HalfDuplexComputes f 2) : ClassicalComputes f 2 := by
  classical
  obtain ⟨P,hP⟩ := hh
  have h : CorrectAt P f 2 := hP
  by_cases ha : ∃ x, P.aliceAct [] x = .receive
  · by_cases hb : ∃ y, P.bobAct [] y = .receive
    · obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact classical_two_of_silent_runs (f := f) ⟨P, x, y, hP, hx, hy⟩
    · have hs (y : Y) : ∃ b, (flip P).aliceAct [] y = .send b := by
        cases he : P.bobAct [] y with
        | receive => exact (hb ⟨y,he⟩).elim
        | send b => exact ⟨b,he⟩
      exact classicalComputes_flip (classical_two_alice_speaks h.flip hs)
  · apply classical_two_alice_speaks h
    intro x
    cases hx : P.aliceAct [] x with
    | receive => exact (ha ⟨x,hx⟩).elim
    | send a => exact ⟨a,rfl⟩

/-- Arbitrary input and output types, including empty types, are permitted.
The protocol itself supplies an output even on an empty input product. -/
theorem feasible_through_two (f : X → Y → Z) (n : ℕ) (hn : n ≤ 2) :
    HalfDuplexComputes f n ↔ ClassicalComputes f n := by
  refine ⟨?_, classical_translates_halfDuplex⟩
  have cases_n : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases_n with rfl | rfl | rfl
  · rintro ⟨P, hP⟩
    refine ⟨.leaf (P.aliceOut []), le_rfl, ?_⟩
    intro x y
    exact (hP x y (fun _ => (false, false))).1
  · exact halfDuplex_one_classical
  · exact halfDuplex_two_classical

end D5.S0.Computability.HalfDuplex

/- Apache-2.0. Lean4Human 9F5D, chronoai-shining cad67552730c0fe66172224d46c6b58268d21c94,
lean/research/depth-three-first-actions/LocalOutputs.lean.
Adapted the imports, namespace, proof structure and hypotheses. -/

namespace D5.S0.Computability.HalfDuplex

variable {X Y Z : Type}

private theorem spliceAlice (P : HalfDuplexProtocol X Y Z)
    (x x' : X) (y y' : Y)
    (adv adv' : ℕ → Bool × Bool) (n : ℕ)
    (h : (halfDuplexRun P x y adv n).1 =
      (halfDuplexRun P x' y' adv' n).1) :
    halfDuplexRun P x' y adv n = halfDuplexRun P x y adv n := by
  revert h
  induction n with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro h
      let u := halfDuplexRun P x y adv n
      let v := halfDuplexRun P x' y' adv' n
      let e := halfDuplexRound
        (P.aliceAct u.1 x) (P.bobAct u.2 y) (adv n)
      let e' := halfDuplexRound
        (P.aliceAct v.1 x') (P.bobAct v.2 y') (adv' n)
      have hlast : u.1 ++ [e.1] = v.1 ++ [e'.1] := h
      have hparts : u.1 = v.1 ∧ e.1 = e'.1 := by
        have hr := congrArg List.reverse hlast
        exact And.comm.mp (by simpa using hr)
      have hrun : halfDuplexRun P x' y adv n = u :=
        ih hparts.1
      have hact : P.aliceAct u.1 x = P.aliceAct u.1 x' := by
        have he := congrArg eventAction hparts.2
        have ha : P.aliceAct u.1 x = P.aliceAct v.1 x' := by
          exact ((eventAction_round (P.aliceAct u.1 x) (P.bobAct u.2 y) (adv n)).1.symm.trans
            (he.trans (eventAction_round (P.aliceAct v.1 x') (P.bobAct v.2 y') (adv' n)).1))
        exact ha.trans
          (congrArg
            (fun t : List HalfDuplexEvent => P.aliceAct t x')
            hparts.1.symm)
      rw [halfDuplexRun, halfDuplexRun, hrun]
      exact congrArg
        (fun r : HalfDuplexEvent × HalfDuplexEvent =>
          (u.1 ++ [r.1], u.2 ++ [r.2]))
        (congrArg
          (fun a : HalfDuplexAction =>
            halfDuplexRound a (P.bobAct u.2 y) (adv n))
          hact.symm)

private theorem spliceBob (P : HalfDuplexProtocol X Y Z) (x x' : X) (y y' : Y)
    (adv adv' : ℕ → Bool × Bool) (n : ℕ)
    (h : (halfDuplexRun P x y adv n).2 = (halfDuplexRun P x' y' adv' n).2) :
    halfDuplexRun P x y' adv n = halfDuplexRun P x y adv n := by
  -- The second run used by the splice can come from any Alice input.
  have hs := spliceAlice (flip P) y y' x x' (fun k => (adv k).swap)
    (fun k => (adv' k).swap) n (by rw [flipRun, flipRun]; exact h)
  simp only [flipRun] at hs
  exact Prod.swap_inj.mp hs

theorem global_of_local (P : HalfDuplexProtocol X Y Z)
    (A : X → List HalfDuplexEvent → Z) (B : Y → List HalfDuplexEvent → Z)
    {f : X → Y → Z} {n : ℕ}
    (h : ∀ x y adv, A x (halfDuplexRun P x y adv n).1 = f x y ∧
      B y (halfDuplexRun P x y adv n).2 = f x y) : HalfDuplexComputes f n := by
  classical
  let relA (t : List HalfDuplexEvent) (x : X) := ∃ y adv, (halfDuplexRun P x y adv n).1 = t
  let relB (t : List HalfDuplexEvent) (y : Y) := ∃ x adv, (halfDuplexRun P x y adv n).2 = t
  let valA (t : List HalfDuplexEvent) :=
    if ht : ∃ x, relA t x then A (Classical.choose ht) t else P.aliceOut []
  let valB (t : List HalfDuplexEvent) :=
    if ht : ∃ y, relB t y then B (Classical.choose ht) t else P.aliceOut []
  let Q := { P with aliceOut := valA, bobOut := valB }
  have hQ (x y adv k) : halfDuplexRun Q x y adv k = halfDuplexRun P x y adv k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [halfDuplexRun, ih, Q]
  refine ⟨Q, fun x y adv => ?_⟩
  rw [hQ]
  constructor
  · let t := (halfDuplexRun P x y adv n).1
    have ht : ∃ a, relA t a := ⟨x, y, adv, rfl⟩
    have hv : valA t = A (Classical.choose ht) t := by simp [valA, ht]
    obtain ⟨y', adv', hw⟩ := Classical.choose_spec ht
    have he := spliceAlice P x _ y y' adv adv' n hw.symm
    have ha := (h (Classical.choose ht) y adv).1
    have hb := (h (Classical.choose ht) y adv).2
    rw [he] at ha hb
    exact hv.trans (ha.trans (hb.symm.trans (h x y adv).2))
  · let t := (halfDuplexRun P x y adv n).2
    have ht : ∃ b, relB t b := ⟨y, x, adv, rfl⟩
    have hv : valB t = B (Classical.choose ht) t := by simp [valB, ht]
    obtain ⟨x', adv', hw⟩ := Classical.choose_spec ht
    have he := spliceBob P x x' y _ adv adv' n hw.symm
    have ha := (h x (Classical.choose ht) adv).1
    have hb := (h x (Classical.choose ht) adv).2
    rw [he] at ha hb
    exact hv.trans (hb.trans (ha.symm.trans (h x y adv).1))

end D5.S0.Computability.HalfDuplex

/- Apache-2.0. Lean4Human 9F5D, chronoai-shining cad67552730c0fe66172224d46c6b58268d21c94,
lean/research/depth-three-first-actions/ThreeRoundFirstActions.lean.
Adapted the imports, namespace, proof structure and hypotheses. -/

namespace D5.S0.Computability.HalfDuplex

variable {X Y Z : Type}

private theorem classical_three_of_first_views
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (root : X → Bool) (firstA : X → HalfDuplexEvent) (firstB : Bool → Y → HalfDuplexEvent)
    (hfirst : ∀ x y, ∃ adv, halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) adv =
      (firstA x, firstB (root x) y)) : ClassicalComputes f 3 := by
  classical
  have hc (b : Bool) : ClassicalComputes (fun (x : {x // root x = b}) y => f x.val y) 2 := by
    let Q : HalfDuplexProtocol {x // root x = b} Y Z :=
      ⟨fun t x => P.aliceAct (firstA x.val :: t) x.val, fun t y => P.bobAct (firstB b y :: t) y,
        P.aliceOut, P.bobOut⟩
    apply halfDuplex_two_classical
    apply global_of_local Q (fun x t => P.aliceOut (firstA x.val :: t))
      (fun y t => P.bobOut (firstB b y :: t))
    intro x y adv
    obtain ⟨u, hu⟩ := hfirst x.val y
    simp only [x.property] at hu
    let fullAdv : ℕ → Bool × Bool
      | 0 => u
      | k+1 => adv k
    have hr (n : ℕ) : halfDuplexRun P x.val y fullAdv (n+1) =
        (firstA x.val :: (halfDuplexRun Q x y adv n).1,
          firstB b y :: (halfDuplexRun Q x y adv n).2) := by
      induction n with
      | zero =>
        let e := halfDuplexRound (P.aliceAct [] x.val) (P.bobAct [] y) u
        change ([e.1], [e.2]) = ([firstA x.val], [firstB b y])
        rw [show e = (firstA x.val, firstB b y) from hu]
      | succ n ih =>
        rw [halfDuplexRun, ih]
        conv_rhs => simp only [halfDuplexRun]
        rfl
    have hh := h x.val y fullAdv
    rw [hr 2] at hh
    exact hh
  exact classical_split (n := 2) root (fun b x => root x = b) (fun x => rfl) hc

private theorem classical_three_when_alice_always_sends
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : CorrectAt P f 3)
    (hs : ∀ (x : X), P.aliceAct [] x ≠ .receive) :
    ClassicalComputes f 3 := by
  refine classical_three_of_first_views h
    (fun (x : X) => wire (P.aliceAct [] x) false)
    (fun (x : X) => .sent (wire (P.aliceAct [] x) false))
    (fun (b : Bool) (y : Y) => localEvent (P.bobAct [] y) b) ?_
  intro x y
  refine ⟨(false, false), ?_⟩
  change
    halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) (false, false) =
      (.sent (wire (P.aliceAct [] x) false),
        localEvent (P.bobAct [] y) (wire (P.aliceAct [] x) false))
  cases ha : P.aliceAct [] x with
  | receive =>
      exact (hs x ha).elim
  | send a =>
      cases hb : P.bobAct [] y <;>
        simp only [halfDuplexRound, wire, localEvent]

private theorem classical_three_when_bob_sends_one_bit
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z}
    (h : CorrectAt P f 3) (q : Bool)
    (hs : ∀ (y : Y) (b : Bool),
      P.bobAct [] y = .send b → b = q) :
    ClassicalComputes f 3 := by
  refine classical_three_of_first_views h
    (fun (x : X) => wire (P.aliceAct [] x) false)
    (fun (x : X) => localEvent (P.aliceAct [] x) q)
    (fun (b : Bool) (y : Y) => localEvent (P.bobAct [] y) b) ?_
  intro x y
  refine ⟨(q, false), ?_⟩
  change
    halfDuplexRound (P.aliceAct [] x) (P.bobAct [] y) (q, false) =
      (localEvent (P.aliceAct [] x) q,
        localEvent (P.bobAct [] y) (wire (P.aliceAct [] x) false))
  cases hb : P.bobAct [] y with
  | receive =>
      cases ha : P.aliceAct [] x <;>
        simp only [halfDuplexRound, wire, localEvent]
  | send b =>
      have hbit : b = q := hs y b hb
      cases ha : P.aliceAct [] x <;>
        simp only [hbit, halfDuplexRound, wire, localEvent]

private theorem classical_three_when_alice_omits_action
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (a : HalfDuplexAction) (hs : ∀ x, P.aliceAct [] x ≠ a) : ClassicalComputes f 3 := by
  cases a with
  | receive => exact classical_three_when_alice_always_sends h hs
  | send b =>
    apply classicalComputes_flip (classical_three_when_bob_sends_one_bit h.flip (!b) ?_)
    intro x c hc
    have hne : c ≠ b := fun he => hs x (he ▸ hc)
    cases b <;> cases c <;> simp_all

private theorem classical_three_when_bob_omits_action
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (a : HalfDuplexAction) (hs : ∀ y, P.bobAct [] y ≠ a) : ClassicalComputes f 3 :=
  classicalComputes_flip (classical_three_when_alice_omits_action h.flip a hs)

private theorem full_first_actions_of_depth_three_gap
    {P : HalfDuplexProtocol X Y Z} {f : X → Y → Z} (h : CorrectAt P f 3)
    (gap : ¬ ClassicalComputes f 3) :
    Function.Surjective (P.aliceAct []) ∧ Function.Surjective (P.bobAct []) := by
  classical
  constructor
  · intro a
    by_contra! he
    exact gap (classical_three_when_alice_omits_action h a he)
  · intro a
    by_contra! he
    exact gap (classical_three_when_bob_omits_action h a he)

/-- At three rounds at least one party must omit some first action.
Smaller budgets put no restriction on the first actions. -/
def ReducedStart (f : X → Y → Z) (n : ℕ) : Prop :=
  ∃ P : HalfDuplexProtocol X Y Z, CorrectAt P f n ∧
    (n = 3 → ¬ (Function.Surjective (P.aliceAct []) ∧
      Function.Surjective (P.bobAct [])))

/-- Up to depth three, classical computation is equivalent to the
existence of a protocol with the stated first-action restriction. -/
theorem classical_iff_reduced_start (f : X → Y → Z) (n : ℕ) (hn : n ≤ 3) :
    ClassicalComputes f n ↔ ReducedStart f n := by
  constructor
  · intro hc
    obtain ⟨P, hs, hp⟩ := (classical_iff_one_sender f n).mp hc
    refine ⟨P, hp, ?_⟩
    rintro e ⟨ha, hb⟩
    obtain ⟨x, hx⟩ := ha .receive
    obtain ⟨y, hy⟩ := hb .receive
    have h := hs x y (fun _ => (false, false)) 0 (by omega)
    change sends (P.aliceAct [] x) ≠ sends (P.bobAct [] y) at h
    exact h (by rw [hx, hy])
  · rintro ⟨P, hp, restricted⟩
    by_cases h : n ≤ 2
    · exact (feasible_through_two f n h).mp ⟨P, hp⟩
    have he : n = 3 := by omega
    subst n
    by_contra gap
    exact restricted rfl (full_first_actions_of_depth_three_gap hp gap)

end D5.S0.Computability.HalfDuplex
