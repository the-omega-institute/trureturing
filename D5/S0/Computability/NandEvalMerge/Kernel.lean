/- GID: D5/S0/Computability/NandEvalMerge/Kernel
   generality: G
   mirror-B: D5/B/S0/Computability/NandEvalMerge/Kernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/Computability/NandEvalMerge/ThreeOperandAdder.outputs_equivalent; instance=D5/S0/Computability/NandEvalMerge/ThreeOperandAdder.steps
   digest: A NAND wire table with union-find classes merges wires only after truth-table evaluation over a cut of at most six wires, and runs from well-formed states are sound under both the single-write and the conflict-mask rule. -/

set_option autoImplicit false

/-!
# NAND evaluation-merge checker

A state is a wire table with union-find classes. Wire `0` is the constant `false`,
wire `1` the constant `true`, wires `2 .. n+1` are the primary inputs `0 .. n-1`, and
every later wire is a two-input NAND gate whose inputs are older wires.

There are two primitives.

* `positNand a b` appends the gate `NAND(a, b)`.
* `evalMerge pairs cut cone` checks that the cut has at most six wires, all cut wires and
  pair wires exist, the cut classes are distinct and none is the class of `0` or `1`.
  It then seeds the cut classes with the basis words of a six-variable truth table,
  evaluates the listed cone gates on 64-bit words, and tests every listed pair. The
  call is all or nothing: if every pair passes, all listed pairs are merged; if a check,
  a cone gate or any single pair fails, the call is rejected and the state is unchanged.

A pair passes when both classes hold words and the two words agree outside the mask `d`.
With `strict = true` (single-write rule) a cone gate whose class already holds a
different word rejects the call, so `d` stays zero and the words must be equal. With
`strict = false` (conflict-mask rule) the differing bits are added to the mask `d` of cut
assignments instead.

Tables are Braun-indexed binary tries; `get_set` is their read-after-write law.
`State.sem` is the reference circuit semantics. `WF s` requires at least two wires,
wires `0` and `1` defined as `false` and `true`, every gate reading two older wires,
and every parent link joining two wires below `size` that have equal semantics under
every input assignment. On such a state `sem_spec` gives the defining equations of
`sem` for constants, inputs and gates; as gates read older wires, these fix `sem` on
every defined wire, and by construction (not a stated theorem) runs from `State.init`
build tables that define every wire below `size`.

`mval_spec`: every valuation of at most six keys is spelled by exactly one row below
`2 ^ rs.length`. `seeded_cone_invariant`: a relation between keys and words that holds
for the seeded words and is preserved by the cone gates holds for every class word after
the cone evaluation, and the mask is zero on every set of lanes where any two words
related to one key agree. `run_sound`: under both rules, a run accepted from a
well-formed state ends in a well-formed state where two wires in the same class have
equal values under every input assignment. `step_mono`: every step the single-write
rule accepts is accepted by the conflict-mask rule with the same result.
`evalMerge_agree`: on a well-formed state the two rules give the same result on every
call whose cut is semantically independent. Kernel-checked examples at the end of the
file, which are not registered theorems, show that independence cannot be dropped: a
reachable state and a dependent-cut call that only the conflict-mask rule accepts.
-/

namespace D5.S0.Computability.NandEvalMerge.Kernel

/-- Definition of one wire. -/
inductive Def where
  | const (b : Bool)
  | input (i : Nat)
  | nand (a b : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- A truth-table word over six cut variables. -/
abbrev Word := BitVec 64

/-- Braun-indexed binary trie: index `0` is the root, odd `i` goes left to `i / 2`,
even nonzero `i` goes right to `i / 2 - 1`. -/
inductive Tree (α : Type) where
  | leaf
  | node (v : Option α) (l r : Tree α)
  deriving Inhabited

namespace Tree
variable {α : Type}

/-- Lookup. -/
def get : Tree α → Nat → Option α
  | leaf, _ => none
  | node v l r, i =>
    if i = 0 then v
    else if i % 2 = 1 then get l (i / 2) else get r (i / 2 - 1)

/-- Root value and subtrees. -/
def children : Tree α → Option α × Tree α × Tree α
  | leaf => (none, leaf, leaf)
  | node v l r => (v, l, r)

/-- Update with a depth bound `fuel`. -/
def setF : Nat → Tree α → Nat → α → Tree α
  | 0, t, _, _ => t
  | fuel + 1, t, i, x =>
    let (v, l, r) := t.children
    if i = 0 then node (some x) l r
    else if i % 2 = 1 then node v (setF fuel l (i / 2) x) r
    else node v l (setF fuel r (i / 2 - 1) x)

/-- Update. The bound `i + 1` exceeds the depth of index `i`. -/
def set (t : Tree α) (i : Nat) (x : α) : Tree α := setF (i + 1) t i x

end Tree

/-- Wire count, wire definitions and union-find parents. -/
structure State where
  size : Nat
  defs : Tree Def
  parent : Tree Nat
  deriving Inhabited

/-- Append wire `s.size` with definition `d`; it is its own class. -/
def State.extend (s : State) (d : Def) : State :=
  { size := s.size + 1, defs := s.defs.set s.size d, parent := s.parent.set s.size s.size }

/-- Append the primary inputs `i, i+1, ..., i+k-1`. -/
def initAux : Nat → Nat → State → State
  | 0, _, s => s
  | k + 1, i, s => initAux k (i + 1) (s.extend (.input i))

/-- Wire `0` is `false`, wire `1` is `true`, wires `2 .. n+1` are inputs `0 .. n-1`. -/
def State.init (n : Nat) : State :=
  initAux n 0
    { size := 2, defs := (Tree.leaf.set 0 (.const false)).set 1 (.const true),
      parent := (Tree.leaf.set 0 0).set 1 1 }

/-- Follow parents for at most `fuel` steps. -/
def findAux (parent : Tree Nat) : Nat → Nat → Nat
  | 0, w => w
  | fuel + 1, w =>
    let p := (parent.get w).getD w
    if p = w then w else findAux parent fuel p

/-- Class representative. -/
def State.find (s : State) (w : Nat) : Nat := findAux s.parent s.size w

/-- Append the gate `NAND(a, b)` over existing wires. -/
def State.positNand (s : State) (a b : Nat) : Option State :=
  if a < s.size ∧ b < s.size then some (s.extend (.nand a b)) else none

/-- Merge the classes of `u` and `v`. -/
def State.union (s : State) (u v : Nat) : State :=
  let ru := s.find u
  let rv := s.find v
  if ru = rv then s
  else { s with parent := if rv < s.size then s.parent.set rv ru else s.parent }

/-- The six basis words of a six-variable truth table: bit `m` of `basis j` is bit `j`
of `m`. -/
def basis : Nat → Word
  | 0 => 0xAAAAAAAAAAAAAAAA#64
  | 1 => 0xCCCCCCCCCCCCCCCC#64
  | 2 => 0xF0F0F0F0F0F0F0F0#64
  | 3 => 0xFF00FF00FF00FF00#64
  | 4 => 0xFFFF0000FFFF0000#64
  | 5 => 0xFFFFFFFF00000000#64
  | _ => 0#64

/-- Class words of one call, keyed by class representative. -/
abbrev ClassWords := Tree Word

/-- Give the `k`-th listed class the basis word `j + k`. -/
def seed : List Nat → Nat → ClassWords → ClassWords
  | [], _, σ => σ
  | r :: rs, j, σ => seed rs (j + 1) (σ.set r (basis j))

/-- Evaluate the cone gates in order; return the class words and the conflict mask. -/
def evalCone (s : State) (strict : Bool) : List Nat → ClassWords → Word → Option (ClassWords × Word)
  | [], σ, d => some (σ, d)
  | g :: gs, σ, d =>
    match s.defs.get g with
    | some (.nand a b) =>
      match σ.get (s.find a), σ.get (s.find b) with
      | some wa, some wb =>
        let w := ~~~(wa &&& wb)
        let rg := s.find g
        match σ.get rg with
        | none => evalCone s strict gs (σ.set rg w) d
        | some old =>
          if old = w then evalCone s strict gs σ d
          else if strict then none
          else evalCone s strict gs σ (d ||| (old ^^^ w))
      | _, _ => none
    | _ => none

/-- Both classes have words, and the words agree outside the mask. -/
def pairOk (s : State) (σ : ClassWords) (d : Word) (p : Nat × Nat) : Bool :=
  match σ.get (s.find p.1), σ.get (s.find p.2) with
  | some wu, some wv => ((wu ^^^ wv) &&& ~~~d) == 0#64
  | _, _ => false

/-- No repeated entry. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- One evaluation-merge call. -/
def State.evalMerge (s : State) (strict : Bool) (pairs : List (Nat × Nat)) (cut cone : List Nat) :
    Option State :=
  let n := s.size
  let reps := cut.map s.find
  if cut.length ≤ 6 && cut.all (fun c => decide (c < n))
      && pairs.all (fun p => decide (p.1 < n) && decide (p.2 < n))
      && nodupB reps && !reps.contains (s.find 0) && !reps.contains (s.find 1) then
    let σ0 : ClassWords := seed reps 0 ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))
    match evalCone s strict cone σ0 0#64 with
    | some (σ, d) =>
      if pairs.all (pairOk s σ d) then some (pairs.foldl (fun st p => st.union p.1 p.2) s)
      else none
    | none => none
  else none

/-- A certificate step. -/
inductive Step where
  | posit (a b : Nat)
  | merge (pairs : List (Nat × Nat)) (cut cone : List Nat)
  deriving Repr, Inhabited

/-- Execute one step. -/
def step (strict : Bool) (s : State) : Step → Option State
  | .posit a b => s.positNand a b
  | .merge pairs cut cone => s.evalMerge strict pairs cut cone

/-- Execute a certificate; `none` if some step is rejected. -/
def run (strict : Bool) : State → List Step → Option State
  | s, [] => some s
  | s, t :: ts =>
    match step strict s t with
    | some s' => run strict s' ts
    | none => none

/-- Wire values with recursion depth `fuel`. -/
def semF (defs : Tree Def) (env : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    match defs.get w with
    | some (.const b) => b
    | some (.input i) => env i
    | some (.nand a b) => !(semF defs env fuel a && semF defs env fuel b)
    | none => false

/-- Reference semantics: the value of wire `w` under the input assignment `env`. -/
def State.sem (s : State) (env : Nat → Bool) (w : Nat) : Bool := semF s.defs env (w + 1) w

/-- Well-formed states: gate inputs are older wires, wires `0` and `1` are the constants,
and every parent link joins two existing wires with equal semantics. -/
structure WF (s : State) : Prop where
  two : 2 ≤ s.size
  acyc : ∀ g a b, s.defs.get g = some (.nand a b) → a < g ∧ b < g
  c0 : s.defs.get 0 = some (.const false)
  c1 : s.defs.get 1 = some (.const true)
  par : ∀ w p, s.parent.get w = some p →
    w < s.size ∧ p < s.size ∧ ∀ env, s.sem env p = s.sem env w

/-! ## Tries -/

private theorem get_children {α : Type} (t : Tree α) (j : Nat) :
    t.get j = (if j = 0 then t.children.1 else if j % 2 = 1 then t.children.2.1.get (j / 2)
      else t.children.2.2.get (j / 2 - 1)) := by
  cases t with
  | leaf => simp [Tree.get, Tree.children]
  | node v l r => simp [Tree.get, Tree.children]

private theorem get_setF {α : Type} : ∀ (fuel : Nat) (t : Tree α) (i j : Nat) (x : α),
    i + 1 < 2 ^ fuel → (t.setF fuel i x).get j = if i = j then some x else t.get j := by
  intro fuel
  induction fuel with
  | zero => intro t i j x h; simp at h
  | succ f ih =>
    intro t i j x h
    rw [get_children t j]
    obtain ⟨v, l, r, hc⟩ : ∃ v l r, t.children = (v, l, r) := ⟨_, _, _, rfl⟩
    simp only [Tree.setF, hc]
    have hp : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; simp [Tree.get]
      · simp [Tree.get, hj]; omega
    · by_cases ho : i % 2 = 1
      · have hlt : i / 2 + 1 < 2 ^ f := by omega
        by_cases hj : j = 0
        · subst hj; simp [Tree.get, hi, ho]
        · by_cases hjo : j % 2 = 1
          · simp only [Tree.get, hi, ho, hj, hjo, ite_false, ite_true]
            rw [ih l (i / 2) (j / 2) x hlt]
            have : (i / 2 = j / 2) ↔ (i = j) := by omega
            by_cases e : i = j <;> simp [e, this]
          · simp only [Tree.get, hi, ho, hj, hjo, ite_false, ite_true]
            have : i ≠ j := by omega
            simp [this]
      · have hlt : i / 2 - 1 + 1 < 2 ^ f := by omega
        by_cases hj : j = 0
        · subst hj; simp [Tree.get, hi, ho]
        · by_cases hjo : j % 2 = 1
          · simp only [Tree.get, hi, ho, hj, hjo, ite_false, ite_true]
            have : i ≠ j := by omega
            simp [this]
          · simp only [Tree.get, hi, ho, hj, hjo, ite_false]
            rw [ih r (i / 2 - 1) (j / 2 - 1) x hlt]
            have : (i / 2 - 1 = j / 2 - 1) ↔ (i = j) := by omega
            by_cases e : i = j <;> simp [e, this]

/-- Writing `x` at index `i` of a trie sets the entry at `i` to `x` and leaves every other
entry as it was. -/
theorem get_set {α : Type} (t : Tree α) (i j : Nat) (x : α) :
    (t.set i x).get j = if i = j then some x else t.get j :=
  get_setF (i + 1) t i j x Nat.lt_two_pow_self

/-! ## Reference semantics -/

private theorem semF_set (defs : Tree Def) (env : Nat → Bool) (n : Nat) (d : Def)
    (hac : ∀ g a b, defs.get g = some (.nand a b) → a < g ∧ b < g) :
    ∀ k w, w < n → semF (defs.set n d) env k w = semF defs env k w := by
  intro k
  induction k with
  | zero => intro w _; rfl
  | succ k ih =>
    intro w hw
    have hne : n ≠ w := by omega
    simp only [semF, get_set, hne, ite_false]
    cases hg : defs.get w with
    | none => rfl
    | some df =>
      cases df with
      | const => rfl
      | input => rfl
      | nand a b =>
        obtain ⟨ha, hb⟩ := hac w a b hg
        simp only [ih a (by omega), ih b (by omega)]

private theorem semF_fuel (defs : Tree Def) (env : Nat → Bool)
    (hac : ∀ g a b, defs.get g = some (.nand a b) → a < g ∧ b < g) :
    ∀ k k' w, w < k → w < k' → semF defs env k w = semF defs env k' w := by
  intro k
  induction k with
  | zero => intro k' w h; omega
  | succ k ih =>
    intro k' w hk hk'
    cases k' with
    | zero => omega
    | succ k' =>
      simp only [semF]
      cases hg : defs.get w with
      | none => rfl
      | some df =>
        cases df with
        | const => rfl
        | input => rfl
        | nand a b =>
          obtain ⟨ha, hb⟩ := hac w a b hg
          simp only [ih k' a (by omega) (by omega), ih k' b (by omega) (by omega)]

private theorem sem_of_nand {s : State}
    (hac : ∀ g a b, s.defs.get g = some (.nand a b) → a < g ∧ b < g) (env : Nat → Bool)
    {g a b : Nat} (hg : s.defs.get g = some (.nand a b)) :
    s.sem env g = !(s.sem env a && s.sem env b) := by
  obtain ⟨ha, hb⟩ := hac g a b hg
  have h1 : s.sem env g = !(semF s.defs env g a && semF s.defs env g b) := by
    simp only [State.sem]; rw [semF.eq_2, hg]
  rw [h1]
  simp only [State.sem]
  rw [semF_fuel s.defs env hac g (a + 1) a (by omega) (by omega),
    semF_fuel s.defs env hac g (b + 1) b (by omega) (by omega)]

private theorem sem_of_input {s : State} (env : Nat → Bool) {w i : Nat}
    (hw : s.defs.get w = some (.input i)) : s.sem env w = env i := by
  simp only [State.sem, semF, hw]

private theorem sem_of_const {s : State} (env : Nat → Bool) {w : Nat} {b : Bool}
    (hw : s.defs.get w = some (.const b)) : s.sem env w = b := by
  simp only [State.sem, semF, hw]

private theorem sem_extend {s : State} (hac : ∀ g a b, s.defs.get g = some (.nand a b) → a < g ∧ b < g)
    (d : Def) (env : Nat → Bool) {w : Nat} (hw : w < s.size) :
    (s.extend d).sem env w = s.sem env w :=
  semF_set s.defs env s.size d hac (w + 1) w hw

/-! ## Well-formedness -/

private theorem WF.parD_sem {s : State} (hs : WF s) (env : Nat → Bool) (w : Nat) :
    s.sem env ((s.parent.get w).getD w) = s.sem env w := by
  cases h : s.parent.get w with
  | none => rfl
  | some p => exact (hs.par w p h).2.2 env

private theorem WF.parD_lt {s : State} (hs : WF s) (w : Nat) (hw : w < s.size) :
    (s.parent.get w).getD w < s.size := by
  cases h : s.parent.get w with
  | none => exact hw
  | some p => exact (hs.par w p h).2.1

private theorem WF.findAux_sem {s : State} (hs : WF s) (env : Nat → Bool) :
    ∀ fuel w, s.sem env (findAux s.parent fuel w) = s.sem env w := by
  intro fuel
  induction fuel with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    simp only [findAux]
    split
    · rfl
    · rw [ih, hs.parD_sem]

private theorem WF.findAux_lt {s : State} (hs : WF s) :
    ∀ fuel w, w < s.size → findAux s.parent fuel w < s.size := by
  intro fuel
  induction fuel with
  | zero => intro w hw; exact hw
  | succ k ih =>
    intro w hw
    simp only [findAux]
    split
    · exact hw
    · exact ih _ (hs.parD_lt w hw)

private theorem WF.find_sem {s : State} (hs : WF s) (env : Nat → Bool) (w : Nat) :
    s.sem env (s.find w) = s.sem env w := hs.findAux_sem env _ w

private theorem WF.find_lt {s : State} (hs : WF s) (w : Nat) (hw : w < s.size) :
    s.find w < s.size := hs.findAux_lt _ w hw

private theorem wf_extend {s : State} (hs : WF s) (d : Def)
    (hd : ∀ a b, d = .nand a b → a < s.size ∧ b < s.size) : WF (s.extend d) where
  two := by simp only [State.extend]; have := hs.two; omega
  acyc := by
    intro g a b hg
    simp only [State.extend, get_set] at hg
    split at hg
    · rename_i h; cases hg; subst h; exact hd a b rfl
    · exact hs.acyc g a b hg
  c0 := by
    have := hs.two
    simp only [State.extend, get_set, show s.size ≠ 0 by omega, ite_false]; exact hs.c0
  c1 := by
    have := hs.two
    simp only [State.extend, get_set, show s.size ≠ 1 by omega, ite_false]; exact hs.c1
  par := by
    intro w p hp
    simp only [State.extend, get_set] at hp
    split at hp
    · rename_i h; cases hp; subst h
      exact ⟨by simp [State.extend], by simp [State.extend], fun _ => rfl⟩
    · obtain ⟨hw, hpl, he⟩ := hs.par w p hp
      refine ⟨by simp only [State.extend]; omega, by simp only [State.extend]; omega, ?_⟩
      intro env
      rw [sem_extend hs.acyc d env hpl, sem_extend hs.acyc d env hw]
      exact he env

private theorem wf_base :
    WF { size := 2, defs := (Tree.leaf.set 0 (.const false)).set 1 (.const true),
         parent := (Tree.leaf.set 0 0).set 1 1 } where
  two := Nat.le_refl 2
  acyc := by
    intro g a b hg
    simp only [get_set, Tree.get] at hg
    split at hg
    · cases hg
    · split at hg <;> cases hg
  c0 := by simp [get_set]
  c1 := by simp [get_set]
  par := by
    intro w p hp
    simp only [get_set, Tree.get] at hp
    split at hp
    · rename_i h; cases hp; subst h; exact ⟨by decide, by decide, fun _ => rfl⟩
    · split at hp
      · rename_i h; cases hp; subst h; exact ⟨by decide, by decide, fun _ => rfl⟩
      · cases hp

private theorem wf_initAux : ∀ (k i : Nat) (s : State), WF s → WF (initAux k i s) := by
  intro k
  induction k with
  | zero => intro i s hs; exact hs
  | succ k ih =>
    intro i s hs
    exact ih (i + 1) _ (wf_extend hs _ (fun a b h => by cases h))

/-- The initial table is well formed. -/
theorem wf_init (n : Nat) : WF (State.init n) := wf_initAux n 0 _ wf_base

/-- On a well-formed state, `sem` is the semantics of the gate table: the constants have
their values, an input wire reads its input, and a gate is the NAND of its inputs. -/
theorem sem_spec {s : State} (hs : WF s) (env : Nat → Bool) :
    s.sem env 0 = false ∧ s.sem env 1 = true ∧
    (∀ w i, s.defs.get w = some (.input i) → s.sem env w = env i) ∧
    (∀ g a b, s.defs.get g = some (.nand a b) → s.sem env g = !(s.sem env a && s.sem env b)) :=
  ⟨sem_of_const env hs.c0, sem_of_const env hs.c1, fun _ _ hw => sem_of_input env hw,
    fun _ _ _ hg => sem_of_nand hs.acyc env hg⟩

/-! ## Union -/

private theorem wf_union {s : State} (hs : WF s) (u v : Nat) (hu : u < s.size)
    (huv : ∀ env, s.sem env u = s.sem env v) :
    WF (s.union u v) ∧ (s.union u v).defs = s.defs ∧ (s.union u v).size = s.size := by
  have hfu := hs.find_lt u hu
  simp only [State.union]
  split
  · exact ⟨hs, rfl, rfl⟩
  · refine ⟨⟨hs.two, hs.acyc, hs.c0, hs.c1, ?_⟩, rfl, rfl⟩
    intro w p hp
    simp only at hp ⊢
    split at hp
    · rename_i hlt
      rw [get_set] at hp
      split at hp
      · rename_i heq; cases hp; subst heq
        refine ⟨hlt, hfu, fun env => ?_⟩
        show s.sem env (s.find u) = s.sem env (s.find v)
        rw [hs.find_sem, hs.find_sem, huv]
      · exact hs.par w p hp
    · exact hs.par w p hp

private theorem wf_foldl_union :
    ∀ (pairs : List (Nat × Nat)) (st : State), WF st →
      (∀ p ∈ pairs, p.1 < st.size ∧ ∀ env, st.sem env p.1 = st.sem env p.2) →
      WF (pairs.foldl (fun st p => st.union p.1 p.2) st) := by
  intro pairs
  induction pairs with
  | nil => intro st hs _; exact hs
  | cons p ps ih =>
    intro st hs hp
    simp only [List.foldl_cons]
    obtain ⟨hlt, hsem⟩ := hp p List.mem_cons_self
    obtain ⟨hw, hd, hz⟩ := wf_union hs p.1 p.2 hlt hsem
    apply ih _ hw
    intro q hq
    obtain ⟨h1, h2⟩ := hp q (List.mem_cons_of_mem _ hq)
    refine ⟨by rw [hz]; exact h1, fun env => ?_⟩
    simp only [State.sem, hd]
    exact h2 env

/-! ## Truth-table rows -/

private theorem basis_bit_fin : ∀ j : Fin 6, ∀ m : Fin 64,
    (basis j.val).getLsbD m.val = m.val.testBit j.val := by
  decide

private theorem basis_bit (j m : Nat) (hj : j < 6) (hm : m < 64) :
    (basis j).getLsbD m = m.testBit j :=
  basis_bit_fin ⟨j, hj⟩ ⟨m, hm⟩

/-- The truth-table row whose `k`-th bit is the value `S` gives the `k`-th listed key. -/
def mval (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | r :: rs => (if S r then 1 else 0) + 2 * mval S rs

private theorem mval_lt (S : Nat → Bool) : ∀ rs : List Nat, mval S rs < 2 ^ rs.length := by
  intro rs
  induction rs with
  | nil => simp [mval]
  | cons r rs ih =>
    simp only [mval, List.length_cons, Nat.pow_succ]
    split <;> omega

private theorem mval_bit (S : Nat → Bool) : ∀ (rs : List Nat) (k : Nat) (hk : k < rs.length),
    (mval S rs).testBit k = S rs[k] := by
  intro rs
  induction rs with
  | nil => intro k hk; simp at hk
  | cons r rs ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [mval, Nat.testBit_zero, List.getElem_cons_zero]
      cases S r <;> simp <;> omega
    | succ k =>
      rw [Nat.testBit_succ]
      have : ((if S r then 1 else 0) + 2 * mval S rs) / 2 = mval S rs := by split <;> omega
      simp only [mval, this, List.getElem_cons_succ]
      exact ih k (by simp at hk; omega)

/-- Every valuation of at most six keys is spelled by exactly one row of the truth table
over those keys: `mval S rs` is below `2 ^ rs.length`, bit `mval S rs` of the `k`-th basis
word is the value of the `k`-th key, and no other row below `2 ^ rs.length` has this
property. -/
theorem mval_spec (S : Nat → Bool) (rs : List Nat) (hlen : rs.length ≤ 6) :
    mval S rs < 2 ^ rs.length ∧
      (∀ (k : Nat) (hk : k < rs.length), (basis k).getLsbD (mval S rs) = S rs[k]) ∧
      ∀ m, m < 2 ^ rs.length →
        (∀ (k : Nat) (hk : k < rs.length), (basis k).getLsbD m = S rs[k]) → m = mval S rs := by
  have h64 : 2 ^ rs.length ≤ 64 := Nat.pow_le_pow_right (n := 2) (by decide) hlen
  have hlt := mval_lt S rs
  refine ⟨hlt, fun k hk => ?_, fun m hm hb => ?_⟩
  · rw [basis_bit k _ (by omega) (by omega)]
    exact mval_bit S rs k hk
  · apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < rs.length
    · rw [← basis_bit i m (by omega) (by omega), hb i hi, mval_bit S rs i hi]
    · have hp : 2 ^ rs.length ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-! ## An invariant of the seeded cone evaluation -/

/-- Every class word satisfies `Q`. -/
private def Inv (Q : Nat → Word → Prop) (σ : ClassWords) : Prop :=
  ∀ x w, σ.get x = some w → Q x w

private theorem Inv.set {Q : Nat → Word → Prop} {σ : ClassWords} (hI : Inv Q σ)
    {x : Nat} {w : Word} (hw : Q x w) : Inv Q (σ.set x w) := by
  intro y v hy
  rw [get_set] at hy
  split at hy
  · rename_i h; cases hy; subst h; exact hw
  · exact hI y v hy

private theorem inv_seed (Q : Nat → Word → Prop) :
    ∀ (rs : List Nat) (j : Nat) (σ : ClassWords), Inv Q σ →
      (∀ (k : Nat) (hk : k < rs.length), Q rs[k] (basis (j + k))) → Inv Q (seed rs j σ) := by
  intro rs
  induction rs with
  | nil => intro j σ hI _; exact hI
  | cons r rs ih =>
    intro j σ hI hb
    simp only [seed]
    apply ih
    · have h0 := hb 0 (by simp); rw [Nat.add_zero, List.getElem_cons_zero] at h0; exact hI.set h0
    · intro k hk
      have := hb (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- The seeded table of a call satisfies every `Q` that holds for its seeded words. -/
private theorem inv_seeded {s : State} {cut : List Nat} (Q : Nat → Word → Prop)
    (h0 : Q (s.find 0) 0#64) (h1 : Q (s.find 1) (BitVec.allOnes 64))
    (hcut : ∀ (k : Nat) (hk : k < cut.length), Q (s.find cut[k]) (basis k)) :
    Inv Q (seed (cut.map s.find) 0
      ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))) := by
  refine inv_seed Q _ 0 _ ((Inv.set (Inv.set (fun _ _ h => by cases h) h0) h1)) ?_
  intro k hk
  rw [Nat.zero_add, List.getElem_map]
  exact hcut k (by simpa using hk)

private theorem inv_cone {s : State} {strict : Bool} (Q : Nat → Word → Prop) (L : Nat → Prop)
    (hlane : ∀ x w w', Q x w → Q x w' → ∀ m, L m → w.getLsbD m = w'.getLsbD m) :
    ∀ (gs : List Nat), (∀ g ∈ gs, ∀ a b wa wb, s.defs.get g = some (.nand a b) →
        Q (s.find a) wa → Q (s.find b) wb → Q (s.find g) (~~~(wa &&& wb))) →
      ∀ (σ : ClassWords) (d : Word) (σ' : ClassWords) (d' : Word),
      evalCone s strict gs σ d = some (σ', d') → Inv Q σ → (∀ m, L m → d.getLsbD m = false) →
      Inv Q σ' ∧ ∀ m, L m → d'.getLsbD m = false := by
  intro gs
  induction gs with
  | nil => intro _ σ d σ' d' h hI hd; cases h; exact ⟨hI, hd⟩
  | cons g gs ih =>
    intro hgate σ d σ' d' h hI hd
    have hgate' := fun g' hg' => hgate g' (List.mem_cons_of_mem _ hg')
    simp only [evalCone] at h
    split at h
    · rename_i a b hg
      split at h
      · rename_i wa wb ha hb
        have hw := hgate g List.mem_cons_self a b wa wb hg (hI _ _ ha) (hI _ _ hb)
        generalize ~~~(wa &&& wb) = w at h hw
        split at h
        · exact ih hgate' _ _ _ _ h (hI.set hw) hd
        · rename_i old hold
          have hold' := hI _ _ hold
          split at h
          · exact ih hgate' _ _ _ _ h hI hd
          · split at h
            · cases h
            · apply ih hgate' _ _ _ _ h hI
              intro m hm
              simp [hd m hm, hlane _ _ _ hold' hw m hm]
      · cases h
    · cases h

/-- An invariant of the seeded cone evaluation, under either rule. Let `Q` be a relation
between class keys and words that holds for the classes of the constants with the
all-zero and the all-ones word, for the class of the `k`-th cut wire with the `k`-th
basis word, and is preserved by every cone gate. Let every two words related to one key
agree at every lane in `L`. Then every class word of the result is related to its key,
and the mask is zero at every lane in `L`. -/
theorem seeded_cone_invariant {s : State} {strict : Bool} {cut cone : List Nat}
    {σ : ClassWords} {d : Word} (Q : Nat → Word → Prop) (L : Nat → Prop)
    (h0 : Q (s.find 0) 0#64) (h1 : Q (s.find 1) (BitVec.allOnes 64))
    (hcut : ∀ (k : Nat) (hk : k < cut.length), Q (s.find cut[k]) (basis k))
    (hgate : ∀ g ∈ cone, ∀ a b wa wb, s.defs.get g = some (.nand a b) →
      Q (s.find a) wa → Q (s.find b) wb → Q (s.find g) (~~~(wa &&& wb)))
    (hlane : ∀ x w w', Q x w → Q x w' → ∀ m, L m → w.getLsbD m = w'.getLsbD m)
    (hc : evalCone s strict cone (seed (cut.map s.find) 0
      ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))) 0#64 = some (σ, d)) :
    (∀ x w, σ.get x = some w → Q x w) ∧ ∀ m, L m → d.getLsbD m = false :=
  inv_cone Q L hlane cone hgate _ _ σ d hc (inv_seeded Q h0 h1 hcut) (by simp)

/-! ## Soundness -/

/-- Bit `m` of a class word is the value of its class under `env`. -/
private def semQ (s : State) (env : Nat → Bool) (m : Nat) (x : Nat) (w : Word) : Prop :=
  w.getLsbD m = s.sem env x

private theorem semQ_const {s : State} (hs : WF s) (env : Nat → Bool) (m : Nat) (hm : m < 64) :
    semQ s env m (s.find 0) 0#64 ∧ semQ s env m (s.find 1) (BitVec.allOnes 64) := by
  unfold semQ; rw [hs.find_sem, hs.find_sem, (sem_spec hs env).1, (sem_spec hs env).2.1,
    BitVec.getLsbD_allOnes]
  exact ⟨by simp, decide_eq_true hm⟩

private theorem semQ_nand {s : State} (hs : WF s) (env : Nat → Bool) (m : Nat) (hm : m < 64)
    {g a b : Nat} (hg : s.defs.get g = some (.nand a b)) {wa wb : Word}
    (ha : semQ s env m (s.find a) wa) (hb : semQ s env m (s.find b) wb) :
    semQ s env m (s.find g) (~~~(wa &&& wb)) := by
  unfold semQ at ha hb ⊢
  rw [hs.find_sem] at ha hb
  rw [hs.find_sem, sem_of_nand hs.acyc env hg]
  rw [BitVec.getLsbD_eq_getElem hm] at ha hb ⊢
  simp [ha, hb]

private theorem pairOk_sem {s : State} (hs : WF s) (env : Nat → Bool) (m : Nat) (hm : m < 64)
    {σ : ClassWords} {d : Word} (hP : ∀ x w, σ.get x = some w → semQ s env m x w)
    (hd : d.getLsbD m = false) (p : Nat × Nat)
    (h : pairOk s σ d p = true) : s.sem env p.1 = s.sem env p.2 := by
  unfold pairOk at h
  split at h
  · rename_i wu wv hu hv
    have h0 : ((wu ^^^ wv) &&& ~~~d) = 0#64 := by simpa using h
    have hb := congrArg (fun x : Word => x.getLsbD m) h0
    have hu' : wu.getLsbD m = _ := hP _ _ hu
    have hv' : wv.getLsbD m = _ := hP _ _ hv
    rw [hs.find_sem] at hu' hv'
    simp [hm] at hb
    rw [BitVec.getLsbD_eq_getElem hm] at hd hu' hv'
    rw [← hu', ← hv']
    by_cases hne : wu[m] = wv[m]
    · exact hne
    · rw [hb hne] at hd; cases hd
  · cases h

private theorem evalMerge_pairs_sem {s : State} (hs : WF s) (strict : Bool)
    (pairs : List (Nat × Nat)) (cut cone : List Nat) (hlen : cut.length ≤ 6)
    {σ : ClassWords} {d : Word}
    (hc : evalCone s strict cone (seed (cut.map s.find) 0
      ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))) 0#64 = some (σ, d))
    (hp : pairs.all (pairOk s σ d) = true) :
    ∀ p ∈ pairs, ∀ env, s.sem env p.1 = s.sem env p.2 := by
  intro p hpm env
  let reps := cut.map s.find
  have hlen' : reps.length ≤ 6 := by simpa [reps] using hlen
  obtain ⟨hlt, hrow, _⟩ := mval_spec (s.sem env) reps hlen'
  have hm : mval (s.sem env) reps < 64 :=
    Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (n := 2) (by decide) hlen')
  obtain ⟨hP, hd⟩ := seeded_cone_invariant (semQ s env (mval (s.sem env) reps))
    (· = mval (s.sem env) reps)
    (semQ_const hs env _ hm).1 (semQ_const hs env _ hm).2
    (fun k hk => by
      have := hrow k (by simpa [reps] using hk)
      simpa [reps, semQ] using this)
    (fun g _ a b _ _ hg ha hb => semQ_nand hs env _ hm hg ha hb)
    (fun _ _ _ h h' _ hn => by subst hn; unfold semQ at h h'; rw [h, h']) hc
  exact pairOk_sem hs env _ hm hP (hd _ rfl) p (List.all_eq_true.mp hp p hpm)

private theorem wf_evalMerge {s s' : State} (hs : WF s) (strict : Bool) (pairs : List (Nat × Nat))
    (cut cone : List Nat) (h : s.evalMerge strict pairs cut cone = some s') : WF s' := by
  simp only [State.evalMerge] at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hcond
    obtain ⟨⟨⟨⟨⟨hlen, _⟩, hpairs⟩, _⟩, _⟩, _⟩ := hcond
    split at h
    · rename_i σ d hc
      split at h
      · rename_i hp
        cases h
        have hsem := evalMerge_pairs_sem hs strict pairs cut cone hlen hc hp
        apply wf_foldl_union pairs s hs
        intro q hq
        exact ⟨(hpairs q hq).1, fun env => hsem q hq env⟩
      · cases h
    · cases h
  · cases h

private theorem wf_step {s s' : State} (hs : WF s) (strict : Bool) (t : Step)
    (h : step strict s t = some s') : WF s' := by
  cases t with
  | posit a b =>
    simp only [step, State.positNand] at h
    split at h
    · rename_i hab
      cases h
      exact wf_extend hs _ (fun x y e => by cases e; exact hab)
    · cases h
  | merge pairs cut cone => exact wf_evalMerge hs strict pairs cut cone h

/-- Soundness of both rules: from a well-formed state, an accepted run ends in a
well-formed state in which wires of the same class have equal values under every
input assignment. -/
theorem run_sound (strict : Bool) : ∀ (steps : List Step) {s s' : State}, WF s →
    run strict s steps = some s' →
    WF s' ∧ ∀ u v, s'.find u = s'.find v → ∀ env, s'.sem env u = s'.sem env v := by
  intro steps
  induction steps with
  | nil =>
    intro s s' hs h
    simp only [run] at h
    cases h
    refine ⟨hs, fun u v huv env => ?_⟩
    rw [← hs.find_sem env u, ← hs.find_sem env v, huv]
  | cons t ts ih =>
    intro s s' hs h
    simp only [run] at h
    split at h
    · rename_i s'' hst
      exact ih (wf_step hs strict t hst) h
    · cases h

/-! ## Monotonicity -/

private theorem evalCone_mono (s : State) : ∀ (gs : List Nat) (σ : ClassWords) (d : Word) (r : ClassWords × Word),
    evalCone s true gs σ d = some r → evalCone s false gs σ d = some r := by
  intro gs
  induction gs with
  | nil => intro σ d r h; simpa [evalCone] using h
  | cons g gs ih =>
    intro σ d r h
    simp only [evalCone] at h ⊢
    cases hg : s.defs.get g with
    | none => simp [hg] at h
    | some df =>
      cases df with
      | const => simp [hg] at h
      | input => simp [hg] at h
      | nand a b =>
        simp only [hg] at h ⊢
        cases ha : σ.get (s.find a) <;> cases hb : σ.get (s.find b) <;>
          simp only [ha, hb] at h ⊢ <;> try contradiction
        rename_i wa wb
        cases hc : σ.get (s.find g) <;> simp only [hc] at h ⊢
        · exact ih _ _ _ h
        · rename_i old
          by_cases heq : old = ~~~(wa &&& wb)
          · simp only [heq, ite_true] at h ⊢; exact ih _ _ _ h
          · simp [heq] at h

/-- Every step accepted by the single-write rule is accepted by the conflict-mask rule
with the same result. -/
theorem step_mono (s : State) (t : Step) (s' : State) (h : step true s t = some s') :
    step false s t = some s' := by
  cases t with
  | posit a b => exact h
  | merge pairs cut cone =>
    simp only [step, State.evalMerge] at h ⊢
    split at h
    · rename_i hcond
      rw [ite_eq_left hcond]
      split at h
      · rename_i σ d hc
        rw [evalCone_mono s cone _ _ _ hc]
        exact h
      · cases h
    · cases h

/-! ## Agreement on independent cuts -/

/-- `env` selects row `m` of the truth table on the wires `rs`. -/
private def Compat (s : State) (rs : List Nat) (m : Nat) (env : Nat → Bool) : Prop :=
  ∀ (j : Nat) (hj : j < rs.length), s.sem env rs[j] = m.testBit j

/-- Every class word is correct at every row under every assignment selecting it. -/
private def QA (s : State) (rs : List Nat) (x : Nat) (w : Word) : Prop :=
  ∀ m, m < 64 → ∀ env, Compat s rs m env → semQ s env m x w

private theorem evalCone_agree {s : State} (hs : WF s) (rs : List Nat)
    (hreal : ∀ m, m < 64 → ∃ env, Compat s rs m env) :
    ∀ (gs : List Nat) (σ : ClassWords) (d : Word), Inv (QA s rs) σ →
      evalCone s true gs σ d = evalCone s false gs σ d := by
  intro gs
  induction gs with
  | nil => intro σ d _; rfl
  | cons g gs ih =>
    intro σ d hP
    simp only [evalCone]
    split
    · rename_i a b hg
      split
      · rename_i wa wb ha hb
        have hw : QA s rs (s.find g) (~~~(wa &&& wb)) := fun m hm env hc =>
          semQ_nand hs env m hm hg (hP _ _ ha m hm env hc) (hP _ _ hb m hm env hc)
        split
        · exact ih _ _ (hP.set hw)
        · rename_i old hold
          have heq : old = ~~~(wa &&& wb) := by
            apply BitVec.eq_of_getLsbD_eq
            intro m hm
            obtain ⟨env, hc⟩ := hreal m hm
            exact Eq.trans (hP _ _ hold m hm env hc) (hw m hm env hc).symm
          rw [ite_eq_left heq, ite_eq_left heq]
          exact ih _ _ hP
      · rfl
    · rfl

/-- On a well-formed state, if every assignment of the cut wires is realised by some
input assignment, the single-write rule and the conflict-mask rule return the same
result, including when both reject. -/
theorem evalMerge_agree {s : State} (hs : WF s) (pairs : List (Nat × Nat)) (cut cone : List Nat)
    (hind : ∀ β : Fin cut.length → Bool, ∃ env, ∀ j : Fin cut.length, s.sem env cut[j] = β j) :
    s.evalMerge true pairs cut cone = s.evalMerge false pairs cut cone := by
  simp only [State.evalMerge]
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
    obtain ⟨⟨⟨⟨⟨hlen, _⟩, _⟩, _⟩, _⟩, _⟩ := hcond
    let reps := cut.map s.find
    have hreal : ∀ m, m < 64 → ∃ env, Compat s reps m env := by
      intro m _
      obtain ⟨env, he⟩ := hind (fun j => m.testBit j.val)
      refine ⟨env, ?_⟩
      intro j hj
      have hj' : j < cut.length := by simpa [reps] using hj
      simp only [reps, List.getElem_map, hs.find_sem]
      exact he ⟨j, hj'⟩
    have hseed := inv_seeded (s := s) (cut := cut) (QA s reps)
      (fun m hm env _ => (semQ_const hs env m hm).1) (fun m hm env _ => (semQ_const hs env m hm).2)
      (fun k hk m hm env hc => by
        have := hc k (by simpa [reps] using hk)
        simp only [reps, List.getElem_map] at this
        show _ = _
        rw [basis_bit k m (by omega) hm, this])
    rw [evalCone_agree hs reps hreal cone _ _ hseed]
  · rfl

/-! ## The independence hypothesis is necessary

Two inputs `x` (wire `2`) and `y` (wire `3`). The prefix builds
`4 = NAND(x,x)`, `5 = P = NAND(x,4)`, `6 = NAND(y,y)`, `7 = Q = NAND(y,6)`,
`8 = NAND(Q,Q)`, `9 = NAND(P,8)`, proves `P ~ 1` on the cut `[x]` and `9 ~ 1` on the
cut `[x, y]`. The probed call then tries `Q ~ 1` on the cut `[Q]`. The wire `Q` is
constantly true, so the cut is not independent: the cone writes the class of `9`,
which already holds the all-ones word, with a word that differs in the unrealisable
row `Q = false`. The single-write rule rejects the call and the conflict-mask rule
accepts it. The prefix state is well formed by `wf_init` and `run_sound`. -/

private def examplePrefix : List Step :=
  [ .posit 2 2, .posit 2 4, .posit 3 3, .posit 3 6, .posit 7 7, .posit 5 8,
    .merge [(5, 1)] [2] [4, 5],
    .merge [(9, 1)] [2, 3] [4, 5, 6, 7, 8, 9] ]

private def exampleCall : Step := .merge [(7, 1)] [7] [8, 9]

/-- Both rules accept the prefix with the same result, and `Q` is not yet in the class
of `1`. -/
example : (run true (State.init 2) examplePrefix).map (fun s => (s.size, s.find 7, s.find 1)) =
    some (10, 7, 9) ∧
    (run false (State.init 2) examplePrefix).map (fun s => (s.size, s.find 7, s.find 1)) =
    some (10, 7, 9) := by
  decide +kernel

/-- The single-write rule rejects the probed call. -/
example : (run true (State.init 2) (examplePrefix ++ [exampleCall])).isNone = true := by
  decide +kernel

/-- The conflict-mask rule accepts it and puts `Q` in the class of `1`. -/
example : (run false (State.init 2) (examplePrefix ++ [exampleCall])).map
    (fun s => s.find 7 == s.find 1) = some true := by
  decide +kernel

end D5.S0.Computability.NandEvalMerge.Kernel
