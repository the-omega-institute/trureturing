/- GID: D5/S0/Computability/NandEvalMerge/CutWidth
   generality: G
   mirror-B: D5/B/S0/Computability/NandEvalMerge/CutWidth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Runs whose merge calls have at most two cut wires keep the value in a sixteen-element locally Boolean NAND algebra constant on classes, so under either rule they never merge the two netlists of the distributive law nor its equivalence formula with the constant true; one three-wire call does. -/

import D5.S0.Computability.NandEvalMerge.MaskEntailment

set_option autoImplicit false

/-!
# Cuts of two wires are incomplete

`M` has sixteen elements: `0`, `1`, the seven points `pt k` of the Fano plane and their
complements `co k`. Its NAND satisfies `0|x = 1`, `1|x = x'`, `x|x = x'`, `x|x' = 1`, and
for distinct points `a`, `b` with third collinear point `c`: `a|b = 1`, `a|b' = b'|a = a'`
and `a'|b' = c'`. For each of the seven lines the block of `0`, `1`, the three points of
the line and their complements is closed under NAND and isomorphic to `Bool × Bool × Bool`,
the three coordinates being the three points; any two elements lie in a common block.

`semM s env` evaluates the wire table in `M`, with the constants `0` and `1`, the input
`i` read from `env i`, and the NAND of `M` at every gate. `MSound s` says that every
parent link joins two wires with equal `M`-values under every assignment.

`run_sound_M` says that from a well-formed state satisfying `MSound`, every run under
either rule whose merge calls have at most two cut wires ends in a state satisfying
`MSound`, in which wires of one class have equal `M`-values under every assignment and
the old wires keep their values. The two cut values lie in a block; each of its three
coordinates reads the cut as one lane of the truth-table words, and along the cone every
class value is in the block and its coordinates are the lane bits of its word, while the
lanes of the mask stay zero. So a pair that passes has equal `M`-values.

`netlist` builds on three inputs `x, y, z` the wire `9 = x ∧ (y ∨ z)`, the wire
`16 = (x ∧ y) ∨ (x ∧ z)` and the wire `24 = ¬((9 → 16) → ¬(16 → 9))`, with `¬p = p|p`,
`p ∧ q = ¬(p|q)`, `p ∨ q = ¬p|¬q` and `p → q = p|¬q`. Under `x ↦ pt 3`, `y ↦ pt 0`,
`z ↦ pt 1` the wires `9` and `16` have the values `pt 3` and `0`, and wire `24` the value
`co 3 ≠ 1`. Hence `netlist_separated`: no run with cuts of at most two wires puts `9` and
`16` in one class, nor `24` in the class of `1`, although both are Boolean identities.
The example at the end merges both with one single-write call on the cut `x, y, z`.
-/

namespace D5.S0.Computability.NandEvalMerge.CutWidth
open D5.S0.Computability.NandEvalMerge.Kernel
open D5.S0.Computability.NandEvalMerge.MaskEntailment

/-! ## The algebra -/

/-- Sixteen elements: `0`, `1`, the points `2 + k` and their complements `9 + k`, `k < 7`. -/
abbrev M := Fin 16

/-- The `k`-th point of the Fano plane. -/
def pt (k : Nat) : M := ⟨(2 + k) % 16, Nat.mod_lt _ (by decide)⟩

/-- The complement of the `k`-th point. -/
def co (k : Nat) : M := ⟨(9 + k) % 16, Nat.mod_lt _ (by decide)⟩

/-- Complement: it exchanges `0` with `1` and each point with its complement. -/
def comp (x : M) : M :=
  if x = 0 then 1 else if x = 1 then 0 else if x.val < 9 then co (x.val - 2) else pt (x.val - 9)

/-- The seven lines of the Fano plane. -/
def lines : List (List Nat) :=
  [[0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5]]

/-- The third point on the line through two distinct points. -/
def third (a b : Nat) : Nat :=
  ((lines.find? (fun l => l.contains a && l.contains b)).map
    (fun l => (l.filter (fun c => c != a && c != b)).headD 0)).getD 0

/-- NAND of `M`. -/
def nandM (x y : M) : M :=
  if x = 0 ∨ y = 0 then 1
  else if x = 1 then comp y
  else if y = 1 then comp x
  else if x = y then comp x
  else if x = comp y then 1
  else if x.val < 9 ∧ y.val < 9 then 1
  else if x.val < 9 then comp x
  else if y.val < 9 then comp y
  else co (third (x.val - 9) (y.val - 9))

private def idx (x : M) : Nat := if x.val < 9 then x.val - 2 else x.val - 9

/-- Membership in the block of line `l`. -/
private def inBlock (l : Fin 7) (x : M) : Bool :=
  x == 0 || x == 1 || (lines.getD l.val []).contains (idx x)

/-- The `i`-th coordinate in the block of line `l`. -/
private def coord (l : Fin 7) (i : Fin 3) (x : M) : Bool :=
  if x = 0 then false else if x = 1 then true
  else if x.val < 9 then idx x == (lines.getD l.val []).getD i.val 0
  else idx x != (lines.getD l.val []).getD i.val 0

private theorem block_pair : ∀ x y : M, ∃ l : Fin 7, inBlock l x = true ∧ inBlock l y = true := by
  decide +kernel

private theorem block_nand : ∀ l : Fin 7, ∀ x y : M, inBlock l x = true → inBlock l y = true →
    inBlock l (nandM x y) = true ∧
      ∀ i : Fin 3, coord l i (nandM x y) = !(coord l i x && coord l i y) := by
  decide +kernel

private theorem block_ext : ∀ l : Fin 7, ∀ x y : M, inBlock l x = true → inBlock l y = true →
    (∀ i : Fin 3, coord l i x = coord l i y) → x = y := by
  decide +kernel

private theorem block_consts : ∀ (l : Fin 7) (i : Fin 3),
    inBlock l 0 = true ∧ inBlock l 1 = true ∧ coord l i 0 = false ∧ coord l i 1 = true := by
  decide

/-! ## Evaluation in `M` -/

/-- Wire values in `M` with recursion depth `fuel`. -/
def semMF (defs : Tree Def) (env : Nat → M) : Nat → Nat → M
  | 0, _ => 0
  | fuel + 1, w =>
    match defs.get w with
    | some (.const b) => if b then 1 else 0
    | some (.input i) => env i
    | some (.nand a b) => nandM (semMF defs env fuel a) (semMF defs env fuel b)
    | none => 0

/-- The value of wire `w` in `M` under the input assignment `env`. -/
def semM (s : State) (env : Nat → M) (w : Nat) : M := semMF s.defs env (w + 1) w

/-- Every parent link joins two wires with equal values in `M` under every assignment. -/
def MSound (s : State) : Prop :=
  ∀ w p, s.parent.get w = some p → ∀ env, semM s env p = semM s env w

/-- A step whose merge call, if any, has at most `k` cut wires. -/
def cutBound (k : Nat) : Step → Prop
  | .posit _ _ => True
  | .merge _ cut _ => cut.length ≤ k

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

private theorem get_set {α : Type} (t : Tree α) (i j : Nat) (x : α) :
    (t.set i x).get j = if i = j then some x else t.get j :=
  get_setF (i + 1) t i j x Nat.lt_two_pow_self

/-! ## Evaluation lemmas -/

private theorem semMF_set (defs : Tree Def) (env : Nat → M) (n : Nat) (d : Def)
    (hac : ∀ g a b, defs.get g = some (.nand a b) → a < g ∧ b < g) :
    ∀ k w, w < n → semMF (defs.set n d) env k w = semMF defs env k w := by
  intro k
  induction k with
  | zero => intro w _; rfl
  | succ k ih =>
    intro w hw
    have hne : n ≠ w := by omega
    simp only [semMF, get_set, hne, ite_false]
    cases hg : defs.get w with
    | none => rfl
    | some df =>
      cases df with
      | const => rfl
      | input => rfl
      | nand a b =>
        obtain ⟨ha, hb⟩ := hac w a b hg
        simp only [ih a (by omega), ih b (by omega)]

private theorem semMF_fuel (defs : Tree Def) (env : Nat → M)
    (hac : ∀ g a b, defs.get g = some (.nand a b) → a < g ∧ b < g) :
    ∀ k k' w, w < k → w < k' → semMF defs env k w = semMF defs env k' w := by
  intro k
  induction k with
  | zero => intro k' w h; omega
  | succ k ih =>
    intro k' w hk hk'
    cases k' with
    | zero => omega
    | succ k' =>
      simp only [semMF]
      cases hg : defs.get w with
      | none => rfl
      | some df =>
        cases df with
        | const => rfl
        | input => rfl
        | nand a b =>
          obtain ⟨ha, hb⟩ := hac w a b hg
          simp only [ih k' a (by omega) (by omega), ih k' b (by omega) (by omega)]

private theorem semM_nand {s : State} (hs : WF s) (env : Nat → M) {g a b : Nat}
    (hg : s.defs.get g = some (.nand a b)) :
    semM s env g = nandM (semM s env a) (semM s env b) := by
  obtain ⟨ha, hb⟩ := hs.acyc g a b hg
  have h1 : semM s env g = nandM (semMF s.defs env g a) (semMF s.defs env g b) := by
    simp only [semM]; rw [semMF.eq_2, hg]
  rw [h1]
  simp only [semM]
  rw [semMF_fuel s.defs env hs.acyc g (a + 1) a (by omega) (by omega),
    semMF_fuel s.defs env hs.acyc g (b + 1) b (by omega) (by omega)]

private theorem semM_zero {s : State} (hs : WF s) (env : Nat → M) : semM s env 0 = 0 := by
  simp only [semM, semMF, hs.c0]; rfl

private theorem semM_one {s : State} (hs : WF s) (env : Nat → M) : semM s env 1 = 1 := by
  simp only [semM, semMF, hs.c1]; rfl

private theorem find_semM {s : State} (hM : MSound s) (env : Nat → M) (w : Nat) :
    semM s env (s.find w) = semM s env w := by
  suffices ∀ fuel w, semM s env (findAux s.parent fuel w) = semM s env w from this _ w
  intro fuel
  induction fuel with
  | zero => intro w; rfl
  | succ k ih =>
    intro w
    simp only [findAux]
    split
    · rfl
    · rw [ih]
      cases h : s.parent.get w with
      | none => rfl
      | some p => exact hM w p h env

/-! ## Steps -/

private theorem msound_extend {s : State} (hs : WF s) (hM : MSound s) (d : Def) :
    MSound (s.extend d) ∧ ∀ w, w < s.size → ∀ env, semM (s.extend d) env w = semM s env w := by
  have hpres : ∀ w, w < s.size → ∀ env, semM (s.extend d) env w = semM s env w :=
    fun w hw env => semMF_set s.defs env s.size d hs.acyc (w + 1) w hw
  refine ⟨?_, hpres⟩
  intro w p hp env
  simp only [State.extend, get_set] at hp
  split at hp
  · rename_i h; cases hp; subst h; rfl
  · obtain ⟨hw, hpl, _⟩ := hs.par w p hp
    rw [hpres p hpl, hpres w hw]
    exact hM w p hp env

private theorem msound_union {s : State} (hM : MSound s) (u v : Nat)
    (huv : ∀ env, semM s env u = semM s env v) :
    MSound (s.union u v) ∧ (s.union u v).defs = s.defs ∧ (s.union u v).size = s.size := by
  simp only [State.union]
  split
  · exact ⟨hM, rfl, rfl⟩
  · refine ⟨?_, rfl, rfl⟩
    intro w p hp env
    simp only at hp
    split at hp
    · rw [get_set] at hp
      split at hp
      · rename_i heq; cases hp; subst heq
        show semM s env (s.find u) = semM s env (s.find v)
        rw [find_semM hM, find_semM hM, huv]
      · exact hM w p hp env
    · exact hM w p hp env

private theorem msound_foldl :
    ∀ (pairs : List (Nat × Nat)) (st : State), MSound st →
      (∀ p ∈ pairs, ∀ env, semM st env p.1 = semM st env p.2) →
      MSound (pairs.foldl (fun st p => st.union p.1 p.2) st) ∧
        (pairs.foldl (fun st p => st.union p.1 p.2) st).defs = st.defs ∧
        (pairs.foldl (fun st p => st.union p.1 p.2) st).size = st.size := by
  intro pairs
  induction pairs with
  | nil => intro st hM _; exact ⟨hM, rfl, rfl⟩
  | cons p ps ih =>
    intro st hM hp
    simp only [List.foldl_cons]
    obtain ⟨hM', hd, hz⟩ := msound_union hM p.1 p.2 (hp p List.mem_cons_self)
    obtain ⟨h1, h2, h3⟩ := ih _ hM' (fun q hq env => by
      simp only [semM, hd]; exact hp q (List.mem_cons_of_mem _ hq) env)
    exact ⟨h1, h2.trans hd, h3.trans hz⟩

private theorem basis01 : ∀ m : Fin 4,
    (basis 0).getLsbD m.val = m.val.testBit 0 ∧ (basis 1).getLsbD m.val = m.val.testBit 1 := by
  decide

/-- The heart of the matter: a passing pair of a call with at most two cut wires has equal
values in `M`. -/
private theorem pairs_M {s : State} (hs : WF s) (hM : MSound s) {strict : Bool}
    {pairs : List (Nat × Nat)} {cut cone : List Nat} (hlen : cut.length ≤ 2) {σ : Sigma}
    {d : Word}
    (hc : evalCone s strict cone (seed (cut.map s.find) 0
      ((Tree.leaf.set (s.find 0) 0#64).set (s.find 1) (BitVec.allOnes 64))) 0#64 = some (σ, d))
    (hp : pairs.all (pairOk s σ d) = true) :
    ∀ p ∈ pairs, ∀ env, semM s env p.1 = semM s env p.2 := by
  intro p hpm env
  have hf := find_semM hM env
  let val := semM s env
  let x0 := val (s.find (cut.getD 0 0))
  let x1 := val (s.find (cut.getD 1 0))
  obtain ⟨l, hx0, hx1⟩ := block_pair x0 x1
  let lane : Fin 3 → Nat := fun i =>
    (if coord l i x0 then 1 else 0) + 2 * (if coord l i x1 then 1 else 0)
  have hl4 : ∀ i, lane i < 4 := by
    intro i; simp only [lane]; split <;> split <;> omega
  have hl0 : ∀ i, (lane i).testBit 0 = coord l i x0 := by
    intro i; simp only [lane]; cases coord l i x0 <;> cases coord l i x1 <;> rfl
  have hl1 : ∀ i, (lane i).testBit 1 = coord l i x1 := by
    intro i; simp only [lane]; cases coord l i x0 <;> cases coord l i x1 <;> rfl
  have hlb : ∀ i, (lane i) < 64 := fun i => by have := hl4 i; omega
  let Q : Nat → Word → Prop := fun x w =>
    inBlock l (val x) = true ∧ ∀ i, coord l i (val x) = w.getLsbD (lane i)
  obtain ⟨hQ, hd⟩ := seeded_cone_invariant (strict := strict) (cut := cut) (cone := cone) Q
    (fun m => ∃ i, m = lane i)
    (by
      refine ⟨?_, fun i => ?_⟩
      · show inBlock l (semM s env (s.find 0)) = true
        rw [hf, semM_zero hs]; exact (block_consts l 0).1
      · show coord l i (semM s env (s.find 0)) = _
        rw [hf, semM_zero hs, (block_consts l i).2.2.1]; simp)
    (by
      refine ⟨?_, fun i => ?_⟩
      · show inBlock l (semM s env (s.find 1)) = true
        rw [hf, semM_one hs]; exact (block_consts l 0).2.1
      · show coord l i (semM s env (s.find 1)) = _
        rw [hf, semM_one hs, (block_consts l i).2.2.2, BitVec.getLsbD_allOnes]
        exact (decide_eq_true (hlb i)).symm)
    (by
      intro k hk
      have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · have e : cut[0] = cut.getD 0 0 := by simp [List.getD_eq_getElem?_getD, hk]
        refine ⟨by rw [e]; exact hx0, fun i => ?_⟩
        rw [e, (basis01 ⟨lane i, hl4 i⟩).1, hl0]
      · have e : cut[1] = cut.getD 1 0 := by simp [List.getD_eq_getElem?_getD, hk]
        refine ⟨by rw [e]; exact hx1, fun i => ?_⟩
        rw [e, (basis01 ⟨lane i, hl4 i⟩).2, hl1])
    (by
      intro g _ a b wa wb hdef ha hb
      have hv : val (s.find g) = nandM (val (s.find a)) (val (s.find b)) := by
        simp only [val]; rw [hf, hf, hf, semM_nand hs env hdef]
      obtain ⟨hin, hco⟩ := block_nand l _ _ ha.1 hb.1
      refine ⟨by rw [hv]; exact hin, fun i => ?_⟩
      rw [hv, hco i, ha.2 i, hb.2 i]
      simp [hlb i])
    (by
      intro x w w' h h' m ⟨i, hi⟩
      subst hi; rw [← h.2 i, ← h'.2 i])
    hc
  have hpp := List.all_eq_true.mp hp p hpm
  unfold pairOk at hpp
  split at hpp
  · rename_i wu wv hu hv
    have h0 : ((wu ^^^ wv) &&& ~~~d) = 0#64 := by simpa using hpp
    have hqu := hQ _ _ hu
    have hqv := hQ _ _ hv
    have heq : val (s.find p.1) = val (s.find p.2) := by
      apply block_ext l _ _ hqu.1 hqv.1
      intro i
      rw [hqu.2 i, hqv.2 i]
      have hb := congrArg (fun z : Word => z.getLsbD (lane i)) h0
      have hdi := hd (lane i) ⟨i, rfl⟩
      have h64 := hlb i
      simp [h64] at hb
      rw [BitVec.getLsbD_eq_getElem (hlb i), BitVec.getLsbD_eq_getElem (hlb i)]
      rw [BitVec.getLsbD_eq_getElem (hlb i)] at hdi
      by_cases hne : wu[lane i] = wv[lane i]
      · exact hne
      · rw [hb hne] at hdi; cases hdi
    have := heq
    simp only [val] at this
    rwa [hf, hf] at this
  · cases hpp

private theorem step_M {s s' : State} (hs : WF s) (hM : MSound s) (strict : Bool) (t : Step)
    (ht : cutBound 2 t) (h : step strict s t = some s') :
    MSound s' ∧ s.size ≤ s'.size ∧ ∀ w, w < s.size → ∀ env, semM s' env w = semM s env w := by
  cases t with
  | posit a b =>
    simp only [step, State.positNand] at h
    split at h
    · cases h
      obtain ⟨h1, h2⟩ := msound_extend hs hM (.nand a b)
      exact ⟨h1, by simp [State.extend], h2⟩
    · cases h
  | merge pairs cut cone =>
    simp only [cutBound] at ht
    simp only [step, State.evalMerge] at h
    split at h
    · split at h
      · rename_i σ d hc
        split at h
        · rename_i hp
          cases h
          obtain ⟨h1, h2, h3⟩ := msound_foldl pairs s hM (pairs_M hs hM ht hc hp)
          refine ⟨h1, by rw [h3]; exact Nat.le_refl _, fun w _ env => ?_⟩
          simp only [semM, h2]
        · cases h
      · cases h
    · cases h

/-! ## Runs -/

/-- Soundness in `M` of runs with cuts of at most two wires, under either rule: from a
well-formed state whose parent links preserve the values in `M`, an accepted run whose
merge calls have at most two cut wires ends in a state whose parent links preserve the
values in `M`, in which wires of one class have equal values in `M` under every input
assignment, and in which every old wire keeps its value. -/
theorem run_sound_M (strict : Bool) : ∀ (steps : List Step) {s s' : State}, WF s → MSound s →
    (∀ t ∈ steps, cutBound 2 t) → run strict s steps = some s' →
    MSound s' ∧ (∀ u v, s'.find u = s'.find v → ∀ env, semM s' env u = semM s' env v) ∧
      ∀ w, w < s.size → ∀ env, semM s' env w = semM s env w := by
  intro steps
  induction steps with
  | nil =>
    intro s s' _ hM _ h
    simp only [run] at h
    cases h
    refine ⟨hM, fun u v huv env => ?_, fun _ _ _ => rfl⟩
    rw [← find_semM hM env u, ← find_semM hM env v, huv]
  | cons t ts ih =>
    intro s s' hs hM hc h
    simp only [run] at h
    split at h
    · rename_i s1 hst
      have hs1 : WF s1 := (run_sound strict [t] hs (by simp only [run, hst])).1
      obtain ⟨hM1, hle, hpres⟩ := step_M hs hM strict t (hc t List.mem_cons_self) hst
      obtain ⟨h1, h2, h3⟩ := ih hs1 hM1 (fun t' ht' => hc t' (List.mem_cons_of_mem _ ht')) h
      exact ⟨h1, h2, fun w hw env => (h3 w (by omega) env).trans (hpres w hw env)⟩
    · cases h

/-- In the initial table every parent link preserves the values in `M`. -/
theorem msound_init (n : Nat) : MSound (State.init n) := by
  suffices h : ∀ (k i : Nat) (s : State), (∀ w p, s.parent.get w = some p → p = w) →
      ∀ w p, (initAux k i s).parent.get w = some p → p = w by
    intro w p hp env
    rw [h n 0 _ (fun w p hp => by
      simp only [get_set] at hp
      split at hp
      · rename_i e; cases hp; exact e
      · split at hp
        · rename_i e; cases hp; exact e
        · cases hp) w p hp]
  intro k
  induction k with
  | zero => intro i s hs; exact hs
  | succ k ih =>
    intro i s hs
    apply ih
    intro w p hp
    simp only [State.extend, get_set] at hp
    split at hp
    · rename_i e; cases hp; exact e
    · exact hs w p hp

/-! ## The distributive law and its equivalence formula -/

/-- On the inputs `x = 2`, `y = 3`, `z = 4`: wire `9 = x ∧ (y ∨ z)`, wire
`16 = (x ∧ y) ∨ (x ∧ z)` and wire `24 = ¬((9 → 16) → ¬(16 → 9))`. -/
def netlist : List Step :=
  [ .posit 3 3, .posit 4 4, .posit 5 6, .posit 2 7, .posit 8 8,
    .posit 2 3, .posit 10 10, .posit 2 4, .posit 12 12, .posit 11 11, .posit 13 13,
    .posit 14 15,
    .posit 16 16, .posit 9 17, .posit 9 9, .posit 16 19, .posit 20 20, .posit 21 21,
    .posit 18 22, .posit 23 23 ]

private def netState : State := (run true (State.init 3) netlist).getD default

private theorem run_netlist (strict : Bool) : run strict (State.init 3) netlist = some netState := by
  cases strict <;> rfl

private def sepEnv (i : Nat) : M := if i = 0 then pt 3 else if i = 1 then pt 0 else pt 1

private theorem netState_values :
    netState.size = 25 ∧ semM netState sepEnv 9 = pt 3 ∧ semM netState sepEnv 16 = 0 ∧
      semM netState sepEnv 24 = co 3 ∧ semM netState sepEnv 1 = 1 := by
  decide +kernel

private theorem run_append (strict : Bool) : ∀ (a b : List Step) (s : State),
    run strict s (a ++ b) = (run strict s a).bind (fun s1 => run strict s1 b) := by
  intro a
  induction a with
  | nil => intro b s; rfl
  | cons t ts ih =>
    intro b s
    simp only [List.cons_append, run]
    split <;> simp [ih]

/-- Under either rule, no run that starts by building `netlist` on three inputs and whose
merge calls have at most two cut wires puts the wires `9` and `16` in one class or the
wire `24` in the class of the constant `1`, although `9` and `16` compute the same Boolean
function and `24` is a Boolean tautology. -/
theorem netlist_separated (strict : Bool) (steps : List Step) (s' : State)
    (hcut : ∀ t ∈ steps, cutBound 2 t)
    (h : run strict (State.init 3) (netlist ++ steps) = some s') :
    s'.find 9 ≠ s'.find 16 ∧ s'.find 24 ≠ s'.find 1 := by
  rw [run_append, run_netlist] at h
  have hpre := run_sound_M strict netlist (wf_init 3) (msound_init 3)
    (fun t ht => by simp only [netlist, List.mem_cons, List.mem_nil_iff, or_false] at ht
                    rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
                      h | h | h | h <;> subst h <;> trivial)
    (run_netlist strict)
  have hwf : WF netState := (run_sound strict netlist (wf_init 3) (run_netlist strict)).1
  obtain ⟨_, hcls, hpres⟩ := run_sound_M strict steps hwf hpre.1 hcut h
  obtain ⟨hsz, h9, h16, h24, h1⟩ := netState_values
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := hcls 9 16 e sepEnv
    rw [hpres 9 (by omega), hpres 16 (by omega), h9, h16] at this
    revert this; decide
  · have := hcls 24 1 e sepEnv
    rw [hpres 24 (by omega), hpres 1 (by omega), h24, h1] at this
    revert this; decide

/-- The bound two is sharp: one single-write call on the cut `x, y, z` merges `9` with `16`
and `24` with `1`. -/
example : (run true (State.init 3) (netlist ++
    [.merge [(9, 16), (24, 1)] [2, 3, 4] (List.range' 5 20)])).map
      (fun s => (s.find 9 == s.find 16, s.find 24 == s.find 1)) = some (true, true) := by
  decide +kernel

end D5.S0.Computability.NandEvalMerge.CutWidth
