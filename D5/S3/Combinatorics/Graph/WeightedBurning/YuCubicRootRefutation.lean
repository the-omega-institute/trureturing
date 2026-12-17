/- GID: D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.claim; result=D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.result; claim=D5/S3/Combinatorics/Graph/WeightedBurning/YuCubicRootRefutation.claim
   digest: Two-arm trees refute the exact burning bound at cubic-root delay growth. -/

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic

/-!
# Uniform-delay graph burning at cubic-root growth

The tree and terminal-pair bound are from Tianxing Yu, arXiv:2612.24508v1, §3.2.
Taking q² core vertices and uniform delay 2q+1 leaves one terminal vertex
uncovered at the exact square-root ceiling and refutes the growth-rate clause
of Question 5.2. The uniform-delay activation rule specializes Definition 2.1
of Abdoli Masinan et al., arXiv:2612.02839v1.
-/

open SimpleGraph
open scoped BigOperators Classical

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.WeightedBurning.YuCubicRootRefutation

abbrev Vertex (s q : ℕ) := Fin s × Option (Fin 2 × Fin q)
private abbrev TerminalIndex (s : ℕ) := Fin s × Fin 2 × Fin 2

private def core {s q : ℕ} (i : Fin s) : Vertex s q := (i, none)
private def arm {s q : ℕ} (i : Fin s) (a : Fin 2) (j : Fin q) : Vertex s q :=
  (i, some (a, j))

private def parentOf {s q : ℕ} (x : Vertex s q) : Vertex s q :=
  match x with
  | (i, none) => core ⟨i.val - 1, by omega⟩
  | (i, some (a, j)) =>
    if j.val = 0 then core i else arm i a ⟨j.val - 1, by omega⟩

private def Parent {s q : ℕ} (x y : Vertex s q) : Prop :=
  x = parentOf y ∧ x ≠ y

/-- A core path with two pendant paths of length q at each core vertex. -/
def twoArm (s q : ℕ) : SimpleGraph (Vertex s q) := .fromRel Parent

private theorem card_vertex (s q : ℕ) :
    Fintype.card (Vertex s q) = s * (2 * q + 1) := by
  simp [Fintype.card_prod, Fintype.card_option, Nat.add_comm]

private theorem adj_iff_parent {s q : ℕ} {x y : Vertex s q} :
    (twoArm s q).Adj x y ↔ Parent x y ∨ Parent y x := by
  rw [twoArm, SimpleGraph.fromRel_adj]
  exact ⟨And.right, fun h => ⟨h.elim And.right (fun hy => Ne.symm hy.2), h⟩⟩

private def rank {s q : ℕ} (x : Vertex s q) : ℕ :=
  x.1.val + x.2.elim 0 (fun p => p.2.val + 1)

private theorem parent_rank {s q : ℕ} {x y : Vertex s q} (h : Parent x y) :
    rank x + 1 = rank y := by
  rcases h with ⟨rfl, hne⟩
  rcases y with ⟨i, _ | ⟨a, j⟩⟩
  · have hi : i.val ≠ 0 := by
      intro hz
      apply hne
      simp only [parentOf, core, hz, Nat.zero_sub, Prod.mk.injEq, and_true]
      exact Fin.ext (by simpa using hz.symm)
    simp only [parentOf, core, rank, Option.elim_none]
    omega
  · by_cases hj : j.val = 0
    · simp [parentOf, core, rank, hj]
    · simp [parentOf, arm, rank, hj]
      omega

private def root {s q : ℕ} (hs : 0 < s) : Vertex s q := core ⟨0, hs⟩

private theorem parent_ne_self {s q : ℕ} (hs : 0 < s) (x : Vertex s q)
    (hx : x ≠ root hs) : parentOf x ≠ x := by
  rcases x with ⟨i, _ | ⟨a, j⟩⟩
  · intro h
    have hi : i.val - 1 = i.val :=
      congrArg (fun v : Vertex s q => v.1.val) h
    apply hx
    exact Prod.ext (Fin.ext (by change i.val = 0; omega)) rfl
  · by_cases hj : j.val = 0
    · simp [parentOf, core, hj]
    · intro h
      have h' : (⟨i, some (a, (⟨j.val - 1, by omega⟩ : Fin q))⟩ : Vertex s q)
          = (i, some (a, j)) := by simpa [parentOf, hj, arm] using h
      have hval := congrArg (fun p : Fin 2 × Fin q => p.2.val)
        (Option.some.inj (congrArg Prod.snd h'))
      dsimp at hval
      omega

private theorem root_reachable {s q : ℕ} (hs : 0 < s) (x : Vertex s q) :
    (twoArm s q).Reachable x (root hs) := by
  by_cases hx : x = root hs
  · subst x
    exact SimpleGraph.Reachable.refl _
  · have hp : Parent (parentOf x) x := ⟨rfl, parent_ne_self hs x hx⟩
    have hr := parent_rank hp
    exact ((adj_iff_parent.mpr (Or.inr hp)).reachable).trans (root_reachable hs (parentOf x))
termination_by rank x
decreasing_by omega

private theorem twoArm_connected {s q : ℕ} (hs : 0 < s) : (twoArm s q).Connected := by
  exact ((twoArm s q).connected_iff_exists_forall_reachable).mpr
    ⟨root hs, fun x => (root_reachable hs x).symm⟩

private theorem parent_root_false {s q : ℕ} (hs : 0 < s) (x : Vertex s q) :
    ¬ Parent x (root hs) := by
  intro h
  have hr := parent_rank h
  change rank x + 1 = 0 at hr
  omega

open scoped Sym2 in
private theorem twoArm_isTree {s q : ℕ} (hs : 0 < s) : (twoArm s q).IsTree := by
  classical
  let G := twoArm s q
  have hconn := twoArm_connected (q := q) hs
  let edgeOf (x : {x : Vertex s q // x ≠ root hs}) : G.edgeSet :=
    ⟨s(parentOf x.val, x.val), G.mem_edgeSet.mpr
      (adj_iff_parent.mpr (Or.inl ⟨rfl, parent_ne_self hs x.val x.property⟩))⟩
  have hsurj : Function.Surjective edgeOf := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rcases adj_iff_parent.mp (G.mem_edgeSet.mp he) with h | h
      · have hy : y ≠ root hs := fun hy => parent_root_false hs x (hy ▸ h)
        exact ⟨⟨y, hy⟩, Subtype.ext (congrArg (fun z => s(z, y)) h.1.symm)⟩
      · have hx : x ≠ root hs := fun hx => parent_root_false hs y (hx ▸ h)
        refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
        change s(parentOf x, x) = s(x, y)
        rw [← h.1, Sym2.eq_swap]
  have hcard₁ := Nat.card_le_card_of_surjective edgeOf hsurj
  have hcard₂ : Nat.card (Vertex s q) ≤ Nat.card G.edgeSet + 1 :=
    hconn.card_vert_le_card_edgeSet_add_one
  have hcard₃ : Nat.card {x : Vertex s q // x ≠ root hs} + 1 = Nat.card (Vertex s q) := by
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl (fun x : Vertex s q => x = root hs), Fintype.card_subtype_eq]
    have hpos : 0 < Fintype.card (Vertex s q) := Fintype.card_pos_iff.mpr ⟨root hs⟩
    omega
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hconn, ?_⟩
  change Nat.card G.edgeSet + 1 = Nat.card (Vertex s q)
  omega

/-- The last two vertices on each leg, indexed without repetition. -/
private def terminal {s q : ℕ} (hq : 2 ≤ q) (m : TerminalIndex s) : Vertex s q :=
  arm m.1 m.2.1 ⟨q - 2 + m.2.2.val, by have := m.2.2.isLt; omega⟩

private theorem terminal_injective {s q : ℕ} (hq : 2 ≤ q) :
    Function.Injective (terminal (s := s) hq) := by
  rintro ⟨i, a, j⟩ ⟨i', a', j'⟩ h
  change (i, some (a, (⟨q - 2 + j.val, _⟩ : Fin q))) =
    (i', some (a', (⟨q - 2 + j'.val, _⟩ : Fin q))) at h
  have hc := congrArg Prod.fst h
  have hleg := Option.some.inj (congrArg Prod.snd h)
  have ha := congrArg Prod.fst hleg
  have hj := congrArg (fun p : Fin 2 × Fin q => p.2.val) hleg
  refine Prod.ext hc (Prod.ext ha (Fin.ext ?_))
  change j.val = j'.val
  change q - 2 + j.val = q - 2 + j'.val at hj
  omega

private theorem card_terminalIndex (s : ℕ) :
    Fintype.card (TerminalIndex s) = 4 * s := by
  simp [Fintype.card_prod]
  omega

private def potential {s q : ℕ} (base : Fin s → ℤ) (sign : Fin s → Fin 2 → Bool)
    (x : Vertex s q) : ℤ :=
  base x.1 + x.2.elim 0 (fun p =>
    if sign x.1 p.1 then (p.2.val : ℤ) + 1 else -((p.2.val : ℤ) + 1))

private theorem parent_potential {s q : ℕ}
    (base : Fin s → ℤ) (sign : Fin s → Fin 2 → Bool)
    (hbase : ∀ i j : Fin s, i.val + 1 = j.val →
      base j ≤ base i + 1 ∧ base i ≤ base j + 1)
    {x y : Vertex s q} (h : Parent x y) :
    potential base sign y ≤ potential base sign x + 1 ∧
    potential base sign x ≤ potential base sign y + 1 := by
  have hstep := parent_rank h
  rcases h with ⟨rfl, _⟩
  rcases y with ⟨i, _ | ⟨a, j⟩⟩
  · let pred : Fin s := ⟨i.val - 1, by omega⟩
    have hi : pred.val + 1 = i.val := by
      simpa [pred, rank, parentOf, core] using hstep
    simpa [potential, parentOf, core, pred] using hbase pred i hi
  · by_cases hj : j.val = 0 <;> by_cases hs : sign i a = true <;>
      simp [potential, parentOf, core, arm, hj, hs] <;> omega

private theorem walk_potential {s q : ℕ} (base : Fin s → ℤ)
    (sign : Fin s → Fin 2 → Bool)
    (hbase : ∀ i j : Fin s, i.val + 1 = j.val →
      base j ≤ base i + 1 ∧ base i ≤ base j + 1)
    {x y : Vertex s q} (p : (twoArm s q).Walk x y) :
    potential base sign y ≤ potential base sign x + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hstep := (adj_iff_parent.mp h).elim
      (fun hp => (parent_potential base sign hbase hp).1)
      (fun hp => (parent_potential base sign hbase hp).2)
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private theorem core_short_walk_terminal {s q : ℕ} (hq : 2 ≤ q) (i : Fin s)
    (m : TerminalIndex s) (p : (twoArm s q).Walk (core i) (terminal hq m))
    (hp : p.length ≤ q - 1) :
    m.1 = i ∧ m.2.2.val = 0 := by
  have hplus := walk_potential (fun k => (k.val : ℤ)) (fun _ _ => true)
    (by intro u v huv; omega) p
  have hminus := walk_potential (fun k => -(k.val : ℤ)) (fun _ _ => true)
    (by intro u v huv; omega) p
  have hright : (m.1.val : ℤ) + ((q - 2 : ℕ) : ℤ) + (m.2.2.val : ℤ) + 1
      ≤ (i.val : ℤ) + (p.length : ℤ) := by
    simpa [potential, terminal, core, arm, Nat.cast_add, add_assoc] using hplus
  have hleft : -(m.1.val : ℤ) + ((q - 2 : ℕ) : ℤ) + (m.2.2.val : ℤ) + 1
      ≤ -(i.val : ℤ) + (p.length : ℤ) := by
    simpa [potential, terminal, core, arm, Nat.cast_add, add_assoc] using hminus
  have hlen : (p.length : ℤ) ≤ ((q - 2 : ℕ) : ℤ) + 1 := by
    have hnat : p.length ≤ q - 2 + 1 := by omega
    have hint : (p.length : ℤ) ≤ ((q - 2 + 1 : ℕ) : ℤ) := by exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_one] using hint
  have hbit : 0 ≤ (m.2.2.val : ℤ) := by positivity
  constructor
  · have hc : (m.1.val : ℤ) = (i.val : ℤ) := by linarith
    exact Fin.ext (by exact_mod_cast hc)
  · have hc : (m.2.2.val : ℤ) = 0 := by linarith
    exact_mod_cast hc

private theorem arm_short_walk_terminal {s q : ℕ} (hq : 2 ≤ q)
    (i : Fin s) (a : Fin 2) (j : Fin q) (m : TerminalIndex s)
    (p : (twoArm s q).Walk (arm i a j) (terminal hq m)) (hp : p.length ≤ q - 1) :
    m.1 = i ∧ m.2.1 = a := by
  by_contra h
  let sign (k : Fin s) (b : Fin 2) : Bool := decide (k ≠ i ∨ b ≠ a)
  have hm : m.1 ≠ i ∨ m.2.1 ≠ a := by
    by_cases hi : m.1 = i
    · exact Or.inr (fun ha => h ⟨hi, ha⟩)
    · exact Or.inl hi
  have hd := walk_potential (fun _ => 0) sign (by intros; simp) p
  have hsep : ((q - 2 : ℕ) : ℤ) + (m.2.2.val : ℤ) + 1
      ≤ -((j.val : ℤ) + 1) + (p.length : ℤ) := by
    simpa [potential, sign, terminal, arm, hm, Nat.cast_add, add_assoc] using hd
  have hlen : (p.length : ℤ) ≤ ((q - 2 : ℕ) : ℤ) + 1 := by
    have hnat : p.length ≤ q - 2 + 1 := by omega
    have hint : (p.length : ℤ) ≤ ((q - 2 + 1 : ℕ) : ℤ) := by exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_one] using hint
  have hj : 0 ≤ (j.val : ℤ) := by positivity
  have hbit : 0 ≤ (m.2.2.val : ℤ) := by positivity
  linarith

private def ShortWalk {V : Type*} (G : SimpleGraph V) (r : ℕ) (x y : V) : Prop :=
  ∃ p : G.Walk x y, p.length ≤ r

private noncomputable def terminalBall {s q : ℕ} (hq : 2 ≤ q)
    (r : ℕ) (x : Vertex s q) : Finset (TerminalIndex s) := by
  classical
  exact Finset.univ.filter (fun m => ShortWalk (twoArm s q) r x (terminal hq m))

private theorem mem_terminalBall {s q : ℕ} {hq : 2 ≤ q} {r : ℕ}
    {x : Vertex s q} {m : TerminalIndex s} :
    m ∈ terminalBall hq r x ↔ ShortWalk (twoArm s q) r x (terminal hq m) := by
  classical
  simp [terminalBall]

private theorem card_terminalBall_zero {s q : ℕ} (hq : 2 ≤ q) (x : Vertex s q) :
    (terminalBall hq 0 x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨p, hp⟩ := mem_terminalBall.mp ha
  obtain ⟨w, hw⟩ := mem_terminalBall.mp hb
  have ha' := Walk.exists_length_eq_zero_iff.mp ⟨p, by omega⟩
  have hb' := Walk.exists_length_eq_zero_iff.mp ⟨w, by omega⟩
  exact terminal_injective hq (ha'.symm.trans hb')

private theorem card_terminalBall {s q : ℕ} (hq : 2 ≤ q) {r : ℕ} (hr : r ≤ q - 1)
    (x : Vertex s q) : (terminalBall hq r x).card ≤ 2 := by
  rcases x with ⟨i, _ | ⟨a, j⟩⟩
  · have hproj := Finset.card_le_card_of_injOn
      (fun m : TerminalIndex s => m.2.1)
      (s := terminalBall hq r (core i)) (t := (Finset.univ : Finset (Fin 2)))
      (by intro m hm; simp)
      (by
        intro u hu v hv huv
        obtain ⟨p, hp⟩ := mem_terminalBall.mp (Finset.mem_coe.mp hu)
        obtain ⟨w, hw⟩ := mem_terminalBall.mp (Finset.mem_coe.mp hv)
        obtain ⟨huc, hud⟩ := core_short_walk_terminal hq i u p (hp.trans hr)
        obtain ⟨hvc, hvd⟩ := core_short_walk_terminal hq i v w (hw.trans hr)
        exact Prod.ext (huc.trans hvc.symm) (Prod.ext huv (Fin.ext (hud.trans hvd.symm))))
    simpa [core] using hproj
  · have hproj := Finset.card_le_card_of_injOn
      (fun m : TerminalIndex s => m.2.2)
      (s := terminalBall hq r (arm i a j)) (t := (Finset.univ : Finset (Fin 2)))
      (by intro m hm; simp)
      (by
        intro u hu v hv huv
        obtain ⟨p, hp⟩ := mem_terminalBall.mp (Finset.mem_coe.mp hu)
        obtain ⟨w, hw⟩ := mem_terminalBall.mp (Finset.mem_coe.mp hv)
        obtain ⟨huc, hua⟩ := arm_short_walk_terminal hq i a j u p (hp.trans hr)
        obtain ⟨hvc, hva⟩ := arm_short_walk_terminal hq i a j v w (hw.trans hr)
        exact Prod.ext (huc.trans hvc.symm) (Prod.ext (hua.trans hva.symm) huv))
    simpa [arm] using hproj

/-- Each index t represents round t+1. The option permits an empty round. -/
abbrev Calendar (V : Type*) := ℕ → Option V

section Activation

variable {V : Type*} (G : SimpleGraph V) (W : ℕ) (S : Calendar V)

/-- The causal closure of source selection and transmission with uniform delay. -/
inductive ActiveBy : ℕ → V → Prop
  | source {t r : ℕ} {v : V} (h : S t = some v) (ht : t + 1 ≤ r) : ActiveBy r v
  | transmit {t r : ℕ} {u v : V} (h : ActiveBy t u) (e : G.Adj u v)
      (ht : t + W ≤ r) : ActiveBy r v

/-- Selected sources must be inactive at the start of their rounds. -/
def Legal : Prop := ∀ t v, S t = some v → ¬ ActiveBy G W S t v

def Completes (r : ℕ) : Prop := ∀ v, ActiveBy G W S r v

private theorem activeAlong {u v : V} (p : G.Walk u v) {r d : ℕ}
    (h : ActiveBy G W S r u) (hd : r + W * p.length ≤ d) :
    ActiveBy G W S d v := by
  induction p generalizing r with
  | nil =>
    have hrd : r ≤ d := by simpa using hd
    cases h with
    | source h ht => exact .source h (ht.trans hrd)
    | transmit h e ht => exact .transmit h e (ht.trans hrd)
  | cons e p ih =>
    apply ih (ActiveBy.transmit h e (Nat.le_refl (r + W)))
    simpa only [Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using hd

/-- Exact walk reachability by the end of round r. -/
private theorem activeBy_iff_walk {r : ℕ} {v : V} :
    ActiveBy G W S r v ↔
      ∃ (t : ℕ) (u : V) (p : G.Walk u v), S t = some u ∧ t + 1 + W * p.length ≤ r := by
  constructor
  · intro h
    induction h with
    | source h ht => exact ⟨_, _, .nil, h, by simpa using ht⟩
    | transmit _ e ht ih =>
      obtain ⟨t, u, p, hs, hp⟩ := ih
      refine ⟨t, u, p.concat e, hs, ?_⟩
      rw [Walk.length_concat, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
      exact (Nat.add_le_add_right hp W).trans ht
  · rintro ⟨t, u, p, hs, hp⟩
    exact activeAlong G W S p (.source hs le_rfl) hp

private theorem completes_mono {r d : ℕ} (hr : r ≤ d) (h : Completes G W S r) :
    Completes G W S d := by
  intro v
  obtain ⟨t, u, p, hs, hp⟩ := (activeBy_iff_walk G W S).mp (h v)
  exact (activeBy_iff_walk G W S).mpr ⟨t, u, p, hs, hp.trans hr⟩

end Activation

private noncomputable def sourceBall {s q : ℕ} (hq : 2 ≤ q)
    (S : Calendar (Vertex s q)) (r t : ℕ) : Finset (TerminalIndex s) :=
  match S t with
  | none => ∅
  | some x => terminalBall hq r x

private theorem sourceBall_zero {s q : ℕ} (hq : 2 ≤ q)
    (S : Calendar (Vertex s q)) (t : ℕ) : (sourceBall hq S 0 t).card ≤ 1 := by
  unfold sourceBall
  split
  · simp
  · exact card_terminalBall_zero hq _

private theorem sourceBall_small {s q : ℕ} (hq : 2 ≤ q)
    (S : Calendar (Vertex s q)) (t : ℕ) : (sourceBall hq S (q - 1) t).card ≤ 2 := by
  unfold sourceBall
  split
  · simp
  · exact card_terminalBall hq le_rfl _

/-- The calendar can activate at most (2q−1)W marked vertices. -/
private theorem card_active_terminals {s q W : ℕ} (hq : 2 ≤ q) (hW : 0 < W)
    (S : Calendar (Vertex s q)) :
    (Finset.univ.filter
      (fun m : TerminalIndex s => ActiveBy (twoArm s q) W S (q * W) (terminal hq m))).card ≤ (2 * q - 1) * W := by
  classical
  let b := (q - 1) * W
  let early := (Finset.range b).biUnion (sourceBall hq S (q - 1))
  let late := (Finset.range W).biUnion (fun t => sourceBall hq S 0 (b + t))
  have hsplit : q * W = b + W := by
    have h : q - 1 + 1 = q := by omega
    simpa [b, Nat.add_mul] using congrArg (fun z : ℕ => z * W) h.symm
  have hsub : (Finset.univ.filter
      (fun m : TerminalIndex s => ActiveBy (twoArm s q) W S (q * W) (terminal hq m))) ⊆ early ∪ late := by
    intro m hm
    obtain ⟨t, u, p, hS, hp⟩ :=
      (activeBy_iff_walk (twoArm s q) W S).mp (Finset.mem_filter.mp hm).2
    rw [Finset.mem_union]
    by_cases ht : t < b
    · left
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, ?_⟩
      simp only [sourceBall, hS]
      refine mem_terminalBall.mpr ⟨p, ?_⟩
      by_contra hn
      have hqle : q ≤ p.length := by omega
      have hmul := Nat.mul_le_mul_left W hqle
      rw [Nat.mul_comm W q] at hmul
      omega
    · right
      have hdecomp : b + (t - b) = t := by omega
      refine Finset.mem_biUnion.mpr ⟨t - b, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [hdecomp, sourceBall, hS]
      refine mem_terminalBall.mpr ⟨p, ?_⟩
      have hmul : W * p.length < W * 1 := by
        rw [Nat.mul_one]
        omega
      have hlen := (Nat.mul_lt_mul_left hW).mp hmul
      omega
  have hear : early.card ≤ b * 2 := by
    calc
      early.card ≤ ∑ t ∈ Finset.range b, (sourceBall hq S (q - 1) t).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.range b, 2 := Finset.sum_le_sum fun t _ => sourceBall_small hq S t
      _ = b * 2 := by simp
  have hlate : late.card ≤ W := by
    calc
      late.card ≤ ∑ t ∈ Finset.range W, (sourceBall hq S 0 (b + t)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.range W, 1 := Finset.sum_le_sum fun t _ => sourceBall_zero hq S (b + t)
      _ = W := by simp
  have hfactor : 2 * q - 1 = (q - 1) * 2 + 1 := by omega
  calc
    _ ≤ (early ∪ late).card := Finset.card_le_card hsub
    _ ≤ early.card + late.card := Finset.card_union_le _ _
    _ ≤ b * 2 + W := Nat.add_le_add hear hlate
    _ = (2 * q - 1) * W := by
      rw [hfactor, Nat.add_mul, Nat.one_mul]
      dsimp [b]
      ring


def delay (q : ℕ) : ℕ := 2 * q + 1
def order (q : ℕ) : ℕ := q ^ 2 * delay q

private theorem exact_count_deficit {q : ℕ} (hq : 2 ≤ q) :
    (2 * q - 1) * delay q = 4 * q ^ 2 - 1 := by
  have h : 2 * q - 1 + 1 = 2 * q := by omega
  have hm := congrArg (fun z : ℕ => z * delay q) h
  rw [Nat.add_mul, Nat.one_mul] at hm
  have hr : (2 * q) * delay q = 4 * q ^ 2 + 2 * q := by unfold delay; ring
  rw [hr] at hm
  change (2 * q - 1) * delay q + (2 * q + 1) = 4 * q ^ 2 + 2 * q at hm
  omega

/-- No calendar with at most one source per round completes in qW rounds or earlier. -/
private theorem no_completion {q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q * delay q)
    (S : Calendar (Vertex (q ^ 2) q)) :
    ¬ Completes (twoArm (q ^ 2) q) (delay q) S k := by
  classical
  intro hc
  have hall := completes_mono _ _ _ hk hc
  have hc' := card_active_terminals hq (W := delay q) (by unfold delay; omega) S
  have hu : (Finset.univ.filter (fun m : TerminalIndex (q ^ 2) =>
      ActiveBy (twoArm (q ^ 2) q) (delay q) S (q * delay q) (terminal hq m))) =
        Finset.univ := Finset.filter_true_of_mem fun m _ => hall (terminal hq m)
  rw [hu, exact_count_deficit hq] at hc'
  have hcard : (Finset.univ : Finset (TerminalIndex (q ^ 2))).card = 4 * q ^ 2 := by
    simpa only [Finset.card_univ] using card_terminalIndex (q ^ 2)
  rw [hcard] at hc'
  have hpos : 0 < q ^ 2 := by positivity
  omega

section Minimum

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem has_legal_completion (hG : G.Connected) (W : ℕ) :
    ∃ r, ∃ S : Calendar V, Legal G W S ∧ Completes G W S r := by
  classical
  obtain ⟨x⟩ := hG.nonempty
  let p (v : V) : G.Walk x v := Classical.choice (hG x v)
  let deadline (v : V) := 1 + W * (p v).length
  let S : Calendar V := fun t => if t = 0 then some x else none
  refine ⟨Finset.univ.sup deadline, S, ?_, ?_⟩
  · intro t v ht ha
    have ht0 : t = 0 := by
      by_contra h
      simp [S, h] at ht
    obtain ⟨i, u, w, _, hw⟩ := (activeBy_iff_walk G W S).mp ha
    omega
  · intro v
    exact (activeBy_iff_walk G W S).mpr ⟨0, x, p v, by simp [S],
      Finset.le_sup (f := deadline) (Finset.mem_univ v)⟩

/-- Minimum completion round among legal calendars on a finite connected graph. -/
noncomputable def burningNumber (hG : G.Connected) (W : ℕ) : ℕ :=
  by classical exact Nat.find (has_legal_completion hG W)

private theorem burningNumber_spec (hG : G.Connected) (W : ℕ) :
    ∃ S : Calendar V, Legal G W S ∧ Completes G W S (burningNumber hG W) := by
  classical
  exact Nat.find_spec (has_legal_completion hG W)

end Minimum

private theorem core_pos {q : ℕ} (hq : 2 ≤ q) : 0 < q ^ 2 :=
  pow_pos (by omega) _

private theorem ceiling_sqrt_order_delay (q : ℕ) :
    Nat.ceil (Real.sqrt ((order q : ℝ) * (delay q : ℝ))) = q * delay q := by
  have hsq : (order q : ℝ) * (delay q : ℝ) = ((q * delay q : ℕ) : ℝ) ^ 2 := by
    simp only [order, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hsq, Real.sqrt_sq (by positivity), Nat.ceil_natCast]

private theorem delay_lt_twice_cubicRoot {q : ℕ} (hq : 2 ≤ q) :
    (delay q : ℝ) < 2 * (order q : ℝ) ^ (1 / 3 : ℝ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hd : (delay q : ℝ) = 2 * q + 1 := by
    simp [delay]
  have hn : (order q : ℝ) = (q : ℝ) ^ 2 * (delay q : ℝ) := by
    simp [order]
  have hsq : (delay q : ℝ) ^ 2 < 8 * (q : ℝ) ^ 2 := by
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hq')]
  have hmul := mul_lt_mul_of_pos_right hsq (show 0 < (delay q : ℝ) by rw [hd]; linarith)
  have hc : ((delay q : ℝ) / 2) ^ 3 < (order q : ℝ) := by
    rw [hn]
    nlinarith only [hmul]
  have hnonneg : 0 ≤ (delay q : ℝ) / 2 := by positivity
  have hr := Real.rpow_lt_rpow (pow_nonneg hnonneg _) hc
    (show (0 : ℝ) < 1 / 3 by norm_num)
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hnonneg] at hr
  norm_num at hr
  linarith

private theorem order_tendsto_atTop : Filter.Tendsto order Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun q hq => ?_⟩
  apply hq.trans
  unfold order delay
  have h : 1 ≤ 2 * q + 1 := by omega
  calc
    q = 1 * q := by simp
    _ ≤ (2 * q + 1) * q := Nat.mul_le_mul_right q h
    _ ≤ q ^ 2 * (2 * q + 1) := by
      rw [Nat.mul_comm (2 * q + 1) q]
      apply Nat.mul_le_mul_right
      cases q with
      | zero => simp
      | succ q =>
        simp [pow_two]

/-- Two-arm trees of order q²(2q+1) with uniform delay 2q+1 exceed the square-root ceiling. -/
theorem cubicRoot_counterexample {q : ℕ} (hq : 2 ≤ q) :
    ∃ (G : SimpleGraph (Vertex (q ^ 2) q)) (hG : G.IsTree),
      Fintype.card (Vertex (q ^ 2) q) = order q ∧
      0 < delay q ∧
      (delay q : ℝ) < 2 * (order q : ℝ) ^ (1 / 3 : ℝ) ∧
      Nat.ceil (Real.sqrt ((order q : ℝ) * (delay q : ℝ))) = q * delay q ∧
      q * delay q < burningNumber hG.connected (delay q) := by
  refine ⟨twoArm (q ^ 2) q, twoArm_isTree (core_pos hq), card_vertex _ _,
    by unfold delay; omega, delay_lt_twice_cubicRoot hq, ceiling_sqrt_order_delay q, ?_⟩
  apply lt_of_not_ge
  intro hle
  obtain ⟨S, _, hS⟩ := burningNumber_spec
    (twoArm_isTree (q := q) (core_pos hq)).connected (delay q)
  exact no_completion hq hle S hS

/-- The growth-rate clause, expressed as validity at all sufficiently large orders. -/
def claim : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ (V : Type) [Fintype V] {W : ℕ},
    N ≤ Fintype.card V → 0 < W → (W : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 / 3 : ℝ) →
    ∀ (G : SimpleGraph V) (hG : G.Connected),
      burningNumber hG W ≤ Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (W : ℝ)))

/-- Arbitrarily large connected trees violate the bound at cubic-root growth. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨N, hN⟩ := h 2 (by norm_num)
  obtain ⟨Q, hQ⟩ := Filter.tendsto_atTop_atTop.mp order_tendsto_atTop N
  let q := max 2 Q
  have hq : 2 ≤ q := le_max_left _ _
  have hn : N ≤ order q := hQ q (le_max_right _ _)
  obtain ⟨G, hG, hcard, hpos, hroot, hceil, hburn⟩ := cubicRoot_counterexample hq
  have hb := hN (Vertex (q ^ 2) q) (W := delay q) (by simpa only [hcard] using hn)
    hpos (by simpa only [hcard] using hroot.le) G hG.connected
  rw [hcard, hceil] at hb
  exact (not_lt_of_ge hb) hburn

end D5.S3.Combinatorics.Graph.WeightedBurning.YuCubicRootRefutation
