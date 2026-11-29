/- GID: D5/S3/Combinatorics/Graph/Barbell/DetourDistance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Barbell/DetourDistance
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact lower detour different-distance number for equal-clique barbells. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import OmegaBuild.Commands

/-! Native simple walks and the lower detour different-distance number of equal-clique barbells. -/

compile_only_with_mathlib

@[expose] public section

namespace AlsinaiAhmed.Barbell

open SimpleGraph SimpleGraph.Walk

/-- The nonattachment vertices of the left clique, the bridge, and the nonattachment vertices
of the right clique, respectively. -/
abbrev Vertex (d L : ℕ) := Fin d ⊕ (Fin (L + 1) ⊕ Fin d)

private abbrev left {d L : ℕ} (i : Fin d) : Vertex d L := .inl i
private abbrev bridge {d L : ℕ} (i : Fin (L + 1)) : Vertex d L := .inr (.inl i)
private abbrev right {d L : ℕ} (i : Fin d) : Vertex d L := .inr (.inr i)

/-- The two cliques have order `d + 1` and are joined by a bridge of `L` edges. -/
def barbell (d L : ℕ) : SimpleGraph (Vertex d L) where
  Adj x y := match x, y with
    | .inl a, .inl b => a ≠ b
    | .inl _, .inr (.inl j) | .inr (.inl j), .inl _ => j.val = 0
    | .inr (.inl i), .inr (.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val
    | .inr (.inr _), .inr (.inl j) | .inr (.inl j), .inr (.inr _) => j.val = L
    | .inr (.inr a), .inr (.inr b) => a ≠ b
    | _, _ => False
  symm.symm := by
    rintro (a | a | a) (b | b | b) <;>
      first | exact fun h => h | exact Ne.symm | exact Or.symm
  loopless.irrefl := by
    rintro (a | a | a)
    · exact fun h => h rfl
    · change ¬ (a.val + 1 = a.val ∨ a.val + 1 = a.val)
      omega
    · exact fun h => h rfl

/-- Edge lengths of native simple walks between the two vertices. -/
def pathLengths {d L : ℕ} (x y : Vertex d L) : Set ℕ :=
  {r | ∃ p : (barbell d L).Walk x y, p.IsPath ∧ p.length = r}

/-- The greatest native simple-walk length between the two vertices. -/
noncomputable def detourDistance {d L : ℕ} (x y : Vertex d L) : ℕ :=
  sSup (pathLengths x y)

/-- A nonempty proper set whose distinct vertices have different detour distances
from every outside vertex. -/
def IsDDD {d L : ℕ} (S : Finset (Vertex d L)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      detourDistance w x ≠ detourDistance w y

/-- The orders of detour different-distance sets maximal under inclusion. -/
def maximalOrders (d L : ℕ) : Set ℕ :=
  {r | ∃ S : Finset (Vertex d L), Maximal IsDDD S ∧ S.card = r}

private theorem transition_index {P : ℕ → Prop} {i j : ℕ}
    (hij : i ≤ j) (hi : P i) (hj : ¬ P j) :
    ∃ k, i ≤ k ∧ k < j ∧ P k ∧ ¬ P (k + 1) := by
  classical
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact (hj hi).elim
  | succ j ih =>
    by_cases h : P j
    · have hij' : i ≤ j := by
        by_contra! hn
        have : i = j + 1 := by omega
        exact hj (this ▸ hi)
      exact ⟨j, hij', by omega, h, hj⟩
    · have hij' : i ≤ j := by
        by_contra! hn
        have : i = j + 1 := by omega
        exact hj (this ▸ hi)
      obtain ⟨k, hk₁, hk₂, hk₃, hk₄⟩ := ih hij' h
      exact ⟨k, hk₁, by omega, hk₃, hk₄⟩

private theorem support_on_side {V : Type*} {G : SimpleGraph V} {x y s : V}
    {P : V → Prop} (hs : P s)
    (hcut : ∀ ⦃a b⦄, G.Adj a b → P a → ¬ P b → a = s ∨ b = s)
    {p : G.Walk x y} (hp : p.IsPath) (hx : P x) (hy : P y) :
    ∀ v ∈ p.support, P v := by
  intro v hv
  obtain ⟨i, hi, hibound⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  by_contra hnv
  have hzero : P (p.getVert 0) := by simpa using hx
  have hend : P (p.getVert p.length) := by simpa using hy
  have hi' : ¬ P (p.getVert i) := hi ▸ hnv
  obtain ⟨a, _, ha, hpa, hna⟩ :=
    transition_index (P := fun k => P (p.getVert k)) (Nat.zero_le i) hzero hi'
  obtain ⟨b, hb, hbl, hnb, hpb⟩ :=
    transition_index (P := fun k => ¬ P (p.getVert k)) hibound hi'
      (fun h => h hend)
  have hpb' : P (p.getVert (b + 1)) := not_not.mp hpb
  have hca := hcut (p.adj_getVert_succ (i := a) (by omega)) hpa hna
  have hcb := hcut (p.adj_getVert_succ (i := b) hbl).symm hpb' hnb
  have hca' : p.getVert a = s := hca.resolve_right (fun h => hna (h.symm ▸ hs))
  have hcb' : p.getVert (b + 1) = s := hcb.resolve_right (fun h => hnb (h.symm ▸ hs))
  have heq : a = b + 1 :=
    hp.getVert_injOn (by change a ≤ p.length; omega) (by change b + 1 ≤ p.length; omega)
      (hca'.trans hcb'.symm)
  omega

def position {d L : ℕ} : Vertex d L → Fin (L + 1)
  | .inl _ => 0
  | .inr (.inl i) => i
  | .inr (.inr _) => Fin.last L

def onLeft {d L : ℕ} : Vertex d L → Bool
  | .inl _ => true
  | .inr _ => false

def onRight {d L : ℕ} : Vertex d L → Bool
  | .inr (.inr _) => true
  | _ => false

private theorem forward_cut {d L k : ℕ} (hk : k < L) {a b : Vertex d L}
    (h : (barbell d L).Adj a b) (ha : (position a).val ≤ k) (hb : k < (position b).val) :
    a = bridge ⟨k, by omega⟩ ∧ b = bridge ⟨k + 1, by omega⟩ := by
  rcases a with (a | a | a) <;> rcases b with (b | b | b) <;>
    dsimp only [barbell, position] at h ha hb ⊢ <;>
    (try simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, Fin.val_last, Fin.val_zero] at *) <;>
    omega

private theorem left_cut {d L : ℕ} {a b : Vertex d L}
    (h : (barbell d L).Adj a b) (ha : onLeft a = false) (hb : onLeft b ≠ false) :
    a = bridge 0 := by
  rcases a with (a | a | a) <;> rcases b with (b | b | b) <;>
    dsimp only [onLeft, barbell] at * <;> simp_all

private theorem right_cut {d L : ℕ} {a b : Vertex d L}
    (h : (barbell d L).Adj a b) (ha : onRight a = false) (hb : onRight b ≠ false) :
    a = bridge (Fin.last L) := by
  rcases a with (a | a | a) <;> rcases b with (b | b | b) <;>
    dsimp only [onRight, barbell] at * <;>
    (first | contradiction | simp_all only [Sum.inr.injEq, Sum.inl.injEq])
  exact Fin.ext h

private theorem position_bounds {d L : ℕ} {x y : Vertex d L} {p : (barbell d L).Walk x y}
    (hp : p.IsPath) {v : Vertex d L} (hv : v ∈ p.support) :
    min (position x) (position y) ≤ position v ∧
      position v ≤ max (position x) (position y) := by
  constructor
  · by_contra! h
    let k := (position v).val
    have hmin : k < (min (position x) (position y)).val := h
    have hx : k < (position x).val := hmin.trans_le (min_le_left _ _)
    have hy : k < (position y).val := hmin.trans_le (min_le_right _ _)
    have hk : k < L := by have := (position x).isLt; omega
    have hs : k < (position (bridge (d := d) (L := L) ⟨k + 1, by omega⟩)).val :=
      Nat.lt_succ_self _
    have := support_on_side (p := p) (P := fun z => k < (position z).val) hs
      (fun {_ _} e ha hb => Or.inl (forward_cut hk e.symm (by omega) ha).2) hp hx hy v hv
    exact (Nat.lt_irrefl k) this
  · by_contra! h
    let k := (max (position x) (position y)).val
    have hmax : k < (position v).val := h
    have hx : (position x).val ≤ k := le_max_left _ _
    have hy : (position y).val ≤ k := le_max_right _ _
    have hk : k < L := by have := (position v).isLt; omega
    have hs : (position (bridge (d := d) (L := L) ⟨k, by omega⟩)).val ≤ k := le_rfl
    have := support_on_side (p := p) (P := fun z => (position z).val ≤ k) hs
      (fun {_ _} e ha hb => Or.inl (forward_cut hk e ha (by omega)).1) hp hx hy v hv
    exact (Nat.not_le_of_lt hmax) this

private theorem path_length_bound {d L : ℕ} {x y : Vertex d L} {p : (barbell d L).Walk x y}
    (hp : p.IsPath) :
    p.length ≤ (max (position x) (position y)).val - (min (position x) (position y)).val +
      (if onLeft x || onLeft y then d else 0) + (if onRight x || onRight y then d else 0) := by
  let sides (take : Bool) : Finset (Fin d) := if take then Finset.univ else ∅
  let possible := (sides (onLeft x || onLeft y)).disjSum
    ((Finset.Icc (min (position x) (position y)) (max (position x) (position y))).disjSum
      (sides (onRight x || onRight y)))
  have hsubset : p.support.toFinset ⊆ possible := by
    intro v hv
    have hv' := List.mem_toFinset.mp hv
    rcases v with (a | i | a)
    · have htake : (onLeft x || onLeft y) = true := by
        by_contra! h
        have h' : (onLeft x || onLeft y) = false := Bool.eq_false_of_not_eq_true h
        obtain ⟨hx, hy⟩ := Bool.or_eq_false_iff.mp h'
        have hbad := support_on_side (p := p) (s := bridge 0) (P := fun z => onLeft z = false)
          rfl (fun {_ _} e ha hb => Or.inl (left_cut e ha hb)) hp hx hy _ hv'
        contradiction
      simp [possible, sides, htake]
    · have hi := position_bounds hp hv'
      simpa [possible, position, Finset.mem_Icc] using hi
    · have htake : (onRight x || onRight y) = true := by
        by_contra! h
        have h' : (onRight x || onRight y) = false := Bool.eq_false_of_not_eq_true h
        obtain ⟨hx, hy⟩ := Bool.or_eq_false_iff.mp h'
        have hbad := support_on_side (p := p) (s := bridge (Fin.last L))
          (P := fun z => onRight z = false)
          rfl (fun {_ _} e ha hb => Or.inl (right_cut e ha hb)) hp hx hy _ hv'
        contradiction
      simp [possible, sides, htake]
  have card_sides (take : Bool) : (sides take).card = if take then d else 0 := by
    cases take <;> simp [sides]
  have hcard := Finset.card_le_card hsubset
  have horder : (min (position x) (position y)).val ≤
      (max (position x) (position y)).val :=
    (min_le_left _ _).trans (le_max_left _ _)
  simp only [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support,
    possible, Finset.card_disjSum, card_sides, Fin.card_Icc] at hcard
  omega

private theorem clique_walk {V A : Type*} [Fintype A] {G : SimpleGraph V}
    (f : A → V) (hinj : Function.Injective f) (hclique : ∀ ⦃a b⦄, a ≠ b → G.Adj (f a) (f b))
    {x y : A} (hxy : x ≠ y) :
    ∃ p : G.Walk (f x) (f y), p.IsPath ∧ p.length = Fintype.card A - 1 ∧
      ∀ z ∈ p.support, z ∈ Set.range f := by
  classical
  let middle : Finset A := (Finset.univ.erase x).erase y
  let vertices := (x :: middle.toList) ++ [y]
  have hx : x ∉ middle := by simp [middle]
  have hy : y ∉ middle := by simp [middle]
  have hn : vertices.Nodup := by
    rw [List.nodup_append']
    simp [hx, hy, Ne.symm hxy, Finset.nodup_toList]
  let mapped := vertices.map f
  have hchain : mapped.IsChain G.Adj := by
    apply List.Pairwise.isChain
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => hclique h) hn
  have hne : mapped ≠ [] := by simp [mapped, vertices]
  have hhead : mapped.head hne = f x := rfl
  have hlast : mapped.getLast hne = f y := by
    simp [mapped, vertices]
  let p := (Walk.ofSupport mapped hne hchain).copy hhead hlast
  have hsupport : p.support = mapped := by simp [p]
  have hymem : y ∈ Finset.univ.erase x := by simp [Ne.symm hxy]
  have hcard : middle.card = Fintype.card A - 1 - 1 := by
    simp [middle, Finset.card_erase_of_mem hymem, Finset.card_erase_of_mem]
  have hpos : 1 < Fintype.card A := by
    simpa using Finset.one_lt_card.mpr
      ⟨x, Finset.mem_univ x, y, Finset.mem_univ y, hxy⟩
  refine ⟨p, Walk.IsPath.mk' (hsupport.symm ▸ hn.map hinj), ?_, ?_⟩
  · have hlen : p.support.length = p.length + 1 := p.length_support
    rw [hsupport] at hlen
    simp only [mapped, vertices, List.length_map, List.length_append, List.length_cons,
      List.length_nil, Finset.length_toList, hcard] at hlen
    have arith (n m : ℕ) (hn : 2 ≤ n) (hm : n - 1 - 1 + 1 + (0 + 1) = m + 1) :
        m = n - 1 := by omega
    exact arith _ _ (Nat.succ_le_of_lt hpos) hlen
  · intro z hz
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp (hsupport ▸ hz)
    exact Set.mem_range_self a

private abbrev leftClique (d L : ℕ) : Option (Fin d) → Vertex d L
  | none => bridge 0
  | some a => left a

private abbrev rightClique (d L : ℕ) : Option (Fin d) → Vertex d L
  | none => bridge (Fin.last L)
  | some a => right a

private theorem left_clique_walk {d L : ℕ} {a b : Option (Fin d)} (h : a ≠ b) :
    ∃ p : (barbell d L).Walk (leftClique d L a) (leftClique d L b),
      p.IsPath ∧ p.length = d ∧ ∀ z ∈ p.support, z ∈ Set.range (leftClique d L) := by
  have hinj : Function.Injective (leftClique d L) := by
    intro u v he
    cases u <;> cases v <;> simp_all [leftClique]
  have hadj : ∀ ⦃u v⦄, u ≠ v → (barbell d L).Adj (leftClique d L u) (leftClique d L v) := by
    intro u v huv
    cases u <;> cases v <;> dsimp only [leftClique, barbell] <;> simp_all
  simpa using clique_walk (leftClique d L) hinj hadj h

private theorem right_clique_walk {d L : ℕ} {a b : Option (Fin d)} (h : a ≠ b) :
    ∃ p : (barbell d L).Walk (rightClique d L a) (rightClique d L b),
      p.IsPath ∧ p.length = d ∧ ∀ z ∈ p.support, z ∈ Set.range (rightClique d L) := by
  have hinj : Function.Injective (rightClique d L) := by
    intro u v he
    cases u <;> cases v <;> simp_all [rightClique]
  have hadj : ∀ ⦃u v⦄, u ≠ v → (barbell d L).Adj (rightClique d L u) (rightClique d L v) := by
    intro u v huv
    cases u <;> cases v <;> dsimp only [rightClique, barbell] <;> simp_all
  simpa using clique_walk (rightClique d L) hinj hadj h

private theorem ascending_bridge_walk {d L : ℕ} (i : Fin (L + 1)) (r : ℕ)
    (hr : i.val + r ≤ L) :
    ∃ p : (barbell d L).Walk (bridge i) (bridge ⟨i.val + r, by omega⟩),
      p.IsPath ∧ p.length = r ∧
        ∀ z ∈ p.support, ∃ k : Fin (L + 1), z = bridge k ∧ i.val ≤ k.val ∧ k.val ≤ i.val + r := by
  induction r with
  | zero =>
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
    intro z hz
    exact ⟨i, Walk.mem_support_nil_iff.mp hz, le_rfl, by omega⟩
  | succ r ih =>
    obtain ⟨p, hp, hl, hs⟩ := ih (by omega)
    let next : Fin (L + 1) := ⟨i.val + (r + 1), by omega⟩
    have he : (barbell d L).Adj (bridge ⟨i.val + r, by omega⟩) (bridge next) :=
      Or.inl (by simp [next, Nat.add_assoc])
    refine ⟨p.concat he, hp.concat ?_ he, by simp [hl], ?_⟩
    · intro hmem
      obtain ⟨k, heq, _, hk⟩ := hs _ hmem
      have hval : next.val = k.val := congrArg Fin.val (by simpa using heq)
      dsimp [next] at hval
      omega
    · intro z hz
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · obtain ⟨k, rfl, hk₁, hk₂⟩ := hs z hz
        exact ⟨k, rfl, hk₁, by omega⟩
      · exact ⟨next, rfl, by dsimp [next]; omega, le_rfl⟩

private theorem bridge_walk {d L : ℕ} (i j : Fin (L + 1)) :
    ∃ p : (barbell d L).Walk (bridge i) (bridge j), p.IsPath ∧
      p.length = max i.val j.val - min i.val j.val ∧
      ∀ z ∈ p.support, ∃ k : Fin (L + 1), z = bridge k := by
  have step (a b : Fin (L + 1)) (hab : a ≤ b) :
      ∃ p : (barbell d L).Walk (bridge a) (bridge b), p.IsPath ∧
        p.length = b.val - a.val ∧ ∀ z ∈ p.support, ∃ k : Fin (L + 1), z = bridge k := by
    have hval : a.val ≤ b.val := hab
    have hb := b.isLt
    obtain ⟨p, hp, hl, hs⟩ := ascending_bridge_walk (d := d) a (b.val - a.val) (by omega)
    have he : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (L + 1)) = b :=
      Fin.ext (by change a.val + (b.val - a.val) = b.val; omega)
    exact ⟨p.copy rfl (congrArg bridge he), by simpa only [Walk.isPath_copy] using hp,
      by simpa using hl,
      fun z hz => let ⟨k, hk, _, _⟩ := hs z (by simpa using hz); ⟨k, hk⟩⟩
  rcases le_total i j with h | h
  · simpa [min_eq_left (show i.val ≤ j.val from h), max_eq_right (show i.val ≤ j.val from h)]
      using step i j h
  · obtain ⟨p, hp, hl, hs⟩ := step j i h
    refine ⟨p.reverse, hp.reverse, ?_, fun z hz => hs z (by simpa using hz)⟩
    simpa [min_eq_right (show j.val ≤ i.val from h), max_eq_left (show j.val ≤ i.val from h)]
      using hl

private theorem append_path {V : Type*} {G : SimpleGraph V} {x a y : V}
    {p : G.Walk x a} {q : G.Walk a y} (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ z ∈ p.support, z ∈ q.support → z = a) : (p.append q).IsPath := by
  refine (Walk.isPath_append p q).mpr ⟨hp, hq.tail, ?_⟩
  intro z hz hz'
  have hza := h z hz (List.mem_of_mem_tail hz')
  have hn : a ∉ q.support.tail := by
    have hnodup : (a :: q.support.tail).Nodup := by
      rw [q.cons_tail_support]
      exact hq.support_nodup
    exact (List.nodup_cons.mp hnodup).1
  exact hn (hza ▸ hz')

private theorem left_bridge_intersection {d L : ℕ} {k : Fin (L + 1)}
    (h : bridge (d := d) k ∈ Set.range (leftClique d L)) : k = 0 := by
  obtain ⟨j, hj⟩ := h
  cases j <;> simpa [leftClique] using hj.symm

private theorem right_bridge_intersection {d L : ℕ} {k : Fin (L + 1)}
    (h : bridge (d := d) k ∈ Set.range (rightClique d L)) : k = Fin.last L := by
  obtain ⟨j, hj⟩ := h
  cases j <;> simpa [rightClique] using hj.symm

private theorem clique_intersection {d L : ℕ} (hL : 1 ≤ L) {z : Vertex d L}
    (ha : z ∈ Set.range (leftClique d L)) (hb : z ∈ Set.range (rightClique d L)) : False := by
  obtain ⟨a, rfl⟩ := ha
  cases a with
  | none =>
    have he := right_bridge_intersection hb
    have := congrArg Fin.val he
    simp at this
    omega
  | some a =>
    obtain ⟨b, hb⟩ := hb
    cases b <;> cases hb

/-- The five distance cases are given by the clamped bridge displacement and a contribution
of `d` from each clique having a nonattachment endpoint. -/
def detourFormula {d L : ℕ} (x y : Vertex d L) : ℕ :=
  if x = y then 0 else
    (max (position x) (position y)).val - (min (position x) (position y)).val +
      (if onLeft x || onLeft y then d else 0) + (if onRight x || onRight y then d else 0)

private theorem detourFormula_comm {d L : ℕ} (x y : Vertex d L) :
    detourFormula x y = detourFormula y x := by
  by_cases he : x = y
  · subst y
    rfl
  · simp only [detourFormula, he, Ne.symm he, ite_false]
    rw [min_comm, max_comm, Bool.or_comm (onLeft y), Bool.or_comm (onRight y)]

private theorem attainable {d L : ℕ} (hL : 1 ≤ L) (x y : Vertex d L) :
    detourFormula x y ∈ pathLengths x y := by
  have left_arm (a : Fin d) (i : Fin (L + 1)) :
      ∃ p : (barbell d L).Walk (left a) (bridge i),
        p.IsPath ∧ p.length = d + i.val ∧
        ∀ z ∈ p.support, z ∈ Set.range (leftClique d L) ∨
          ∃ k : Fin (L + 1), z = bridge k := by
    obtain ⟨p, hp, hl, hs⟩ :=
      left_clique_walk (d := d) (L := L) (a := some a) (b := none) (by simp)
    obtain ⟨q, hq, hql, hqs⟩ := bridge_walk (d := d) 0 i
    have happ : (p.append q).IsPath := append_path hp hq (by
      intro z hz hz'
      obtain ⟨k, rfl⟩ := hqs z hz'
      exact congrArg bridge (left_bridge_intersection (hs _ hz)))
    refine ⟨p.append q, happ, by simp [hl, hql], ?_⟩
    intro z hz
    rcases (Walk.mem_support_append_iff p q).mp hz with h | h
    · exact Or.inl (hs z h)
    · exact Or.inr (hqs z h)
  have right_arm (i : Fin (L + 1)) (a : Fin d) :
      ∃ p : (barbell d L).Walk (bridge i) (right a),
        p.IsPath ∧ p.length = L - i.val + d := by
    obtain ⟨p, hp, hl, hs⟩ := bridge_walk (d := d) i (Fin.last L)
    obtain ⟨q, hq, hql, hqs⟩ :=
      right_clique_walk (d := d) (L := L) (a := none) (b := some a) (by simp)
    have hi : i.val ≤ L := Nat.le_of_lt_succ i.isLt
    have happ : (p.append q).IsPath := append_path hp hq (by
      intro z hz hz'
      obtain ⟨k, rfl⟩ := hs z hz
      exact congrArg bridge (right_bridge_intersection (hqs _ hz')))
    exact ⟨p.append q, happ, by simp [hl, hql, min_eq_left hi, max_eq_right hi]⟩
  have left_right (a b : Fin d) : (d + L + d) ∈ pathLengths (L := L) (left a) (right b) := by
    obtain ⟨p, hp, hl, hs⟩ := left_arm a (Fin.last L)
    obtain ⟨q, hq, hql, hqs⟩ :=
      right_clique_walk (d := d) (L := L) (a := none) (b := some b) (by simp)
    have happ : (p.append q).IsPath := append_path hp hq (by
      intro z hz hz'
      rcases hs z hz with h | ⟨k, rfl⟩
      · exact (clique_intersection hL h (hqs z hz')).elim
      · exact congrArg bridge (right_bridge_intersection (hqs _ hz')))
    exact ⟨p.append q, happ, by simp [hl, hql]⟩
  have hcomm (a b : Vertex d L) (hab : detourFormula a b ∈ pathLengths a b) :
      detourFormula b a ∈ pathLengths b a := by
    obtain ⟨p, hp, hl⟩ := hab
    exact ⟨p.reverse, hp.reverse, by simpa [detourFormula_comm b a] using hl⟩
  by_cases he : x = y
  · subst y
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp [detourFormula]⟩
  have same_left (a b : Fin d) (hn : a ≠ b) :
      detourFormula (L := L) (left a) (left b) ∈ pathLengths (L := L) (left a) (left b) := by
    obtain ⟨p, hp, hl, _⟩ :=
      left_clique_walk (d := d) (L := L) (a := some a) (b := some b) (by simpa)
    exact ⟨p, hp, by simpa [detourFormula, hn, position, onLeft, onRight] using hl⟩
  have same_right (a b : Fin d) (hn : a ≠ b) :
      detourFormula (L := L) (right a) (right b) ∈ pathLengths (L := L) (right a) (right b) := by
    obtain ⟨p, hp, hl, _⟩ :=
      right_clique_walk (d := d) (L := L) (a := some a) (b := some b) (by simpa)
    exact ⟨p, hp, by simpa [detourFormula, hn, position, onLeft, onRight] using hl⟩
  have from_left (a : Fin d) (i : Fin (L + 1)) :
      detourFormula (L := L) (left a) (bridge i) ∈ pathLengths (L := L) (left a) (bridge i) := by
    obtain ⟨p, hp, hl, _⟩ := left_arm a i
    exact ⟨p, hp, by simpa [detourFormula, position, onLeft, onRight, Nat.add_comm] using hl⟩
  have to_right (i : Fin (L + 1)) (a : Fin d) :
      detourFormula (L := L) (bridge i) (right a) ∈ pathLengths (L := L) (bridge i) (right a) := by
    obtain ⟨p, hp, hl⟩ := right_arm i a
    have hi : i ≤ Fin.last L := Fin.le_last _
    exact ⟨p, hp, by
      simpa [detourFormula, position, onLeft, onRight, min_eq_left hi, max_eq_right hi] using hl⟩
  have across (a b : Fin d) :
      detourFormula (L := L) (left a) (right b) ∈ pathLengths (L := L) (left a) (right b) := by
    simpa [detourFormula, position, onLeft, onRight, Nat.add_comm d L] using left_right a b
  rcases x with (a | i | a) <;> rcases y with (b | j | b)
  · exact same_left a b (fun h => he (congrArg left h))
  · exact from_left a j
  · exact across a b
  · exact hcomm _ _ (from_left b i)
  · obtain ⟨p, hp, hl, _⟩ := bridge_walk (d := d) i j
    exact ⟨p, hp, by simpa [detourFormula, he, position, onLeft, onRight] using hl⟩
  · exact to_right i b
  · exact hcomm _ _ (across b a)
  · exact hcomm _ _ (to_right j a)
  · exact same_right a b (fun h => he (congrArg right h))

private theorem detourDistance_eq_formula {d L : ℕ} (hL : 1 ≤ L) (x y : Vertex d L) :
    detourDistance x y = detourFormula x y := by
  apply IsGreatest.csSup_eq
  refine ⟨attainable hL x y, ?_⟩
  rintro n ⟨p, hp, rfl⟩
  by_cases he : x = y
  · subst y
    have hnil := Walk.isPath_iff_nil.mp hp
    simp [detourFormula, hnil.eq_nil]
  · simpa [detourFormula, he] using path_length_bound hp

private def MidpointClosed (T : Finset ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ k : ℕ, 2 * k = a + b → k ∈ T

-- Adapted from the arithmetic argument in D5.S3.Combinatorics.Graph.Lollipop.DetourDistance.
private theorem consecutive_sum_odd {T : Finset ℕ} (hT : MidpointClosed T)
    {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hgap : ∀ c ∈ T, a < c → c < b → False) : (a + b) % 2 = 1 := by
  by_contra h
  have heq : 2 * ((a + b) / 2) = a + b := by omega
  exact hgap _ (hT a ha b hb _ heq) (by omega) (by omega)

private theorem consecutive_gaps_eq {T : Finset ℕ} (hT : MidpointClosed T)
    {a b c : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a < b) (hbc : b < c)
    (hgap₁ : ∀ v ∈ T, a < v → v < b → False)
    (hgap₂ : ∀ v ∈ T, b < v → v < c → False) : b - a = c - b := by
  have h₁ := consecutive_sum_odd hT ha hb hab hgap₁
  have h₂ := consecutive_sum_odd hT hb hc hbc hgap₂
  let v := (a + c) / 2
  have hsum : 2 * v = a + c := by dsimp [v]; omega
  have hv : v ∈ T := hT a ha c hc v hsum
  rcases lt_trichotomy v b with hlt | heq | hgt
  · exact (hgap₁ v hv (by omega) hlt).elim
  · omega
  · exact (hgap₂ v hv hgt (by omega)).elim

private theorem midpoint_progression {T : Finset ℕ}
    (hT : MidpointClosed T) (hsize : 2 ≤ T.card) :
    ∃ a q : ℕ, q % 2 = 1 ∧
      ∀ j : ℕ, j ∈ T ↔ ∃ r < T.card, j = a + r * q := by
  let e := T.orderIsoOfFin rfl
  let f (r : ℕ) (hr : r < T.card) : ℕ := (e ⟨r, hr⟩).val
  have hfmem (r : ℕ) (hr : r < T.card) : f r hr ∈ T := (e ⟨r, hr⟩).property
  have hlt {r s : ℕ} (hr : r < T.card) (hs : s < T.card) :
      f r hr < f s hs ↔ r < s :=
    e.lt_iff_lt
  have hgap (r : ℕ) (hr : r + 1 < T.card) :
      ∀ v ∈ T, f r (by omega) < v → v < f (r + 1) hr → False := by
    intro v hv hav hvb
    let k := e.symm ⟨v, hv⟩
    have he : f k.val k.isLt = v := congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)
    have h1 := (hlt (by omega : r < T.card) k.isLt).mp (he.symm ▸ hav)
    have h2 := (hlt k.isLt hr).mp (he.symm ▸ hvb)
    omega
  let a := f 0 (by omega)
  let q := f 1 (by omega) - a
  have hab : a < f 1 (by omega) := (hlt (by omega) (by omega)).mpr (by decide)
  have hodd : q % 2 = 1 := by
    have h := consecutive_sum_odd hT (hfmem 0 (by omega))
      (hfmem 1 (by omega)) hab (hgap 0 (by omega))
    dsimp [q, a] at *
    omega
  have hstep (r : ℕ) (hr : r + 1 < T.card) :
      f (r + 1) hr = f r (by omega) + q := by
    induction r with
    | zero => dsimp [q, a] at *; omega
    | succ r ih =>
      have hprev := ih (by omega)
      have hg := consecutive_gaps_eq hT (hfmem r (by omega)) (hfmem (r + 1) (by omega))
        (hfmem (r + 2) (by omega)) ((hlt (by omega) (by omega)).mpr (by omega))
        ((hlt (by omega) (by omega)).mpr (by omega)) (hgap r (by omega)) (hgap (r + 1) hr)
      have hl := (hlt (by omega : r + 1 < T.card) hr).mpr (by omega)
      change f (r + 2) hr = f (r + 1) (by omega) + q
      omega
  have hformula (r : ℕ) (hr : r < T.card) : f r hr = a + r * q := by
    induction r with
    | zero => simp [a]
    | succ r ih => rw [hstep r hr, ih (by omega), Nat.succ_mul, Nat.add_assoc]
  refine ⟨a, q, hodd, fun j => ⟨?_, ?_⟩⟩
  · intro hj
    let k := e.symm ⟨j, hj⟩
    have he : f k.val k.isLt = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    exact ⟨k.val, k.isLt, he.symm.trans (hformula _ _)⟩
  · rintro ⟨r, hr, rfl⟩
    exact hformula r hr ▸ hfmem r hr

def bridgePointSets (L : ℕ) : Finset (Finset ℕ) :=
  let starts := Finset.range (L + 1)
  let indices := starts.product (starts.product starts)
  insert ∅ ((starts.image fun a => {a}) ∪
    ((indices.filter fun t =>
        t.2.1 % 2 = 1 ∧ 1 ≤ t.2.2 ∧ t.1 + t.2.1 * t.2.2 ≤ L).image
      fun t => (Finset.range (t.2.2 + 1)).image fun i => t.1 + t.2.1 * i))

private theorem mem_bridgePointSets_of_midpoint {L : ℕ} {T : Finset ℕ}
    (hbound : ∀ t ∈ T, t ≤ L) (hmid : MidpointClosed T) : T ∈ bridgePointSets L := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact Finset.mem_insert_self _ _
  have hpos := Finset.card_pos.mpr hT
  by_cases hcard : T.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have ha : a ≤ L := hbound a (Finset.mem_singleton_self a)
    unfold bridgePointSets
    exact Finset.mem_insert_of_mem <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr (by omega), rfl⟩
  obtain ⟨a, q, hodd, hform⟩ := midpoint_progression hmid (by omega)
  let h := T.card - 1
  have hhpos : 0 < h := by dsimp [h]; omega
  have hhcard : h + 1 = T.card := by dsimp [h]; omega
  have hlast : a + h * q ≤ L := hbound _ ((hform _).mpr ⟨h, by omega, rfl⟩)
  have hqpos : 0 < q := by omega
  have haq : a + q * h ≤ L := by simpa only [Nat.mul_comm q h] using hlast
  have ha : a < L + 1 := by omega
  have hq : q < L + 1 := by
    have := Nat.le_mul_of_pos_right q hhpos
    omega
  have hh : h < L + 1 := by
    have := Nat.le_mul_of_pos_left h hqpos
    omega
  have hrepr : (Finset.range (h + 1)).image (fun i => a + q * i) = T := by
    ext j
    rw [Finset.mem_image, hform]
    simp only [Finset.mem_range, hhcard, Nat.mul_comm q, eq_comm]
  unfold bridgePointSets
  refine Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨(a, q, h), ?_, hrepr⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mk_mem_product (Finset.mem_range.mpr ha)
    (Finset.mk_mem_product (Finset.mem_range.mpr hq) (Finset.mem_range.mpr hh)),
    hodd, hhpos, haq⟩

def withSides (d L : ℕ) (T : Finset ℕ) (left right : Bool) : Finset ℤ :=
  (T.image fun i : ℕ => (i : ℤ)) ∪
    (if left then {-(d : ℤ)} else ∅) ∪
    (if right then {(L : ℤ) + d} else ∅)

def labels (d L : ℕ) : Finset ℤ :=
  insert (-(d : ℤ)) (insert ((L : ℤ) + d) (Finset.Icc 0 (L : ℤ)))

def admissible (d L : ℕ) (S : Finset ℤ) : Prop :=
  S.Nonempty ∧
  (-(d : ℤ) ∈ S → 0 ∉ S) ∧
  ((L : ℤ) + d ∈ S → (L : ℤ) ∉ S) ∧
  ∀ x ∈ labels d L, ∀ y ∈ labels d L,
    x ∈ S → y ∈ S → ∀ k ∈ Finset.Icc (0 : ℤ) L, 2 * k = x + y → k ∈ S

instance (d L : ℕ) : DecidablePred (admissible d L) := by
  intro S
  unfold admissible
  infer_instance

def candidates (d L : ℕ) : Finset (Finset ℤ) :=
  ((bridgePointSets L).biUnion fun T =>
    {withSides d L T false false, withSides d L T false true,
     withSides d L T true false, withSides d L T true true}).filter (admissible d L)

def maximalCandidates (d L : ℕ) : Finset (Finset ℤ) :=
  (candidates d L).filter fun S =>
    ((candidates d L).filter fun T => S ⊆ T ∧ S ≠ T) = ∅

private theorem mem_maximalCandidates {d L : ℕ} {S : Finset ℤ} :
    S ∈ maximalCandidates d L ↔
      S ∈ candidates d L ∧ ∀ ⦃T⦄, T ∈ candidates d L → S ⊆ T → S = T := by
  rw [maximalCandidates, Finset.mem_filter, Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, ?_⟩
    intro T hT hST
    by_contra hne
    exact hmax hT ⟨hST, hne⟩
  · rintro ⟨hS, hmax⟩
    refine ⟨hS, ?_⟩
    intro T hT hbad
    exact hbad.2 (hmax hT hbad.1)

private theorem maximalCandidates_nonempty {d L : ℕ} (h : (candidates d L).Nonempty) :
    (maximalCandidates d L).Nonempty := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_max_image (candidates d L) Finset.card h
  refine ⟨S, mem_maximalCandidates.mpr ⟨hS, ?_⟩⟩
  intro T hT hST
  exact Finset.eq_of_subset_of_card_le hST (hcard T hT)

def candidateOrders (d L : ℕ) : Finset ℕ :=
  (maximalCandidates d L).image Finset.card

def arithmeticNumber (d L : ℕ) : ℕ :=
  if h : (candidateOrders d L).Nonempty then (candidateOrders d L).min' h else 0

private theorem answer_isLeast {d L : ℕ} (h : (candidates d L).Nonempty) :
    IsLeast (↑(candidateOrders d L) : Set ℕ) (arithmeticNumber d L) := by
  have hn : (candidateOrders d L).Nonempty := (maximalCandidates_nonempty h).image _
  rw [arithmeticNumber, dite_eq_left hn]
  exact Finset.isLeast_min' _ _

/-- Bridge coordinates and the two integer labels for nonattachment clique vertices. -/
def label {d L : ℕ} : Vertex d L → ℤ
  | .inl _ => -(d : ℤ)
  | .inr (.inl i) => (i.val : ℤ)
  | .inr (.inr _) => (L : ℤ) + d

private theorem label_mem {d L : ℕ} (v : Vertex d L) : label v ∈ labels d L := by
  rcases v with (a | i | a)
  · simp [labels, label]
  · change (i.val : ℤ) ∈ labels d L
    exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by have := i.isLt; omega⟩
  · simp [labels, label]

private theorem left_view {d L : ℕ} (hL : 1 ≤ L) (a : Fin d) (v : Vertex d L)
    (hne : left a ≠ v) :
    (detourDistance (left a) v : ℤ) = (d : ℤ) + max 0 (label v) := by
  rw [detourDistance_eq_formula hL]
  rcases v with (b | i | b)
  · simp [detourFormula, hne, position, onLeft, onRight, label]
  · simp [detourFormula, position, onLeft, onRight, label, add_comm]
  · simp [detourFormula, position, onLeft, onRight, label, add_comm]
    omega

private theorem right_view {d L : ℕ} (hL : 1 ≤ L) (a : Fin d) (v : Vertex d L)
    (hne : right a ≠ v) :
    (detourDistance (right a) v : ℤ) = (d : ℤ) + max 0 ((L : ℤ) - label v) := by
  rw [detourDistance_eq_formula hL]
  rcases v with (b | i | b)
  · simp [detourFormula, position, onLeft, onRight, label]
    omega
  · have hi : i ≤ Fin.last L := Fin.le_last _
    have hi' : i.val ≤ L := Nat.le_of_lt_succ i.isLt
    simp [detourFormula, position, onLeft, onRight, label, min_eq_right hi, max_eq_left hi,
      Int.ofNat_sub hi', max_eq_right (show 0 ≤ (L : ℤ) - i.val by omega), add_comm]
  · simp [detourFormula, hne, position, onLeft, onRight, label]

private theorem bridge_view {d L : ℕ} (hL : 1 ≤ L) (i : Fin (L + 1)) (v : Vertex d L) :
    detourDistance (bridge i) v = ((i.val : ℤ) - label v).natAbs := by
  rw [detourDistance_eq_formula hL]
  have hi : i ≤ Fin.last L := Fin.le_last _
  have hi' : i.val ≤ L := Nat.le_of_lt_succ i.isLt
  rcases v with (a | j | a)
  · apply Int.ofNat_inj.mp
    rw [Int.natAbs_of_nonneg (by simp [label]; omega)]
    simp [detourFormula, position, onLeft, onRight, label]
  · by_cases h : i = j
    · subst j
      simp [detourFormula, label]
    · rcases le_total i j with hij | hij
      · have hij' : i.val ≤ j.val := hij
        apply Int.ofNat_inj.mp
        rw [Int.ofNat_natAbs_of_nonpos (by simp [label]; omega)]
        simp [detourFormula, label, position, onLeft, onRight, h, min_eq_left hij,
          max_eq_right hij, Int.ofNat_sub hij']
      · have hij' : j.val ≤ i.val := hij
        apply Int.ofNat_inj.mp
        rw [Int.natAbs_of_nonneg (by simp [label]; omega)]
        simp [detourFormula, label, position, onLeft, onRight, h, min_eq_right hij,
          max_eq_left hij, Int.ofNat_sub hij']
  · apply Int.ofNat_inj.mp
    rw [Int.ofNat_natAbs_of_nonpos (by simp [label]; omega)]
    simp [detourFormula, label, position, onLeft, onRight, min_eq_left hi, max_eq_right hi,
      Int.ofNat_sub hi']
    omega

private theorem equal_bridge_distances {d L : ℕ} (hL : 1 ≤ L) (i : Fin (L + 1))
    {x y : Vertex d L} (hne : label x ≠ label y) :
    detourDistance (bridge i) x = detourDistance (bridge i) y ↔
      2 * (i.val : ℤ) = label x + label y := by
  rw [bridge_view hL, bridge_view hL, Int.natAbs_eq_natAbs_iff]
  constructor
  · rintro (h | h)
    · exact (hne (by omega)).elim
    · omega
  · intro h
    exact Or.inr (by omega)

private theorem equal_labels_equal_distances {d L : ℕ} (hL : 1 ≤ L)
    {w x y : Vertex d L} (hx : w ≠ x) (hy : w ≠ y) (he : label x = label y) :
    detourDistance w x = detourDistance w y := by
  rcases w with (a | i | a)
  · exact Int.ofNat_inj.mp (by rw [left_view hL a x hx, left_view hL a y hy, he])
  · rw [bridge_view hL, bridge_view hL, he]
  · exact Int.ofNat_inj.mp (by rw [right_view hL a x hx, right_view hL a y hy, he])

private theorem injective_on_ddd {d L : ℕ} (hL : 1 ≤ L) {S : Finset (Vertex d L)}
    (hS : IsDDD S) : Set.InjOn label (↑S : Set (Vertex d L)) := by
  intro x hx y hy he
  by_contra hn
  have hproper : ∃ w, w ∉ S := by
    by_contra! h
    exact hS.2.1 (Finset.eq_univ_of_forall h)
  obtain ⟨w, hw⟩ := hproper
  exact hS.2.2 w hw x hx y hy hn <| equal_labels_equal_distances hL
    (fun h => hw (h.symm ▸ hx)) (fun h => hw (h.symm ▸ hy)) he

private theorem left_collision {d L : ℕ} (hd : 2 ≤ d) {x y : ℤ}
    (hx : x ∈ labels d L) (hy : y ∈ labels d L) (hne : x ≠ y)
    (he : max 0 x = max 0 y) :
    (x = -(d : ℤ) ∧ y = 0) ∨ (y = -(d : ℤ) ∧ x = 0) := by
  simp only [labels, Finset.mem_insert, Finset.mem_Icc] at hx hy
  rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy <;> omega

private theorem right_collision {d L : ℕ} (hd : 2 ≤ d) {x y : ℤ}
    (hx : x ∈ labels d L) (hy : y ∈ labels d L) (hne : x ≠ y)
    (he : max 0 ((L : ℤ) - x) = max 0 ((L : ℤ) - y)) :
    (x = (L : ℤ) + d ∧ y = L) ∨ (y = (L : ℤ) + d ∧ x = L) := by
  simp only [labels, Finset.mem_insert, Finset.mem_Icc] at hx hy
  rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy <;> omega

private theorem exists_outside_left {d L : ℕ} (hd : 2 ≤ d) {S : Finset (Vertex d L)}
    (hinj : Set.InjOn label (↑S : Set (Vertex d L))) : ∃ a : Fin d, left a ∉ S := by
  by_contra! hall
  have he := hinj (hall ⟨0, by omega⟩) (hall ⟨1, by omega⟩) rfl
  cases he

private theorem exists_outside_right {d L : ℕ} (hd : 2 ≤ d) {S : Finset (Vertex d L)}
    (hinj : Set.InjOn label (↑S : Set (Vertex d L))) : ∃ a : Fin d, right a ∉ S := by
  by_contra! hall
  have he := hinj (hall ⟨0, by omega⟩) (hall ⟨1, by omega⟩) rfl
  cases he

private theorem bridge_mem_iff {d L : ℕ} (hd : 2 ≤ d) {S : Finset (Vertex d L)}
    (i : Fin (L + 1)) : bridge i ∈ S ↔ (i.val : ℤ) ∈ S.image label := by
  constructor
  · intro hi
    exact Finset.mem_image_of_mem label hi
  · intro hi
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hi
    rcases v with (a | j | a)
    · simp only [label] at he
      omega
    · have he' : j = i := Fin.ext (by simpa [label] using he)
      exact he' ▸ hv
    · simp only [label] at he
      have := i.isLt
      omega

private theorem ddd_to_admissible {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {S : Finset (Vertex d L)} (hS : IsDDD S) : admissible d L (S.image label) := by
  have hi := injective_on_ddd hL hS
  refine ⟨hS.1.image _, ?_, ?_, ?_⟩
  · intro hx hy
    obtain ⟨x, hxs, hxl⟩ := Finset.mem_image.mp hx
    have hys := (bridge_mem_iff hd (S := S) 0).mpr (by simpa using hy)
    obtain ⟨a, ha⟩ := exists_outside_left hd hi
    apply hS.2.2 (left a) ha x hxs (bridge 0) hys
    · intro he
      have hh := congrArg label he
      rw [hxl] at hh
      simp only [label, Fin.val_zero, Fin.val_last] at hh
      omega
    · apply Int.ofNat_inj.mp
      rw [left_view hL a x (fun he => ha (he.symm ▸ hxs)), left_view hL a _ (by simp), hxl]
      simp [label]
  · intro hx hy
    obtain ⟨x, hxs, hxl⟩ := Finset.mem_image.mp hx
    have hys := (bridge_mem_iff hd (S := S) (Fin.last L)).mpr (by simpa using hy)
    obtain ⟨a, ha⟩ := exists_outside_right hd hi
    apply hS.2.2 (right a) ha x hxs (bridge (Fin.last L)) hys
    · intro he
      have hh := congrArg label he
      rw [hxl] at hh
      simp only [label, Fin.val_zero, Fin.val_last] at hh
      omega
    · apply Int.ofNat_inj.mp
      rw [right_view hL a x (fun he => ha (he.symm ▸ hxs)), right_view hL a _ (by simp), hxl]
      simp [label]
  · intro x _ y _ hx hy k hk hmid
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    by_cases hne : label v = label w
    · have : k = label v := by omega
      rw [this]
      exact Finset.mem_image_of_mem label hv
    obtain ⟨hk₀, hkL⟩ := Finset.mem_Icc.mp hk
    let i : Fin (L + 1) := ⟨k.toNat, by omega⟩
    have hik : (i.val : ℤ) = k := Int.toNat_of_nonneg hk₀
    rw [← hik, ← bridge_mem_iff hd]
    by_contra hb
    exact hS.2.2 _ hb _ hv _ hw (fun h => hne (congrArg label h))
      ((equal_bridge_distances hL i hne).mpr (hik.symm ▸ hmid))

private theorem admissible_to_ddd {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {S : Finset (Vertex d L)} (hi : Set.InjOn label (↑S : Set (Vertex d L)))
    (hS : admissible d L (S.image label)) : IsDDD S := by
  refine ⟨Finset.image_nonempty.mp hS.1, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_outside_left hd hi
    intro he
    exact ha (he.symm ▸ Finset.mem_univ _)
  intro w hw x hx y hy hxy he
  have hne : label x ≠ label y := fun eq => hxy (hi hx hy eq)
  have hxl : label x ∈ S.image label := Finset.mem_image_of_mem _ hx
  have hyl : label y ∈ S.image label := Finset.mem_image_of_mem _ hy
  have hxw : w ≠ x := fun eq => hw (eq.symm ▸ hx)
  have hyw : w ≠ y := fun eq => hw (eq.symm ▸ hy)
  rcases w with (a | i | a)
  · have he' := congrArg (fun n : ℕ => (n : ℤ)) he
    rw [left_view hL a x hxw, left_view hL a y hyw] at he'
    rcases left_collision hd (label_mem x) (label_mem y) hne (by omega) with
      ⟨hx', hy'⟩ | ⟨hy', hx'⟩
    · exact hS.2.1 (hx' ▸ hxl) (hy' ▸ hyl)
    · exact hS.2.1 (hy' ▸ hyl) (hx' ▸ hxl)
  · apply hw
    apply (bridge_mem_iff hd i).mpr
    exact hS.2.2.2 _ (label_mem x) _ (label_mem y) hxl hyl _
      (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by have := i.isLt; omega⟩)
      ((equal_bridge_distances hL i hne).mp he)
  · have he' := congrArg (fun n : ℕ => (n : ℤ)) he
    rw [right_view hL a x hxw, right_view hL a y hyw] at he'
    rcases right_collision hd (label_mem x) (label_mem y) hne (by omega) with
      ⟨hx', hy'⟩ | ⟨hy', hx'⟩
    · exact hS.2.2.1 (hx' ▸ hxl) (hy' ▸ hyl)
    · exact hS.2.2.1 (hy' ▸ hyl) (hx' ▸ hxl)

private theorem bridgePointSets_bound {L : ℕ} {T : Finset ℕ} (hT : T ∈ bridgePointSets L)
    {j : ℕ} (hj : j ∈ T) : j ≤ L := by
  simp only [bridgePointSets, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range] at hT
  rcases hT with rfl | ⟨a, ha, rfl⟩ | ⟨⟨a, q, h⟩, ⟨_, _, _, hlast⟩, rfl⟩
  · exact (Finset.notMem_empty j hj).elim
  · have he := Finset.mem_singleton.mp hj
    omega
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left q hi') a).trans hlast

private theorem candidates_exact {d L : ℕ} {S : Finset ℤ} :
    S ∈ candidates d L ↔ S ⊆ labels d L ∧ admissible d L S := by
  rw [candidates, Finset.mem_filter]
  constructor
  · rintro ⟨h, ha⟩
    refine ⟨?_, ha⟩
    obtain ⟨T, hT, hside⟩ := Finset.mem_biUnion.mp h
    have hwith (l r : Bool) : withSides d L T l r ⊆ labels d L := by
      intro j hj
      have hsingle_left : (if l then {-(d : ℤ)} else ∅) ⊆ labels d L := by
        cases l <;> simp [labels]
      have hsingle_right : (if r then {(L : ℤ) + d} else ∅) ⊆ labels d L := by
        cases r <;> simp [labels]
      simp only [withSides, Finset.mem_union, Finset.mem_image] at hj
      rcases hj with (⟨i, hi, rfl⟩ | h) | h
      · exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
          Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast bridgePointSets_bound hT hi⟩
      · exact hsingle_left h
      · exact hsingle_right h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hside
    rcases hside with rfl | rfl | rfl | rfl <;> exact hwith _ _
  · rintro ⟨hsub, ha⟩
    let T := (S.filter fun x => x ∈ Finset.Icc (0 : ℤ) L).image Int.toNat
    have mem_T (i : ℕ) : i ∈ T ↔ i ≤ L ∧ (i : ℤ) ∈ S := by
      dsimp [T]
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨hxS, hxI⟩ := Finset.mem_filter.mp hx
        obtain ⟨hx0, hxL⟩ := Finset.mem_Icc.mp hxI
        exact ⟨by omega, by rwa [Int.toNat_of_nonneg hx0]⟩
      · rintro ⟨hi, his⟩
        exact ⟨(i : ℤ), Finset.mem_filter.mpr
          ⟨his, Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast hi⟩⟩,
          Int.toNat_natCast _⟩
    have hT : T ∈ bridgePointSets L := by
      apply mem_bridgePointSets_of_midpoint (fun i hi => ((mem_T i).mp hi).1)
      intro a haa b hbb k hk
      obtain ⟨haL, haS⟩ := (mem_T a).mp haa
      obtain ⟨hbL, hbS⟩ := (mem_T b).mp hbb
      have hkL : k ≤ L := by omega
      exact (mem_T k).mpr ⟨hkL, ha.2.2.2 _ (hsub haS) _ (hsub hbS) haS hbS _
        (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast hkL⟩) (by omega)⟩
    let l := decide (-(d : ℤ) ∈ S)
    let r := decide ((L : ℤ) + d ∈ S)
    have hrepr : S = withSides d L T l r := by
      ext j
      simp only [withSides, Finset.mem_union, Finset.mem_image, mem_T]
      constructor
      · intro hj
        have hjl := hsub hj
        simp only [labels, Finset.mem_insert, Finset.mem_Icc] at hjl
        rcases hjl with rfl | rfl | ⟨hj₀, hjL⟩
        · exact Or.inl (Or.inr (by simp [l, hj]))
        · exact Or.inr (by simp [r, hj])
        · exact Or.inl (Or.inl ⟨j.toNat, ⟨by omega, by simpa [Int.toNat_of_nonneg hj₀]⟩,
            Int.toNat_of_nonneg hj₀⟩)
      · rintro ((⟨i, ⟨_, hi⟩, rfl⟩ | h) | h)
        · exact hi
        · by_cases hs : -(d : ℤ) ∈ S
          · have : j = -(d : ℤ) := by simpa [l, hs] using h
            exact this.symm ▸ hs
          · simp [l, hs] at h
        · by_cases hs : (L : ℤ) + d ∈ S
          · have : j = (L : ℤ) + d := by simpa [r, hs] using h
            exact this.symm ▸ hs
          · simp [r, hs] at h
    refine ⟨Finset.mem_biUnion.mpr ⟨T, hT, ?_⟩, ha⟩
    rw [hrepr]
    cases l <;> cases r <;> simp

private theorem label_surjective {d L : ℕ} (hd : 2 ≤ d) {t : ℤ} (ht : t ∈ labels d L) :
    ∃ v : Vertex d L, label v = t := by
  simp only [labels, Finset.mem_insert, Finset.mem_Icc] at ht
  rcases ht with rfl | rfl | ⟨ht₀, htL⟩
  · exact ⟨left ⟨0, by omega⟩, rfl⟩
  · exact ⟨right ⟨0, by omega⟩, rfl⟩
  · exact ⟨bridge ⟨t.toNat, by omega⟩, Int.toNat_of_nonneg ht₀⟩

private theorem lift_candidate {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {S : Finset (Vertex d L)} (hi : Set.InjOn label (↑S : Set (Vertex d L)))
    {T : Finset ℤ} (hT : T ∈ candidates d L) (hST : S.image label ⊆ T) :
    ∃ U : Finset (Vertex d L), IsDDD U ∧ S ⊆ U ∧ U.image label = T := by
  classical
  obtain ⟨hsub, ha⟩ := candidates_exact.mp hT
  have exists_rep (t : {t // t ∈ T}) : ∃ v : Vertex d L,
      label v = t.val ∧ (t.val ∈ S.image label → v ∈ S) := by
    by_cases ht : t.val ∈ S.image label
    · obtain ⟨v, hv, hv'⟩ := Finset.mem_image.mp ht
      exact ⟨v, hv', fun _ => hv⟩
    · obtain ⟨v, hv⟩ := label_surjective hd (hsub t.property)
      exact ⟨v, hv, fun h => (ht h).elim⟩
  choose rep hrep hkeep using exists_rep
  let U := T.attach.image rep
  have hU : U.image label = T := by
    ext t
    constructor
    · rintro ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      rw [hrep]
      exact j.property
    · intro ht
      exact Finset.mem_image.mpr ⟨rep ⟨t, ht⟩,
        Finset.mem_image_of_mem _ (Finset.mem_attach _ _), hrep _⟩
  have hinj : Set.InjOn label (↑U : Set (Vertex d L)) := by
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    rw [hrep, hrep] at hxy
    exact congrArg rep (Subtype.ext hxy)
  refine ⟨U, admissible_to_ddd hd hL hinj (hU.symm ▸ ha), ?_, hU⟩
  intro v hv
  have ht : label v ∈ S.image label := Finset.mem_image_of_mem _ hv
  let k : {t // t ∈ T} := ⟨label v, hST ht⟩
  have he : rep k = v := hi (hkeep k ht) hv (hrep k)
  exact Finset.mem_image.mpr ⟨k, Finset.mem_attach _ _, he⟩

private theorem candidate_of_ddd {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {S : Finset (Vertex d L)} (hS : IsDDD S) : S.image label ∈ candidates d L :=
  candidates_exact.mpr ⟨by
    rintro t ht
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ht
    exact label_mem v, ddd_to_admissible hd hL hS⟩

private theorem maximal_image {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {S : Finset (Vertex d L)} (hS : IsDDD S) :
    Maximal IsDDD S ↔ S.image label ∈ maximalCandidates d L := by
  rw [mem_maximalCandidates]
  constructor
  · intro hmax
    refine ⟨candidate_of_ddd hd hL hS, ?_⟩
    intro T hT hST
    obtain ⟨U, hU, hSU, rfl⟩ := lift_candidate hd hL (injective_on_ddd hL hS) hT hST
    rw [Finset.Subset.antisymm hSU (hmax.2 hU hSU)]
  · rintro ⟨_, hmax⟩
    refine ⟨hS, ?_⟩
    intro U hU hSU
    have he := hmax (candidate_of_ddd hd hL hU) (Finset.image_subset_image hSU)
    have hcardS := Finset.card_image_of_injOn (injective_on_ddd hL hS)
    have hcardU := Finset.card_image_of_injOn (injective_on_ddd hL hU)
    rw [he, hcardU] at hcardS
    exact (Finset.eq_of_subset_of_card_le hSU hcardS.le).ge

private theorem orders_eq {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    maximalOrders d L = (↑(candidateOrders d L) : Set ℕ) := by
  ext k
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact Finset.mem_image.mpr ⟨S.image label, (maximal_image hd hL hS.1).mp hS,
      Finset.card_image_of_injOn (injective_on_ddd hL hS.1)⟩
  · intro hk
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hk
    have hTc := (mem_maximalCandidates.mp hT).1
    obtain ⟨S, hS, _, he⟩ := lift_candidate hd hL
      (S := ∅) (by simp) hTc (by simp)
    refine ⟨S, (maximal_image hd hL hS).mpr (he.symm ▸ hT), ?_⟩
    rw [← he, Finset.card_image_of_injOn (injective_on_ddd hL hS)]

private theorem candidate_exists {d L : ℕ} (hd : 2 ≤ d) : (candidates d L).Nonempty := by
  refine ⟨Finset.Icc 0 (L : ℤ), candidates_exact.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  · refine ⟨⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg _⟩⟩, ?_, ?_, ?_⟩
    · intro h
      have := (Finset.mem_Icc.mp h).1
      omega
    · intro h
      have := (Finset.mem_Icc.mp h).2
      omega
    · intro _ _ _ _ _ _ k hk _
      exact hk

/-- The finite arithmetic minimum equals the least order of a native inclusion-maximal
detour different-distance set for every barbell in Theorem 2.8. -/
theorem lower_detour_different_distance (d L : ℕ) (hd : 2 ≤ d) (hL : 1 ≤ L) :
    IsLeast (maximalOrders d L) (arithmeticNumber d L) := by
  rw [orders_eq hd hL]
  exact answer_isLeast (candidate_exists hd)

end AlsinaiAhmed.Barbell
