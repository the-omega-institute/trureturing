/- GID: D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.claim; result=D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.result; claim=D5/S3/Combinatorics/Graph/GeneralPosition/ShallcrossProblem82.claim
   digest: An eight-vertex graph refutes fastest ordinary coverage by a largest team under either rule. -/

/-
proof_shape: result: content
admission_basis: open-problem-resolution (#45367; Refuted)
The eight-vertex witness and the cut-vertex argument are due to GPT Pro.
-/

import D5.S3.Combinatorics.Graph.GeneralPosition.CylinderSevenTen
import D5.S3.Combinatorics.Graph.MutualVisibility.Model
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

namespace ShallcrossProblem82

open SimpleGraph
open D5.S3.Combinatorics.Graph.GeneralPosition.CylinderSevenTen
open D5.S3.Combinatorics.Graph.MutualVisibility (Visible)

set_option autoImplicit false

inductive Rule where
  | generalPosition
  | mutualVisibility

section Model

variable {V : Type*} [DecidableEq V]

def Position (rule : Rule) (G : SimpleGraph V) (S : Finset V) : Prop :=
  match rule with
  | .generalPosition => IsGeneralPosition G S
  | .mutualVisibility => Visible G S

def Move (rule : Rule) (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v, v ∉ S ∧ G.Adj u v ∧ T = insert v (S.erase u) ∧ Position rule G T

/-- The indices record move count, initial occupancy, final occupancy, and visited vertices. -/
inductive Run (rule : Rule) (G : SimpleGraph V) :
    ℕ → Finset V → Finset V → Finset V → Prop
  | start {S} : Position rule G S → Run rule G 0 S S S
  | step {n S T U A} : Run rule G n S T A → Move rule G T U →
      Run rule G (n + 1) S U (A ∪ U)

def CoverAt (rule : Rule) (G : SimpleGraph V) (k n : ℕ) : Prop :=
  ∃ S T A : Finset V, S.card = k ∧ Run rule G n S T A ∧ ∀ v : V, v ∈ A

def Feasible (rule : Rule) (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ n, CoverAt rule G k n

def IsMaximum (rule : Rule) (G : SimpleGraph V) (m : ℕ) : Prop :=
  Feasible rule G m ∧ ∀ k, Feasible rule G k → k ≤ m

def IsFastest (rule : Rule) (G : SimpleGraph V) (k t : ℕ) : Prop :=
  CoverAt rule G k t ∧ ∀ n, CoverAt rule G k n → t ≤ n

/-- A largest feasible team attains a time at most that of every covering run. -/
def FastestClaim (rule : Rule) : Prop :=
  ∀ (V : Type) [DecidableEq V] [Fintype V] (G : SimpleGraph V),
    G.Connected → ∀ m, IsMaximum rule G m →
      ∃ t, CoverAt rule G m t ∧ ∀ k n, CoverAt rule G k n → t ≤ n

private theorem FastestClaim.minimum_comparison {rule : Rule} (h : FastestClaim rule)
    {W : Type} [DecidableEq W] [Fintype W] (G : SimpleGraph W)
    (hG : G.Connected) {m k t u : ℕ}
    (hm : IsMaximum rule G m) (ht : IsFastest rule G m t) (hu : IsFastest rule G k u) :
    t ≤ u := by
  obtain ⟨n, hn, hle⟩ := h W G hG m hm
  exact (ht.2 n hn).trans (hle k u hu.1)

private theorem Move.card {rule : Rule} {G : SimpleGraph V} {S T : Finset V}
    (h : Move rule G S T) : T.card = S.card := by
  obtain ⟨u, hu, v, hv, _, rfl, _⟩ := h
  rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hu]
  have := Finset.card_pos.mpr ⟨u, hu⟩
  omega

private theorem Run.card {rule : Rule} {G : SimpleGraph V} {n : ℕ} {S T A : Finset V}
    (h : Run rule G n S T A) : T.card = S.card := by
  induction h with
  | start => rfl
  | step _ hm ih => exact hm.card.trans ih

private theorem Run.last {rule : Rule} {G : SimpleGraph V} {n : ℕ} {S T A : Finset V}
    (h : Run rule G n S T A) : Position rule G T := by
  cases h with
  | start hs => exact hs
  | step _ hm =>
    obtain ⟨_, _, _, _, _, _, hp⟩ := hm
    exact hp

private theorem Run.current_subset {rule : Rule} {G : SimpleGraph V}
    {n : ℕ} {S T A : Finset V} (h : Run rule G n S T A) : T ⊆ A := by
  cases h with
  | start => exact subset_rfl
  | step => exact Finset.subset_union_right

private theorem Run.visited_card {rule : Rule} {G : SimpleGraph V}
    {n : ℕ} {S T A : Finset V} (h : Run rule G n S T A) : A.card ≤ S.card + n := by
  induction h with
  | start => simp
  | @step n S T U A hr hm ih =>
    obtain ⟨u, hu, v, hv, _, rfl, _⟩ := hm
    have hUnion : A ∪ insert v (T.erase u) = insert v A := by
      ext w
      have hsub : T.erase u ⊆ A := Finset.erase_subset _ _ |>.trans hr.current_subset
      simp only [Finset.mem_union, Finset.mem_insert]
      grind
    rw [hUnion]
    have := Finset.card_insert_le v A
    omega

end Model

section Witness

local notation "va" => (0 : Fin 8)
local notation "vb" => (1 : Fin 8)
local notation "vc" => (2 : Fin 8)
local notation "vx" => (3 : Fin 8)
local notation "vp" => (4 : Fin 8)
local notation "vy" => (5 : Fin 8)
local notation "vq" => (6 : Fin 8)
local notation "vr" => (7 : Fin 8)

private def edges : List (Fin 8 × Fin 8) :=
  [(va, vb), (vb, vc), (vc, va), (va, vx), (vx, vp), (vx, vy), (vy, vq), (vy, vr)]

private def arcs : List (Fin 8 × Fin 8) := edges ++ edges.map Prod.swap

def graph : SimpleGraph (Fin 8) where
  Adj u v := (u,v) ∈ arcs
  symm := ⟨by
    decide +kernel⟩
  loopless := ⟨by
    decide +kernel⟩

instance graphAdj : DecidableRel graph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u,v) ∈ arcs))

private def distance (u v : Fin 8) : ℕ :=
  (![![0,1,1,1,2,2,3,3],
     ![1,0,1,2,3,3,4,4],
     ![1,1,0,2,3,3,4,4],
     ![1,2,2,0,1,1,2,2],
     ![2,3,3,1,0,2,3,3],
     ![2,3,3,1,2,0,1,1],
     ![3,4,4,2,3,1,0,2],
     ![3,4,4,2,3,1,2,0]] : Fin 8 → Fin 8 → ℕ) u v

private theorem distance_zero : ∀ u v : Fin 8, distance u v = 0 ↔ u = v := by
  decide +kernel

private theorem edge_bound :
    ∀ u v w : Fin 8, graph.Adj u v → distance u w ≤ distance v w + 1 := by
  intro u
  fin_cases u <;> decide +kernel

private theorem descent_exists :
    ∀ u w : Fin 8, u ≠ w → ∃ v, graph.Adj u v ∧ distance u w = distance v w + 1 := by
  decide +kernel

private theorem descent_unique :
    ∀ u w v z : Fin 8, graph.Adj u v → graph.Adj u z →
      distance u w = distance v w + 1 → distance u w = distance z w + 1 → v = z := by
  intro u
  fin_cases u <;> decide +kernel

private theorem walk_bound {u w : Fin 8} (s : graph.Walk u w) : distance u w ≤ s.length := by
  induction s with
  | nil => simpa using (distance_zero _ _).mpr rfl
  | cons h _ ih =>
    exact (edge_bound _ _ _ h).trans (Nat.add_le_add_right ih 1)

private theorem walk_exists (u w : Fin 8) : ∃ s : graph.Walk u w, s.length = distance u w := by
  generalize hn : distance u w = n
  induction n generalizing u with
  | zero =>
    obtain rfl := (distance_zero u w).mp hn
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    have hne : u ≠ w := fun h => by
      have := (distance_zero u w).mpr h
      omega
    obtain ⟨v, hv, hd⟩ := descent_exists u w hne
    obtain ⟨s, hs⟩ := ih v (by omega)
    exact ⟨.cons hv s, by simp [hs]⟩

private theorem graph_connected : graph.Connected :=
  ⟨fun u w => ⟨(walk_exists u w).choose⟩⟩

private theorem graph_dist (u w : Fin 8) : graph.dist u w = distance u w := by
  obtain ⟨s, hs⟩ := walk_exists u w
  obtain ⟨t, ht⟩ := graph_connected.exists_walk_length_eq_dist u w
  exact le_antisymm (hs ▸ graph.dist_le s) (ht ▸ walk_bound t)

private theorem tight_tail {u v w : Fin 8} (h : graph.Adj u v) (s : graph.Walk v w)
    (hs : (s.cons h).length = distance u w) :
    s.length = distance v w ∧ distance u w = distance v w + 1 := by
  have hb := walk_bound s
  have he := edge_bound u v w h
  simp only [Walk.length_cons] at hs
  omega

private theorem tight_unique {u w : Fin 8} (s : graph.Walk u w) :
    ∀ t : graph.Walk u w, s.length = distance u w → t.length = distance u w → s = t := by
  induction s with
  | nil =>
    intro t hs ht
    have hzero : t.length = 0 := ht.trans hs.symm
    exact (Walk.length_eq_zero_iff.mp hzero).eq_nil.symm
  | @cons u v w h s ih =>
    intro t hs ht
    obtain ⟨hs', hd⟩ := tight_tail h s hs
    cases t with
    | nil =>
      simp only [Walk.length_nil] at ht
      omega
    | @cons _ z _ h' t =>
      obtain ⟨ht', hd'⟩ := tight_tail h' t ht
      have hvz := descent_unique u w v z h h' hd hd'
      subst z
      rw [ih t hs' ht']

private theorem unique_shortest_walk (u w : Fin 8) :
    ∃! s : graph.Walk u w, s.length = graph.dist u w := by
  obtain ⟨s, hs⟩ := walk_exists u w
  rw [graph_dist]
  exact ⟨s, hs, fun t ht => tight_unique t s ht hs⟩

private theorem visible_iff_generalPosition (S : Finset (Fin 8)) : Visible graph S ↔ IsGeneralPosition graph S := by
  constructor
  · intro h u hu v hv w hw huv hvw huw hgeo
    obtain ⟨s, hs, ha⟩ := h u hu w hw huw
    obtain ⟨t, ht⟩ := graph_connected.exists_walk_length_eq_dist u v
    obtain ⟨l, hl⟩ := graph_connected.exists_walk_length_eq_dist v w
    have htl : (t.append l).length = graph.dist u w := by
      rw [Walk.length_append, ht, hl]
      exact hgeo
    obtain ⟨g, _, hg⟩ := unique_shortest_walk u w
    have heq : t.append l = s := (hg _ htl).trans (hg _ hs).symm
    have hv' : v ∈ (t.append l).support :=
      (Walk.mem_support_append_iff t l).mpr (Or.inl t.end_mem_support)
    exact (ha v (heq ▸ hv') hv).elim (fun h => huv h.symm) hvw
  · intro h u hu w hw huw
    obtain ⟨s, hs⟩ := graph_connected.exists_walk_length_eq_dist u w
    refine ⟨s, hs, ?_⟩
    intro v hv hvs
    by_contra! hn
    apply h u hu v hvs w hw (Ne.symm hn.1) hn.2 huw
    obtain ⟨t, l, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
    have ht := graph.dist_le t
    have hl := graph.dist_le l
    have htri := graph_connected.dist_triangle (u := u) (v := v) (w := w)
    unfold OnGeodesic
    rw [Walk.length_append] at hs
    omega

private theorem position_iff (rule : Rule) (S : Finset (Fin 8)) :
    Position rule graph S ↔ IsGeneralPosition graph S := by
  cases rule with
  | generalPosition => rfl
  | mutualVisibility => exact visible_iff_generalPosition S

-- Every entry lists the middle vertex second, on a shortest walk between the other two.
private def forbidden : List ((Fin 8) × (Fin 8) × (Fin 8)) :=
  [(vb,va,vx), (vb,va,vp), (vb,va,vy), (vb,va,vq), (vb,va,vr), (vc,va,vx),
   (vc,va,vp), (vc,va,vy), (vc,va,vq), (vc,va,vr), (va,vx,vp), (va,vx,vy),
   (va,vx,vq), (va,vx,vr), (va,vy,vq), (va,vy,vr), (vb,vx,vp), (vb,vx,vy),
   (vb,vx,vq), (vb,vx,vr), (vb,vy,vq), (vb,vy,vr), (vc,vx,vp), (vc,vx,vy),
   (vc,vx,vq), (vc,vx,vr), (vc,vy,vq), (vc,vy,vr), (vp,vx,vy), (vp,vx,vq),
   (vp,vx,vr), (vx,vy,vq), (vx,vy,vr), (vp,vy,vq), (vp,vy,vr), (vq,vy,vr)]

private def SortedTriple (u v w : Fin 8) (t : Fin 8 × (Fin 8) × (Fin 8)) : Prop :=
  (u = t.1 ∧ v = t.2.1 ∧ w = t.2.2) ∨
  (u = t.1 ∧ w = t.2.1 ∧ v = t.2.2) ∨
  (v = t.1 ∧ u = t.2.1 ∧ w = t.2.2) ∨
  (v = t.1 ∧ w = t.2.1 ∧ u = t.2.2) ∨
  (w = t.1 ∧ u = t.2.1 ∧ v = t.2.2) ∨
  (w = t.1 ∧ v = t.2.1 ∧ u = t.2.2)

private instance (u v w : Fin 8) (t : Fin 8 × (Fin 8) × (Fin 8)) : Decidable (SortedTriple u v w t) := by
  unfold SortedTriple
  infer_instance

private theorem forbidden_complete :
    ∀ u v w : Fin 8, u ≠ v → v ≠ w → u ≠ w → distance u v + distance v w = distance u w →
      ∃ t ∈ forbidden, SortedTriple u v w t := by
  intro u
  fin_cases u <;> decide +kernel

private theorem forbidden_sound :
    ∀ t ∈ forbidden, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
      distance t.1 t.2.1 + distance t.2.1 t.2.2 = distance t.1 t.2.2 := by
  decide +kernel

private def goodCheck (S : Finset (Fin 8)) : Bool :=
  forbidden.all fun t => !(decide (t.1 ∈ S) && decide (t.2.1 ∈ S) && decide (t.2.2 ∈ S))

private def Good (S : Finset (Fin 8)) : Prop := goodCheck S = true

private instance goodDecidable (S : Finset (Fin 8)) : Decidable (Good S) :=
  inferInstanceAs (Decidable (goodCheck S = true))

private theorem good_iff_forbidden (S : Finset (Fin 8)) :
    Good S ↔ ∀ t ∈ forbidden, ¬ (t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S) := by
  simp only [Good, goodCheck, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem good_iff_position (rule : Rule) (S : Finset (Fin 8)) : Good S ↔ Position rule graph S := by
  rw [position_iff, good_iff_forbidden]
  constructor
  · intro h u hu v hv w hw huv hvw huw hgeo
    have hd : distance u v + distance v w = distance u w := by
      simpa only [OnGeodesic, graph_dist] using hgeo
    obtain ⟨t, ht, hperm⟩ := forbidden_complete u v w huv hvw huw hd
    apply h t ht
    unfold SortedTriple at hperm
    grind
  · intro h t ht hmem
    obtain ⟨huv, hvw, huw, hd⟩ := forbidden_sound t ht
    exact h t.1 hmem.1 t.2.1 hmem.2.1 t.2.2 hmem.2.2 huv hvw huw
      (by simpa only [OnGeodesic, graph_dist])

private def neighbors (S : Finset (Fin 8)) : List (Finset (Fin 8)) :=
  arcs.filterMap fun (u,v) =>
    if u ∈ S ∧ v ∉ S ∧ Good (insert v (S.erase u)) then some (insert v (S.erase u))
    else none

private theorem mem_neighbors_iff (rule : Rule) (S T : Finset (Fin 8)) :
    T ∈ neighbors S ↔ Move rule graph S T := by
  unfold neighbors Move
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨u,v⟩, hadj, he⟩
    dsimp at he
    split at he
    · rename_i hc
      have ht := (Option.some.inj he).symm
      exact ⟨u, hc.1, v, hc.2.1, hadj, ht, ht ▸ (good_iff_position _ _).mp hc.2.2⟩
    · contradiction
  · rintro ⟨u, hu, v, hv, hadj, rfl, hg⟩
    refine ⟨(u,v), hadj, ?_⟩
    dsimp
    have hg' := (good_iff_position rule _).mpr hg
    simp [hu, hv, hg']

private def SmallSide (S : Finset (Fin 8)) : Prop :=
  (S ∩ {vy,vq,vr}).card ≤ 1

private instance (S : Finset (Fin 8)) : Decidable (SmallSide S) := by
  unfold SmallSide
  infer_instance

private def Pinned (S : Finset (Fin 8)) : Prop :=
  S.card = 3 ∧ vb ∈ S ∧ vc ∈ S

private instance (S : Finset (Fin 8)) : Decidable (Pinned S) := by
  unfold Pinned
  infer_instance

private theorem at_y :
    ∀ S : Finset (Fin 8), 3 ≤ S.card → vy ∈ S → ¬ SmallSide S → ¬ Good S := by
  decide +kernel

private theorem at_x :
    ∀ S : Finset (Fin 8), 3 ≤ S.card → vx ∈ S → SmallSide S → ¬ Pinned S → ¬ Good S := by
  decide +kernel

private def SameClass (S T : Finset (Fin 8)) : Prop :=
  (SmallSide S ↔ SmallSide T) ∧ (Pinned S ↔ Pinned T)

private instance (S T : Finset (Fin 8)) : Decidable (SameClass S T) := by
  unfold SameClass
  infer_instance

private theorem move_invariants_check :
    ∀ S : Finset (Fin 8), 3 ≤ S.card → ∀ e ∈ arcs, e.1 ∈ S → e.2 ∉ S →
      let T := insert e.2 (S.erase e.1)
      SameClass S T ∨ ¬ Good S ∨ ¬ Good T := by
  decide +kernel

private theorem move_invariants {rule : Rule} {S T : Finset (Fin 8)} (hc : 3 ≤ S.card)
    (hp : Position rule graph S) (hm : Move rule graph S T) : SameClass S T := by
  obtain ⟨u, hu, v, hv, he, rfl, hp'⟩ := hm
  rcases move_invariants_check S hc (u,v) he hu hv with h | h | h
  · exact h
  · exact (h ((good_iff_position _ _).mpr hp)).elim
  · exact (h ((good_iff_position _ _).mpr hp')).elim

private theorem Run.visit_invariant {rule : Rule} {n : ℕ} {S T A : Finset (Fin 8)}
    (h : Run rule graph n S T A) {Q : Finset (Fin 8) → Prop}
    (stable : ∀ U W, U.card = S.card → Position rule graph U → Move rule graph U W →
      (Q U ↔ Q W)) :
    (Q T ↔ Q S) ∧
      ∀ v ∈ A, ∃ U : Finset (Fin 8), v ∈ U ∧ U.card = S.card ∧ Position rule graph U ∧ (Q U ↔ Q S) := by
  induction h with
  | start hp =>
    exact ⟨Iff.rfl, fun v hv => ⟨_, hv, rfl, hp, Iff.rfl⟩⟩
  | @step n S T U A h hm ih =>
    have hi := (stable T U h.card h.last hm).symm.trans (ih stable).1
    refine ⟨hi, fun v hv => ?_⟩
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (ih stable).2 v hv
    · exact ⟨U, hv, hm.card.trans h.card, (Run.step h hm).last, hi⟩

private theorem covering_pinned {rule : Rule} {n : ℕ} {S T A : Finset (Fin 8)}
    (h : Run rule graph n S T A) (hc : 3 ≤ S.card) (hcover : ∀ v : Fin 8, v ∈ A) : Pinned S := by
  have stable (U W : Finset (Fin 8)) (hu : U.card = S.card) (hp : Position rule graph U)
      (hm : Move rule graph U W) :=
    move_invariants (hu ▸ hc) hp hm
  have hsmall := (h.visit_invariant fun U W hu hp hm => (stable U W hu hp hm).1).2
  obtain ⟨Y, hyv, hyc, hyp, hyi⟩ := hsmall vy (hcover vy)
  have hs : SmallSide S := hyi.mp (by
    by_contra hy
    exact at_y Y (hyc ▸ hc) hyv hy ((good_iff_position _ _).mpr hyp))
  have hrel := (h.visit_invariant (Q := fun U => SmallSide U → Pinned U)
    fun U W hu hp hm => imp_congr (stable U W hu hp hm).1 (stable U W hu hp hm).2).2
  obtain ⟨Z, hzv, hzc, hzp, hzi⟩ := hrel vx (hcover vx)
  exact hzi.mp (fun hz => by
    by_contra hp
    exact at_x Z (hzc ▸ hc) hzv hz hp ((good_iff_position _ _).mpr hzp)) hs


private def pinnedAt (z : Fin 8) : Finset (Fin 8) := {vb,vc,z}

private def freeVertices : List (Fin 8) := [va,vx,vp,vy,vq,vr]

private theorem pinned_mem :
    ∀ S : Finset (Fin 8), Pinned S → ∃ z ∈ freeVertices, S = pinnedAt z := by
  decide +kernel

private def pinnedNext (z : Fin 8) : List (Fin 8) :=
  (![ [vx], [], [], [vp,vy,va], [vx], [vq,vr,vx], [vy], [vy] ] : Fin 8 → List (Fin 8)) z

private theorem pinned_next_exact :
    ∀ z ∈ freeVertices, neighbors (pinnedAt z) = (pinnedNext z).map pinnedAt := by
  decide +kernel

private theorem pinned_next_closed :
    ∀ z ∈ freeVertices, ∀ w ∈ pinnedNext z, w ∈ freeVertices := by
  decide +kernel

private def visited (mask : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter fun v => mask.testBit v.val

private def robotMask (z : Fin 8) : ℕ := 6 ||| 2 ^ z.val

private theorem visited_robotMask : ∀ z : Fin 8, visited (robotMask z) = pinnedAt z := by
  decide +kernel

private theorem visited_or (m n : ℕ) : visited (m ||| n) = visited m ∪ visited n := by
  ext w
  simp [visited, Nat.testBit_or, Bool.or_eq_true]

/-- Encode occupancy by the free robot and visits by a bit mask. -/
private def pinnedSuccessors (s : (Fin 8 × ℕ)) : List (Fin 8 × ℕ) :=
  (pinnedNext s.1).map fun z => (z, s.2 ||| robotMask z)

private def pinnedReach : ℕ → List (Fin 8 × ℕ)
  | 0 => freeVertices.map fun z => (z, robotMask z)
  | n+1 => ((pinnedReach n).flatMap pinnedSuccessors).eraseDups

private theorem pinnedReach_complete {rule : Rule} {n : ℕ} {S T A : Finset (Fin 8)}
    (h : Run rule graph n S T A) (hs : ∃ z ∈ freeVertices, S = pinnedAt z) :
    ∃ s ∈ pinnedReach n, s.1 ∈ freeVertices ∧ T = pinnedAt s.1 ∧ A = visited s.2 := by
  induction h with
  | start hp =>
    obtain ⟨z, hz, rfl⟩ := hs
    exact ⟨(z,robotMask z), List.mem_map_of_mem hz, hz, rfl, (visited_robotMask z).symm⟩
  | @step n S T U A hr hm ih =>
    obtain ⟨s, hreach, hsfree, ht, ha⟩ := ih hs
    rw [ht, ← mem_neighbors_iff rule, pinned_next_exact _ hsfree] at hm
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
    refine ⟨(w, s.2 ||| robotMask w), ?_, pinned_next_closed _ hsfree _ hw, rfl, ?_⟩
    · rw [pinnedReach, List.mem_eraseDups, List.mem_flatMap]
      exact ⟨s, hreach, List.mem_map_of_mem hw⟩
    · rw [ha]
      change visited s.2 ∪ pinnedAt w = visited (s.2 ||| robotMask w)
      rw [visited_or, visited_robotMask]

set_option maxRecDepth 10000 in
private theorem no_short_pinned_cover :
    ∀ n : Fin 7, ∀ t ∈ pinnedReach n.val, visited t.2 ≠ Finset.univ := by
  intro n
  fin_cases n <;> decide +kernel

private theorem cover_iff_univ (A : Finset (Fin 8)) : (∀ v : Fin 8, v ∈ A) ↔ A = Finset.univ := by
  simp [Finset.eq_univ_iff_forall]

private theorem three_lower (rule : Rule) (n : ℕ) (h : CoverAt rule graph 3 n) : 7 ≤ n := by
  by_contra! hn
  obtain ⟨S, T, A, hc, hr, ha⟩ := h
  have hp := covering_pinned hr (by omega) ha
  obtain ⟨s, hs, _, _, hA⟩ := pinnedReach_complete hr (pinned_mem S hp)
  exact no_short_pinned_cover ⟨n, hn⟩ s hs (hA ▸ (cover_iff_univ A).mp ha)

private theorem two_lower (rule : Rule) (n : ℕ) (h : CoverAt rule graph 2 n) : 6 ≤ n := by
  obtain ⟨S, T, A, hc, hr, ha⟩ := h
  have hb := hr.visited_card
  rw [(cover_iff_univ A).mp ha, Finset.card_univ, Fintype.card_fin, hc] at hb
  omega

private theorem feasible_le_three (rule : Rule) (k : ℕ) (h : Feasible rule graph k) : k ≤ 3 := by
  by_contra! hk
  obtain ⟨n, S, T, A, hc, hr, ha⟩ := h
  have hp := (covering_pinned hr (by omega) ha).1
  omega

/-- Follow an explicit list of new occupancies, recording each position visited. -/
private def follow (s : Finset (Fin 8) × Finset (Fin 8)) : List (Finset (Fin 8)) → Option (Finset (Fin 8) × Finset (Fin 8))
  | [] => some s
  | T :: rest =>
    if T ∈ neighbors s.1 then follow (T, s.2 ∪ T) rest else none

private theorem follow_sound (rule : Rule) (path : List (Finset (Fin 8))) (s t : Finset (Fin 8) × Finset (Fin 8))
    (h : follow s path = some t) {n : ℕ} {S : Finset (Fin 8)}
    (hr : Run rule graph n S s.1 s.2) : Run rule graph (n + path.length) S t.1 t.2 := by
  induction path generalizing s n with
  | nil =>
    have hst : s = t := Option.some.inj h
    simpa [hst] using hr
  | cons T rest ih =>
    rw [follow] at h
    split at h
    · rename_i hm
      have := ih (T, s.2 ∪ T) h (.step hr ((mem_neighbors_iff rule _ _).mp hm))
      rw [List.length_cons]
      convert this using 1
      omega
    · contradiction

private theorem cover_of_trace (rule : Rule) (S T : Finset (Fin 8)) (path : List (Finset (Fin 8)))
    (hg : Good S) (hf : follow (S,S) path = some (T, Finset.univ)) :
    CoverAt rule graph S.card path.length := by
  have hr := follow_sound rule path (S,S) (T,Finset.univ) hf
    (Run.start ((good_iff_position rule S).mp hg))
  exact ⟨S, T, Finset.univ, rfl, by simpa using hr, Finset.mem_univ⟩

private theorem two_cover (rule : Rule) : CoverAt rule graph 2 6 := by
  exact cover_of_trace rule {vb,vq} {vp,vr}
    [{vc,vq}, {va,vq}, {vx,vq}, {vp,vq}, {vp,vy}, {vp,vr}] (by decide +kernel) (by decide +kernel)

private theorem three_cover (rule : Rule) : CoverAt rule graph 3 7 := by
  exact cover_of_trace rule {va,vb,vc} {vr,vb,vc}
    [{vx,vb,vc}, {vp,vb,vc}, {vx,vb,vc}, {vy,vb,vc}, {vq,vb,vc}, {vy,vb,vc}, {vr,vb,vc}]
    (by decide +kernel) (by decide +kernel)

private theorem maximum_three (rule : Rule) : IsMaximum rule graph 3 :=
  ⟨⟨7, three_cover rule⟩, fun k hk => feasible_le_three rule k hk⟩

private theorem fastest_two (rule : Rule) : IsFastest rule graph 2 6 :=
  ⟨two_cover rule, two_lower rule⟩

private theorem fastest_three (rule : Rule) : IsFastest rule graph 3 7 :=
  ⟨three_cover rule, three_lower rule⟩

private theorem fastest_claim_false (rule : Rule) : ¬ FastestClaim rule := by
  intro h
  have hle := h.minimum_comparison graph graph_connected (maximum_three rule)
    (fastest_three rule) (fastest_two rule)
  omega

private theorem general_position_refutation : ¬ FastestClaim .generalPosition :=
  fastest_claim_false .generalPosition

private theorem mutual_visibility_refutation : ¬ FastestClaim .mutualVisibility :=
  fastest_claim_false .mutualVisibility

end Witness

/-- At least one of the two position rules always admits a fastest ordinary cover
    with a largest feasible team. -/
def claim : Prop :=
  FastestClaim .generalPosition ∨ FastestClaim .mutualVisibility

/-- The same witness refutes the proposed fastest-team rule for each position predicate. -/
theorem result : ¬ claim :=
  fun h => h.elim general_position_refutation mutual_visibility_refutation

end ShallcrossProblem82
