/- GID: D5/S0/Rewriting/TypedSKCountermodel
   generality: G
   mirror-B: D5/B/S0/Rewriting/TypedSKCountermodel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S0/Rewriting/TypedSKCountermodel.check_sound; instance=D5/S0/Rewriting/TypedSKCountermodel.check
   digest: Finite rooted countermodels independently refute implicational TypedSK goals. -/

import Batteries.Tactic.OpenPrivate
import D5.S0.Rewriting.TypedSKProofSearch
import Init.Data.List.FinRange
import Init.Data.List.Find
import Init.Data.List.Range

/-! Check an explicitly numbered finite Kripke model against the original
ordered hypotheses and goal. A failed finite search supplies such a model. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S0.Rewriting.TypedSKCountermodel

open TypedSK (Ty Derives)
open TypedSK.Ty

/-- World labels range from zero to `size - 1`. An edge is an ordered pair
of worlds. An atom entry gives its world and atomic label. The lists are
interpreted by membership, so repeated entries carry the same information. -/
structure Model where
  size : Nat
  root : Nat
  edges : List (Nat × Nat)
  trueAtoms : List (Nat × Nat)

inductive Failure where
  | index
  | rootReach
  | reflexivity
  | antisymmetry
  | transitivity
  | persistence
  | assumption
  | goal
  deriving DecidableEq

def Model.edge (m : Model) (w v : Nat) : Bool :=
  decide ((w, v) ∈ m.edges)

def Model.value (m : Model) (w a : Nat) : Bool :=
  decide ((w, a) ∈ m.trueAtoms)

private def implies (p q : Bool) : Bool := !p || q

private theorem implies_iff (p q : Bool) :
    implies p q = true ↔ (p = true → q = true) := by
  cases p <;> cases q <;> decide

/-- Implication tests every supplied successor, including the current world
when the relation is reflexive. Atomic truth is a finite membership test. -/
def Model.force (m : Model) (w : Nat) : Ty → Bool
  | atom a => m.value w a
  | arr a b => (List.range m.size).all fun v =>
    implies (m.edge w v && m.force v a) (m.force v b)

private def Forces (m : Model) (w : Nat) : Ty → Prop
  | atom a => m.value w a = true
  | arr a b => ∀ v < m.size, m.edge w v = true → Forces m v a → Forces m v b

private theorem force_iff (m : Model) (w : Nat) (a : Ty) :
    m.force w a = true ↔ Forces m w a := by
  induction a generalizing w with
  | atom a => rfl
  | arr a b ha hb =>
    simp only [Model.force, List.all_eq_true, List.mem_range, implies_iff,
      Bool.and_eq_true, and_imp, ha, hb, Forces]

private structure Frame (m : Model) : Prop where
  rootInside : m.root < m.size
  edgesInside : ∀ p ∈ m.edges, p.1 < m.size ∧ p.2 < m.size
  atomsInside : ∀ p ∈ m.trueAtoms, p.1 < m.size
  rooted : ∀ w < m.size, m.edge m.root w = true
  reflexive : ∀ w < m.size, m.edge w w = true
  antisymmetric : ∀ w < m.size, ∀ v < m.size,
    m.edge w v = true → m.edge v w = true → w = v
  transitive : ∀ w < m.size, ∀ v < m.size, ∀ z < m.size,
    m.edge w v = true → m.edge v z = true → m.edge w z = true
  persistent : ∀ p ∈ m.trueAtoms, ∀ v < m.size, m.edge p.1 v = true → m.value v p.2 = true

private def indexCheck (m : Model) : Bool :=
  decide (m.root < m.size) &&
    m.edges.all (fun p => decide (p.1 < m.size ∧ p.2 < m.size)) &&
    m.trueAtoms.all (fun p => decide (p.1 < m.size))

private def frameTests (m : Model) : List ((Unit → Bool) × Failure) :=
  let ws := List.range m.size
  [(fun _ => indexCheck m, .index),
   (fun _ => ws.all (m.edge m.root), .rootReach),
   (fun _ => ws.all (fun w => m.edge w w), .reflexivity),
   (fun _ => ws.all (fun w => ws.all (fun v =>
      implies (m.edge w v && m.edge v w) (decide (w = v)))), .antisymmetry),
   (fun _ => ws.all (fun w => ws.all (fun v => ws.all (fun z =>
      implies (m.edge w v && m.edge v z) (m.edge w z)))), .transitivity),
   (fun _ => m.trueAtoms.all (fun p => ws.all (fun v =>
      implies (m.edge p.1 v) (m.value v p.2))), .persistence)]

private def firstFailure : List ((Unit → Bool) × Failure) → Except Failure Unit
  | [] => .ok ()
  | (test, why) :: rest => if test () then firstFailure rest else .error why

private theorem firstFailure_ok (tests : List ((Unit → Bool) × Failure)) :
    firstFailure tests = .ok () ↔ ∀ p ∈ tests, p.1 () = true := by
  induction tests with
  | nil => simp [firstFailure]
  | cons p rest ih =>
    rcases p with ⟨test, why⟩
    cases result : test () <;> simp [firstFailure, result, ih]

private theorem frame_ok (m : Model) : firstFailure (frameTests m) = .ok () ↔ Frame m := by
  rw [firstFailure_ok]
  simp only [frameTests, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, indexCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    implies_iff, and_imp]
  constructor
  · rintro ⟨⟨⟨root, edges⟩, atoms⟩, reach, refl, anti, trans, mono⟩
    exact ⟨root, edges, atoms, reach, refl, anti, trans, mono⟩
  · intro h
    exact ⟨⟨⟨h.rootInside, h.edgesInside⟩, h.atomsInside⟩, h.rooted, h.reflexive,
      h.antisymmetric, h.transitive, h.persistent⟩

/-- Check the supplied model and report the first rejected condition. -/
def check (Γ : List Ty) (a : Ty) (m : Model) : Except Failure Unit :=
  match firstFailure (frameTests m) with
  | .error why => .error why
  | .ok () =>
    if Γ.all (m.force m.root) then
      if m.force m.root a then .error .goal else .ok ()
    else .error .assumption

private theorem check_ok (Γ : List Ty) (a : Ty) (m : Model) :
    check Γ a m = .ok () ↔
      Frame m ∧ (∀ t ∈ Γ, Forces m m.root t) ∧ ¬ Forces m m.root a := by
  cases frame : firstFailure (frameTests m) with
  | error why =>
    have invalid : ¬ Frame m := fun ok => by
      have yes := (frame_ok m).mpr ok
      rw [frame] at yes
      cases yes
    simp [check, frame, invalid]
  | ok done =>
    cases done
    have valid := (frame_ok m).mp frame
    cases hyp : Γ.all (m.force m.root) <;> cases target : m.force m.root a <;>
      simp [check, frame, valid, hyp, target, ← force_iff, ← List.all_eq_true]

private theorem frame_forces_mono {m : Model} (valid : Frame m)
    {w v : Nat} (hw : w < m.size) (hv : v < m.size) (edge : m.edge w v = true)
    (a : Ty) : Forces m w a → Forces m v a := by
  cases a with
  | atom a =>
    intro holds
    exact valid.persistent (w, a) (of_decide_eq_true holds) v hv edge
  | arr a b =>
    intro holds z hz vz x
    exact holds z hz (valid.transitive w hw v hv z hz edge vz) x

private theorem derives_forces {m : Model} (valid : Frame m)
    {Γ : List Ty} {a : Ty} (d : Derives Γ a) (w : Nat) (hw : w < m.size)
    (assumptions : ∀ t ∈ Γ, Forces m w t) : Forces m w a := by
  induction d with
  | hyp member => exact assumptions _ member
  | k a b =>
    intro v hv _ h z hz vz _
    exact frame_forces_mono valid hv hz vz a h
  | s a b c =>
    intro u hu _ f v hv uv g z hz vz x
    have implication := f z hz (valid.transitive u hu v hv z hz uv vz) x
    exact implication z hz (valid.reflexive z hz) (g z hz vz x)
  | mp _ _ f x => exact f w hw (valid.reflexive w hw) x

/-- Every accepted certificate refutes the input in the full Hilbert calculus. -/
theorem check_sound (Γ : List Ty) (a : Ty) (m : Model) (h : check Γ a m = .ok ()) :
    ¬ Derives Γ a := by
  obtain ⟨valid, assumptions, failure⟩ := (check_ok Γ a m).mp h
  exact fun d => failure (derives_forces valid d m.root valid.rootInside assumptions)

open TypedSKProofSearch (Entry formulas project search trace)
open private contexts project_world contexts_length world_subset mem_project
  marked marked_iff Marked Sound Sealed World input_mem trace_correct state_mem
  formulas_closed ClosedUnderChildren from D5.S0.Rewriting.TypedSKProofSearch
open private truth forces forces_mono from D5.S0.Rewriting.TypedSKProofSearch

private def subsetB (Γ Δ : List Ty) : Bool :=
  Γ.all fun t => decide (t ∈ Δ)

private theorem subsetB_iff {Γ Δ : List Ty} : subsetB Γ Δ = true ↔ Γ ⊆ Δ := by
  simp only [subsetB, List.all_eq_true, decide_eq_true_eq, List.subset_def]

private def cone (u r : List Ty) : List (List Ty) :=
  (contexts u).filter (subsetB r)

private theorem mem_cone {u r w : List Ty} : w ∈ cone u r ↔ w ∈ contexts u ∧ r ⊆ w := by
  simp only [cone, List.mem_filter, subsetB_iff]

private theorem eraseDups_nodup (u : List Ty) : u.eraseDups.Nodup := by
  cases u with
  | nil => exact List.nodup_nil
  | cons a u =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDups_nodup (u.filter (fun b => !b == a))⟩
    intro mem
    have kept := (List.mem_filter.mp (List.mem_eraseDups.mp mem)).2
    simp at kept
termination_by u.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem contexts_nodup {u : List Ty} (unique : u.Nodup) : (contexts u).Nodup := by
  induction u with
  | nil => simp [contexts]
  | cons a u ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    change ((contexts u) ++ (contexts u).map (a :: ·)).Pairwise (· ≠ ·)
    rw [List.pairwise_append]
    refine ⟨ih tail, (ih tail).map _ (fun _ _ ne eq => ne (List.cons.inj eq).2), ?_⟩
    intro w hw _ hv eq
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv
    have member : a ∈ w := eq.symm ▸ List.mem_cons_self
    exact absent (world_subset hw member)

private theorem project_fixed {u w : List Ty} (unique : u.Nodup)
    (world : w ∈ contexts u) : project u w = w := by
  induction u generalizing w with
  | nil =>
    have empty : w = [] := by simpa [contexts] using world
    subst w
    rfl
  | cons a u ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    simp only [contexts, List.mem_append] at world
    rcases world with skipped | included
    · have out : a ∉ w := fun h => absent (world_subset skipped h)
      simpa [project, out] using ih tail skipped
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp included
      have rest : project u (a :: v) = project u v := by
        apply List.filter_congr
        intro t mt
        have different : t ≠ a := fun eq => absent (eq ▸ mt)
        simp [different]
      have here : decide (a ∈ a :: v) = true := decide_eq_true List.mem_cons_self
      change ((a :: u).filter fun t => decide (t ∈ a :: v)) = a :: v
      rw [List.filter_cons, here]
      exact congrArg (a :: ·) (rest.trans (ih tail hv))

private theorem eq_of_inclusion {u w v : List Ty} (unique : u.Nodup)
    (hw : w ∈ contexts u) (hv : v ∈ contexts u) (forward : w ⊆ v) (back : v ⊆ w) :
    w = v := by
  rw [← project_fixed unique hw, ← project_fixed unique hv]
  apply List.filter_congr
  intro t _
  by_cases member : t ∈ w
  · simp [member, forward member]
  · have absent : t ∉ v := fun h => member (back h)
    simp [member, absent]

private def numberedEdges (ws : List (List Ty)) : List (Nat × Nat) :=
  (List.finRange ws.length).flatMap fun i => (List.finRange ws.length).filterMap fun j =>
    if subsetB (ws.get i) (ws.get j) then some (i.val, j.val) else none

private theorem numberedEdges_iff (ws : List (List Ty)) (w v : Nat) :
    (w, v) ∈ numberedEdges ws ↔
      ∃ (hw : w < ws.length) (hv : v < ws.length), ws[w]'hw ⊆ ws[v]'hv := by
  simp only [numberedEdges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, entry⟩
    split at entry
    next allowed =>
      obtain ⟨iw, jv⟩ := Prod.mk.inj (Option.some.inj entry)
      subst w
      subst v
      exact ⟨i.isLt, j.isLt, subsetB_iff.mp allowed⟩
    next => cases entry
  · rintro ⟨hw, hv, related⟩
    exact ⟨⟨w, hw⟩, ⟨v, hv⟩, by simp [subsetB_iff.mpr related]⟩

private def numberedAtoms (u : List Ty) (table : List Entry) (ws : List (List Ty)) :
    List (Nat × Nat) :=
  (List.finRange ws.length).flatMap fun i => u.filterMap fun t =>
    match t with
    | atom n => if marked table (ws.get i, atom n) then some (i.val, n) else none
    | arr _ _ => none

private theorem numberedAtoms_iff (u : List Ty) (table : List Entry) (ws : List (List Ty))
    (w n : Nat) :
    (w, n) ∈ numberedAtoms u table ws ↔
      ∃ hw : w < ws.length, atom n ∈ u ∧ Marked table (ws[w]'hw, atom n) := by
  simp only [numberedAtoms, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, t, mem, entry⟩
    cases t with
    | arr a b => cases entry
    | atom k =>
      change (if marked table (ws.get i, atom k) then some (i.val, k) else none) = _ at entry
      by_cases found : marked table (ws.get i, atom k) = true
      · rw [ite_eq_left found] at entry
        obtain ⟨iw, kn⟩ := Prod.mk.inj (Option.some.inj entry)
        subst w
        subst n
        exact ⟨i.isLt, mem, marked_iff.mp found⟩
      · rw [ite_eq_right found] at entry
        cases entry
  · rintro ⟨hw, mem, found⟩
    exact ⟨⟨w, hw⟩, atom n, mem, by simp [marked_iff.mpr found]⟩

private def canonical (u r : List Ty) (table : List Entry) : Model :=
  let ws := cone u r
  ⟨ws.length, ws.idxOf r, numberedEdges ws, numberedAtoms u table ws⟩

private def coneWorld (u r : List Ty) (i : Nat) (hi : i < (cone u r).length) : World u :=
  ⟨(cone u r)[i], (mem_cone.mp (List.getElem_mem hi)).1⟩

private theorem root_inside {u r : List Ty} (hr : r ∈ contexts u) :
    (cone u r).idxOf r < (cone u r).length :=
  List.idxOf_lt_length_of_mem (mem_cone.mpr ⟨hr, fun {_} h => h⟩)

private theorem edge_iff {u r : List Ty} {table : List Entry} {w v : Nat} :
    (canonical u r table).edge w v = true ↔
      ∃ (hw : w < (cone u r).length) (hv : v < (cone u r).length),
        (coneWorld u r w hw).val ⊆ (coneWorld u r v hv).val := by
  have membership : (canonical u r table).edge w v = true ↔
      (w, v) ∈ numberedEdges (cone u r) := ⟨of_decide_eq_true, decide_eq_true⟩
  exact membership.trans (numberedEdges_iff _ _ _)

private theorem atom_iff {u r : List Ty} {table : List Entry} {w n : Nat} :
    (canonical u r table).value w n = true ↔
      ∃ hw : w < (cone u r).length, atom n ∈ u ∧
        Marked table ((coneWorld u r w hw).val, atom n) := by
  have membership : (canonical u r table).value w n = true ↔
      (w, n) ∈ numberedAtoms u table (cone u r) := ⟨of_decide_eq_true, decide_eq_true⟩
  exact membership.trans (numberedAtoms_iff _ _ _ _ _)

private theorem canonical_frame {u r : List Ty} {table : List Entry}
    (unique : u.Nodup) (hr : r ∈ contexts u) (hc : ClosedUnderChildren u)
    (sound : Sound u table) (closed : Sealed u table) : Frame (canonical u r table) := by
  have rlt := root_inside hr
  have rvalue : (coneWorld u r ((cone u r).idxOf r) rlt).val = r :=
    List.getElem_idxOf rlt
  refine ⟨rlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ member
    obtain ⟨hx, hy, _⟩ := (numberedEdges_iff (cone u r) x y).mp member
    exact ⟨hx, hy⟩
  · rintro ⟨x, n⟩ member
    exact ((numberedAtoms_iff u table (cone u r) x n).mp member).choose
  · intro w hw
    apply edge_iff.mpr
    refine ⟨rlt, hw, ?_⟩
    change (coneWorld u r ((cone u r).idxOf r) rlt).val ⊆ (coneWorld u r w hw).val
    rw [rvalue]
    exact (mem_cone.mp (List.getElem_mem hw)).2
  · intro w hw
    exact edge_iff.mpr ⟨hw, hw, fun {_} h => h⟩
  · intro w hw v hv f b
    obtain ⟨_, _, h⟩ := edge_iff.mp f
    obtain ⟨_, _, k⟩ := edge_iff.mp b
    have nodup : (cone u r).Nodup := (contexts_nodup unique).filter _
    exact nodup.eq_of_getElem_eq hw hv
      (eq_of_inclusion unique (coneWorld u r w hw).property (coneWorld u r v hv).property h k)
  · intro w hw v _ z hz f b
    obtain ⟨_, _, h⟩ := edge_iff.mp f
    obtain ⟨_, _, k⟩ := edge_iff.mp b
    exact edge_iff.mpr ⟨hw, hz, fun {_} mem => k (h mem)⟩
  · rintro ⟨w, n⟩ member v hv related
    obtain ⟨hw, ha, holds⟩ := atom_iff.mp (show (canonical u r table).value w n = true from
      decide_eq_true member)
    obtain ⟨_, _, le⟩ := edge_iff.mp related
    exact atom_iff.mpr ⟨hv, ha,
      forces_mono hc sound closed (w := coneWorld u r w hw)
        (v := coneWorld u r v hv) le (atom n) holds⟩

private theorem cone_forces (u r : List Ty) (table : List Entry) (t : Ty)
    (hc : ClosedUnderChildren u) (ht : t ∈ u) (w : Nat) (hw : w < (cone u r).length) :
    Forces (canonical u r table) w t ↔ forces table (coneWorld u r w hw) t := by
  induction t generalizing w with
  | atom n =>
    change (canonical u r table).value w n = true ↔
      Marked table ((coneWorld u r w hw).val, atom n)
    exact ⟨fun h => (atom_iff.mp h).choose_spec.2, fun h => atom_iff.mpr ⟨hw, ht, h⟩⟩
  | arr a b ha hb =>
    obtain ⟨am, bm⟩ := hc ht
    constructor
    · intro holds v related ante
      have vr : r ⊆ v.val := fun {_} mem => related ((mem_cone.mp (List.getElem_mem hw)).2 mem)
      obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (mem_cone.mpr ⟨v.property, vr⟩)
      have same : coneWorld u r i hi = v := Subtype.ext eq
      have incl : (coneWorld u r w hw).val ⊆ (coneWorld u r i hi).val := by
        rw [same]
        exact related
      have premise : forces table (coneWorld u r i hi) a := same.symm ▸ ante
      have result := (hb bm i hi).mp (holds i hi (edge_iff.mpr ⟨hw, hi, incl⟩)
        ((ha am i hi).mpr premise))
      exact same ▸ result
    · intro holds v hv related ante
      obtain ⟨_, _, incl⟩ := edge_iff.mp related
      exact (hb bm v hv).mpr (holds (coneWorld u r v hv) incl ((ha am v hv).mp ante))

/-- On a failed search, enumerate the worlds above the projected input and
take their edge and atom tables from the frozen closure. -/
def extract (Γ : List Ty) (a : Ty) : Option Model :=
  if search Γ a then none
  else some (canonical (formulas Γ a) (project (formulas Γ a) Γ) (trace Γ a))

private theorem canonical_ok (Γ : List Ty) (a : Ty) (no : search Γ a = false) :
    check Γ a (canonical (formulas Γ a) (project (formulas Γ a) Γ) (trace Γ a)) = .ok () := by
  let u := formulas Γ a
  let r := project u Γ
  let table := trace Γ a
  have ru : r ∈ contexts u := project_world u Γ
  have rlt := root_inside ru
  have eq : coneWorld u r ((cone u r).idxOf r) rlt = (⟨r, ru⟩ : World u) :=
    Subtype.ext (List.getElem_idxOf rlt)
  have hc : ClosedUnderChildren u := fun {_ _} h => formulas_closed Γ a h
  obtain ⟨sound, closed⟩ := trace_correct Γ a
  have unique : u.Nodup := eraseDups_nodup _
  apply (check_ok Γ a (canonical u r table)).mpr
  refine ⟨canonical_frame unique ru hc sound closed, ?_, ?_⟩
  · intro t inΓ
    have inU : t ∈ u := input_mem (List.mem_cons_of_mem a inΓ)
    have member : t ∈ r := mem_project.mpr ⟨inU, inΓ⟩
    have found : Marked table (r, t) :=
      closed (state_mem ru inU) (Or.inl member)
    apply (cone_forces u r table t hc inU _ rlt).mpr
    rw [eq]
    exact (truth hc sound closed t inU ⟨r, ru⟩).mp found
  · intro forced
    have inU : a ∈ u := input_mem List.mem_cons_self
    have holds := (cone_forces u r table a hc inU _ rlt).mp forced
    rw [eq] at holds
    have yes : search Γ a = true := marked_iff.mpr ((truth hc sound closed a inU ⟨r, ru⟩).mpr holds)
    rw [no] at yes
    cases yes

/-- Every emitted model passes the independent check and respects the world bound. -/
theorem extract_valid (Γ : List Ty) (a : Ty) (m : Model) (h : extract Γ a = some m) :
    check Γ a m = .ok () ∧ m.size ≤ 2 ^ (formulas Γ a).length := by
  cases eq : search Γ a with
  | true => simp [extract, eq] at h
  | false =>
    have same : canonical (formulas Γ a) (project (formulas Γ a) Γ) (trace Γ a) = m :=
      by simpa [extract, eq] using h
    subst m
    refine ⟨canonical_ok Γ a eq, ?_⟩
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (contexts_length _))

/-- The negative certificate exists exactly on a failed finite proof search. -/
theorem extract_iff_search (Γ : List Ty) (a : Ty) :
    (∃ m, extract Γ a = some m) ↔ search Γ a = false := by
  cases eq : search Γ a <;> simp [extract, eq]
private def A : Ty := atom 0
private def B : Ty := atom 1
private def peirce : Ty := arr (arr (arr A B) A) A

private def one : Model := ⟨1, 0, [(0, 0)], []⟩
private def two : Model := ⟨2, 0, [(0, 0), (0, 1), (1, 1)], [(1, 0)]⟩

example : check [] A one = .ok () := rfl
example : check [] peirce two = .ok () := rfl
example : check [] peirce {two with edges := [(0, 0), (0, 1)]} = .error .reflexivity := rfl
example : check [] peirce {two with edges := [(0, 0), (1, 1)]} = .error .rootReach := rfl
example : check [] peirce {two with trueAtoms := [(0, 0)]} = .error .persistence := rfl
example : check [A] peirce two = .error .assumption := rfl
example : check [] (arr A A) two = .error .goal := rfl
example : check [] peirce {two with trueAtoms := [(2, 0)]} = .error .index := rfl
example : check [] peirce {two with edges := [(0, 0), (0, 1), (1, 0), (1, 1)]} =
    .error .antisymmetry := rfl

example : check [] A
    ⟨4, 0, [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)], []⟩ =
    .error .transitivity := rfl

end D5.S0.Rewriting.TypedSKCountermodel
