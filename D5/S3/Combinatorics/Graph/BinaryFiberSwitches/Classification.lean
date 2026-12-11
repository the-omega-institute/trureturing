/- GID: D5/S3/Combinatorics/Graph/BinaryFiberSwitches/Classification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/BinaryFiberSwitches/Classification
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Basic]
   utility: none
   digest: All binary fibers have rectangle paths exactly on chordal bipartite support. -/

import D5.S3.Combinatorics.Graph.BinaryFiberSwitches.ChordRefinement
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Strict supported four-switch connectivity and the induced-cycle obstruction
on tagged bipartite support graphs, with arbitrary finite labeled margins. -/

set_option autoImplicit false
namespace D5.S3.Combinatorics.Graph.BinaryFiberSwitches
open Transportation.SupportedBooleanCycles
universe u v
variable {U : Type u} {V : Type v}
noncomputable section

/-- The tagged bipartite support graph. Equal row and column labels retain
different tags, and allowed diagonal cells remain edges. -/
def supportGraph (E : U → V → Prop) : SimpleGraph (U ⊕ V) where
  Adj
    | .inl a, .inr b => E a b
    | .inr b, .inl a => E a b
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- The simple alternating cycle with k vertices in each tagged part. -/
def alternatingGraph (k : ℕ) : SimpleGraph (Fin k ⊕ Fin k) :=
  supportGraph (fun i j => j = i ∨ j = finRotate k i)

/-- Every tagged simple cycle of length 2k at least six fails to be induced.
The embedding is tested on every pair of vertices, including equal-part pairs. -/
def NoInducedLongCycles (E : U → V → Prop) : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (r : Fin k → U) (c : Fin k → V),
    Function.Injective r → Function.Injective c →
    ¬ ∀ x y : Fin k ⊕ Fin k,
      (supportGraph E).Adj (Sum.map r c x) (Sum.map r c y) ↔
        (alternatingGraph k).Adj x y

/-- Connectivity of every binary fiber with fixed individual labeled margins. -/
def AllFibersConnected [Fintype U] [Fintype V] (E : U → V → Prop) : Prop :=
  ∀ A B : Table U V, Supported E A → Supported E B → SameMargins A B →
    RectangleReach E A B

private theorem tagged_map_injective (w : Cycle U V) :
    Function.Injective (Sum.map w.row w.col) := by
  intro x y h
  cases x <;> cases y <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq] at h ⊢
  · exact w.row_injective h
  · exact w.col_injective h

private theorem native_graph_correspondence (E : U → V → Prop) (w : Cycle U V) :
    InducedCycle E w ↔
      (Function.Injective (Sum.map w.row w.col) ∧
        ∀ x y : Fin w.k ⊕ Fin w.k,
          (supportGraph E).Adj (Sum.map w.row w.col x) (Sum.map w.row w.col y) ↔
            (alternatingGraph w.k).Adj x y) := by
  constructor
  · intro h
    refine ⟨tagged_map_injective w,?_⟩
    intro x y
    cases x with
    | inl i =>
      cases y with
      | inl j => exact Iff.rfl
      | inr j => exact h i j
    | inr i =>
      cases y with
      | inl j => exact h j i
      | inr j => exact Iff.rfl
  · intro h i j
    exact h.2 (.inl i) (.inr j)

private theorem graph_criterion_iff (E : U → V → Prop) :
    NoInducedLongCycles E ↔ ChordalSupport E := by
  constructor
  · intro h w hk hi
    exact h w.k hk w.row w.col w.row_injective w.col_injective
      ((native_graph_correspondence E w).mp hi).2
  · intro h k hk r c hr hc hi
    let w : Cycle U V := ⟨k,by omega,r,c,hr,hc⟩
    apply h w hk
    exact (native_graph_correspondence E w).mpr ⟨tagged_map_injective w,hi⟩

private theorem supported_connected [Fintype U] [Fintype V]
    (E : U → V → Prop) (hc : ChordalSupport E) (A B : Table U V)
    (ha : Supported E A) (hb : Supported E B) (hm : SameMargins A B) :
    RectangleReach E A B := by
  obtain ⟨n,hchain,hbound⟩ := bounded_conformal_chain E A B ha hb hm
  clear hbound
  clear ha hm
  induction hchain with
  | done hs => exact Relation.ReflTransGen.refl
  | @step M N n k hs hm move correcting tail ih =>
    obtain ⟨w,_,p,hw,hp,rfl⟩ := move
    have hal : Alternating w M p := fun i => ⟨(hp i).1,(hp i).2.2.1⟩
    exact (cycle_refines E hc w M p hw hal hs).trans ih

private theorem rotate_not_fixed (w : Cycle U V) (i : Fin w.k) : finRotate w.k i ≠ i := by
  haveI := i.neZero
  intro he
  have hr := finRotate_apply i
  have hh : i + 1 = i + 0 := by simpa only [hr, add_zero] using he
  have hone : (1 : Fin w.k) = 0 := add_left_cancel hh
  have hv := congrArg Fin.val hone
  have hk : 1 < w.k := by have := w.minimum; omega
  simpa [Fin.val_one, Nat.mod_eq_of_lt hk] using hv

private theorem rotate_value {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [coe_finRotate]
  split_ifs <;> simp_all only [Fin.ext_iff, Fin.val_last] <;> omega

private theorem rotate_no_two_cycle (w : Cycle U V) (hk : 3 ≤ w.k)
    (i j : Fin w.k) (hi : j = finRotate w.k i) (hj : i = finRotate w.k j) : False := by
  have h1 := congrArg Fin.val hi
  have h2 := congrArg Fin.val hj
  rw [rotate_value (by omega)] at h1 h2
  split_ifs at h1 h2 <;> have := i.isLt <;> have := j.isLt <;> omega

private theorem induced_cycle_obstruction [Fintype U] [Fintype V]
    (E : U → V → Prop) (w : Cycle U V) (hk : 3 ≤ w.k) (hi : InducedCycle E w) :
    ∃ A B : Table U V, Supported E A ∧ Supported E B ∧ SameMargins A B ∧
      ¬ RectangleReach E A B := by
  classical
  let A : Table U V := fun a b => decide ((a,b) ∈ red w)
  let B : Table U V := flip w A
  have ha : Supported E A := by
    intro a b h
    have hx : (a,b) ∈ red w := by simpa only [A, decide_eq_true_eq] using h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx
    cases he
    exact (hi i i).mpr (Or.inl rfl)
  have hred (i : Fin w.k) : A (w.row i) (w.col i) = true := by
    simp only [A, decide_eq_true_eq, mem_red_row]
  have hblue (i : Fin w.k) : A (w.row i) (w.col (finRotate w.k i)) = false := by
    simp only [A, decide_eq_false_iff_not, mem_red_row]
    intro he
    exact rotate_not_fixed w i (w.col_injective he)
  have hbred (i : Fin w.k) : B (w.row i) (w.col i) = false := by
    have hm : (w.row i,w.col i) ∈ cells w :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simp only [B, Transportation.SupportedBooleanCycles.flip, hm, ↓reduceIte, hred, Bool.not_true]
  have hbblue (i : Fin w.k) : B (w.row i) (w.col (finRotate w.k i)) = true := by
    have hm : (w.row i,w.col (finRotate w.k i)) ∈ cells w :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simp only [B, Transportation.SupportedBooleanCycles.flip, hm, ↓reduceIte, hblue, Bool.not_false]
  have hb : Supported E B := by
    intro a b h
    by_cases hx : (a,b) ∈ cells w
    · rcases Finset.mem_union.mp hx with hx | hx <;>
        obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx <;> cases he
      · exact (hi i i).mpr (Or.inl rfl)
      · exact (hi i (finRotate w.k i)).mpr (Or.inr rfl)
    · exact ha a b (by simpa only [B, Transportation.SupportedBooleanCycles.flip,
        hx, ↓reduceIte] using h)
  have hm' := flip_margins w A B (fun i => ⟨hred i,hbred i,hblue i,hbblue i⟩)
  have hm : SameMargins A B := ⟨fun a => (hm'.1 a).symm,fun b => (hm'.2 b).symm⟩
  have no_rectangle (r s : U) (c d : V) (hrs : r ≠ s)
      (hac : A r c = true) (hsd : A s d = true)
      (herd : E r d) (hesc : E s c) : False := by
    have hx : (r,c) ∈ red w := by simpa only [A, decide_eq_true_eq] using hac
    have hy : (s,d) ∈ red w := by simpa only [A, decide_eq_true_eq] using hsd
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,hf⟩ := Finset.mem_image.mp hy
    cases he
    cases hf
    have hij : i ≠ j := by intro h; exact hrs (congrArg w.row h)
    have hji : j = finRotate w.k i := ((hi i j).mp herd).resolve_left (Ne.symm hij)
    have hij' : i = finRotate w.k j := ((hi j i).mp hesc).resolve_left hij
    exact rotate_no_two_cycle w hk i j hji hij'
  have nostep : ∀ N, ¬ RectangleStep E A N := by
    intro N h
    obtain ⟨q,hq,p,hallow,hpat,hflip⟩ := h
    let z : Fin q.k := ⟨0,by omega⟩
    let o : Fin q.k := ⟨1,by omega⟩
    have hrot0 : finRotate q.k z = o := by
      apply Fin.ext
      have h := rotate_value (by omega : 0 < q.k) z
      simp only [z, o, Fin.val_mk] at h ⊢
      split_ifs at h <;> omega
    have hrot1 : finRotate q.k o = z := by
      apply Fin.ext
      have h := rotate_value (by omega : 0 < q.k) o
      simp only [z, o, Fin.val_mk] at h ⊢
      split_ifs at h <;> omega
    have hrows : q.row z ≠ q.row o := by
      intro hh
      have he := congrArg Fin.val (q.row_injective hh)
      change 0 = 1 at he
      omega
    cases p with
    | true =>
      exact no_rectangle (q.row z) (q.row o) (q.col z) (q.col o) hrows
        (hpat z).1 (hpat o).1 (by simpa only [hrot0] using (hallow z).2)
        (by simpa only [hrot1] using (hallow o).2)
    | false =>
      exact no_rectangle (q.row z) (q.row o) (q.col o) (q.col z) hrows
        (by simpa only [hrot0, Bool.not_false] using (hpat z).2.2.1)
        (by simpa only [hrot1, Bool.not_false] using (hpat o).2.2.1)
        (hallow z).1 (hallow o).1
  refine ⟨A,B,ha,hb,hm,?_⟩
  intro h
  rcases h.cases_head with he | ⟨N,hs,_⟩
  · let z : Fin w.k := ⟨0,by omega⟩
    have hh := congrFun (congrFun he (w.row z)) (w.col z)
    rw [hred, hbred] at hh
    contradiction
  · exact nostep N hs.1

/-- Every binary fiber is connected by strict legal rectangles exactly when
the tagged support graph has no induced simple cycle of length at least six. -/
theorem binary_fibers_connected_iff [Fintype U] [Fintype V] (E : U → V → Prop) :
    AllFibersConnected E ↔ NoInducedLongCycles E := by
  rw [graph_criterion_iff]
  constructor
  · intro h w hk hi
    obtain ⟨A,B,ha,hb,hm,hn⟩ := induced_cycle_obstruction E w hk hi
    exact hn (h A B ha hb hm)
  · intro hc A B ha hb hm
    exact supported_connected E hc A B ha hb hm

#print axioms binary_fibers_connected_iff
end
end D5.S3.Combinatorics.Graph.BinaryFiberSwitches
