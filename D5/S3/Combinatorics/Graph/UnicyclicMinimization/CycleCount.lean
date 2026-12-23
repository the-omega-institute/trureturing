/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/CycleCount
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Enumerates connected cycle supports by intervals and evaluates their scores. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.ConstructionParameters
import Mathlib.Algebra.Group.Fin.Basic

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

variable {m : ℕ}

private abbrev C (m : ℕ) := Fin (m + 3)

private def translate (a : C m) : cycleGraph (m + 3) ≃g cycleGraph (m + 3) where
  toEquiv := Equiv.addRight a
  map_rel_iff' := by
    intro x y
    change (cycleGraph (m + 3)).Adj (x + a) (y + a) ↔ _
    simp [cycleGraph_adj, add_sub_add_right_eq_sub]

private theorem translate_connected (a : C m) (S : Set (C m)) :
    ((cycleGraph (m + 3)).induce {v | v - a ∈ S}).Connected ↔
      ((cycleGraph (m + 3)).induce S).Connected := by
  let e : (cycleGraph (m + 3)).induce S ≃g
        (cycleGraph (m + 3)).induce {v | v - a ∈ S} :=
    { toEquiv :=
        { toFun v := ⟨v.val + a, by simpa only [Set.mem_ofPred_eq, add_sub_cancel_right] using v.property⟩
          invFun v := ⟨v.val - a, v.property⟩
          left_inv v := Subtype.ext (add_sub_cancel_right _ _)
          right_inv v := Subtype.ext (sub_add_cancel _ _) }
      map_rel_iff' := fun {x y} => (translate a).map_rel_iff }
  exact e.connected_iff.symm

private theorem adj_iff_path_of_ne_last {u v : C m}
    (hu : u ≠ Fin.last (m + 2)) (hv : v ≠ Fin.last (m + 2)) :
    (cycleGraph (m + 3)).Adj u v ↔ (pathGraph (m + 3)).Adj u v := by
  refine ⟨fun h => ?_, fun h => pathGraph_le_cycleGraph h⟩
  rw [cycleGraph_adj', pathGraph_adj] at *
  have aux (a b : C m) (hb : b ≠ Fin.last (m + 2))
      (hd : (a - b).val = 1) : b.val + 1 = a.val := by
    have hbv : b.val < m + 2 := by
      have := b.isLt
      have : b.val ≠ m + 2 := fun he => hb (Fin.ext he)
      omega
    by_cases hab : b ≤ a
    · rw [Fin.coe_sub_iff_le.mpr hab] at hd
      omega
    · have hlt := Fin.lt_def.mp (lt_of_not_ge hab)
      have hwrap : m + 3 - b.val + a.val < m + 3 := by omega
      rw [Fin.val_sub, Nat.mod_eq_of_lt hwrap] at hd
      omega
  exact h.elim (fun h => Or.inr (aux u v hv h)) (fun h => Or.inl (aux v u hu h))

private theorem path_walk_mem {S : Set (C m)} {u v : S}
    (w : ((pathGraph (m + 3)).induce S).Walk u v) {z : C m}
    (hu : u.val ≤ z) (hv : z ≤ v.val) : z ∈ S := by
  induction w with
  | nil =>
    have hz := le_antisymm hv hu
    exact hz ▸ ‹S›.property
  | @cons u u' v h w ih =>
    by_cases hz : u'.val ≤ z
    · exact ih hz hv
    · have hu' : u.val.val ≤ z.val := hu
      have hlt : z.val < u'.val.val := Fin.lt_def.mp (lt_of_not_ge hz)
      have hadj := pathGraph_adj.mp (show (pathGraph (m + 3)).Adj u.val u'.val from h)
      have he : z = u.val := Fin.ext (by rcases hadj with h' | h' <;> omega)
      exact he ▸ u.property

private theorem prefix_connected (b : C m) :
    ((cycleGraph (m + 3)).induce (Set.Iic b)).Connected := by
  let first : Set.Iic b := ⟨0, Fin.zero_le _⟩
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨first, ?_⟩
  have reach (j : ℕ) (v : Set.Iic b) (hv : v.val.val = j) :
      ((cycleGraph (m + 3)).induce (Set.Iic b)).Reachable first v := by
    induction j generalizing v with
    | zero =>
      have h : v = first := Subtype.ext (Fin.ext hv)
      exact h ▸ Reachable.rfl
    | succ j ih =>
      let u : C m := ⟨j, by have := v.val.isLt; omega⟩
      have hu : u ≤ b := le_trans (Fin.le_def.mpr (by change j ≤ v.val.val; omega)) v.property
      refine (ih ⟨u, hu⟩ rfl).trans (Adj.reachable ?_)
      change (cycleGraph (m + 3)).Adj u v.val
      exact pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl hv.symm))
  intro v
  exact reach _ v rfl

/-- A connected support missing the last vertex and containing zero is a prefix. -/
private theorem eq_prefix {s : Finset (C m)}
    (h : ((cycleGraph (m + 3)).induce (s : Set (C m))).Connected)
    (hzero : 0 ∈ s) (hlast : Fin.last (m + 2) ∉ s) :
    ∃ b : Fin (m + 2), s = Iic (Fin.castSucc b) := by
  have hne : s.Nonempty := ⟨_, hzero⟩
  let b := s.max' hne
  have hb : b ∈ s := max'_mem _ _
  have hb' : b.val < m + 2 := by
    have hneq : b ≠ Fin.last (m + 2) := fun he => hlast (he ▸ hb)
    have hv : b.val ≠ m + 2 := fun he => hneq (Fin.ext he)
    have := b.isLt
    omega
  refine ⟨⟨b.val, hb'⟩, ?_⟩
  have he : ((cycleGraph (m + 3)).induce (s : Set (C m))) =
      ((pathGraph (m + 3)).induce (s : Set (C m))) := by
    ext u v
    apply adj_iff_path_of_ne_last
    · intro hu
      exact hlast (hu ▸ u.property)
    · intro hv
      exact hlast (hv ▸ v.property)
  rw [he] at h
  ext z
  rw [mem_Iic]
  change z ∈ s ↔ z ≤ b
  refine ⟨fun hz => le_max' _ _ hz, fun hz => ?_⟩
  obtain ⟨w⟩ := h.preconnected ⟨0, hzero⟩ ⟨b, hb⟩
  exact path_walk_mem w (Fin.zero_le z) hz

/-- The proper cyclic interval starting at `a` with `b + 1` vertices. -/
def cyclicInterval (a : Fin (m + 3)) (b : Fin (m + 2)) : Finset (Fin (m + 3)) :=
  univ.filter fun v => (v - a).val ≤ b.val

@[simp] theorem mem_cyclicInterval {a v : Fin (m + 3)} {b : Fin (m + 2)} :
    v ∈ cyclicInterval a b ↔ (v - a).val ≤ b.val := by
  simp [cyclicInterval]

private theorem cyclicInterval_connected (a : C m) (b : Fin (m + 2)) :
    ((cycleGraph (m + 3)).induce (cyclicInterval a b : Set (C m))).Connected := by
  have he : (cyclicInterval a b : Set (C m)) = {v | v - a ∈ Set.Iic (Fin.castSucc b)} := by
    ext v
    simp [Fin.le_def]
  rw [he, translate_connected]
  exact prefix_connected (Fin.castSucc b)

private theorem pred_eq_last (m : ℕ) : (-1 : C m) = Fin.last (m + 2) := by
  apply Fin.ext
  rw [show (-1 : C m) = 0 - 1 by simp, Fin.val_sub]
  change (m + 2) % (m + 3) = m + 2
  exact Nat.mod_eq_of_lt (by omega)

private theorem start_iff {a v : C m} {b : Fin (m + 2)} :
    v ∈ cyclicInterval a b ∧ v - 1 ∉ cyclicInterval a b ↔ v = a := by
  simp only [mem_cyclicInterval, not_le]
  have hsub : v - 1 - a = (v - a) - 1 := by rw [← sub_add_eq_sub_sub, add_comm 1 a, sub_add_eq_sub_sub]
  rw [hsub]
  constructor
  · rintro ⟨hv, hprev⟩
    by_contra h
    have hpos : (0 : C m) < v - a := by
      exact Fin.pos_iff_ne_zero.mpr (sub_ne_zero.mpr h)
    have hone : (1 : C m) ≤ v - a := hpos
    rw [Fin.coe_sub_iff_le.mpr hone] at hprev
    have hval : (1 : C m).val = 1 := rfl
    omega
  · rintro rfl
    simp only [sub_self, Fin.val_zero, Nat.zero_le, true_and, zero_sub, pred_eq_last,
      Fin.val_last]
    exact b.isLt

open Fin.NatCast in
private theorem exists_start {s : Finset (C m)} (hne : s.Nonempty) (hproper : s ≠ univ) :
    ∃ a ∈ s, a - 1 ∉ s := by
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := hne
  have reach (i : ℕ) : a - (i : C m) ∈ s := by
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      have hstep : a - (i.succ : C m) = (a - (i : C m)) - 1 := by
        rw [Nat.cast_succ, sub_add_eq_sub_sub]
      rw [hstep]
      exact h _ ih
  apply hproper
  apply eq_univ_of_forall
  intro v
  simpa using reach (a - v).val

private theorem exists_cyclicInterval {s : Finset (C m)}
    (h : ((cycleGraph (m + 3)).induce (s : Set (C m))).Connected)
    (hs : s ≠ univ) : ∃ (a : C m) (b : Fin (m + 2)), cyclicInterval a b = s := by
  obtain ⟨⟨v, hv⟩⟩ := h.nonempty
  obtain ⟨a, ha, hap⟩ := exists_start ⟨v, hv⟩ hs
  let t : Finset (C m) := univ.filter fun v => v + a ∈ s
  have ht : (t : Set (C m)) = {v | v - (-a) ∈ (s : Set (C m))} := by
    ext v
    simp [t]
  have hconn := (translate_connected (-a) (s : Set (C m))).mpr h
  rw [← ht] at hconn
  have ht0 : 0 ∈ t := by simp [t, ha]
  have htl : Fin.last (m + 2) ∉ t := by
    simpa [t, ← pred_eq_last, sub_eq_add_neg, add_comm] using hap
  obtain ⟨b, hb⟩ := eq_prefix hconn ht0 htl
  refine ⟨a, b, ?_⟩
  ext v
  have he : (v - a) ∈ t ↔ v ∈ s := by simp [t]
  rw [hb, mem_Iic, Fin.le_def] at he
  exact mem_cyclicInterval.trans he

private theorem cyclicInterval_injective :
    Function.Injective (fun ab : C m × Fin (m + 2) => cyclicInterval ab.1 ab.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  change cyclicInterval a b = cyclicInterval a' b' at h
  have ha : a = a' := by
    have hh := (start_iff (a := a) (v := a) (b := b)).mpr rfl
    rw [h] at hh
    exact start_iff.mp hh
  subst a'
  have le_of_eq (x y : Fin (m + 2)) (hx : cyclicInterval a x = cyclicInterval a y) :
      x.val ≤ y.val := by
    have hmem : Fin.castSucc x + a ∈ cyclicInterval a x := by simp
    rw [hx] at hmem
    simpa using hmem
  have hb : b = b' := Fin.ext (le_antisymm (le_of_eq _ _ h) (le_of_eq _ _ h.symm))
  subst b'
  rfl

/-- The full cycle and the proper cyclic intervals, enumerated by their
starting vertex and length. -/
def cyclicSupports (m : ℕ) : Finset (Finset (Fin (m + 3))) :=
  insert univ ((univ : Finset (Fin (m + 3) × Fin (m + 2))).image
    (fun ab => cyclicInterval ab.1 ab.2))

/-- The interval enumeration gives exactly the connected cycle supports. -/
theorem connectedSupports_eq_cyclicSupports (m : ℕ) :
    connectedSupports m = cyclicSupports m := by
  ext s
  simp only [cyclicSupports, mem_connectedSupports, mem_insert, mem_image, mem_univ, true_and]
  constructor
  · intro hs
    by_cases he : s = univ
    · exact Or.inl he
    · obtain ⟨a, b, h⟩ := exists_cyclicInterval hs he
      exact Or.inr ⟨(a, b), h⟩
  · rintro (rfl | ⟨⟨a, b⟩, rfl⟩)
    · rw [show ((univ : Finset (C m)) : Set (C m)) = Set.univ by ext; simp]
      exact ((cycleGraph (m + 3)).induceUnivIso.connected_iff).mpr connected_cycleGraph_add_one
    · exact cyclicInterval_connected a b

/-- A bare cycle on `m + 3` vertices has one support for each start
and each proper positive interval length, and one full-cycle support. -/
theorem connectedSetCount_cycle (m : ℕ) :
    connectedSetCount (cycleGraph (m + 3)) = (m + 3) * (m + 2) + 1 := by
  have hfull : (univ : Finset (C m)) ∉
      (univ : Finset (C m × Fin (m + 2))).image (fun ab => cyclicInterval ab.1 ab.2) := by
    rintro h
    obtain ⟨⟨a, b⟩, _, he⟩ := mem_image.mp h
    have hn := (start_iff (a := a) (v := a) (b := b)).mpr rfl
    change cyclicInterval a b = univ at he
    exact hn.2 (he ▸ mem_univ _)
  rw [← weighted_one]
  simp [weighted, cycle_supports, connectedSupports_eq_cyclicSupports, cyclicSupports, hfull,
    card_image_of_injective _ cyclicInterval_injective, Nat.add_comm]

/-- Feasibility and score of the zero-cut construction. -/
theorem bareCycle_attains (m : ℕ) :
    (cycleGraph (m + 3)).Connected ∧ Nat.card (cycleGraph (m + 3)).edgeSet = m + 3 ∧
      Nat.card (Fin (m + 3)) = m + 3 ∧ cutCount (cycleGraph (m + 3)) = 0 ∧
      connectedSetCount (cycleGraph (m + 3)) = (m + 3) * (m + 2) + 1 := by
  refine ⟨connected_cycleGraph_add_one, edgeCount_cycle m, Nat.card_fin _, ?_,
    connectedSetCount_cycle m⟩
  change Nat.card {v // IsCut (cycleGraph (m + 3)) v} = _
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun v => cycle_not_cut m v v.property⟩

/-- Compute the construction score by ranging over cyclic intervals. -/
def Pattern.intervalScore {m : ℕ} (p : Pattern m) (c : ℕ) : ℕ :=
  let x := c - p.activeCount
  let P := ∑ s ∈ (cyclicSupports m).filter (fun s => 0 ∉ s), ∏ i ∈ s, 2 ^ p.atRoot i
  let A := 2 ^ p.rootLeaves *
    ∑ s ∈ (cyclicSupports m).filter (fun s => 0 ∈ s), ∏ i ∈ s.erase 0, 2 ^ p.atRoot i
  let B := p.factorB
  p.leafCount + P + x.choose 2 + (A + B) * x + A * B

theorem Pattern.intervalScore_eq_score {m : ℕ} (p : Pattern m) (c : ℕ) :
    p.intervalScore c = p.score c := by
  simp only [intervalScore, score, avoiding, factorA, containing, connectedSupports_eq_cyclicSupports]

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
