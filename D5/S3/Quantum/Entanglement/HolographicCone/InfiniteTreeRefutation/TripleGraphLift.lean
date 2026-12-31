/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/TripleGraphLift
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/TripleGraphLift
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: The exact finite weighted graph realization of three-leaf splitting. -/

module

public import D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.ColorProfiles

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CutTheory
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.ColorProfiles
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Coarsening

/-! The exact finite weighted graph realization of three-leaf splitting. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

public section

@[expose] def joinedSide {a b : ℕ} (A : Finset (Fin a)) (B : Finset (Fin b)) :
    Finset (Fin (a + b)) := A.image (Fin.castAdd b) ∪ B.image (Fin.natAdd a)

@[simp] theorem joinedSide_old {a b : ℕ} (A : Finset (Fin a)) (B : Finset (Fin b))
    (i : Fin a) : Fin.castAdd b i ∈ joinedSide A B ↔ i ∈ A := by
  simp only [joinedSide, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨j, hj, he⟩ | ⟨j, _, he⟩)
    · have hh : j = i := Fin.ext (congrArg (fun z : Fin (a + b) => z.val) he)
      simpa [hh] using hj
    · have := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
  · intro h
    exact Or.inl ⟨i, h, rfl⟩

@[simp] theorem joinedSide_new {a b : ℕ} (A : Finset (Fin a)) (B : Finset (Fin b))
    (i : Fin b) : Fin.natAdd a i ∈ joinedSide A B ↔ i ∈ B := by
  simp only [joinedSide, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (⟨j, _, he⟩ | ⟨j, hj, he⟩)
    · have := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · have hh : j = i := Fin.ext (Nat.add_left_cancel
        (congrArg (fun z : Fin (a + b) => z.val) he))
      simpa [hh] using hj
  · intro h
    exact Or.inr ⟨i, h, rfl⟩

def oldSplitColor {N : ℕ} (p : Fin (N + 1)) : Option (Fin (N + 3)) :=
  Fin.lastCases none (fun i => some (Fin.castAdd 3 i)) p

@[simp] theorem oldSplitColor_last (N : ℕ) :
    oldSplitColor (Fin.last N) = none := by simp [oldSplitColor]

@[simp] theorem oldSplitColor_castSucc {N : ℕ} (p : Fin N) :
    oldSplitColor p.castSucc = some (Fin.castAdd 3 p) := by simp [oldSplitColor]

noncomputable def splitWeight {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (w : ℝ) : Fin (G.numVerts + 3) → Fin (G.numVerts + 3) → ℝ :=
  Fin.addCases
    (fun u => Fin.addCases (G.w u) (fun _ => if u = vp then w else 0))
    (fun _ => Fin.addCases (fun v => if v = vp then w else 0) (fun _ => 0))

@[expose] noncomputable def tripleSplitGraph {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (_hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) : GraphModel (N + 2) where
  numVerts := G.numVerts + 3
  w := splitWeight G vp (entropy G {Fin.last N})
  nonneg u v := by
    refine Fin.addCases (fun u => ?_) (fun u => ?_) u <;>
      refine Fin.addCases (fun v => ?_) (fun v => ?_) v
    · simpa [splitWeight] using G.nonneg u v
    · simp only [splitWeight, Fin.addCases_left, Fin.addCases_right]
      split_ifs <;> first | exact le_of_lt hw | exact le_rfl
    · simp only [splitWeight, Fin.addCases_left, Fin.addCases_right]
      split_ifs <;> first | exact le_of_lt hw | exact le_rfl
    · simp [splitWeight]
  symm u v := by
    refine Fin.addCases (fun u => ?_) (fun u => ?_) u <;>
      refine Fin.addCases (fun v => ?_) (fun v => ?_) v
    · simpa [splitWeight] using G.symm u v
    all_goals simp [splitWeight]
  diag u := by
    refine Fin.addCases (fun u => ?_) (fun u => ?_) u
    · simpa [splitWeight] using G.diag u
    · simp [splitWeight]
  label := Fin.addCases (fun v => (G.label v).bind oldSplitColor)
    (fun j => some (Fin.natAdd N j))
  appears p := by
    refine Fin.addCases (m := N) (n := 3) (fun p => ?_) (fun p => ?_) p
    · obtain ⟨v, hv⟩ := G.appears p.castSucc
      exact ⟨Fin.castAdd 3 v, by simp [hv]⟩
    · exact ⟨Fin.natAdd G.numVerts p, by simp⟩

@[simp] theorem splitWeight_old {N : ℕ} (G : GraphModel N) (vp u v : Fin G.numVerts)
    (w : ℝ) : splitWeight G vp w (Fin.castAdd 3 u) (Fin.castAdd 3 v) = G.w u v := by
  simp [splitWeight]

@[simp] theorem splitWeight_out {N : ℕ} (G : GraphModel N) (vp u : Fin G.numVerts)
    (w : ℝ) (j : Fin 3) :
    splitWeight G vp w (Fin.castAdd 3 u) (Fin.natAdd G.numVerts j) =
      if u = vp then w else 0 := by simp [splitWeight]

@[simp] theorem splitWeight_in {N : ℕ} (G : GraphModel N) (vp u : Fin G.numVerts)
    (w : ℝ) (j : Fin 3) :
    splitWeight G vp w (Fin.natAdd G.numVerts j) (Fin.castAdd 3 u) =
      if u = vp then w else 0 := by simp [splitWeight]

@[simp] theorem splitWeight_leaves {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (w : ℝ) (i j : Fin 3) :
    splitWeight G vp w (Fin.natAdd G.numVerts i) (Fin.natAdd G.numVerts j) = 0 := by
  simp [splitWeight]

theorem split_leaf_weight {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) (j : Fin 3) (v : Fin (G.numVerts + 3)) :
    (tripleSplitGraph G vp hu hw).w (Fin.natAdd G.numVerts j) v =
      if v = Fin.castAdd 3 vp then entropy G {Fin.last N} else 0 := by
  refine Fin.addCases (fun v => ?_) (fun v => ?_) v
  · simp [tripleSplitGraph, splitWeight, Fin.ext_iff]
  · have he : Fin.natAdd G.numVerts v ≠ Fin.castAdd 3 vp := by
      intro he
      have := congrArg Fin.val he
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp [tripleSplitGraph, splitWeight, he]

theorem tripleSplitGraph_old_weight {N : ℕ} (G : GraphModel N) (vp u v : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) :
    (tripleSplitGraph G vp hu hw).w (Fin.castAdd 3 u) (Fin.castAdd 3 v) = G.w u v :=
  splitWeight_old G vp u v _

theorem tripleSplitGraph_old_port_bulk {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) :
    (tripleSplitGraph G vp hu hw).label (Fin.castAdd 3 vp) = none := by
  simp [tripleSplitGraph, (hu vp).mpr rfl]

private theorem oldSplitColor_ne_last {N : ℕ} (q : Fin (N + 1)) :
    oldSplitColor q ≠ some (Fin.last (N + 2)) := by
  refine Fin.lastCases ?_ (fun q => ?_) q
  · simp
  · simp only [oldSplitColor_castSucc, ne_eq, Option.some.injEq]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_last] at this
    omega

theorem tripleSplitGraph_unique_last {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) (v : Fin (G.numVerts + 3)) :
    (tripleSplitGraph G vp hu hw).label v = some (Fin.last (N + 2)) ↔
      v = Fin.natAdd G.numVerts (2 : Fin 3) := by
  refine Fin.addCases (fun v => ?_) (fun v => ?_) v
  · have he : Fin.castAdd 3 v ≠ Fin.natAdd G.numVerts (2 : Fin 3) := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    simp only [tripleSplitGraph, Fin.addCases_left, he, iff_false]
    cases h : G.label v with
    | none => simp
    | some q => simpa using oldSplitColor_ne_last q
  · simp [tripleSplitGraph, Fin.ext_iff]

theorem split_cutCost {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) (C : Finset (Fin G.numVerts))
    (B : Finset (Fin 3)) :
    cutCost (tripleSplitGraph G vp hu hw) (joinedSide C B) = cutCost G C +
      (if vp ∈ C then (3 - B.card : ℕ) else B.card) * entropy G {Fin.last N} := by
  classical
  let w := entropy G {Fin.last N}
  have hsym (a b : Bool) : gap a b = gap b a := by cases a <;> cases b <;> rfl
  have cross : (∑ u : Fin G.numVerts, ∑ j : Fin 3,
      (if u = vp then w else 0) * gap (decide (u ∈ C)) (decide (j ∈ B))) =
      ∑ j : Fin 3, w * gap (decide (vp ∈ C)) (decide (j ∈ B)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ite_mul, zero_mul]
    simp
  have count : (∑ j : Fin 3, w * gap (decide (vp ∈ C)) (decide (j ∈ B))) =
      (if vp ∈ C then (3 - B.card : ℕ) else B.card) * w := by
    by_cases h : vp ∈ C
    · simp only [h, decide_true, gap]
      have he : (fun j : Fin 3 => w * if true = decide (j ∈ B) then 0 else 1) =
          fun j => if j ∈ Bᶜ then w else 0 := by
        funext j
        by_cases hj : j ∈ B <;> simp [hj]
      rw [he, ← Finset.sum_filter]
      have hf : (Finset.univ.filter fun j : Fin 3 => j ∈ Bᶜ) = Bᶜ := by ext; simp
      rw [hf]
      simp [Finset.card_compl]
    · simp only [h, decide_false, gap]
      have he : (fun j : Fin 3 => w * if false = decide (j ∈ B) then 0 else 1) =
          fun j => if j ∈ B then w else 0 := by
        funext j
        by_cases hj : j ∈ B <;> simp [hj]
      rw [he, ← Finset.sum_filter]
      simp
  have hl := cut_double (G := tripleSplitGraph G vp hu hw) (joinedSide C B)
  have ho := cut_double (G := G) C
  change (∑ u : Fin (G.numVerts + 3), ∑ v : Fin (G.numVerts + 3),
    splitWeight G vp w u v * gap (decide (u ∈ joinedSide C B))
      (decide (v ∈ joinedSide C B))) =
      2 * cutCost (tripleSplitGraph G vp hu hw) (joinedSide C B) at hl
  simp only [Fin.sum_univ_add, Finset.sum_add_distrib,
    splitWeight_old, splitWeight_out, splitWeight_in, splitWeight_leaves,
    joinedSide_old, joinedSide_new, zero_mul, Finset.sum_const_zero] at hl
  have reverse : (∑ j : Fin 3, ∑ u : Fin G.numVerts,
      (if u = vp then w else 0) * gap (decide (j ∈ B)) (decide (u ∈ C))) =
      ∑ j : Fin 3, w * gap (decide (vp ∈ C)) (decide (j ∈ B)) := by
    simp_rw [hsym (decide (_ ∈ B)), ite_mul, zero_mul]
    simp
  change _ + _ + (_ + 0) = _ at hl
  change (∑ u : Fin G.numVerts, ∑ v : Fin G.numVerts,
    G.w u v * gap (decide (u ∈ C)) (decide (v ∈ C))) = _ at ho
  rw [ho, cross, reverse, count] at hl
  dsimp [w] at hl
  linarith only [hl]

end

theorem split_feasible {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) (A : Finset (Fin N))
    (B : Finset (Fin 3)) (C : Finset (Fin G.numVerts)) :
    cutFeasible (tripleSplitGraph G vp hu hw) (newCoalition N A B) (joinedSide C B) ↔
      cutFeasible G (oldCoalition N A (decide (vp ∈ C))) C := by
  constructor
  · intro h v p hp
    refine Fin.lastCases ?_ (fun p => ?_) p hp
    · intro hp
      have he := (hu v).mp hp
      subst v
      simp
    · intro hp
      have hv : (tripleSplitGraph G vp hu hw).label (Fin.castAdd 3 v) =
          some (Fin.castAdd 3 p) := by simp [tripleSplitGraph, hp]
      exact (joinedSide_old C B v).symm.trans ((h _ _ hv).trans
        ((mem_colorJoin_left A B p).trans (mem_old_left N A _ p).symm))
  · intro h v p hp
    revert p
    refine Fin.addCases (fun v => ?_) (fun j => ?_) v
    · intro p hp
      simp only [tripleSplitGraph, Fin.addCases_left] at hp
      cases he : G.label v with
      | none => simp [he] at hp
      | some q =>
        simp only [he, Option.bind_some] at hp
        revert he hp
        refine Fin.lastCases ?_ (fun q => ?_) q
        · intro _ hp
          simp at hp
        · intro he hp
          have hp' : Fin.castAdd 3 q = p := by simpa using hp
          subst p
          exact (joinedSide_old C B v).trans ((h v q.castSucc he).trans
            ((mem_old_left N A _ q).trans (mem_colorJoin_left A B q).symm))
    · intro p hp
      have hp' : Fin.natAdd N j = p := by simpa [tripleSplitGraph] using hp
      subst p
      exact (joinedSide_new C B j).trans (mem_colorJoin_right A B j).symm

theorem feasible_split_side {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) (A : Finset (Fin N)) (B : Finset (Fin 3))
    (D : Finset (Fin (G.numVerts + 3)))
    (hD : cutFeasible (tripleSplitGraph G vp hu hw) (newCoalition N A B) D) :
    ∃ C, D = joinedSide C B := by
  refine ⟨Finset.univ.filter (fun v => Fin.castAdd 3 v ∈ D), ?_⟩
  ext v
  refine Fin.addCases (fun v => ?_) (fun j => ?_) v
  · simp
  · have hj : (tripleSplitGraph G vp hu hw).label (Fin.natAdd G.numVerts j) =
        some (Fin.natAdd N j) := by simp [tripleSplitGraph]
    rw [joinedSide_new]
    exact (hD _ _ hj).trans (mem_colorJoin_right A B j)

public theorem entropy_tripleSplitGraph {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) (A : Finset (Fin N)) (B : Finset (Fin 3)) :
    entropy (tripleSplitGraph G vp hu hw) (newCoalition N A B) =
      min (entropy G (oldCoalition N A false) + B.card * entropy G {Fin.last N})
        (entropy G (oldCoalition N A true) + (3 - B.card : ℕ) * entropy G {Fin.last N}) := by
  have upper (b : Bool) :
      entropy (tripleSplitGraph G vp hu hw) (newCoalition N A B) ≤
        entropy G (oldCoalition N A b) +
          (if b then (3 - B.card : ℕ) else B.card) * entropy G {Fin.last N} := by
    obtain ⟨C, hC, he⟩ := exists_min (G := G) (oldCoalition N A b)
    have hv : vp ∈ C ↔ b = true := by
      simpa using hC vp (Fin.last N) ((hu vp).mpr rfl)
    have hb : decide (vp ∈ C) = b := by cases b <;> simp_all
    have hf := (split_feasible G vp hu hw A B C).mpr (by simpa [hb] using hC)
    have hc := entropy_le hf
    rw [split_cutCost, he] at hc
    cases b <;> simpa [hv] using hc
  apply le_antisymm (le_min (upper false) (upper true))
  obtain ⟨D, hD, he⟩ := exists_min (G := tripleSplitGraph G vp hu hw) (newCoalition N A B)
  obtain ⟨C, rfl⟩ := feasible_split_side G vp hu hw A B D hD
  have hc := entropy_le ((split_feasible G vp hu hw A B C).mp hD)
  rw [← he, split_cutCost]
  by_cases hv : vp ∈ C
  · have hb : decide (vp ∈ C) = true := by simp [hv]
    rw [hb] at hc
    rw [ite_eq_left hv]
    exact (min_le_right _ _).trans (add_le_add hc le_rfl)
  · have hb : decide (vp ∈ C) = false := by simp [hv]
    rw [hb] at hc
    rw [ite_eq_right hv]
    exact (min_le_left _ _).trans (add_le_add hc le_rfl)

theorem tripleSplitGraph_profile {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) :
    splitProfile (entropy (tripleSplitGraph G vp hu hw)) =
      tripleFormula (coarseProfile (entropy G)) (entropy G {Fin.last N}) := by
  funext A B
  change entropy (tripleSplitGraph G vp hu hw) (newCoalition N A B) = _
  rw [entropy_tripleSplitGraph]
  have hr := coarseProfile_sac (entropy_fullSAC G)
  have h1 := hr.subadd A ∅ false true (by simp) rfl
  have h2 := hr.subadd Aᶜ ∅ false true (by simp) rfl
  have hp0 := hr.pure A false
  have hp1 := hr.pure A true
  simp only [Finset.union_empty, Bool.false_or, coarseProfile, oldCoalition_single] at h1 h2 hp0 hp1
  simp only [Bool.not_false, Bool.not_true] at hp0 hp1
  rw [hp0, hp1] at h2
  have hb : B.card ≤ 3 := by simpa using Finset.card_le_univ B
  have hm := triple_minimum (entropy G (oldCoalition N A false))
      (entropy G (oldCoalition N A true)) (entropy G {Fin.last N})
      (le_of_lt hw) h2 h1 B.card hb
  by_cases hk : 2 ≤ B.card <;> simpa [tripleFormula, coarseProfile, hk] using hm

theorem tripleSplitGraph_last_entropy {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) :
    entropy (tripleSplitGraph G vp hu hw) {Fin.last (N + 2)} =
      entropy G {Fin.last N} := by
  have h := congrFun (congrFun (tripleSplitGraph_profile G vp hu hw) ∅) {2}
  have hp : Fin.natAdd N (2 : Fin 3) = Fin.last (N + 2) := rfl
  simpa [splitProfile, newCoalition, colorJoin, hp, tripleFormula, coarseProfile,
    entropy_empty] using h

def tripleColorQuotient (N : ℕ) : Fin (N + 3) → Fin (N + 1) :=
  Fin.addCases Fin.castSucc (fun _ => Fin.last N)

theorem tripleColorQuotient_surjective (N : ℕ) : Function.Surjective (tripleColorQuotient N) := by
  intro p
  refine Fin.lastCases ?_ (fun p => ?_) p
  · exact ⟨Fin.natAdd N (0 : Fin 3), by simp [tripleColorQuotient]⟩
  · exact ⟨Fin.castAdd 3 p, by simp [tripleColorQuotient]⟩

theorem triple_pullback {N : ℕ} (A : Finset (Fin N)) (b : Bool) :
    pullbackCoalition (tripleColorQuotient N) (oldCoalition N A b) =
      newCoalition N A (if b then Finset.univ else ∅) := by
  apply colorJoin_ext (m := N) (n := 3)
  · intro p
    simp only [pullbackCoalition, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [tripleColorQuotient, Fin.addCases_left, mem_old_left,
      newCoalition, mem_colorJoin_left]
  · intro p
    simp only [pullbackCoalition, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b <;> simp [tripleColorQuotient, newCoalition]

theorem tripleSplitGraph_coarsening {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N}) (X : Finset (Fin (N + 1))) :
    entropy (tripleSplitGraph G vp hu hw) (pullbackCoalition (tripleColorQuotient N) X) =
      entropy G X := by
  obtain ⟨A, b, rfl⟩ := oldCoalition_surjective X
  rw [triple_pullback]
  have h := congrFun (congrFun (tripleSplitGraph_profile G vp hu hw) A)
    (if b then Finset.univ else ∅)
  cases b <;> simpa [splitProfile, tripleFormula, coarseProfile] using h

theorem tripleSplitGraph_no_tree {N : ℕ} (G : GraphModel N) (vp : Fin G.numVerts)
    (hu : ∀ v, G.label v = some (Fin.last N) ↔ v = vp)
    (hw : 0 < entropy G {Fin.last N})
    (hn : ¬ ∃ T : GraphModel N, IsTreeModel T ∧ ∀ X, entropy T X = entropy G X) :
    ¬ ∃ T : GraphModel (N + 2), IsTreeModel T ∧
      ∀ X, entropy T X = entropy (tripleSplitGraph G vp hu hw) X :=
  no_tree_of_coarsening (tripleColorQuotient N) (tripleColorQuotient_surjective N)
    _ _ (tripleSplitGraph_coarsening G vp hu hw) hn

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
