/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Hasse, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Prod, mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.claim; result=D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.result; claim=D5/S3/Combinatorics/Graph/MutualVisibility/BabuProblem2Refutation.claim
   digest: The three-vertex path and the Heawood graph give a 42-vertex counterexample to Babu et al. Problem 2. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.Model
import D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
Babu, Brešar, Lakshmanan S and Samadi, arXiv:2510.10284v1, §8, Problem 2.
The distance-two visibility and domination predicates follow §1 and §1.1.
The witness is the Cartesian product of the three-vertex path and the
cyclic incidence model of the Heawood graph.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem2Refutation

open SimpleGraph
open D5.S3.Combinatorics.Graph.MutualVisibility

section Coloring

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]

private def colorFiber (color : V → C) (c : C) : Finset V :=
  Finset.univ.filter (fun v => color v = c)

private def IsColoring (G : SimpleGraph V) (color : V → C) : Prop :=
  ∀ c, Visible G (colorFiber color c) ∧
    ∀ u ∈ colorFiber color c, ∀ v ∈ colorFiber color c, G.dist u v ≤ 2

private def PairCheck (G : SimpleGraph V) (color : V → C) : Prop :=
  ∀ u v, u ≠ v → color u = color v →
    G.Adj u v ∨ ∃ middle, G.Adj u middle ∧ G.Adj middle v ∧ color middle ≠ color u

@[instance_reducible] private def pairCheckDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → C) :
    Decidable (PairCheck G color) :=
  inferInstanceAs (Decidable (∀ u v, u ≠ v → color u = color v →
    G.Adj u v ∨ ∃ middle, G.Adj u middle ∧ G.Adj middle v ∧ color middle ≠ color u))

omit [DecidableEq V] in
private theorem mem_colorFiber {color : V → C} {c : C} {v : V} :
    v ∈ colorFiber color c ↔ color v = c := by
  simp [colorFiber]

private theorem pairCheck_iff_isColoring (G : SimpleGraph V) (color : V → C) :
    PairCheck G color ↔ IsColoring G color := by
  constructor
  · intro checked c
    have geodesic : ∀ u ∈ colorFiber color c, ∀ v ∈ colorFiber color c, u ≠ v →
        ∃ p : G.Walk u v, p.length = G.dist u v ∧ p.length ≤ 2 ∧
          ∀ z ∈ p.support, z ∈ colorFiber color c → z = u ∨ z = v := by
      intro u hu v hv hne
      have cu := mem_colorFiber.mp hu
      have cv := mem_colorFiber.mp hv
      by_cases adjacent : G.Adj u v
      · refine ⟨.cons adjacent .nil, ?_, by simp, ?_⟩
        · simp [dist_eq_one_iff_adj.mpr adjacent]
        · intro z hz _
          simpa using hz
      · obtain ⟨middle, hum, hmv, hm⟩ :=
          (checked u v hne (cu.trans cv.symm)).resolve_left adjacent
        let walk : G.Walk u v := .cons hum (.cons hmv .nil)
        have len : walk.length = 2 := rfl
        have upper := G.dist_le walk
        have lower := walk.reachable.one_lt_dist_of_ne_of_not_adj hne adjacent
        refine ⟨walk, by omega, by omega, ?_⟩
        intro z hz hzFiber
        simp only [walk, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact (hm ((mem_colorFiber.mp hzFiber).trans cu.symm)).elim
        · exact Or.inr rfl
    constructor
    · intro u hu v hv hne
      obtain ⟨p, hdist, _, hsupport⟩ := geodesic u hu v hv hne
      exact ⟨p, hdist, hsupport⟩
    · intro u hu v hv
      by_cases hne : u = v
      · simp [hne]
      · obtain ⟨p, hdist, hlen, _⟩ := geodesic u hu v hv hne
        simpa [hdist] using hlen
  · intro valid u v hne hc
    have hu : u ∈ colorFiber color (color u) := mem_colorFiber.mpr rfl
    have hv : v ∈ colorFiber color (color u) := mem_colorFiber.mpr hc.symm
    obtain ⟨p, hdist, hsupport⟩ := (valid (color u)).1 u hu v hv hne
    have hlen : p.length ≤ 2 := hdist.symm ▸ (valid (color u)).2 u hu v hv
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ middle _ hum tail =>
      cases tail with
      | nil => exact Or.inl hum
      | @cons _ next _ hmn tail =>
        cases tail with
        | nil =>
          refine Or.inr ⟨middle, hum, hmn, ?_⟩
          intro hm
          have hmem : middle ∈ (Walk.cons hum (Walk.cons hmn Walk.nil)).support := by simp
          rcases hsupport middle hmem (mem_colorFiber.mpr hm) with heq | heq
          · exact G.irrefl (heq ▸ hum)
          · exact G.irrefl (heq ▸ hmn)
        | cons h tail =>
          simp only [Walk.length_cons] at hlen
          omega

private def Colorable (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ color : V → Fin n, IsColoring G color

private noncomputable def chi (G : SimpleGraph V) : ℕ :=
  sInf {n | Colorable G n}

omit [DecidableEq V] in
private theorem chi_le {G : SimpleGraph V} {n : ℕ} (h : Colorable G n) : chi G ≤ n :=
  Nat.sInf_le h

omit [DecidableEq V] in
private theorem chi_attained {G : SimpleGraph V} {n : ℕ} (h : Colorable G n) :
    Colorable G (chi G) :=
  Nat.sInf_mem (show {n | Colorable G n}.Nonempty from ⟨n, h⟩)

private theorem chi_eq_two {G : SimpleGraph V} (hTwo : Colorable G 2)
    {u v : V} (hNe : u ≠ v) (hNotAdj : ¬ G.Adj u v) : chi G = 2 := by
  have hUpper := chi_le hTwo
  obtain ⟨color, valid⟩ := chi_attained hTwo
  have hLower : 2 ≤ chi G := by
    by_contra! small
    have hc : ∀ x y : Fin (chi G), x = y := by
      intro x y
      apply Fin.ext
      have hx := x.isLt
      have hy := y.isLt
      omega
    obtain adjacent | ⟨middle, _, _, hm⟩ :=
      (pairCheck_iff_isColoring G color).mpr valid u v hNe (hc (color u) (color v))
    · exact hNotAdj adjacent
    · exact hm (hc (color middle) (color u))
  exact le_antisymm hUpper hLower

end Coloring

attribute [local instance] pairCheckDecidable

private abbrev Path := Fin 3
private abbrev HeawoodVertex := Fin 7 ⊕ Fin 7

private abbrev path : SimpleGraph Path := pathGraph 3

private def differenceSet (i j : Fin 7) : Prop :=
  (i.val + 7 - j.val) % 7 = 0 ∨
  (i.val + 7 - j.val) % 7 = 1 ∨
  (i.val + 7 - j.val) % 7 = 3

local instance (i j : Fin 7) : Decidable (differenceSet i j) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private def heawoodAdj : HeawoodVertex → HeawoodVertex → Prop
  | .inl i, .inr j | .inr j, .inl i => differenceSet i j
  | _, _ => False

private def heawood : SimpleGraph HeawoodVertex where
  Adj := heawoodAdj
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u; cases u <;> exact id⟩

local instance : DecidableRel heawood.Adj := by
  intro u v
  change Decidable (heawoodAdj u v)
  cases u <;> cases v <;> unfold heawoodAdj <;> infer_instance

private def side : HeawoodVertex → Fin 2
  | .inl _ => 0
  | .inr _ => 1

private def pathColor (i : Path) : Fin 2 := if i = 1 then 1 else 0

private def productColor (v : Path × HeawoodVertex) : Fin 6 :=
  ⟨v.1.val * 2 + (side v.2).val, by
    have hLayer := v.1.isLt
    have hSide := (side v.2).isLt
    omega⟩

private theorem path_connected : path.Connected := connected_pathGraph_add_one 2

private theorem heawood_connected : heawood.Connected := by
  let root : HeawoodVertex := .inl 0
  have close : ∀ v : HeawoodVertex, root = v ∨ heawood.Adj root v ∨
      (∃ m, heawood.Adj root m ∧ heawood.Adj m v) ∨
      (∃ m n, heawood.Adj root m ∧ heawood.Adj m n ∧ heawood.Adj n v) := by
    decide +kernel
  have reachable : ∀ v, heawood.Reachable root v := by
    intro v
    rcases close v with rfl | ha | ⟨m, hrm, hmv⟩ | ⟨m, n, hrm, hmn, hnv⟩
    · exact Reachable.rfl
    · exact ha.reachable
    · exact hrm.reachable.trans hmv.reachable
    · exact hrm.reachable.trans (hmn.reachable.trans hnv.reachable)
  exact ⟨fun u v => (reachable u).symm.trans (reachable v)⟩

private theorem path_control_accepted : PairCheck path pathColor := by decide +kernel

private theorem heawood_side_checked : PairCheck heawood side := by decide +kernel

private theorem path_chi : chi path = 2 :=
  chi_eq_two ⟨pathColor, (pairCheck_iff_isColoring _ _).mp path_control_accepted⟩
    (u := 0) (v := 2) (by decide) (by decide +kernel)

private theorem heawood_chi : chi heawood = 2 :=
  chi_eq_two ⟨side, (pairCheck_iff_isColoring _ _).mp heawood_side_checked⟩
    (u := .inl 0) (v := .inl 1) (by decide) (by decide)

private theorem product_isColoring : IsColoring (path □ heawood) productColor := by
  apply (pairCheck_iff_isColoring _ _).mp
  rintro ⟨i, u⟩ ⟨j, v⟩ hne hc
  have hVal := congrArg Fin.val hc
  change i.val * 2 + (side u).val = j.val * 2 + (side v).val at hVal
  have hu := (side u).isLt
  have hv := (side v).isLt
  have hij : i = j := Fin.ext (by omega)
  have huv : side u = side v := Fin.ext (by omega)
  subst j
  have hUV : u ≠ v := fun h => hne (by rw [h])
  rcases heawood_side_checked u v hUV huv with hadj | ⟨m, hum, hmv, hm⟩
  · exact Or.inl (boxProd_adj_right.mpr hadj)
  · refine Or.inr ⟨(i, m), boxProd_adj_right.mpr hum, boxProd_adj_right.mpr hmv, ?_⟩
    intro h
    apply hm
    apply Fin.ext
    have h := congrArg Fin.val h
    change i.val * 2 + (side m).val = i.val * 2 + (side u).val at h
    omega

private abbrev product : SimpleGraph (Path × HeawoodVertex) := path □ heawood

local instance : DecidableRel product.Adj := fun u v =>
  inferInstanceAs (Decidable (path.Adj u.1 v.1 ∧ u.2 = v.2 ∨
    heawood.Adj u.2 v.2 ∧ u.1 = v.1))

/-- Vertices at distance one or two receive distinct labels. -/
private def separationLabel (v : Path × HeawoodVertex) : Fin 7 :=
  match v.2 with
  | .inl i => (i + Fin.ofNat _ (2 * v.1.val))
  | .inr j => (j + Fin.ofNat _ (4 + 2 * v.1.val))

private def SeparatedAtTwo : Prop :=
  ∀ u v, separationLabel u = separationLabel v → u ≠ v →
    ¬ (product.Adj u v ∨ ∃ middle, product.Adj u middle ∧ product.Adj middle v)

local instance : Decidable SeparatedAtTwo :=
  inferInstanceAs (Decidable (∀ u v, separationLabel u = separationLabel v → u ≠ v →
    ¬ (product.Adj u v ∨ ∃ middle, product.Adj u middle ∧ product.Adj middle v)))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem separationLabel_checked : SeparatedAtTwo := by
  decide +kernel

private theorem product_colorFiber_card {n : ℕ} {color : Path × HeawoodVertex → Fin n}
    (valid : IsColoring product color) (c : Fin n) : (colorFiber color c).card ≤ 7 := by
  have checked := (pairCheck_iff_isColoring _ _).mpr valid
  have bound : (colorFiber color c).card ≤ (Finset.univ : Finset (Fin 7)).card := by
    apply Finset.card_le_card_of_injOn separationLabel (fun _ _ => Finset.mem_univ _)
    intro u hu v hv sameLabel
    by_contra hne
    have sameColor := (mem_colorFiber.mp hu).trans (mem_colorFiber.mp hv).symm
    apply separationLabel_checked u v sameLabel hne
    rcases checked u v hne sameColor with adjacent | ⟨m, hum, hmv, _⟩
    · exact Or.inl adjacent
    · exact Or.inr ⟨m, hum, hmv⟩
  simpa using bound

private theorem product_chi : chi product = 6 := by
  have feasible : Colorable product 6 := ⟨productColor, product_isColoring⟩
  obtain ⟨color, valid⟩ := chi_attained feasible
  have counted : 42 ≤ chi product * 7 := calc
    42 = (Finset.univ : Finset (Path × HeawoodVertex)).card := by decide
    _ = ∑ c : Fin (chi product), (colorFiber color c).card := by
      apply Finset.card_eq_sum_card_fiberwise
      simp
    _ ≤ ∑ _c : Fin (chi product), 7 :=
      Finset.sum_le_sum fun c _ => product_colorFiber_card valid c
    _ = chi product * 7 := by simp
  have upper := chi_le feasible
  omega

private def pathDominator : Finset Path := {1}

private def heawoodDominators : Finset HeawoodVertex := {.inr 0, .inr 1, .inl 5, .inl 6}

private def ClosedCovers {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ∨ ∃ w, w ∈ S ∧ G.Adj v w

local instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Decidable (ClosedCovers G S) :=
  inferInstanceAs (Decidable (∀ v, v ∈ S ∨ ∃ w, w ∈ S ∧ G.Adj v w))

private theorem path_gamma : path.dominationNumber = 1 := by
  have covers : ClosedCovers path pathDominator := by decide +kernel
  have upper := path.dominationNumber_le_of_isDominating pathDominator covers
  have size : pathDominator.card = 1 := by decide
  obtain ⟨S, hS, hCard⟩ := path.exists_isNDominatingSet_dominationNumber
  have nonempty : S.Nonempty := by
    rcases hS 0 with h | ⟨w, hw, _⟩
    · exact ⟨0, h⟩
    · exact ⟨w, hw⟩
  have lower := Finset.card_pos.mpr nonempty
  omega

private def closedNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun w => w = v ∨ G.Adj w v)

private theorem heawood_gamma : heawood.dominationNumber = 4 := by
  have covers : ClosedCovers heawood heawoodDominators := by decide +kernel
  have upper := heawood.dominationNumber_le_of_isDominating heawoodDominators covers
  have size : heawoodDominators.card = 4 := by decide
  have bounds : ∀ v, (closedNeighbors heawood v).card = 4 := by decide +kernel
  obtain ⟨S, hS, hCard⟩ := heawood.exists_isNDominatingSet_dominationNumber
  have subset : (Finset.univ : Finset HeawoodVertex) ⊆
      S.biUnion (closedNeighbors heawood) := by
    intro v _
    apply Finset.mem_biUnion.mpr
    rcases hS v with h | ⟨w, hw, hvw⟩
    · exact ⟨v, h, by simp [closedNeighbors]⟩
    · exact ⟨w, hw, by simp [closedNeighbors, hvw]⟩
  have counted : 14 ≤ S.card * 4 := calc
    14 = (Finset.univ : Finset HeawoodVertex).card := by decide
    _ ≤ (S.biUnion (closedNeighbors heawood)).card := Finset.card_le_card subset
    _ ≤ ∑ v ∈ S, (closedNeighbors heawood v).card := Finset.card_biUnion_le
    _ = S.card * 4 := by simp [bounds]
  omega

/-- The proposed domination lower bound for all finite connected simple graphs. -/
def claim : Prop :=
  ∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
    max (chi G * H.dominationNumber) (chi H * G.dominationNumber) ≤ chi (G □ H)

private theorem witness :
    path.Connected ∧ heawood.Connected ∧
    chi (path □ heawood) = 6 ∧
    max (chi path * heawood.dominationNumber) (chi heawood * path.dominationNumber) = 8 :=
  ⟨path_connected, heawood_connected, product_chi,
    by rw [path_chi, heawood_chi, path_gamma, heawood_gamma]; decide⟩

private theorem strict_witness :
    chi (path □ heawood) <
      max (chi path * heawood.dominationNumber) (chi heawood * path.dominationNumber) := by
  obtain ⟨_, _, hExact, hRight⟩ := witness
  rw [hExact, hRight]
  decide

/-- The exact 42-vertex witness contradicts the universal bound. -/
theorem result : ¬ claim := by
  intro h
  exact (not_le_of_gt strict_witness)
    (h Path HeawoodVertex path heawood witness.1 witness.2.1)

end D5.S3.Combinatorics.Graph.MutualVisibility.BabuProblem2Refutation
