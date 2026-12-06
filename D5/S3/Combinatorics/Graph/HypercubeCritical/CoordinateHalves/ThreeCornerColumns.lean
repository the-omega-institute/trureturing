/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/ThreeCornerColumns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/ThreeCornerColumns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Balanced cube supports have independent three-corner columns. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
Three selected corners above each of two adjacent retained positions
produce either a selected square or a selected six-cycle. Consequently
the positions with three selected corners are independent in the
retained cube.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.ThreeCornerColumns

open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCriticalSpectrum (Q flip flip_adj IsBalanced)
open BalancedCubeGirth (flip_comm no_selected_square no_six_cycle adjacent_exists_flip)
open SimpleGraph (Walk)

/-- The actual four vertices of a two-axis column. -/
def corners {m : Nat} (x : Q m) (i j : Fin m) : Finset (Q m) :=
  {x, flip x i, flip x j, flip (flip x i) j}

/-- Selected vertices, counted as a finset rather than as a list of labels. -/
def selectedCorners {m : Nat} (C : Finset (Q m)) (x : Q m) (i j : Fin m) :
    Finset (Q m) :=
  (corners x i j).filter (fun v => v ∈ C)

theorem corners_flip_i {m : Nat} (x : Q m) (i j : Fin m) :
    corners (flip x i) i j = corners x i j := by
  classical
  ext v
  simp only [corners, BalancedCriticalSpectrum.flip_flip, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem corners_flip_j {m : Nat} (x : Q m) (i j : Fin m) :
    corners (flip x j) i j = corners x i j := by
  classical
  ext v
  simp only [corners, flip_comm x j i, BalancedCriticalSpectrum.flip_flip,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem selectedCorners_flip_i {m : Nat} (C : Finset (Q m))
    (x : Q m) (i j : Fin m) :
    selectedCorners C (flip x i) i j = selectedCorners C x i j := by
  unfold selectedCorners
  rw [corners_flip_i]

theorem selectedCorners_flip_j {m : Nat} (C : Finset (Q m))
    (x : Q m) (i j : Fin m) :
    selectedCorners C (flip x j) i j = selectedCorners C x i j := by
  unfold selectedCorners
  rw [corners_flip_j]

/-- Elementary bookkeeping for two three-subsets of a square. No distinctness
assumption is needed: the hypothesis counts actual elements of a finset. -/
private theorem three_of_four {α : Type*} [DecidableEq α]
    (C : Finset α) (a b c d : α)
    (h : 3 ≤ (({a, b, c, d} : Finset α).filter (fun v => v ∈ C)).card) :
    (a ∈ C ∧ b ∈ C ∧ c ∈ C) ∨
    (a ∈ C ∧ b ∈ C ∧ d ∈ C) ∨
    (a ∈ C ∧ c ∈ C ∧ d ∈ C) ∨
    (b ∈ C ∧ c ∈ C ∧ d ∈ C) := by
  by_cases ha : a ∈ C <;> by_cases hb : b ∈ C <;>
    by_cases hc : c ∈ C <;> by_cases hd : d ∈ C
  all_goals
    first
    | exact Or.inl ⟨ha, hb, hc⟩
    | exact Or.inr (Or.inl ⟨ha, hb, hd⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨ha, hc, hd⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨hb, hc, hd⟩))
    | have hsmall : (({a, b, c, d} : Finset α).filter (fun v => v ∈ C)).card ≤ 2 := by
        simp only [Finset.filter_insert, Finset.filter_singleton,
          ha, hb, hc, hd, ite_true, ite_false]
        first
        | exact Finset.card_le_two
        | simp
      omega

/-- The exceptional pair of triples is the hexagon
`x, x+i, x+i+k, x+i+k+j, x+j+k, x+j, x`.
This constructs that particular cycle and invokes the existing girth theorem. -/
theorem opposite_triples_incompatible {m : Nat} {C : Finset (Q m)}
    (hC : IsBalanced C) {x : Q m} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : x ∈ C) (hxi : flip x i ∈ C) (hxj : flip x j ∈ C)
    (hxik : flip (flip x i) k ∈ C)
    (hxjk : flip (flip x j) k ∈ C)
    (hxikj : flip (flip (flip x i) k) j ∈ C) : False := by
  classical
  let a : (C : Set (Q m)) := ⟨x, hx⟩
  let b : (C : Set (Q m)) := ⟨flip x i, hxi⟩
  let c : (C : Set (Q m)) := ⟨flip (flip x i) k, hxik⟩
  let d : (C : Set (Q m)) := ⟨flip (flip (flip x i) k) j, hxikj⟩
  let e : (C : Set (Q m)) := ⟨flip (flip x j) k, hxjk⟩
  let f : (C : Set (Q m)) := ⟨flip x j, hxj⟩
  let G := (hypercube m).induce (C : Set (Q m))
  have hab : G.Adj a b := flip_adj x i
  have hbc : G.Adj b c := flip_adj (flip x i) k
  have hcd : G.Adj c d := flip_adj (flip (flip x i) k) j
  have hde : G.Adj d e := by
    change (hypercube m).Adj
      (flip (flip (flip x i) k) j) (flip (flip x j) k)
    rw [flip_comm (flip x i) k j, flip_comm x i j,
      flip_comm (flip x j) i k]
    exact (flip_adj (flip (flip x j) k) i).symm
  have hef : G.Adj e f := (flip_adj (flip x j) k).symm
  have hfa : G.Adj f a := (flip_adj x j).symm
  let p : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hcd
    (Walk.cons hde (Walk.cons hef (Walk.cons hfa Walk.nil)))))
  have hp : p.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by simp [p]⟩
    simp only [p, Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_copy]
    rw [Walk.isPath_def]
    change [b, c, d, e, f, a].Nodup
    apply List.Nodup.of_map
      (fun v : (C : Set (Q m)) => (v.val i, v.val j, v.val k))
    -- Distinctness is certified by the three actual coordinates; all other
    -- coordinates are irrelevant. These are symbolic Bool cases, not a
    -- decision procedure for quantified cube geometry.
    cases h₁ : x i <;> cases h₂ : x j <;> cases h₃ : x k <;>
      simp [a, b, c, d, e, f, BalancedCriticalSpectrum.flip,
        hij, hik, hjk, Ne.symm hij, Ne.symm hik, Ne.symm hjk, h₁, h₂, h₃]
  exact no_six_cycle hC p hp (by rfl)

/-- With the first triple normalized to an L, each possible neighboring triple
is ruled out by a square, except for the opposite L, ruled out by the hexagon. -/
private theorem selected_L_not_neighbor_three {m : Nat} {C : Finset (Q m)}
    (hC : IsBalanced C) {x : Q m} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hx : x ∈ C) (hxi : flip x i ∈ C) (hxj : flip x j ∈ C)
    (hneighbor : 3 ≤ (selectedCorners C (flip x k) i j).card) : False := by
  classical
  obtain h | h | h | h := three_of_four C
    (flip x k) (flip (flip x k) i) (flip (flip x k) j)
    (flip (flip (flip x k) i) j) hneighbor
  · exact no_selected_square hC hik hx hxi h.1
      (by simpa only [flip_comm x k i] using h.2.1)
  · exact no_selected_square hC hik hx hxi h.1
      (by simpa only [flip_comm x k i] using h.2.1)
  · exact no_selected_square hC hjk hx hxj h.1
      (by simpa only [flip_comm x k j] using h.2.1)
  · apply opposite_triples_incompatible hC hij hik hjk hx hxi hxj
    · simpa only [flip_comm x k i] using h.1
    · simpa only [flip_comm x k j] using h.2.1
    · simpa only [flip_comm x k i] using h.2.2

/-- Neighboring retained positions cannot both have at least three selected
corners, for any choice of the two deleted axes and a third retained axis. -/
theorem not_both_three {m : Nat} {C : Finset (Q m)}
    (hC : IsBalanced C) {x : Q m} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hfirst : 3 ≤ (selectedCorners C x i j).card)
    (hsecond : 3 ≤ (selectedCorners C (flip x k) i j).card) : False := by
  classical
  obtain h | h | h | h := three_of_four C
    x (flip x i) (flip x j) (flip (flip x i) j) hfirst
  · exact selected_L_not_neighbor_three hC hij hik hjk h.1 h.2.1 h.2.2 hsecond
  · apply selected_L_not_neighbor_three hC hij hik hjk (x := flip x i) h.2.1
    · simpa only [BalancedCriticalSpectrum.flip_flip] using h.1
    · exact h.2.2
    · rw [flip_comm x i k, selectedCorners_flip_i]
      exact hsecond
  · apply selected_L_not_neighbor_three hC hij hik hjk (x := flip x j) h.2.1
    · simpa only [flip_comm x j i] using h.2.2
    · simpa only [BalancedCriticalSpectrum.flip_flip] using h.1
    · rw [flip_comm x j k, selectedCorners_flip_j]
      exact hsecond
  · apply selected_L_not_neighbor_three hC hij hik hjk
      (x := flip (flip x i) j) h.2.2
    · simpa only [flip_comm (flip x i) j i, BalancedCriticalSpectrum.flip_flip] using h.2.1
    · simpa only [BalancedCriticalSpectrum.flip_flip] using h.1
    · rw [flip_comm (flip x i) j k, flip_comm x i k,
        selectedCorners_flip_j, selectedCorners_flip_i]
      exact hsecond

/-- Quantitative reusable form: a column with three selected corners forces
each neighbor in a retained direction to have at most two selected corners. -/
theorem neighbor_column_card_le_two {m : Nat} {C : Finset (Q m)}
    (hC : IsBalanced C) {x : Q m} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hfirst : 3 ≤ (selectedCorners C x i j).card) :
    (selectedCorners C (flip x k) i j).card ≤ 2 := by
  by_contra h
  exact not_both_three hC hij hik hjk hfirst (by omega)

/-- Embed a retained position by adjoining two false coordinates. The column
above it is `corners (liftPosition x) 0 (Fin.succ 0)`. -/
def liftPosition {n : Nat} (x : Q n) : Q (n + 2) :=
  Fin.cases false (Fin.cases false x)

theorem liftPosition_flip {n : Nat} (x : Q n) (k : Fin n) :
    liftPosition (flip x k) = flip (liftPosition x) k.succ.succ := by
  funext r
  induction r using Fin.cases with
  | zero =>
      simp [liftPosition, BalancedCriticalSpectrum.flip, Ne.symm (Fin.succ_ne_zero k.succ)]
  | succ r =>
      induction r using Fin.cases with
      | zero =>
          change false = Function.update (liftPosition x) k.succ.succ
            (!(liftPosition x) k.succ.succ) (Fin.succ (0 : Fin (n + 1)))
          have hne : Fin.succ (0 : Fin (n + 1)) ≠ k.succ.succ := by
            intro h
            exact Fin.succ_ne_zero k (Fin.succ_injective _ h).symm
          rw [Function.update_of_ne hne] <;> rfl
      | succ r =>
          by_cases hr : r = k <;>
            simp [liftPosition, BalancedCriticalSpectrum.flip, hr]

/-- Retained positions above which at least three corners belong to `C`. -/
def threeCornerPositions {n : Nat} (C : Finset (Q (n + 2))) : Finset (Q n) :=
  Finset.univ.filter (fun x =>
    3 ≤ (selectedCorners C (liftPosition x) 0 (Fin.succ (0 : Fin (n + 1)))).card)

theorem mem_threeCornerPositions {n : Nat} {C : Finset (Q (n + 2))} {x : Q n} :
    x ∈ threeCornerPositions C ↔
      3 ≤ (selectedCorners C (liftPosition x) 0 (Fin.succ (0 : Fin (n + 1)))).card := by
  classical
  simp only [threeCornerPositions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The positions with at least three selected corners form an independent set
in the retained cube Q n. No low-syndrome, cardinality, or degree hypothesis is
needed in addition to balancedness of the ambient support. -/
theorem threeCornerPositions_independent {n : Nat} {C : Finset (Q (n + 2))}
    (hC : IsBalanced C) :
    (hypercube n).IsIndepSet (threeCornerPositions C : Set (Q n)) := by
  intro x hx y hy _hne hxy
  obtain ⟨k, rfl⟩ := adjacent_exists_flip hxy
  have hij : (0 : Fin (n + 2)) ≠ Fin.succ (0 : Fin (n + 1)) :=
    (Fin.succ_ne_zero _).symm
  have hik : (0 : Fin (n + 2)) ≠ k.succ.succ :=
    (Fin.succ_ne_zero _).symm
  have hjk : Fin.succ (0 : Fin (n + 1)) ≠ k.succ.succ := by
    intro he
    exact Fin.succ_ne_zero k (Fin.succ_injective _ he).symm
  apply not_both_three hC hij hik hjk (mem_threeCornerPositions.mp hx)
  simpa only [liftPosition_flip] using (mem_threeCornerPositions.mp hy)

end D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves.ThreeCornerColumns
