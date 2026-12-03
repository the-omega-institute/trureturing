/- GID: D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation.claim; result=D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation.result; claim=D5/S3/Combinatorics/SpectralGraph/SpinalWeightedFiedlerRefutation.claim
   digest: A positively weighted spinal tree with constant pendant-path weights has nondiametral Fiedler extrema. -/

import D5.S3.Combinatorics.SpectralGraph.FiedlerResistanceInvariantWeightsRefutation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

set_option autoImplicit false

open Matrix Finset
open SimpleGraph
open D5.S3.Combinatorics.SpectralGraph.FiedlerResistanceInvariantWeightsRefutation
  (wLap lambda2 lambda2_eq_of_rayleigh)

namespace D5.S3.Combinatorics.SpectralGraph.SpinalWeightedFiedlerRefutation

/-- A diametral path through every branching vertex. -/
def IsSpine {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {a b : Fin n} (p : G.Walk a b) : Prop :=
  p.IsPath ∧ p.length = G.diam ∧ ∀ v, 3 ≤ G.degree v → v ∈ p.support

/-- Edges along each path attached to the spine at its first vertex have equal weight. -/
def ConstantPendantWeights {n : ℕ} {G : SimpleGraph (Fin n)}
    {a b : Fin n} (spine : G.Walk a b) (w : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ {r t : Fin n} (p : G.Walk r t), p.IsPath → r ∈ spine.support →
    (∀ v ∈ p.support.tail, v ∉ spine.support) →
    ∀ e ∈ p.edges, ∀ f ∈ p.edges, w e = w f

/-- The constant-pendant-path version of Question 9.1. -/
def claim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ), 2 ≤ n → G.IsTree →
    (∀ e ∈ G.edgeSet, 0 < w e) →
    (∃ (a b : Fin n) (p : G.Walk a b), IsSpine G p ∧ ConstantPendantWeights p w) →
    ∀ u : Fin n → ℝ, u ≠ 0 →
      wLap G w *ᵥ u = lambda2 G w • u →
      ∀ x y, (∀ v, u v ≤ u x) → (∀ v, u y ≤ u v) → G.dist x y = G.diam

private def edgeList : Finset (Sym2 (Fin 5)) :=
  {s(0, 1), s(1, 2), s(0, 3), s(0, 4)}

private def tree : SimpleGraph (Fin 5) where
  Adj i j := s(i, j) ∈ edgeList
  symm := ⟨fun {i j} h => (Sym2.eq_swap (a := i) (b := j)) ▸ h⟩
  loopless := ⟨by
    change ∀ i : Fin 5, s(i,i) ∉ edgeList
    decide⟩

private instance treeAdj : DecidableRel tree.Adj :=
  fun i j => inferInstanceAs (Decidable (s(i,j) ∈ edgeList))

private lemma edgeSet_tree : tree.edgeSet = (edgeList : Set (Sym2 (Fin 5))) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ i j => rfl

private def arm01 : tree.Walk 0 1 := .cons (by decide) .nil
private def arm12 : tree.Walk 1 2 := .cons (by decide) .nil
private def arm03 : tree.Walk 0 3 := .cons (by decide) .nil
private def arm04 : tree.Walk 0 4 := .cons (by decide) .nil

private def fromRoot (v : Fin 5) : tree.Walk 0 v :=
  Fin.cases .nil (Fin.cases arm01 (Fin.cases (arm01.append arm12)
    (Fin.cases arm03 (Fin.cases arm04 (fun i => i.elim0))))) v

private lemma tree_connected : tree.Connected := by
  apply SimpleGraph.Connected.mk
  intro v w
  exact ⟨(fromRoot v).reverse.append (fromRoot w)⟩

private lemma tree_isTree : tree.IsTree := by
  refine tree.isTree_iff_connected_and_card.mpr ⟨tree_connected, ?_⟩
  rw [edgeSet_tree, Nat.card_coe_set_eq]
  rw [Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

private def spine : tree.Walk 2 3 := arm12.reverse.append (arm01.reverse.append arm03)
private def shortPath : tree.Walk 3 4 := arm03.reverse.append arm04

private lemma length_eq_dist {a b : Fin 5} (p : tree.Walk a b) (hp : p.IsPath) :
    p.length = tree.dist a b := by
  obtain ⟨q, hq, hlen⟩ := tree_connected.exists_path_of_dist a b
  have heq := tree_isTree.isAcyclic.subsingleton_path a b |>.elim
    (⟨p, hp⟩ : tree.Path a b) ⟨q, hq⟩
  exact (congrArg (fun s : tree.Path a b => s.val.length) heq).trans hlen

private lemma spine_dist : tree.dist 2 3 = 3 := by
  rw [← length_eq_dist spine (by rw [Walk.isPath_def]; decide)]
  rfl

private lemma short_dist : tree.dist 3 4 = 2 := by
  rw [← length_eq_dist shortPath (by rw [Walk.isPath_def]; decide)]
  rfl

private lemma root_dist (v : Fin 5) : tree.dist 0 v ≤ if v = 2 then 2 else 1 := by
  apply (tree.dist_le (fromRoot v)).trans
  fin_cases v <;> decide

private lemma tree_diam : tree.diam = 3 := by
  apply le_antisymm
  · obtain ⟨a, b, hab⟩ := tree.exists_dist_eq_diam
    rw [← hab]
    by_cases heq : a = b
    · subst b
      simp
    have h := tree_connected.dist_triangle (u := a) (v := 0) (w := b)
    rw [tree.dist_comm (u := a) (v := 0)] at h
    have ha := root_dist a
    have hb := root_dist b
    by_cases h₂ : a = 2
    · subst a
      have hb₂ : b ≠ 2 := fun hb' => heq hb'.symm
      simp at ha
      simp [hb₂] at hb
      omega
    · simp [h₂] at ha
      split at hb <;> omega
  · rw [← spine_dist]
    exact tree.dist_le_diam (tree.connected_iff_ediam_ne_top.mp tree_connected)

private lemma isSpine : IsSpine tree spine := by
  refine ⟨?_, tree_diam.symm, ?_⟩
  · rw [Walk.isPath_def]
    decide
  · intro v
    fin_cases v <;> decide

private noncomputable def weights (e : Sym2 (Fin 5)) : ℝ :=
  if e = s(0, 1) ∨ e = s(1, 2) then 4 else 1

private lemma weights_pos (e : Sym2 (Fin 5)) : 0 < weights e := by
  unfold weights
  split <;> norm_num

private lemma constantPendantWeights : ConstantPendantWeights spine weights := by
  intro r t p hp _ hout e he f hf
  have onlyFour : ∀ v ∈ p.support.tail, v = (4 : Fin 5) := by
    intro v hv
    have hnot := hout v hv
    fin_cases v
    all_goals first | rfl | exact (hnot (by decide)).elim
  have hcard : p.support.tail.toFinset.card ≤ ({4} : Finset (Fin 5)).card := by
    apply Finset.card_le_card
    intro v hv
    simpa using onlyFour v (List.mem_toFinset.mp hv)
  have hn := (p.isPath_def.mp hp).tail
  rw [List.toFinset_card_of_nodup hn, Finset.card_singleton] at hcard
  have hlen : p.support.tail.length = p.length := by cases p <;> simp
  rw [hlen, ← p.length_edges] at hcard
  revert he hf hcard
  generalize p.edges = edges
  cases edges with
  | nil => simp
  | cons e₀ rest =>
    cases rest with
    | nil => simp_all
    | cons e₁ rest => simp

private noncomputable def vector : Fin 5 → ℝ := ![0, 0, 0, 1, -1]

private lemma lap : wLap tree weights =
    !![6, -4, 0, -1, -1; -4, 8, -4, 0, 0; 0, -4, 4, 0, 0;
       -1, 0, 0, 1, 0; -1, 0, 0, 0, 1] := by
  ext i j
  simp only [wLap, Finset.sum_filter]
  fin_cases i <;> fin_cases j <;>
    norm_num [tree, edgeList, weights, Sym2.eq, Fin.sum_univ_succ]

private lemma energy (x : Fin 5 → ℝ) :
    dotProduct x (wLap tree weights *ᵥ x) =
      4 * (x 0 - x 1)^2 + 4 * (x 1 - x 2)^2 + (x 0 - x 3)^2 + (x 0 - x 4)^2 := by
  rw [lap]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

private lemma sos (x : Fin 5 → ℝ) (hs : ∑ i, x i = 0) :
    56 * (dotProduct x (wLap tree weights *ᵥ x) - dotProduct x x) =
      8 * (7 * x 0 - 3 * x 1 + x 2)^2 + 5 * (8 * x 1 - 5 * x 2)^2 +
        35 * (x 2)^2 := by
  rw [energy]
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.reduceSucc, add_zero] at hs ⊢
  linear_combination -112 * x 0 * hs

private lemma vector_nonzero : vector ≠ 0 := by
  intro h
  have h3 := congrFun h (3 : Fin 5)
  norm_num [vector] at h3

private lemma vector_sum : ∑ i, vector i = 0 := by
  norm_num [vector, Fin.sum_univ_succ]

private lemma vector_eigen : wLap tree weights *ᵥ vector = vector := by
  rw [lap]
  funext i
  fin_cases i <;> norm_num [vector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma lambda2_one : lambda2 tree weights = 1 := by
  refine lambda2_eq_of_rayleigh tree weights 1 ?_ vector vector_nonzero vector_sum ?_
  · intro x hs
    have h := sos x hs
    have hn : 0 ≤
        8 * (7 * x 0 - 3 * x 1 + x 2)^2 + 5 * (8 * x 1 - 5 * x 2)^2 +
        35 * (x 2)^2 := by positivity
    rw [← h] at hn
    linarith
  · simpa using vector_eigen

private lemma strict_max (v : Fin 5) (h : v ≠ 3) : vector v < vector 3 := by
  fin_cases v <;> (try contradiction) <;> norm_num [vector] at *

private lemma strict_min (v : Fin 5) (h : v ≠ 4) : vector 4 < vector v := by
  fin_cases v <;> (try contradiction) <;> norm_num [vector] at *

/-- The two unit-weight leaves are the unique extrema at the Fiedler value. -/
theorem result : ¬ claim := by
  intro h
  have hmax (v : Fin 5) : vector v ≤ vector 3 := by
    by_cases hv : v = 3
    · subst v; exact le_rfl
    · exact (strict_max v hv).le
  have hmin (v : Fin 5) : vector 4 ≤ vector v := by
    by_cases hv : v = 4
    · subst v; exact le_rfl
    · exact (strict_min v hv).le
  have heigen : wLap tree weights *ᵥ vector = lambda2 tree weights • vector := by
    rw [lambda2_one, one_smul]
    exact vector_eigen
  have hdist := h 5 tree weights (by decide) tree_isTree (fun e _ => weights_pos e)
    ⟨2, 3, spine, isSpine, constantPendantWeights⟩ vector vector_nonzero heigen
    3 4 hmax hmin
  rw [short_dist, tree_diam] at hdist
  omega

end D5.S3.Combinatorics.SpectralGraph.SpinalWeightedFiedlerRefutation
