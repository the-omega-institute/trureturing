/- GID: D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.CycleGraph]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.claim; result=D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.result; claim=D5/S3/Combinatorics/Graph/Saturation/DegreeBoundaryCounterexample.claim
   digest: A saturated nine-vertex graph refutes Question 5.4 at the one-third degree boundary. -/
import D5.S3.Combinatorics.Graph.Saturation.ClebschSequenceSeparation
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! A nine-vertex counterexample to Łuczak–Polcyn–Reiher,
*Strong Brandt–Thomassé Theorems*, arXiv:2406.10745v1, Question 5.4. -/

namespace D5.S3.Combinatorics.Graph.Saturation.DegreeBoundaryCounterexample

open Finset SimpleGraph
open ClebschSequenceSeparation (HasD)

/-- Open neighborhoods distinguish vertices. -/
def TwinFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v, (∀ w, G.Adj u w ↔ G.Adj v w) → u = v

/-- Nonempty independent fibers, with complete bipartite adjacency exactly
over the edges of the simple base graph. -/
def IsBlowUp {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ q : V → W, Function.Surjective q ∧ ∀ u v, G.Adj u v ↔ H.Adj (q u) (q v)

/-- Equal quotient images have equal open neighborhoods. -/
private theorem quotient_injective_of_twinFree {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : TwinFree G) (q : V → W)
    (hadj : ∀ u v, G.Adj u v ↔ H.Adj (q u) (q v)) :
    Function.Injective q := by
  intro u v huv
  apply hG u v
  intro w
  rw [hadj u w, hadj v w, huv]

/-- A twin-free blow-up of a finite simple graph has the same order as its base. -/
private theorem card_eq_of_twinFree_blowUp {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : TwinFree G)
    (h : IsBlowUp G H) : Fintype.card V = Fintype.card W := by
  obtain ⟨q, hsurj, hadj⟩ := h
  exact Nat.le_antisymm
    (Fintype.card_le_of_injective q (quotient_injective_of_twinFree hG q hadj))
    (Fintype.card_le_of_surjective q hsurj)

/-- Orders of the Andrásfai graphs (§3) and Vega graphs (§4). -/
def FamilyOrder (n : ℕ) : Prop :=
  (∃ i : ℕ, 1 ≤ i ∧ n = 3 * i - 1) ∨
    (∃ i mu nu : ℕ, 2 ≤ i ∧ mu ≤ 1 ∧ nu ≤ 1 ∧
      n = 3 * i - 1 + 8 - mu - nu)

/-- The broader class of blow-ups of all simple graphs of a source-family order. -/
def FamilyOrderBlowUp {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, ∃ H : SimpleGraph (Fin n), FamilyOrder n ∧ IsBlowUp G H

private theorem nine_not_family_order : ¬ FamilyOrder 9 := by
  rintro (⟨i, hi, h⟩ | ⟨i, mu, nu, hi, hmu, hnu, h⟩) <;> omega

/-- Any finite simple base of a source-family order gives a member of the
broader class. This also accounts for arbitrary relabelings of the base. -/
private theorem familyOrderBlowUp_of_base {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (horder : FamilyOrder (Fintype.card W)) (h : IsBlowUp G H) :
    FamilyOrderBlowUp G := by
  classical
  let e := Fintype.equivFin W
  obtain ⟨q, hq, hadj⟩ := h
  let K : SimpleGraph (Fin (Fintype.card W)) := H.comap e.symm
  refine ⟨Fintype.card W, K, horder, e ∘ q, e.surjective.comp hq, ?_⟩
  intro u v
  simpa [K, Function.comp_def, SimpleGraph.comap] using hadj u v

/-- The cycle edges on 0,…,5, the path 6–7–8, and the six attachments. -/
def forwardEdge (u v : Fin 9) : Prop :=
  (u.val < 6 ∧ v.val < 6 ∧ v.val = (u.val + 1) % 6) ∨
  (u = 6 ∧ v = 7) ∨ (u = 7 ∧ v = 8) ∨
  (u = 6 ∧ (v = 0 ∨ v = 3)) ∨
  (u = 7 ∧ (v = 1 ∨ v = 4)) ∨
  (u = 8 ∧ (v = 2 ∨ v = 5))

instance : DecidableRel forwardEdge := fun u v => by
  unfold forwardEdge
  infer_instance

def graph : SimpleGraph (Fin 9) where
  Adj u v := forwardEdge u v ∨ forwardEdge v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance graphDecidable : DecidableRel graph.Adj :=
  fun u v => inferInstanceAs (Decidable (forwardEdge u v ∨ forwardEdge v u))

private theorem no_triangle :
    ∀ u v w : Fin 9, ¬ (graph.Adj u v ∧ graph.Adj u w ∧ graph.Adj v w) := by decide

private theorem nonedge_common_neighbor :
    ∀ u v : Fin 9, u ≠ v → ¬ graph.Adj u v →
      ∃ w, graph.Adj u w ∧ graph.Adj v w := by decide

private theorem maximal_triangle_free :
    Maximal (fun G : SimpleGraph (Fin 9) => G.CliqueFree 3) graph := by
  refine ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨u, v, w, huv, huw, hvw, _⟩ := is3Clique_iff.mp hs
    exact no_triangle u v w ⟨huv, huw, hvw⟩
  · intro H hH hle u v huv
    by_contra hmissing
    obtain ⟨w, huw, hvw⟩ := nonedge_common_neighbor u v huv.ne hmissing
    exact hH {u, v, w} (is3Clique_triple_iff.mpr ⟨huv, hle huw, hle hvw⟩)

private theorem degree_formula :
    ∀ v : Fin 9, graph.degree v = if v = 7 then 4 else 3 := by decide

private theorem min_degree_eq_three : graph.minDegree = 3 := by
  apply Nat.le_antisymm
  · have h := graph.minDegree_le_degree 0
    rw [degree_formula] at h
    exact h
  · apply graph.le_minDegree_of_forall_le_degree
    intro v
    rw [degree_formula]
    split <;> decide

private theorem twin_free : TwinFree graph := by
  have hd : ∀ u v : Fin 9, u ≠ v →
      ∃ w, ¬ (graph.Adj u w ↔ graph.Adj v w) := by decide
  intro u v h
  by_contra hne
  obtain ⟨w, hw⟩ := hd u v hne
  exact hw (h w)

private theorem no_familyOrderBlowUp : ¬ FamilyOrderBlowUp graph := by
  rintro ⟨n, H, horder, h⟩
  have hcard := card_eq_of_twinFree_blowUp twin_free h
  simp only [Fintype.card_fin] at hcard
  exact nine_not_family_order (hcard.symm ▸ horder)

def hexagon (i : Fin (3 * 2)) : Fin 9 := ⟨i.val, by omega⟩

private theorem hexagon_injective : Function.Injective hexagon := by
  intro i j h
  exact Fin.ext (congrArg (fun x : Fin 9 => x.val) h)

private theorem hexagon_induced :
    ∀ i j : Fin 6, graph.Adj (hexagon i) (hexagon j) ↔ (cycleGraph 6).Adj i j := by
  decide

private theorem hexagon_neighbor_count :
    ∀ y : Fin 9, (univ.filter fun i => graph.Adj y (hexagon i)).card = 2 := by decide

private theorem fails_D2 : ¬ HasD graph 2 := by
  intro h
  unfold HasD at h
  rw [Subsingleton.elim (Classical.decRel graph.Adj) graphDecidable] at h
  obtain ⟨y, hy⟩ := h 2 (by decide) (by decide) hexagon
  rw [hexagon_neighbor_count] at hy
  omega

/-- All hypotheses of Question 5.4, with the specified strict-degree witness,
and the independent six-cycle obstruction. -/
private theorem luczak_polcyn_reiher_question_5_4_counterexample :
    Maximal (fun G : SimpleGraph (Fin 9) => G.CliqueFree 3) graph ∧
    3 * graph.minDegree ≥ Fintype.card (Fin 9) ∧
    3 * graph.degree 7 > Fintype.card (Fin 9) ∧
    ¬ FamilyOrderBlowUp graph ∧ ¬ HasD graph 2 := by
  refine ⟨maximal_triangle_free, ?_, ?_, no_familyOrderBlowUp, fails_D2⟩
  · rw [min_degree_eq_three]
    decide
  · rw [degree_formula]
    decide

/-- The proposed universal conclusion, enlarged to all source-family base orders. -/
def claim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    Maximal (fun H : SimpleGraph (Fin n) => H.CliqueFree 3) G →
    3 * G.minDegree ≥ n → (∃ v, 3 * G.degree v > n) → FamilyOrderBlowUp G

/-- Question 5.4 has a negative answer even for the broader class. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨hmax, hmin, hstrict, hno, _⟩ :=
    luczak_polcyn_reiher_question_5_4_counterexample
  exact hno (h 9 graph hmax hmin ⟨7, hstrict⟩)

#print axioms quotient_injective_of_twinFree
#print axioms card_eq_of_twinFree_blowUp
#print axioms familyOrderBlowUp_of_base
#print axioms luczak_polcyn_reiher_question_5_4_counterexample
#print axioms result
#print axioms hexagon_injective
#print axioms hexagon_induced
#print axioms hexagon_neighbor_count

end D5.S3.Combinatorics.Graph.Saturation.DegreeBoundaryCounterexample
