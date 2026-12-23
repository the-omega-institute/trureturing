/- GID: D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.claim; result=D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.result; claim=D5/S3/Combinatorics/Graph/Tournaments/OsayeAverageEccentricityRefutation.claim
   digest: A 2-connected tournament on eight vertices has average eccentricity 22/8 above 21/8. -/

import D5.S3.Combinatorics.Graph.Walks.SolidResolvingTournamentBase
import D5.S3.ConceptDynamics.GraphIrregularity.LinkIrregularTournamentExistence
import Mathlib.Combinatorics.Quiver.ConnectedComponent
import Mathlib.Data.Fintype.BigOperators

/-! Osaye's Conjecture 4.1 (arXiv:2610.35970v1) fails for the layer sizes
`(1, 2, 2, 2, 1)`. The equal-layer comparison uses sizes `(2, 2, 2, 2)`. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Tournaments.OsayeAverageEccentricityRefutation

open D5.S3.ConceptDynamics.GraphIrregularity.LinkIrregularTournamentExistence (IsTournament)
open D5.S3.Combinatorics.Graph.Walks.SolidResolvingTournamentBase
  (directedDistance maskArc walkBound directedDistance_le_walkBound)
open scoped BigOperators

private abbrev relationQuiver {V : Type*} (R : V → V → Prop) : Quiver V :=
  ⟨fun u v => PLift (R u v)⟩

private def connectedAfterDeleting {n : ℕ} (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) :
    Prop :=
  let V := {v : Fin n // v ∉ S}
  letI : Quiver V := relationQuiver (fun u v => R u.val v.val)
  Quiver.IsStronglyConnected V

private def vertexConnected {n : ℕ} (k : ℕ) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ S : Finset (Fin n), S.card < k → connectedAfterDeleting R S

private noncomputable def eccentricity {n : ℕ} (R : Fin n → Fin n → Prop) (u : Fin n) : ℕ∞ :=
  Finset.univ.sup (directedDistance R u)

/-- On a strong tournament every distance is finite, so the conversion to natural
numbers leaves the eccentricities unchanged. -/
private noncomputable def averageEccentricity {n : ℕ} (R : Fin n → Fin n → Prop) : ℚ :=
  (∑ u, ((eccentricity R u).toNat : ℚ)) / n

private def layerArc {n : ℕ} (layer : Fin n → ℕ) (u v : Fin n) : Prop :=
  layer v = layer u + 1 ∨ layer v + 2 ≤ layer u ∨ (layer u = layer v ∧ u < v)

private instance {n : ℕ} (layer : Fin n → ℕ) : DecidableRel (layerArc layer) := by
  intro u v
  unfold layerArc
  infer_instance

private def comparison (n k : ℕ) : Fin n → Fin n → Prop :=
  layerArc (fun v => v.val / k)

/-- Osaye, Conjecture 4.1. Labels in `Fin n` represent arbitrary tournaments of order `n`. -/
def claim : Prop :=
  ∀ k n : ℕ, 1 ≤ k → k ∣ n → 3 * k ≤ n →
    ∀ R : Fin n → Fin n → Prop, IsTournament R → vertexConnected k R →
      averageEccentricity R ≤ averageEccentricity (comparison n k) ∧
        averageEccentricity (comparison n k) = (n : ℚ) / (2 * k) - 1 / 2 +
          (6 * (k : ℚ) - 3) / n

private abbrev Vertex := Fin 8

private def witnessLayer : Vertex → ℕ := ![0, 1, 1, 2, 2, 3, 3, 4]

private abbrev witnessArc : Vertex → Vertex → Prop := layerArc witnessLayer

private theorem witness_tournament : IsTournament witnessArc := by
  unfold IsTournament
  decide

/-- Natural distance labels for nonempty consecutive layers, checked below for
the two orientations on eight vertices. -/
private def distanceLabel {n : ℕ} (layer : Fin n → ℕ) (u v : Fin n) : ℕ :=
  if layer u < layer v then layer v - layer u
  else if layer v + 2 ≤ layer u then 1
  else if layer v < layer u then 2
  else if u = v then 0
  else if u < v then 1
  else 3

/-- Labels initialized at zero and increasing by at most one per arc bound the
length of every walk below. A certified bounded walk supplies the reverse bound. -/
private theorem distance_eq_label {n : ℕ} (R : Fin n → Fin n → Prop)
    (label : Fin n → Fin n → ℕ) (mask : ℕ)
    (hArc : ∀ u v, maskArc mask u v = true → R u v)
    (hZero : ∀ u, label u u = 0)
    (hStep : ∀ u v w, R v w → label u w ≤ label u v + 1)
    (hWalk : ∀ u v, walkBound mask (label u v) u v = true)
    (u v : Fin n) : directedDistance R u v = label u v := by
  apply le_antisymm
  · exact directedDistance_le_walkBound R id mask hArc (label u v) u v (hWalk u v)
  · unfold directedDistance
    let quiver : Quiver (Fin n) := relationQuiver R
    refine le_iInf (fun p => ?_)
    have hLength (a : Fin n) (q : Quiver.Path u a) : label u a ≤ q.length := by
      induction q with
      | nil => simp [hZero]
      | @cons b c q e ih =>
        exact (hStep u b c e.down).trans (Nat.add_le_add_right ih 1)
    exact_mod_cast hLength v p

private theorem witness_distance (u v : Vertex) :
    directedDistance witnessArc u v = distanceLabel witnessLayer u v := by
  refine distance_eq_label witnessArc (distanceLabel witnessLayer) 249324419 ?_ ?_ ?_ ?_ u v
  · decide
  · decide
  · decide
  · decide

private theorem comparison_distance (u v : Vertex) :
    directedDistance (comparison 8 2) u v = distanceLabel (fun w => w.val / 2) u v := by
  refine distance_eq_label (comparison 8 2) (distanceLabel (fun w => w.val / 2))
    265085319 ?_ ?_ ?_ ?_ u v
  · change ∀ a b : Vertex, maskArc 265085319 a b = true → layerArc (fun w => w.val / 2) a b
    decide
  · decide
  · change ∀ a b c : Vertex, layerArc (fun w => w.val / 2) b c →
      distanceLabel (fun w => w.val / 2) a c ≤ distanceLabel (fun w => w.val / 2) a b + 1
    decide
  · decide

/-- A finite distance supplies reachability even when the ambient relation
can be disconnected. The infimum over an empty path type is infinity. -/
private theorem reachable_of_distance_le {V : Type*} {R : V → V → Prop} {u v : V} {d : ℕ}
    (h : directedDistance R u v ≤ d) : @Quiver.Reachable V (relationQuiver R) u v := by
  let quiver : Quiver V := relationQuiver R
  change Nonempty (Quiver.Path u v)
  by_contra hn
  let emptyPaths : IsEmpty (Quiver.Path u v) := ⟨fun p => hn ⟨p⟩⟩
  simp [directedDistance] at h

/-- The masks use the increasing order of the seven surviving vertices. -/
private def deletionMask : Vertex → ℕ :=
  ![1947847, 1947841, 1947841, 1935555, 1935555, 1415619, 1415619, 2070979]

private theorem witness_connected : vertexConnected 2 witnessArc := by
  intro S hS
  have hSmall : S.card = 0 ∨ S.card = 1 := by omega
  rcases hSmall with hEmpty | hSingleton
  · have hS' := Finset.card_eq_zero.mp hEmpty
    subst S
    change ∀ a b : {v : Vertex // v ∉ (∅ : Finset Vertex)},
      @Quiver.Reachable _ (relationQuiver (fun u v => witnessArc u.val v.val)) a b
    intro a b
    let lift (i : Vertex) : {v : Vertex // v ∉ (∅ : Finset Vertex)} := ⟨i, by simp⟩
    have hArc : ∀ (u v : Vertex), maskArc 249324419 u v = true → witnessArc u v := by decide
    have hWalk : ∀ (u v : Vertex), walkBound 249324419 4 u v = true := by decide
    exact reachable_of_distance_le (directedDistance_le_walkBound
      (fun u v => witnessArc u.val v.val) lift 249324419 hArc 4 a.val b.val (hWalk a.val b.val))
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hSingleton
    change ∀ a b : {v : Vertex // v ∉ ({x} : Finset Vertex)},
      @Quiver.Reachable _ (relationQuiver (fun u v => witnessArc u.val v.val)) a b
    intro a b
    have a_ne : a.val ≠ x := by simpa using a.property
    have b_ne : b.val ≠ x := by simpa using b.property
    let lift (i : Fin 7) : {v : Vertex // v ∉ ({x} : Finset Vertex)} :=
      ⟨x.succAbove i, by simp⟩
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq a_ne
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq b_ne
    have ha : lift i = a := Subtype.ext hi
    have hb : lift j = b := Subtype.ext hj
    have hArc : ∀ (t : Vertex) (u v : Fin 7), maskArc (deletionMask t) u v = true →
        witnessArc (t.succAbove u) (t.succAbove v) := by decide
    have hWalk : ∀ (t : Vertex) (u v : Fin 7), walkBound (deletionMask t) 4 u v = true := by
      decide
    rw [← ha, ← hb]
    exact reachable_of_distance_le (directedDistance_le_walkBound
      (fun u v => witnessArc u.val v.val) lift (deletionMask x) (hArc x) 4 i j (hWalk x i j))

private def witnessEccentricity : Vertex → ℕ := ![4, 3, 3, 2, 3, 2, 3, 2]

private def comparisonEccentricity : Vertex → ℕ := ![3, 3, 2, 3, 2, 3, 2, 3]

private theorem eccentricity_eq_label {n : ℕ} (R : Fin n → Fin n → Prop)
    (distance : Fin n → Fin n → ℕ) (ecc : Fin n → ℕ)
    (hDist : ∀ u v, directedDistance R u v = distance u v)
    (hBound : ∀ u v, distance u v ≤ ecc u)
    (hAttain : ∀ u, ∃ v, distance u v = ecc u)
    (u : Fin n) : eccentricity R u = ecc u := by
  unfold eccentricity
  apply le_antisymm
  · refine Finset.sup_le (fun v _ => ?_)
    rw [hDist]
    exact_mod_cast hBound u v
  · obtain ⟨v, hv⟩ := hAttain u
    have hle := Finset.le_sup (f := directedDistance R u) (Finset.mem_univ v)
    simpa only [hDist, hv] using hle

private theorem witness_average : averageEccentricity witnessArc = 22 / 8 := by
  have hEcc := eccentricity_eq_label witnessArc (distanceLabel witnessLayer)
    witnessEccentricity witness_distance (by decide) (by decide)
  unfold averageEccentricity
  simp_rw [hEcc, ENat.toNat_natCast]
  norm_num [Fin.sum_univ_succ, witnessEccentricity]

private theorem comparison_average : averageEccentricity (comparison 8 2) = 21 / 8 := by
  have hEcc := eccentricity_eq_label (comparison 8 2) (distanceLabel (fun w => w.val / 2))
    comparisonEccentricity comparison_distance (by decide) (by decide)
  unfold averageEccentricity
  simp_rw [hEcc, ENat.toNat_natCast]
  norm_num [Fin.sum_univ_succ, comparisonEccentricity]

/-- The unequal-layer tournament has mean outward eccentricity `22/8`, whereas
the equal-layer tournament in the conjecture has mean `21/8`. -/
theorem result : ¬ claim := by
  intro h
  have hBound := (h 2 8 (by decide) (by decide) (by decide)
    witnessArc witness_tournament witness_connected).1
  rw [witness_average, comparison_average] at hBound
  norm_num at hBound

end D5.S3.Combinatorics.Graph.Tournaments.OsayeAverageEccentricityRefutation
