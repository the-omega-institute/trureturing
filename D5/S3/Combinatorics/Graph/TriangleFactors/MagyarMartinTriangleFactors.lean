/- GID: D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.claim; result=D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.result; claim=D5/S3/Combinatorics/Graph/TriangleFactors/MagyarMartinTriangleFactors.claim
   digest: A balanced tripartite graph without a triangle factor has triangle factors in its two- and three-clone blow-ups. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Set.Card

/-!
Csaba Magyar and Ryan R. Martin, "Tripartite Version of the Corrádi–Hajnal Theorem",
arXiv:1605.06647v1, Sections 1.1–1.2 and Conjecture 5.1 (p. 21).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors

open Finset

/-- A partition of the entire vertex set into three-vertex cliques. -/
public def HasTriangleFactor {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ F : Finset (Finset V), (∀ T ∈ F, G.IsNClique 3 T) ∧
    (∀ v : V, ∃! T, T ∈ F ∧ v ∈ T)

/-- An edge joins two clones exactly when their original vertices are adjacent. -/
public def blowUp {V : Type*} (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) :=
  G.comap Prod.fst

/-- Conjecture 5.1, over finite simple graphs relabelled on `Fin n`. -/
public def claim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℕ), 0 < t →
    HasTriangleFactor (blowUp G t) ∧ HasTriangleFactor (blowUp G (t + 1)) →
    HasTriangleFactor G

private def triangle {V : Type*} [DecidableEq V] (a b c : V) : Finset V := {a, b, c}

private def rows : List (Finset (Fin 33)) :=
  [triangle 3 4 5, triangle 6 7 8, triangle 9 10 11, triangle 12 13 14,
   triangle 15 16 17, triangle 18 19 20, triangle 21 22 23,
   triangle 24 25 26, triangle 27 28 29, triangle 30 31 32]

private def spokes : List (Finset (Fin 33)) :=
  [triangle 0 3 9, triangle 0 6 12, triangle 1 4 13, triangle 1 7 10,
   triangle 2 5 11, triangle 2 8 14,
   triangle 0 15 24, triangle 0 18 27, triangle 0 21 30,
   triangle 1 16 28, triangle 1 19 31, triangle 1 22 25,
   triangle 2 17 32, triangle 2 20 26, triangle 2 23 29]

private def together (a b : Fin 33) : Bool :=
  (rows ++ spokes).any (fun T => decide (a ∈ T ∧ b ∈ T))

private def graph : SimpleGraph (Fin 33) where
  Adj a b := a ≠ b ∧ together a b = true
  symm.symm a b h := by
    refine ⟨h.1.symm, ?_⟩
    have ht := h.2
    simp only [together, List.any_eq_true, decide_eq_true_eq] at ht ⊢
    obtain ⟨T, hT, ha, hb⟩ := ht
    exact ⟨T, hT, hb, ha⟩
  loopless.irrefl _ h := h.1 rfl

private instance : DecidableRel graph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ together a b = true))

/-- Checking ordered neighbour pairs checks all cliques through the specified vertex. -/
private theorem incident {v : Fin 33} {allowed : Finset (Finset (Fin 33))}
    (check : ∀ a b, graph.Adj v a → graph.Adj v b → graph.Adj a b →
      triangle v a b ∈ allowed)
    {T : Finset (Fin 33)} (hT : graph.IsNClique 3 T) (hv : v ∈ T) :
    T ∈ allowed := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hT
  rcases (show v = a ∨ v = b ∨ v = c from by simpa using hv) with rfl | rfl | rfl
  · exact check b c hab hac hbc
  · simpa only [triangle, insert_comm] using check a c hab.symm hbc hac
  · have perm : triangle v a b = ({a, b, v} : Finset _) := by
      ext x
      simp only [triangle, mem_insert, mem_singleton]
      tauto
    exact perm ▸ check a b hac.symm hbc.symm hab

private def hubChoices : Finset (Finset (Fin 33)) :=
  {triangle 0 3 9, triangle 0 6 12, triangle 0 15 24,
   triangle 0 18 27, triangle 0 21 30}

private theorem atHub {T : Finset (Fin 33)} (hT : graph.IsNClique 3 T) (h0 : 0 ∈ T) :
    T ∈ hubChoices :=
  incident (by decide +kernel) hT h0

/-- Starting at a spoke through hub 0, the next left vertex forces a second
spoke. Its right row then forces a distinct spoke through hub 0. -/
private theorem forcedSpokes {F : Finset (Finset (Fin 33))}
    (cliques : ∀ T ∈ F, graph.IsNClique 3 T)
    (cover : ∀ v : Fin 33, ∃! T, T ∈ F ∧ v ∈ T)
    {first leftRow spoke rightRow last : Finset (Fin 33)} {a b c d : Fin 33}
    (hfirst : first ∈ F)
    (hleft : ∀ i j, graph.Adj b i → graph.Adj b j → graph.Adj i j →
      triangle b i j ∈ ({leftRow, spoke} : Finset _))
    (hright : ∀ i j, graph.Adj d i → graph.Adj d j → graph.Adj i j →
      triangle d i j ∈ ({rightRow, last} : Finset _))
    (ha : a ∈ first) (hal : a ∈ leftRow) (hfl : first ≠ leftRow)
    (hc : c ∈ spoke) (hcr : c ∈ rightRow) (hsr : spoke ≠ rightRow)
    (h0f : 0 ∈ first) (h0l : 0 ∈ last) (hneq : first ≠ last) : False := by
  have hunique (v : Fin 33) {A B : Finset (Fin 33)}
      (hA : A ∈ F ∧ v ∈ A) (hB : B ∈ F ∧ v ∈ B) : A = B :=
    (cover v).unique hA hB
  obtain ⟨T, ⟨hTF, hbT⟩, _⟩ := cover b
  have hT := incident hleft (cliques T hTF) hbT
  have hs : spoke ∈ F := by
    rcases (show T = leftRow ∨ T = spoke from by simpa using hT) with rfl | rfl
    · exact (hfl (hunique a ⟨hfirst, ha⟩ ⟨hTF, hal⟩)).elim
    · exact hTF
  obtain ⟨U, ⟨hUF, hdU⟩, _⟩ := cover d
  have hU := incident hright (cliques U hUF) hdU
  have hl : last ∈ F := by
    rcases (show U = rightRow ∨ U = last from by simpa using hU) with rfl | rfl
    · exact (hsr (hunique c ⟨hs, hc⟩ ⟨hUF, hcr⟩)).elim
    · exact hUF
  exact hneq (hunique 0 ⟨hfirst, h0f⟩ ⟨hl, h0l⟩)

set_option maxHeartbeats 3000000 in
private theorem noBaseFactor : ¬ HasTriangleFactor graph := by
  rintro ⟨F, cliques, cover⟩
  obtain ⟨T, ⟨hTF, h0⟩, _⟩ := cover 0
  have hT := atHub (cliques T hTF) h0
  simp only [hubChoices, mem_insert, mem_singleton] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl
  · exact forcedSpokes cliques cover (a := 3) (b := 4) (c := 13) (d := 12)
      (leftRow := (triangle 3 4 5)) (spoke := (triangle 1 4 13))
      (rightRow := (triangle 12 13 14)) (last := (triangle 0 6 12)) hTF
      (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h0 (by decide) (by decide)
  · exact forcedSpokes cliques cover (a := 6) (b := 7) (c := 10) (d := 9)
      (leftRow := (triangle 6 7 8)) (spoke := (triangle 1 7 10))
      (rightRow := (triangle 9 10 11)) (last := (triangle 0 3 9)) hTF
      (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h0 (by decide) (by decide)
  · exact forcedSpokes cliques cover (a := 15) (b := 16) (c := 28) (d := 27)
      (leftRow := (triangle 15 16 17)) (spoke := (triangle 1 16 28))
      (rightRow := (triangle 27 28 29)) (last := (triangle 0 18 27)) hTF
      (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h0 (by decide) (by decide)
  · exact forcedSpokes cliques cover (a := 18) (b := 19) (c := 31) (d := 30)
      (leftRow := (triangle 18 19 20)) (spoke := (triangle 1 19 31))
      (rightRow := (triangle 30 31 32)) (last := (triangle 0 21 30)) hTF
      (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h0 (by decide) (by decide)
  · exact forcedSpokes cliques cover (a := 21) (b := 22) (c := 25) (d := 24)
      (leftRow := (triangle 21 22 23)) (spoke := (triangle 1 22 25))
      (rightRow := (triangle 24 25 26)) (last := (triangle 0 15 24)) hTF
      (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) h0 (by decide) (by decide)

/-- The certificate labels clone `s` of vertex `v` by `v + 33 * s`. -/
private def clone {t : ℕ} [NeZero t] (label : ℕ) : Fin 33 × Fin t :=
  (Fin.ofNat _ label, Fin.ofNat _ (label / 33))

private def lift {t : ℕ} [NeZero t] (a b c : ℕ) : Finset (Fin 33 × Fin t) :=
  triangle (clone a) (clone b) (clone c)

private def factorTwo : List (Finset (Fin 33 × Fin 2)) :=
  [lift 0 3 9, lift 6 12 33, lift 1 4 13, lift 7 10 34, lift 2 5 11, lift 8 14 35,
   lift 36 37 38, lift 39 40 41, lift 42 43 44, lift 45 46 47,
   lift 15 16 17, lift 48 49 50, lift 18 19 20, lift 51 52 53,
   lift 21 22 23, lift 54 55 56, lift 24 25 26, lift 57 58 59,
   lift 27 28 29, lift 60 61 62, lift 30 31 32, lift 63 64 65]

private def factorThree : List (Finset (Fin 33 × Fin 3)) :=
  [lift 0 15 24, lift 18 27 33, lift 21 30 66, lift 1 16 28, lift 19 31 34,
   lift 22 25 67, lift 2 17 32, lift 20 26 35, lift 23 29 68,
   lift 3 4 5, lift 36 37 38, lift 69 70 71, lift 6 7 8, lift 39 40 41, lift 72 73 74,
   lift 9 10 11, lift 42 43 44, lift 75 76 77, lift 12 13 14, lift 45 46 47, lift 78 79 80,
   lift 48 49 50, lift 81 82 83, lift 51 52 53, lift 84 85 86, lift 54 55 56, lift 87 88 89,
   lift 57 58 59, lift 90 91 92, lift 60 61 62, lift 93 94 95, lift 63 64 65, lift 96 97 98]

private instance {t : ℕ} : DecidableRel (blowUp graph t).Adj := fun a b =>
  inferInstanceAs (Decidable (graph.Adj a.1 b.1))

private theorem fromCertificate {t : ℕ} (blocks : List (Finset (Fin 33 × Fin t)))
    (cliques : blocks.all (fun T => decide ((blowUp graph t).IsNClique 3 T)) = true)
    (cover : ∀ v : Fin 33 × Fin t, blocks.countP (fun T => decide (v ∈ T)) = 1) :
    HasTriangleFactor (blowUp graph t) := by
  refine ⟨blocks.toFinset, ?_, fun v => ?_⟩
  · intro T hT
    exact of_decide_eq_true (List.all_eq_true.mp cliques T (List.mem_toFinset.mp hT))
  · have hv := cover v
    rw [List.countP_eq_length_filter] at hv
    obtain ⟨T, hT⟩ := List.length_eq_one_iff.mp hv
    have single : blocks.toFinset.filter (v ∈ ·) = {T} := by
      ext U
      have memEq : U ∈ blocks.filter (fun A => decide (v ∈ A)) ↔ U ∈ [T] := by rw [hT]
      simpa using memEq
    refine ⟨T, ?_, fun U hU => ?_⟩
    · exact mem_filter.mp (single ▸ mem_singleton_self T)
    · have : U ∈ blocks.toFinset.filter (v ∈ ·) := mem_filter.mpr hU
      rwa [single, mem_singleton] at this

private def color (v : Fin 33) : Fin 3 :=
  if v.val < 3 then Fin.ofNat _ v.val
  else if v.val < 9 ∨ 15 ≤ v.val ∧ v.val < 24 then Fin.ofNat _ (v.val + 1)
  else Fin.ofNat _ (v.val + 2)

private theorem partiteDegree (v : Fin 33) (k : Fin 3) :
    Set.ncard {w | color w = k ∧ graph.Adj v w} =
      (Finset.univ.filter (fun w => color w = k ∧ graph.Adj v w)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext w
  simp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- The certified graph has three independent parts of size 11. Its minimum
number of neighbours in another part is two, attained at vertex 3 in color 0.
The two- and three-clone blow-ups have triangle factors and the base graph does not. -/
public def balancedCounterexample :
    {G : SimpleGraph (Fin 33) // ∃ col : Fin 33 → Fin 3,
      (∀ ⦃u v⦄, G.Adj u v → col u ≠ col v) ∧
      (∀ k, (Finset.univ.filter (fun v => col v = k)).card = 11) ∧
      (∀ v k, col v ≠ k →
        2 ≤ Set.ncard {w | col w = k ∧ G.Adj v w}) ∧
      col 3 ≠ 0 ∧ Set.ncard {w | col w = 0 ∧ G.Adj 3 w} = 2 ∧
      HasTriangleFactor (blowUp G 2) ∧ HasTriangleFactor (blowUp G 3) ∧
      ¬ HasTriangleFactor G} := by
  refine ⟨graph, color, ?_, ?_, ?_, ?_, ?_, ?_, ?_, noBaseFactor⟩
  · decide +kernel
  · decide +kernel
  · simp only [partiteDegree]
    decide +kernel
  · decide
  · rw [partiteDegree]
    decide +kernel
  · exact fromCertificate factorTwo (by decide +kernel) (by decide +kernel)
  · exact fromCertificate factorThree (by decide +kernel) (by decide +kernel)

/-- The literal conjecture fails at `t = 2`. -/
public theorem result : ¬ claim := by
  intro h
  obtain ⟨_, _, _, _, _, _, hTwo, hThree, hBase⟩ := balancedCounterexample.property
  exact hBase (h 33 balancedCounterexample.val 2 (by decide) ⟨hTwo, hThree⟩)

end D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors
