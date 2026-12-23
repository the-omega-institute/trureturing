/- GID: D5/S3/Combinatorics/SquareTilings/SquareEntropy
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop square entropy for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.ExceptionalIncidence
import D5.S3.Combinatorics.SquareTilings.SquarePackings
import D5.S3.Combinatorics.SquareTilings.TargetReduction

/-! Develop square entropy for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

namespace GKWSquareStage

abbrev SquareTiling (d : ℕ) := ↥(gkwPartitions 2 d {2} Set.univ)

noncomputable instance squareTilingFintype (d : ℕ) : Fintype (SquareTiling d) :=
  Fintype.ofFinite _

theorem squareTiling_nonempty {d : ℕ} (hd : 2 ≤ d) : Nonempty (SquareTiling d) := by
  let S : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hS : S.card = 2 := by
    unfold S
    apply Finset.card_pair
    intro h
    have hVal := congrArg Fin.val h
    exact Nat.zero_ne_one (show (0 : ℕ) = 1 from hVal)
  refine ⟨⟨Set.range (fun a => gkwSquareFace a S), ?_, ?_, ?_⟩⟩
  · rintro B ⟨a, rfl⟩
    exact ⟨2, rfl, S, a, hS, rfl⟩
  · rintro B ⟨a, rfl⟩ C ⟨b, rfl⟩ hne
    refine Set.disjoint_left.mpr fun x hxa hxb => hne ?_
    ext z
    change (∀ j ∉ S, z j = a j) ↔ (∀ j ∉ S, z j = b j)
    constructor
    · intro hz j hj
      exact (hz j hj).trans ((hxa j hj).symm.trans (hxb j hj))
    · intro hz j hj
      exact (hz j hj).trans ((hxb j hj).symm.trans (hxa j hj))
  · ext x
    exact ⟨fun _ => trivial, fun _ => Set.mem_sUnion.mpr
      ⟨gkwSquareFace x S, ⟨x, rfl⟩, fun _ _ => rfl⟩⟩

theorem squareTiling_edge_exists {d : ℕ} (P : SquareTiling d) (v : GKWPoint 2 d) :
    ∃ e : SquareEdge d, (squareIndex d e).val ∈ P.val ∧ v ∈ squareVertices d e := by
  have hv : v ∈ ⋃₀ P.val := by rw [P.property.2.2]; trivial
  obtain ⟨B, hB, hv⟩ := Set.mem_sUnion.mp hv
  obtain ⟨r, hr, hc⟩ := P.property.1 B hB
  have hr' : r = 2 := hr
  subst r
  let e : SquareEdge d := (squareIndex d).symm ⟨B, hc⟩
  refine ⟨e, ?_, ?_⟩
  · simpa [e] using hB
  · simpa [squareVertices, e] using hv

noncomputable def squareTiling_edge {d : ℕ} (P : SquareTiling d) (v : GKWPoint 2 d) :
    SquareEdge d :=
  (squareTiling_edge_exists P v).choose

theorem squareTiling_edge_mem {d : ℕ} (P : SquareTiling d) (v : GKWPoint 2 d) :
    (squareIndex d (squareTiling_edge P v)).val ∈ P.val ∧
      v ∈ squareVertices d (squareTiling_edge P v) :=
  (squareTiling_edge_exists P v).choose_spec

theorem squareTiling_edge_unique {d : ℕ} (P : SquareTiling d) (v : GKWPoint 2 d)
    (e : SquareEdge d) (he : (squareIndex d e).val ∈ P.val) (hv : v ∈ squareVertices d e) :
    squareTiling_edge P v = e := by
  apply (squareIndex d).injective
  apply Subtype.ext
  by_contra hNe
  obtain ⟨hP, hMem⟩ := squareTiling_edge_mem P v
  have hDisj := P.property.2.1 hP he hNe
  exact Set.disjoint_left.mp hDisj (by simpa [squareVertices] using hMem)
    (by simpa [squareVertices] using hv)

theorem squareTiling_edge_injective (d : ℕ) :
    Function.Injective (squareTiling_edge (d := d)) := by
  intro P Q hEq
  have hSub (A B : SquareTiling d) (h : squareTiling_edge A = squareTiling_edge B) :
      A.val ⊆ B.val := by
    intro S hS
    obtain ⟨r, hr, hc⟩ := A.property.1 S hS
    have hr' : r = 2 := hr
    subst r
    obtain ⟨v, hv⟩ := (Set.ncard_pos (s := S)).mp (by rw [gkw_cube_square_ncard hc]; decide)
    let e : SquareEdge d := (squareIndex d).symm ⟨S, hc⟩
    have he := squareTiling_edge_unique A v e (by simpa [e] using hS)
      (by simpa [squareVertices, e] using hv)
    have hB := (squareTiling_edge_mem B v).1
    rw [← h, he] at hB
    simpa [e] using hB
  exact Subtype.ext (Set.Subset.antisymm (hSub P Q hEq) (hSub Q P hEq.symm))

theorem squareEntropy_bound {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m) :
    Real.log (gkwF 2 d {2}) - (2 : ℝ)^d / 4 * Real.log (d.choose 2) ≤
      (2 : ℝ)^d * ∑ k : Fin m, ((1 / (m : ℝ)) * ((k : ℕ) / (m : ℝ)) ^ 3) *
        Real.log ((6 * ((d - 1 : ℕ) : ℝ)) / (d.choose 2) +
          (((k : ℕ) + 1 : ℝ) / (m : ℝ)) ^ 12) := by
  classical
  let vertices := squareVertices d
  let bad (P : SquareTiling d) (v : GKWPoint 2 d) :=
    (exceptionalEdges vertices (Finset.univ.image (squareTiling_edge P))).filter (fun e => v ∈ vertices e)
  have hCodegree (v u : GKWPoint 2 d) (hne : v ≠ u) :
      (Finset.univ.filter (fun e => v ∈ vertices e ∧ u ∈ vertices e)).card ≤ d - 1 := by
    simpa only [star, Finset.filter_filter] using squareVertices_codegree d v u hne.symm
  have hMem (P : SquareTiling d) (v : GKWPoint 2 d) : v ∈ vertices (squareTiling_edge P v) :=
    (squareTiling_edge_mem P v).2
  have hSame (P : SquareTiling d) (v u : GKWPoint 2 d)
      (hu : u ∈ vertices (squareTiling_edge P v)) : squareTiling_edge P u = squareTiling_edge P v :=
    squareTiling_edge_unique P u _ (squareTiling_edge_mem P v).1 hu
  have hBad P v : bad P v ⊆ Finset.univ.filter (fun e => v ∈ vertices e) := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
  have hGood P v e (hv : e ∈ Finset.univ.filter (fun e => v ∈ vertices e)) (he : e ∉ bad P v) :
      Set.InjOn (squareTiling_edge P) (↑((vertices e).erase v) : Set (GKWPoint 2 d)) ∧
        ∀ u ∈ (vertices e).erase v, squareTiling_edge P v ≠ squareTiling_edge P u := by
    have hv' := (Finset.mem_filter.mp hv).2
    apply not_exceptional_injOn vertices (squareTiling_edge P) (hMem P) e v hv'
    exact fun h => he (Finset.mem_filter.mpr ⟨h, hv'⟩)
  have hBadSum P : (∑ v, ((bad P v).card : ℝ)) ≤ (Fintype.card (GKWPoint 2 d) : ℝ) *
      (6 * ((d - 1 : ℕ) : ℝ)) := by
    exact_mod_cast exceptional_incidence_bound vertices (squareTiling_edge P) 4 (d - 1)
      (squareVertices_size d) hCodegree (hMem P) (hSame P)
  have hTiling : (Finset.univ : Finset (SquareTiling d)).Nonempty := by
    let := squareTiling_nonempty hd
    exact Finset.univ_nonempty
  have hF : (Fintype.card (SquareTiling d) : ℝ) = gkwF 2 d {2} := by
    rw [gkwF, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hV : (Fintype.card (GKWPoint 2 d) : ℝ) = (2 : ℝ)^d := by simp
  have h := finitePriorityEntropy_bound hm vertices (squareTiling_edge (d := d)) Finset.univ
    hTiling 4 (d.choose 2) (by decide) (Nat.choose_pos hd) (squareVertices_size d)
    (squareVertices_degree d) (fun P _ => hMem P) (fun P _ => hSame P)
    (squareTiling_edge_injective d).injOn bad (6 * ((d - 1 : ℕ) : ℝ))
    (fun P _ => hBad P) (fun P _ => hGood P) (fun P _ => hBadSum P)
  simpa only [Finset.card_univ, hF, hV, show 4 - 1 = (3 : ℕ) by decide,
    show 3 * 4 = (12 : ℕ) by decide, Nat.cast_ofNat] using h

end GKWSquareStage

end GKW
