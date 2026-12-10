/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidFiles
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATBipyramidFiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Number the bipyramid vertices and rows, including the malformed-input fallback, and certify the paired binary table, its size, and the equivalence with raw SAT. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidGluing
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFaceCompleteness

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidFiles
open Complexity KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
open KleinOctantSATAxisTableWords (Table parse file parse_iff file_bounds)
open KleinOctantSATAxisColorReduction (endpoints Source SimpleRows Colorable selectGraph select_correct select_simple)
open KleinOctantSATAxisClosedEdges (Paired panel)
open KleinOctantSATBipyramidGluing (Vertex Row faces attach)
set_option autoImplicit false

private def site (G : Table 2) : Vertex (Fin G.vertices) (Fin G.rows) ≃ Fin (G.vertices+G.rows*6) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def table (G : Table 2) : Table 3 where
  vertices := G.vertices+G.rows*6
  rows := G.rows*12
  atIndex r := site G ∘ faces (endpoints G) (finProdFinEquiv.symm r)

theorem row_indices (G : Table 2) (e : Fin G.rows) (r : Fin 12) (i : Fin 3) :
    ((table G).atIndex (finProdFinEquiv (e,r)) i).val =
      match panel r i with
      | .inl b => (G.atIndex e (if b then 1 else 0)).val
      | .inr j => G.vertices+e.val*6+j.val := by
  simp only [table,Function.comp_apply,Equiv.symm_apply_apply,faces]
  cases eq : panel r i with
  | inl b => cases b <;> rfl
  | inr j => simp [attach,site,finProdFinEquiv]; omega

theorem paired_rows (G : Table 2) (h : SimpleRows G) : Paired (table G).atIndex := by
  intro s i j ne
  let idx : Row (Fin G.rows) ≃ Fin (G.rows*12) := finProdFinEquiv
  obtain ⟨t,⟨apart,⟨a,ha⟩,⟨b,hb⟩⟩,only⟩ := KleinOctantSATBipyramidGluing.paired (endpoints G) h (idx.symm s) i j ne
  have pos (u : Row (Fin G.rows)) (k : Fin 3) : (table G).atIndex (idx u) k=site G (faces (endpoints G) u k) := by
    simp [table,idx]
  refine ⟨idx t,⟨fun eq => apart (idx.eq_symm_apply.mpr eq),
    ⟨a,(pos t a).trans (congrArg (site G) ha)⟩,⟨b,(pos t b).trans (congrArg (site G) hb)⟩⟩,?_⟩
  rintro u ⟨neq,⟨c,hc⟩,⟨d,hd⟩⟩
  apply idx.symm.injective
  rw [Equiv.symm_apply_apply]
  exact only _ ⟨fun eq => neq (idx.symm.injective eq),⟨c,(site G).injective hc⟩,⟨d,(site G).injective hd⟩⟩

theorem correct (G : Table 2) : (∃ a,∀ r,Legal ((table G).atIndex r) a) ↔ Colorable G := by
  let eq := KleinOctantSATBipyramidGluing.assignments (endpoints G)
  constructor
  · rintro ⟨a,ok⟩
    have b : Solution (faces (endpoints G)) := ⟨a ∘ site G,fun r => by
      have h := ok (finProdFinEquiv r)
      simp only [table,Equiv.symm_apply_apply] at h
      exact h⟩
    exact ⟨_,(eq.symm b).property⟩
  · rintro ⟨a,ok⟩
    let b := eq ⟨a,ok⟩
    refine ⟨b.val ∘ (site G).symm,fun r => ?_⟩
    simpa [table,Legal,Function.comp_def] using b.property (finProdFinEquiv.symm r)

def reduce (w : Word) := file (table (selectGraph w))

theorem paired_output (w : Word) : ∃ T, parse 3 (reduce w)=some T ∧ Paired T.atIndex :=
  ⟨_,(parse_iff ..).mpr rfl,paired_rows _ (select_simple w)⟩

theorem graph_iff (w : Word) : Source w ↔ KleinOctantSATAxisFaceNP.faces (reduce w) := by
  rw [← select_correct,← correct]
  constructor
  · rintro ⟨a,ok⟩; exact ⟨_,rfl,a,ok⟩
  · rintro ⟨T,eq,a,ok⟩
    have x := (parse_iff _ T).mpr eq
    have y := (parse_iff _ (table (selectGraph w))).mpr (show reduce w=_ from rfl)
    rw [y] at x
    cases x; exact ⟨a,ok⟩

theorem sat_iff (w : Word) : SAT.SAT w ↔ KleinOctantSATAxisFaceNP.faces (reduce (KleinOctantSATFormulaGraphWords.reduce w)) :=
  (KleinOctantSATFormulaGraphWords.word_iff w).trans (graph_iff _)

theorem file_length (G : Table 2) : (file (table G)).length≤
    G.vertices+18*G.rows+2+36*G.rows*(G.vertices+6*G.rows) := by
  have h := (file_bounds (table G)).2
  change (file (table G)).length≤G.vertices+G.rows*6+G.rows*12+2+G.rows*12*(3*(G.vertices+G.rows*6)) at h
  nlinarith only [h]

theorem output_length (w : Word) : (reduce w).length≤5000*(w.length+1)^2 := by
  let G := selectGraph w
  have branch : G.vertices+G.rows≤w.length ∨ G=KleinOctantSATAxisColorReduction.clique := by
    dsimp only [G,KleinOctantSATAxisColorReduction.selectGraph]
    cases p : parse 2 w with
    | none => exact Or.inr rfl
    | some U =>
      by_cases s : SimpleRows U
      · left
        simp only [s,ite_true]
        rw [(parse_iff ..).mp p]
        have := (file_bounds U).1; omega
      · simp [s]
  change (file (table G)).length≤_
  have size := file_length G
  rcases branch with h|h
  · have mul := Nat.mul_le_mul (show 36*G.rows≤36*w.length by omega)
      (show G.vertices+6*G.rows≤6*w.length by omega)
    nlinarith only [size,mul,h,Nat.zero_le G.vertices,Nat.zero_le G.rows]
  · rw [h]
    have actual : (file (table KleinOctantSATAxisColorReduction.clique)).length=4062 := by decide +kernel
    rw [actual]; nlinarith only [Nat.zero_le w.length, Nat.zero_le (w.length^2)]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATBipyramidFiles
