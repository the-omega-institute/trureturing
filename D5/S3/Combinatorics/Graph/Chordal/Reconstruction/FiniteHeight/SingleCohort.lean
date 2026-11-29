/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/SingleCohort
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gain reconstruction by one pivot per birth bag. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CliqueTreeBirth
import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension

/-! # Single-cohort separators -/

namespace SimpleGraph.FiniteHeight

open ChordalResidualExtension (Skew Triangle holonomy residual_skew)

private noncomputable def cohortBase {V I E : Type*} [AddZeroClass E]
    (born : V → I) (depth : I → ℕ) (pivot : I → V) (g : V → V → E) (b : I) : E :=
  if _hd : depth (born (pivot b)) < depth b then
    cohortBase born depth pivot g (born (pivot b)) + g (pivot (born (pivot b))) (pivot b)
  else 0
termination_by depth b
decreasing_by exact _hd

/-- A common pivot gives residual at most one on edges within a birth cohort.
If each separator lies in a single cohort, an entering edge adds at most one curl. -/
theorem single_cohort_potential {V I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : SimpleGraph I} {G : SimpleGraph V} {K : I → Set V}
    (hK : IsCliqueTree T G K) (r : I)
    (hcohort : ∀ b x y, x ∈ K b → y ∈ K b →
      birthBag hK r x ≠ b → birthBag hK r y ≠ b →
      birthBag hK r x = birthBag hK r y)
    (g : V → V → E) (hg : Skew g)
    (ht : ∀ a b c, Triangle G a b c → ‖holonomy g a b c‖ ≤ 1) :
    ∃ u : V → E, ∀ x y, G.Adj x y → ‖g x y + u x - u y‖ ≤ 2 := by
  classical
  by_cases hV : Nonempty V
  swap
  · exact ⟨fun _ => 0, fun x _ _ => (hV ⟨x⟩).elim⟩
  let R := RootedAncestors.ofTree hK.isTree r
  let born := birthBag hK r
  let pivot (b : I) : V :=
    if h : ∃ v, v ∈ K b ∧ born v ≠ b then h.choose
    else if h : (K b).Nonempty then h.some else Classical.choice hV
  have pivot_mem (b : I) (hb : (K b).Nonempty) : pivot b ∈ K b := by
    by_cases h : ∃ v, v ∈ K b ∧ born v ≠ b
    · simpa only [pivot, dite_eq_left h] using h.choose_spec.1
    · simpa only [pivot, dite_eq_right h, dite_eq_left hb] using hb.some_mem
  have pivot_earlier (b : I) (hb : ∃ v, v ∈ K b ∧ born v ≠ b) : born (pivot b) ≠ b := by
    simpa only [pivot, dite_eq_left hb] using hb.choose_spec.2
  have birth_mem (v : V) : v ∈ K (born v) := mem_birthBag hK r v
  have birth_lt {v : V} {b : I} (hv : v ∈ K b) (hne : born v ≠ b) :
      R.depth (born v) < R.depth b := by
    obtain ⟨hle, hancestor⟩ := birthBag_ancestor hK r hv
    change R.depth (born v) ≤ R.depth b at hle
    change R.atDepth b (R.depth (born v)) = born v at hancestor
    apply lt_of_le_of_ne hle
    intro heq
    rw [heq, R.atDepth_self] at hancestor
    exact hne hancestor.symm
  have curl {a b c : V} (hab : a = b ∨ G.Adj a b) (hbc : b = c ∨ G.Adj b c)
      (hac : a = c ∨ G.Adj a c) : ‖holonomy g a b c‖ ≤ 1 := by
    rcases hab with rfl | hab
    · simp [holonomy, hg.diagonal]
    rcases hbc with rfl | hbc
    · simp [holonomy, hg.diagonal]
    rcases hac with rfl | hac
    · simp [holonomy, hg b a, hg.diagonal]
    exact ht _ _ _ ⟨hab, hbc, hac⟩
  have near {b : I} {x y : V} (hx : x ∈ K b) (hy : y ∈ K b) : x = y ∨ G.Adj x y :=
    (eq_or_ne x y).imp_right (hK.clique b hx hy)
  let u (v : V) := cohortBase born R.depth pivot g (born v) + g (pivot (born v)) v
  have same {x y : V} (hxy : born x = born y) : ‖ChordalResidualExtension.residual g u x y‖ ≤ 1 := by
    have hx : x ∈ K (born x) := birth_mem x
    have hy : y ∈ K (born x) := hxy.symm ▸ birth_mem y
    have hp := pivot_mem (born x) ⟨x, hx⟩
    have heq : ChordalResidualExtension.residual g u x y = holonomy g (pivot (born x)) x y := by
      unfold ChordalResidualExtension.residual holonomy
      dsimp only [u]
      rw [← hxy]
      abel
    rw [heq]
    exact curl (near hp hx) (near hx hy) (near hp hy)
  have forward {x y : V} (hxy : G.Adj x y) (hle : R.depth (born x) ≤ R.depth (born y)) :
      ‖ChordalResidualExtension.residual g u x y‖ ≤ 2 := by
    by_cases he : born x = born y
    · exact (same he).trans (by norm_num)
    let b := born y
    let p := pivot b
    have hx : x ∈ K b := (adj_birthBag_of_depth_le hK r hxy hle).1
    have hy : y ∈ K b := birth_mem y
    have hp : p ∈ K b := pivot_mem b ⟨y, hy⟩
    have hpold : born p ≠ b := pivot_earlier b ⟨x, hx, he⟩
    have hpb : R.depth (born p) < R.depth b := birth_lt hp hpold
    have hxp : born x = born p := hcohort b x p hx hp he hpold
    have hbase : cohortBase born R.depth pivot g b = u p := by
      rw [cohortBase, dite_eq_left hpb]
    have huy : u y = u p + g p y := by
      change cohortBase born R.depth pivot g b + g p y = _
      rw [hbase]
    have heq : ChordalResidualExtension.residual g u x y = ChordalResidualExtension.residual g u x p - holonomy g x p y := by
      unfold ChordalResidualExtension.residual holonomy
      rw [huy]
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (by
      have h₁ := same hxp
      have h₂ := curl (near hx hp) (near hp hy) (Or.inr hxy)
      linarith)
  refine ⟨u, fun x y hxy => ?_⟩
  have hxy' : ‖ChordalResidualExtension.residual g u x y‖ ≤ 2 := by
    rcases le_total (R.depth (born x)) (R.depth (born y)) with h | h
    · exact forward hxy h
    · have hfit := forward hxy.symm h
      rw [residual_skew hg u x y, norm_neg] at hfit
      exact hfit
  have heq : g x y + u x - u y = ChordalResidualExtension.residual g u x y := by
    unfold ChordalResidualExtension.residual
    abel
  rwa [heq]

end SimpleGraph.FiniteHeight
