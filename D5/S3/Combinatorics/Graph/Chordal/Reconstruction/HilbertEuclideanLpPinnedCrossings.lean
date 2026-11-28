/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/HilbertEuclideanLpPinnedCrossings
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/HilbertEuclideanLpPinnedCrossings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none -/

import OmegaBuild.Commands
import OmegaMath.Combinatorics.Graph.HilbertStarPotentials
import OmegaMath.Combinatorics.Graph.PinnedWordTransfer
import OmegaMath.Combinatorics.Graph.PinnedPlanarCertificate
import OmegaMath.Combinatorics.Graph.PinnedLpTemplates
import OmegaMath.Combinatorics.Graph.PinnedWalshContacts
import OmegaMath.Combinatorics.Graph.PinnedSimplexFlow

compile_only_with_mathlib

/-! # Pinned gain reconstruction and Hilbert clique stars -/

namespace SimpleGraph

open ChordalResidualExtension (Skew Triangle holonomy)
open PinnedFlow (Dual Supported divergence mass pairing)
open PinnedWordCopy (Vertex graph gain)

section Copying

variable {A B X : Type*} [Fintype A] [Nonempty A] [Fintype B]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The inherited word-core gain has unit curl. Every potential on the copy
satisfies the finite dual-flow lower bound on its maximum edge residual. -/
theorem pinned_word_core_reconstruction
    (T : SimpleGraph (A ⊕ B)) (hT : T.IsChordal) (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (g₀ : (A ⊕ B) → (A ⊕ B) → X) (hg : Skew g₀)
    (hc : ∀ a b : A, ‖g₀ (.inl a) (.inl b)‖ ≤ 1)
    (ht : ∀ a b c, Triangle T a b c → ‖holonomy g₀ a b c‖ ≤ 1)
    (φ : (A ⊕ B) → (A ⊕ B) → Dual X) (hφ : Skew φ) (hφT : Supported T φ)
    (hzero : ∀ b, divergence φ (Sum.inr b) = 0)
    (hφS : ∀ a b, φ (Sum.inl a) (Sum.inl b) = 0) (hM : 0 < mass φ) (n : ℕ) :
    (graph (n := n) T).IsChordal ∧ Skew (gain (n := n) g₀) ∧
    (∀ i j k, Triangle (graph (n := n) T) i j k →
      ‖holonomy (gain g₀) i j k‖ ≤ 1) ∧
    ∀ (u : Vertex A B n → X) (R : ℝ), 0 ≤ R →
      (∀ i j, (graph T).Adj i j → ‖gain g₀ i j + u i - u j‖ ≤ R) →
      (pairing φ g₀ - mass φ * Real.sqrt (((Fintype.card A : ℝ) - 1) / (n + 1))) /
        (mass φ + mass φ * Real.sqrt (((Fintype.card A : ℝ) - 1) / (n + 1))) ≤ R := by
  have h := PinnedWordCopy.normalized_gain (n := n) T hS g₀ hg hc ht
  refine ⟨PinnedWordCopy.isChordal_graph hT hS, h.1, h.2.2, fun u R hR hu => ?_⟩
  let e : PinnedWordCopy.Word A (n + 1) ↪ Vertex A B n := ⟨Sum.inl, Sum.inl_injective⟩
  exact PinnedWordCopy.residual_cap_ge_pinned_flow g₀ (gain g₀) e
    PinnedWordCopy.copy (fun _ _ => rfl) (fun _ _ hne => hne) h.2.1 φ hφ hφS hzero
    (fun l i j hij => by
      have hT : T.Adj i j := by_contra fun hn => hij (hφT i j hn)
      exact ⟨hT, (PinnedWordCopy.copy_adj_iff T hS l i j).mpr hT,
        PinnedWordCopy.gain_copy g₀ hg l i j⟩)
    hM u hR (fun i j hij => by
      have he : ChordalResidualExtension.residual (gain g₀) u i j =
          gain g₀ i j + u i - u j := by
        unfold ChordalResidualExtension.residual
        abel
      rw [he]
      exact hu i j hij)

/-- Every nonnegative cap that works on all copied graphs is at least the
pinned dual-flow ratio. This implies the global chordal lower bound. -/
theorem pinned_ratio_le_uniform_word_core_cap
    (T : SimpleGraph (A ⊕ B)) (hT : T.IsChordal)
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (g₀ : (A ⊕ B) → (A ⊕ B) → X) (hg : Skew g₀)
    (hc : ∀ a b : A, ‖g₀ (.inl a) (.inl b)‖ ≤ 1)
    (ht : ∀ a b c, Triangle T a b c → ‖holonomy g₀ a b c‖ ≤ 1)
    (φ : (A ⊕ B) → (A ⊕ B) → Dual X) (hφ : Skew φ) (hφT : Supported T φ)
    (hzero : ∀ b, divergence φ (Sum.inr b) = 0)
    (hφS : ∀ a b, φ (Sum.inl a) (Sum.inl b) = 0) (hM : 0 < mass φ)
    {R : ℝ} (hR : 0 ≤ R) (h :
      ∀ n, ∃ u : Vertex A B n → X, ∀ i j, (graph T).Adj i j →
        ‖gain g₀ i j + u i - u j‖ ≤ R) :
    pairing φ g₀ / mass φ ≤ R := by
  by_contra! hlt
  have hs : 1 ≤ Fintype.card A := Fintype.card_pos
  obtain ⟨n, hn⟩ := PinnedWordCopy.exists_wordLength_strict hs hM hR hlt
  obtain ⟨u, hu⟩ := h n
  have hb := (pinned_word_core_reconstruction T hT hS g₀ hg hc ht φ hφ hφT
    hzero hφS hM n).2.2.2 u R hR hu
  exact hn.not_ge hb

/-- If the template has a clique-bag tree rooted at the pinned clique, the
copied graph has a clique-bag tree of the same rooted height. -/
theorem pinned_word_core_cliqueTree {I : Type*} {T : SimpleGraph (A ⊕ B)}
    {S : SimpleGraph I} {K : I → Set (A ⊕ B)}
    (hK : IsCliqueTree S T K) (r : I) (hr : K r = Set.range (Sum.inl : A → A ⊕ B))
    (n : ℕ) :
    IsCliqueTree (PinnedWordCopy.copiedTree (C := PinnedWordCopy.Line A n) S r)
      (graph (n := n) T) (PinnedWordCopy.copiedBag K r) ∧
    (∀ (l : PinnedWordCopy.Line A n) (i : I),
      (PinnedWordCopy.copiedTree S r).dist none (PinnedWordCopy.treeMap r l i) =
        S.dist r i) ∧
    (∀ h : ℕ, (∀ i, S.dist r i ≤ h) →
      ∀ x : PinnedWordCopy.BagIndex (PinnedWordCopy.Line A n) I r,
        (PinnedWordCopy.copiedTree S r).dist none x ≤ h) := by
  exact ⟨PinnedWordCopy.copied_cliqueTree hK r hr,
    fun l i => PinnedWordCopy.copiedTree_root_distance hK.isTree r l i,
    fun _ hh => PinnedWordCopy.copiedTree_height hK.isTree r hh⟩

/-- A strict pinned dual-flow gap gives a finite word core with a uniform
strict edge residual for every potential. -/
theorem exists_pinned_word_core_crossing
    (T : SimpleGraph (A ⊕ B)) (hT : T.IsChordal)
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (g₀ : (A ⊕ B) → (A ⊕ B) → X) (hg : Skew g₀)
    (hc : ∀ a b : A, ‖g₀ (.inl a) (.inl b)‖ ≤ 1)
    (ht : ∀ a b c, Triangle T a b c → ‖holonomy g₀ a b c‖ ≤ 1)
    (φ : (A ⊕ B) → (A ⊕ B) → Dual X) (hφ : Skew φ) (hφT : Supported T φ)
    (hzero : ∀ b, divergence φ (Sum.inr b) = 0)
    (hφS : ∀ a b, φ (Sum.inl a) (Sum.inl b) = 0) (hM : 0 < mass φ)
    {R : ℝ} (hR : 0 ≤ R) (h : R < pairing φ g₀ / mass φ) :
    ∃ (n : ℕ) (Q : ℝ), R < Q ∧
      (graph (n := n) T).IsChordal ∧ Skew (gain (n := n) g₀) ∧
      (∀ i j k, Triangle (graph (n := n) T) i j k →
        ‖holonomy (gain g₀) i j k‖ ≤ 1) ∧
      ∀ u : Vertex A B n → X, ∃ i j, (graph T).Adj i j ∧
        Q < ‖gain g₀ i j + u i - u j‖ := by
  have hs : 1 ≤ Fintype.card A := Fintype.card_pos
  obtain ⟨n, hn⟩ := PinnedWordCopy.exists_wordLength_strict hs hM hR h
  let b := (pairing φ g₀ - mass φ * Real.sqrt (((Fintype.card A : ℝ) - 1) / (n + 1))) /
    (mass φ + mass φ * Real.sqrt (((Fintype.card A : ℝ) - 1) / (n + 1)))
  have hb₀ : R < b := hn
  let Q := (R + b) / 2
  have hRQ : R < Q := by dsimp [Q]; linarith
  have hQb : Q < b := by dsimp [Q]; linarith
  obtain ⟨hG, hg', ht', hbound⟩ :=
    pinned_word_core_reconstruction T hT hS g₀ hg hc ht φ hφ hφT hzero hφS hM n
  refine ⟨n, Q, hRQ, hG, hg', ht', fun u => ?_⟩
  by_contra! ha
  exact hQb.not_ge (hbound u Q (hR.trans hRQ.le) ha)

end Copying

/-- Clique stars with finite vertex sets admit the stated uniform Hilbert
gain reconstruction bound. A root-to-leaf separator may be empty. -/
theorem hilbert_star_of_cliques_gain_potential
    {V I E : Type*} [Finite V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} (T : CliqueTree G I) (root : I)
    (hroot : T.parent root = none) (hleaf : ∀ i, i ≠ root → T.parent i = some root)
    (g : V → V → E) (hg : Skew g)
    (ht : ∀ i j k, Triangle G i j k → ‖holonomy g i j k‖ ≤ 1) :
    (∃ u : V → E, ∀ i j, G.Adj i j → ‖g i j + u i - u j‖ ≤
      2 - (2 - Real.sqrt 2) / (1 + Real.sqrt (1 + 2 * Real.sqrt 2) - Real.sqrt 2)) ∧
    (2 - (2 - Real.sqrt 2) / (1 + Real.sqrt (1 + 2 * Real.sqrt 2) - Real.sqrt 2) : ℝ)
      < 1621 / 1000 := by
  have he : HilbertStar.bound =
      2 - (2 - Real.sqrt 2) / (1 + Real.sqrt (1 + 2 * Real.sqrt 2) - Real.sqrt 2) := by
    unfold HilbertStar.bound HilbertStar.weight HilbertStar.edgeRadius HilbertStar.radius
    rw [div_eq_mul_inv]
  rw [← he]
  refine ⟨?_, HilbertStar.bound_lt⟩
  obtain ⟨u, hu⟩ := HilbertStar.exists_clique_star_potential T root hroot hleaf g hg ht
  refine ⟨u, fun i j hij => ?_⟩
  have hh := hu i j hij
  unfold ChordalResidualExtension.residual at hh
  convert hh using 2 <;> abel

section HeightTwo

noncomputable def heightTwoValue : ℝ :=
  (3 + 2 * Real.sqrt 2) / (2 * Real.sqrt (1 + 2 * Real.sqrt 2))

/-- The scalar minimax in the height-two orthogonal-simplex family has
its maximum at the largest transverse radius. -/
theorem height_two_simplex_scalar_minimax :
    (∀ z t : ℝ, 0 ≤ z → 0 ≤ t → t ≤ Real.sqrt 2 →
      z ^ 2 + t ^ 2 ≤ (1 + Real.sqrt 2) ^ 2 →
      ∃ p : ℝ, max |p| (Real.sqrt ((z - p) ^ 2 + t ^ 2)) ≤ heightTwoValue) ∧
    (∀ p : ℝ, heightTwoValue ≤ max |p|
      (Real.sqrt ((Real.sqrt (1 + 2 * Real.sqrt 2) - p) ^ 2 +
        (Real.sqrt 2) ^ 2))) ∧
    (148939 / 100000 : ℝ) < heightTwoValue := by
  let r := Real.sqrt 2
  let a := Real.sqrt (1 + 2 * r)
  let q := heightTwoValue
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha₀ : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha : a ^ 2 = 1 + 2 * r := Real.sq_sqrt (by positivity)
  have hq : 2 * a * q = (1 + r) ^ 2 := by
    change 2 * a * ((3 + 2 * r) / (2 * a)) = _
    field_simp
    nlinarith
  have hq₀ : 0 < q := by
    change 0 < (3 + 2 * r) / (2 * a)
    positivity
  have hra : r ≤ a := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) ha₀.le
    rw [ha, hr]
    nlinarith
  have hqr : r ≤ q := by
    apply le_of_mul_le_mul_left (b := 2 * a)
    · nlinarith only [hq, ha, hr, sq_nonneg (a - r)]
    · positivity
  have hqa : q ≤ a := by
    apply le_of_mul_le_mul_left (b := 2 * a)
    · rw [hq]
      nlinarith only [ha, hr, show 1 ≤ 2 * r by nlinarith [hr, hr₀]]
    · positivity
  refine ⟨?_, ?_, ?_⟩
  · intro z t hz ht ht' hbudget
    change t ≤ r at ht'
    change z ^ 2 + t ^ 2 ≤ (1 + r) ^ 2 at hbudget
    by_cases hzq : z ≤ q
    · refine ⟨z, max_le (by rwa [abs_of_nonneg hz]), ?_⟩
      rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq ht]
      exact ht'.trans hqr
    let u := Real.sqrt ((1 + r) ^ 2 - t ^ 2)
    have htSq := pow_le_pow_left₀ ht ht' 2
    have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
    have hu : u ^ 2 = (1 + r) ^ 2 - t ^ 2 :=
      Real.sq_sqrt (by linarith only [hbudget, sq_nonneg z])
    have hzu : z ≤ u :=
      le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hu₀ (by linarith only [hu, hbudget])
    have hau : a ≤ u := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hu₀
      nlinarith only [hu, ha, hr, htSq]
    have hs := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hzq)) (sub_le_sub_right hzu q) 2
    have hm := mul_le_mul_of_nonneg_right hau (show 0 ≤ 2 * q by positivity)
    refine ⟨q, max_le (by rw [abs_of_nonneg hq₀.le]) ?_⟩
    apply (Real.sqrt_le_iff).2
    exact ⟨hq₀.le, by nlinarith only [hs, hm, hq, hu]⟩
  · intro p
    change q ≤ max |p| (Real.sqrt ((a - p) ^ 2 + r ^ 2))
    by_cases hp : q ≤ |p|
    · exact hp.trans (le_max_left _ _)
    have hlt : p ≤ q := (le_abs_self p).trans (le_of_not_ge hp)
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hqa) (sub_le_sub_left hlt a) 2
    have hlow : q ≤ Real.sqrt ((a - p) ^ 2 + r ^ 2) := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by positivity)]
      nlinarith only [hsq, hq, ha, hr]
    exact hlow.trans (le_max_right _ _)
  · have hrl : (14142135 / 10000000 : ℝ) < r := by
      by_contra! h
      have hs := pow_le_pow_left₀ hr₀ h 2
      rw [hr] at hs
      norm_num at hs
    have hru : r < 14142136 / 10000000 := by
      by_contra! h
      have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 14142136 / 10000000) h 2
      rw [hr] at hs
      norm_num at hs
    have hau : a < 19566368 / 10000000 := by
      by_contra! h
      have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 19566368 / 10000000) h 2
      rw [ha] at hs
      norm_num at hs
      linarith
    change (148939 / 100000 : ℝ) < (3 + 2 * r) / (2 * a)
    apply (lt_div_iff₀ (by positivity)).2
    linarith

end HeightTwo

section FiniteCrossing

variable {X : Type*} [NormedAddCommGroup X]

/-- A finite chordal unit-curl gain whose optimal residual exceeds the threshold
by a uniform positive margin over all potentials. -/
def StrictChordalCrossing (X : Type*) [NormedAddCommGroup X] (R : ℝ) : Prop :=
  ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (g : Fin m → Fin m → X) (Q : ℝ),
    R < Q ∧ G.IsChordal ∧ Skew g ∧
    (∀ i j k, Triangle G i j k → ‖holonomy g i j k‖ ≤ 1) ∧
    ∀ u : Fin m → X, ∃ i j, G.Adj i j ∧ Q < ‖g i j + u i - u j‖

private theorem strict_crossing_of_witness {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsChordal) {g : V → V → X} (hg : Skew g)
    (ht : ∀ i j k, Triangle G i j k → ‖holonomy g i j k‖ ≤ 1)
    {R Q : ℝ} (hRQ : R < Q)
    (hu : ∀ u : V → X, ∃ i j, G.Adj i j ∧ Q < ‖g i j + u i - u j‖) :
    StrictChordalCrossing X R := by
  classical
  let e := (Fintype.equivFin V).symm
  refine ⟨_, G.comap e, (fun i j => g (e i) (e j)), Q, hRQ,
    hG.comap e.toEmbedding, (fun i j => hg (e i) (e j)), ?_, ?_⟩
  · exact fun i j k h => ht (e i) (e j) (e k) h
  · intro u
    obtain ⟨i, j, hij, hres⟩ := hu (u ∘ e.symm)
    refine ⟨e.symm i, e.symm j, ?_, ?_⟩
    · simpa only [SimpleGraph.comap_adj, e.apply_symm_apply] using hij
    · simpa only [Function.comp_apply, e.apply_symm_apply] using hres

private theorem crossing_of_pinned_template {A B : Type*} [Fintype A] [Nonempty A]
    [Fintype B] [NormedSpace ℝ X] (T : SimpleGraph (A ⊕ B)) (hT : T.IsChordal)
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B)))
    (g : (A ⊕ B) → (A ⊕ B) → X) (hg : Skew g)
    (hc : ∀ a b : A, ‖g (.inl a) (.inl b)‖ ≤ 1)
    (ht : ∀ a b c, Triangle T a b c → ‖holonomy g a b c‖ ≤ 1)
    (φ : (A ⊕ B) → (A ⊕ B) → Dual X) (hφ : Skew φ) (hφT : Supported T φ)
    (hzero : ∀ b, divergence φ (Sum.inr b) = 0)
    (hφS : ∀ a b, φ (Sum.inl a) (Sum.inl b) = 0)
    {R : ℝ} (hR : 0 ≤ R) (hgap : R * mass φ < pairing φ g) :
    StrictChordalCrossing X R := by
  have hnum : 0 < pairing φ g :=
    (mul_nonneg hR (PinnedFlow.mass_nonneg φ)).trans_lt hgap
  have hM := PinnedFlow.mass_pos_of_pairing_pos hnum
  obtain ⟨n, Q, hQ, hG, hγ, hcurl, hu⟩ := exists_pinned_word_core_crossing T hT hS g hg hc ht
    φ hφ hφT hzero hφS hM hR ((lt_div_iff₀ hM).mpr hgap)
  exact strict_crossing_of_witness hG hγ hcurl hQ hu

theorem StrictChordalCrossing.mono {R Q : ℝ} (h : StrictChordalCrossing X Q) (hRQ : R ≤ Q) :
    StrictChordalCrossing X R := by
  obtain ⟨m, G, g, C, hC, hG, hg, hc, hu⟩ := h
  exact ⟨m, G, g, C, hRQ.trans_lt hC, hG, hg, hc, hu⟩

end FiniteCrossing

section Euclidean

open scoped BigOperators InnerProductSpace

/-- The planar rational template gives a strict residual above 1.16557. -/
theorem euclideanPlane_pinned_crossing :
    StrictChordalCrossing (EuclideanSpace ℝ (Fin 2)) (116557 / 100000) ∧
      2 / Real.sqrt 3 < (116557 / 100000 : ℝ) := by
  classical
  let e : (Fin 5 ⊕ Fin 3) ≃ Fin 8 := finSumFinEquiv
  let G := PinnedEuclidean.Planar.graph.comap e
  let g u v := PinnedEuclidean.Planar.gain (e u) (e v)
  let φ u v := PinnedEuclidean.Planar.dualFlow (e u) (e v)
  have hold (a : Fin 5) : PinnedEuclidean.Planar.old (e (.inl a)) := a.isLt
  have hfresh (b : Fin 3) : ¬ PinnedEuclidean.Planar.old (e (.inr b)) := by
    change ¬ 5 + b.val < 5
    omega
  have hS : G.IsClique (Set.range (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 3)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    change PinnedEuclidean.Planar.graph.Adj (e (.inl a)) (e (.inl b))
    refine ⟨fun h => hab (e.injective h), ⟨0, ?_, ?_⟩⟩
    all_goals
      have ha := a.isLt
      have hb := b.isLt
      fin_cases a <;> fin_cases b <;> decide
  refine ⟨?_, ?_⟩
  · refine crossing_of_pinned_template G
      (PinnedEuclidean.Planar.graph_isChordal.comap e.toEmbedding) hS g
      (fun u v => PinnedEuclidean.Planar.gain_skew (e u) (e v))
      (fun a b => PinnedEuclidean.Planar.old_edge_cap _ _ (hold a) (hold b))
      (fun u v w h => PinnedEuclidean.Planar.triangle_cap _ _ _ h) φ
      (fun u v => PinnedEuclidean.Planar.dualFlow_skew (e u) (e v))
      (fun u v h => PinnedEuclidean.Planar.dualFlow_supported (e u) (e v) h)
      (fun b => (PinnedFlow.divergence_reindex e _ _).trans
        (PinnedEuclidean.Planar.dualFlow_fresh_balance _ (hfresh b)))
      (fun a b => PinnedEuclidean.Planar.dualFlow_nonold _ _ (hold a) (hold b))
      (by norm_num) ?_
    rw [show PinnedFlow.mass φ = _ from PinnedFlow.mass_reindex e _,
      show PinnedFlow.pairing φ g = _ from PinnedFlow.pairing_reindex e _ _]
    linarith [PinnedEuclidean.Planar.dualFlow_strict_copy_margin]
  · have h := PinnedEuclidean.Planar.strict_planar_jung_comparison
    have hs : 0 < Real.sqrt 3 := by positivity
    have hs₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have he : 2 / Real.sqrt 3 = Real.sqrt (4 / 3 : ℝ) := by
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3), div_pow, hs₂]
      norm_num
    simpa only [he] using h

private theorem euclidean_crossing_from_dimension_three (d : ℕ) (hd : 3 ≤ d) :
    StrictChordalCrossing (EuclideanSpace ℝ (Fin d))
      (Real.sqrt (2 * (d : ℝ) / (d + 1))) := by
  classical
  let Y := EuclideanSpace ℝ (Fin d)
  let e := (PinnedEuclidean.vertexEquiv (d + 1) d).symm
  let T := (PinnedEuclidean.graph (d + 1) d).comap e
  let f (u v : PinnedEuclidean.Vertex (d + 1) d) : Dual Y :=
    InnerProductSpace.toDualMap ℝ Y (PinnedEuclidean.euclideanOrientedFlow d u v)
  let ψ := PinnedFlow.skewCompletion f
  let g u v := PinnedEuclidean.euclideanGain d (e u) (e v)
  let φ u v := ψ (e u) (e v)
  have hT := (PinnedEuclidean.graph_isChordal (d + 1) d).comap e.toEmbedding
  have hold (v : Fin (d + 1) ⊕ Fin d) : (e (.inl v)).old := by cases v <;> trivial
  have hS : T.IsClique (Set.range (Sum.inl : (Fin (d + 1) ⊕ Fin d) → _)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    refine ⟨fun h => hab (e.injective h), ?_⟩
    cases a <;> cases b <;> trivial
  have hφ : PinnedFlow.Supported T φ := by
    intro u v huv
    have huv' : ¬ (PinnedEuclidean.graph (d + 1) d).Adj (e v) (e u) :=
      fun h => huv h.symm
    simp [φ, ψ, PinnedFlow.skewCompletion, f,
      PinnedEuclidean.euclidean_flow_supported d (e u) (e v) huv,
      PinnedEuclidean.euclidean_flow_supported d (e v) (e u) huv']
  have hzero (b : Bool) : PinnedFlow.divergence φ (.inr b) = 0 := by
    rw [show PinnedFlow.divergence φ (.inr b) = _ from
      PinnedFlow.divergence_reindex e ψ _]
    unfold PinnedFlow.divergence ψ PinnedFlow.skewCompletion f
    simp_rw [← map_sub]
    have hb := PinnedEuclidean.euclidean_flow_fresh_divergence d hd
    cases b
    · simpa only [e, PinnedEuclidean.vertexEquiv, LinearIsometry.map_sum, map_sub, map_zero]
        using congrArg (InnerProductSpace.toDualMap ℝ Y) hb.1
    · simpa only [e, PinnedEuclidean.vertexEquiv, LinearIsometry.map_sum, map_sub, map_zero]
        using congrArg (InnerProductSpace.toDualMap ℝ Y) hb.2
  have hoff (a b : Fin (d + 1) ⊕ Fin d) : φ (.inl a) (.inl b) = 0 := by
    simp [φ, ψ, PinnedFlow.skewCompletion, f, PinnedEuclidean.euclidean_flow_nonold d
      (e (.inl a)) (e (.inl b)) (hold a) (hold b),
      PinnedEuclidean.euclidean_flow_nonold d (e (.inl b)) (e (.inl a)) (hold b) (hold a)]
  have hdata := PinnedEuclidean.euclidean_flow_certificate d hd
  have hpair : PinnedFlow.pairing φ g = PinnedEuclidean.pairing (1 / (d : ℝ)) := by
    rw [show PinnedFlow.pairing φ g = _ from PinnedFlow.pairing_reindex e ψ _,
      PinnedFlow.skewCompletion_pairing f _ (PinnedEuclidean.euclideanGain_skew d)]
    simp_rw [PinnedEuclidean.sum_vertex, f, InnerProductSpace.toDualMap_apply_apply,
      PinnedEuclidean.euclideanOrientedFlow, PinnedEuclidean.euclideanGain]
    simpa [PinnedEuclidean.euclideanOrientedFlow, PinnedEuclidean.euclideanGain,
      PinnedEuclidean.gain, add_assoc] using hdata.1
  have hmass : PinnedFlow.mass φ ≤ PinnedEuclidean.mass (1 / (d : ℝ)) := by
    rw [show PinnedFlow.mass φ = PinnedFlow.mass ψ from PinnedFlow.mass_reindex e ψ]
    refine (PinnedFlow.skewCompletion_mass_le f).trans_eq ?_
    simp_rw [PinnedEuclidean.sum_vertex, f, LinearIsometry.norm_map,
      PinnedEuclidean.euclideanOrientedFlow]
    simpa [PinnedEuclidean.euclideanOrientedFlow, add_assoc] using hdata.2.1
  have hrad := PinnedEuclidean.radius_dimension d (by omega)
  refine crossing_of_pinned_template T hT hS g
    (fun u v => PinnedEuclidean.euclideanGain_skew d (e u) (e v))
    (fun a b => PinnedEuclidean.euclideanGain_old_cap d hd _ _ (hold a) (hold b))
    (fun u v w h => PinnedEuclidean.euclideanGain_triangle_cap d hd _ _ _ h)
    φ (fun u v => PinnedFlow.skewCompletion_skew f (e u) (e v))
    hφ hzero hoff (Real.sqrt_nonneg _) ?_
  rw [hpair, ← hrad]
  exact (mul_le_mul_of_nonneg_left hmass (by unfold PinnedEuclidean.radius; positivity)).trans_lt
    hdata.2.2

/-- Every Euclidean dimension at least two has a finite chordal witness above
twice its Jung constant. -/
theorem euclidean_all_dimensions_pinned_crossing (d : ℕ) (hd : 2 ≤ d) :
    StrictChordalCrossing (EuclideanSpace ℝ (Fin d))
      (Real.sqrt (2 * (d : ℝ) / (d + 1))) := by
  by_cases he : d = 2
  · subst d
    refine euclideanPlane_pinned_crossing.1.mono ?_
    norm_num only [Nat.cast_ofNat]
    convert PinnedEuclidean.Planar.strict_planar_jung_comparison.le using 2 <;> norm_num
  · exact euclidean_crossing_from_dimension_three d (by omega)

end Euclidean

section FiniteLp

open PinnedLp

/-- Finite signed-pair sites give a chordal crossing for the upper range of
real exponents. The coordinates carry the finite ell-p norm. -/
theorem lp_signed_pair_pinned_crossing (p : ℝ) (hp : 2 ≤ p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by exact_mod_cast (show (1 : ℝ) ≤ p by linarith)⟩
    ∃ (D : Type) (_ : Fintype D),
      StrictChordalCrossing (Space p D) ((2 : ℝ) ^ (1 / min p (p / (p - 1)))) := by
  classical
  let q := p / (p - 1)
  have hp₁ : 1 < p := by linarith
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp₁
  letI : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by exact_mod_cast hpq.symm.lt.le⟩
  obtain ⟨r, t, hr, ht, _, hcurl, hzero, hM, hratio⟩ :=
    exists_signedPair_strict_flow hp hpq
  letI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let x := normalizedPairSite (p := p) false (I := Fin r)
  let y := normalizedPairSite (p := p) true (I := Fin r)
  let f := pairDual (p := p) q false (I := Fin r)
  let h := pairDual (p := p) q true (I := Fin r)
  let Y (a : Fin r × Fin r) := (7 / 10 : ℝ) • x a.1 + (13 / 20 : ℝ) • y a.2
  let Z (a : Fin r × Fin r) := (26 / 25 : ℝ) • x a.1 + y a.2
  let G := PinnedLp.graph (Fin r) (Fin r)
  have hcard : 2 ≤ Fintype.card (Fin r) := by simpa using hr
  refine ⟨PairCoordinates (Fin r), inferInstance, ?_⟩
  exact crossing_of_pinned_template G (PinnedLp.graph_isPEO (Fin r) (Fin r)).isChordal
    (old_isClique (Fin r) (Fin r)) (PinnedLp.gain Y Z) (PinnedLp.gain_skew Y Z)
    (gain_old_edge_cap (signedPair_gain_bounds hp hcard)) hcurl
    (flow f h t) (flow_skew f h t) (flow_supported f h t) hzero (flow_old_old f h t)
    (Real.rpow_nonneg (by norm_num) _) ((lt_div_iff₀ hM).mp hratio)

end FiniteLp


section Hilbert

open PinnedSimplex

private theorem crossing_of_simplex_certificate {h : ℕ} {C : Rational.Data h}
    (H : Rational.Certificate C) (ht : 0 ≤ C.threshold) :
    StrictChordalCrossing (Ambient C.sizes) (C.threshold : ℝ) := by
  classical
  letI : Nonempty (Label C.sizes) := ⟨fun r => ⟨0, H.sizes_pos r⟩⟩
  obtain ⟨hg, hc, hcurl⟩ := H.normalized_gain
  exact crossing_of_pinned_template (PinnedSimplex.graph C.sizes)
    (graph_chordal C.sizes) (old_clique C.sizes) H.gain hg hc hcurl
    H.flow H.flow_skew H.flow_supported H.flow_fresh_zero H.flow_old_zero
    (by exact_mod_cast ht) (H.flow_strict_pairing ht)

/-- The finite height-three orthogonal-simplex template crosses three halves. -/
theorem hilbert_pinned_crossing_three_halves :
    StrictChordalCrossing (Ambient Rational.heightThree.sizes) (3 / 2) := by
  apply (crossing_of_simplex_certificate Rational.height_three_certificate
      (by norm_num [Rational.heightThree])).mono
  norm_num [Rational.heightThree]

/-- The finite height-fourteen orthogonal-simplex template crosses 1.53225. -/
theorem hilbert_pinned_crossing_153225 :
    StrictChordalCrossing (Ambient Rational.heightFourteen.sizes) (153225 / 100000) := by
  convert crossing_of_simplex_certificate Rational.height_fourteen_certificate
    (by norm_num [Rational.heightFourteen]) using 1
  norm_num [Rational.heightFourteen]

end Hilbert


section AllFiniteLp

open PinnedLp

/-- Every real exponent strictly between one and infinity admits a finite
chordal crossing above the real Lp Jung threshold. -/
theorem lp_all_exponents_pinned_crossing (p : ℝ) (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by exact_mod_cast hp.le⟩
    ∃ (D : Type) (_ : Fintype D),
      StrictChordalCrossing (Space p D) ((2 : ℝ) ^ (1 / min p (p / (p - 1)))) := by
  classical
  by_cases hp₂ : 2 ≤ p
  · exact lp_signed_pair_pinned_crossing p hp₂
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  letI : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by exact_mod_cast hpq.symm.lt.le⟩
  obtain ⟨d, t, hd, ht, _, hc, hcurl, hzero, hM, hratio⟩ :=
    Walsh.exists_strict_flow (le_of_not_ge hp₂) hpq
  let x := Walsh.site (p := p) d false
  let y := Walsh.site (p := p) d true
  let f := Walsh.dual (p := p) q d false
  let h := Walsh.dual (p := p) q d true
  let Y (a : Walsh.Index d × Walsh.Index d) :=
    (13 / 20 : ℝ) • x a.1 + (57 / 100 : ℝ) • y a.2
  let Z (a : Walsh.Index d × Walsh.Index d) := (27 / 25 : ℝ) • x a.1 + y a.2
  let G := PinnedLp.graph (Walsh.Index d) (Walsh.Index d)
  refine ⟨Walsh.Coordinates d, inferInstance, ?_⟩
  exact crossing_of_pinned_template G (PinnedLp.graph_isPEO _ _).isChordal
    (old_isClique _ _) (PinnedLp.gain Y Z) (PinnedLp.gain_skew Y Z) hc hcurl
    (flow f h t) (flow_skew f h t) (flow_supported f h t) hzero (flow_old_old f h t)
    (Real.rpow_nonneg (by norm_num) _) ((lt_div_iff₀ hM).mp hratio)

end AllFiniteLp


end SimpleGraph
