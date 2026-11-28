/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/HilbertEuclideanLpPinnedCrossings
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/HilbertEuclideanLpPinnedCrossings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite pinned-template copying, Jung crossings, and Hilbert clique-star potentials. -/

import OmegaBuild.Commands
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.HilbertStarPotentials
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedWordTransfer
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedPlanarCertificate
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.DimensionThree
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.DimensionEleven
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.LastBlockRealization
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedLpTemplates
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedCertificates.IntervalStep
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedWalshContacts
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.PinnedCrossings.PinnedSimplexFlow
import D5.S3.Combinatorics.Graph.Chordal.EliminationForest
import D5.S3.Combinatorics.Graph.Chordal.CliqueTreeBanachPotential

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
      have hT : T.Adj i j := by
        by_contra hn
        exact hij (hφT i j hn)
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
  have hrone : 1 ≤ r := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hr₀
    rw [hr]
    norm_num
  have h2a : 0 < 2 * a := by positivity
  have hqr : r ≤ q := by
    refine le_of_mul_le_mul_left ?_ h2a
    nlinarith only [hq, ha, hr, sq_nonneg (a - r)]
  have hqa : q ≤ a := by
    refine le_of_mul_le_mul_left ?_ h2a
    rw [hq]
    nlinarith only [ha, hr, hrone]
  refine ⟨?_, ?_, ?_⟩
  · intro z t hz ht ht' hbudget
    change t ≤ r at ht'
    change z ^ 2 + t ^ 2 ≤ (1 + r) ^ 2 at hbudget
    by_cases hzq : z ≤ q
    · refine ⟨z, max_le (by rwa [abs_of_nonneg hz]) ?_⟩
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

private theorem crossing_of_word_core_at {A B X : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : SimpleGraph (A ⊕ B)) (hT : T.IsChordal)
    (hS : T.IsClique (Set.range (Sum.inl : A → A ⊕ B))) (g : (A ⊕ B) → (A ⊕ B) → X)
    (hg : Skew g) (hc : ∀ a b : A, ‖g (.inl a) (.inl b)‖ ≤ 1)
    (ht : ∀ a b c, Triangle T a b c → ‖holonomy g a b c‖ ≤ 1)
    (φ : (A ⊕ B) → (A ⊕ B) → Dual X) (hφ : Skew φ) (hsupp : Supported T φ)
    (hzero : ∀ b, divergence φ (.inr b) = 0)
    (hoff : ∀ a b, φ (Sum.inl a) (Sum.inl b) = 0) (hM : 0 < mass φ)
    (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hgap : let b := Real.sqrt (((Fintype.card A : ℝ) - 1) / (n + 1))
      R < (pairing φ g - mass φ * b) / (mass φ + mass φ * b)) :
    StrictChordalCrossing X R := by
  obtain ⟨hG, hskew, hcurl, hbound⟩ :=
    pinned_word_core_reconstruction T hT hS g hg hc ht φ hφ hsupp hzero hoff hM n
  let b := Real.sqrt (((Fintype.card A : ℝ) - 1) / (n + 1))
  let cap := (pairing φ g - mass φ * b) / (mass φ + mass φ * b)
  change R < cap at hgap
  let Q := (R + cap) / 2
  have hRQ : R < Q := by dsimp [Q]; linarith only [hgap]
  have hQ : Q < cap := by dsimp [Q]; linarith only [hgap]
  refine strict_crossing_of_witness hG hskew hcurl hRQ (fun u => ?_)
  by_contra! hu
  exact hQ.not_ge (hbound u Q (hR.trans hRQ.le) hu)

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
    · have he : e (.inr false) = PinnedEuclidean.Vertex.p := rfl
      rw [he, ← map_sum, hb.1, map_zero]
    · have he : e (.inr true) = PinnedEuclidean.Vertex.q := rfl
      rw [he, ← map_sum, hb.2, map_zero]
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

section LastBlock

open PinnedSimplex PinnedSimplex.LastBlock

private theorem StrictChordalCrossing.isometryEquiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℝ} (h : StrictChordalCrossing X R) (e : X ≃ₗᵢ[ℝ] Y) :
    StrictChordalCrossing Y R := by
  obtain ⟨m, T, g, Q, hRQ, hT, hg, hc, hu⟩ := h
  refine ⟨m, T, fun i j => e (g i j), Q, hRQ, hT, ?_, ?_, ?_⟩
  · intro i j
    change e (g j i) = -e (g i j)
    rw [hg i j, map_neg]
  · intro i j k ht
    change ‖e (g i j) + e (g j k) - e (g i k)‖ ≤ 1
    rw [← map_add, ← map_sub, e.norm_map]
    exact hc i j k ht
  · intro v
    obtain ⟨i, j, hij, hres⟩ := hu (e.symm ∘ v)
    refine ⟨i, j, hij, ?_⟩
    simpa only [Function.comp_apply, ← e.norm_map (g i j + e.symm (v i) - e.symm (v j)),
      map_sub, map_add, e.apply_symm_apply] using hres

private theorem last_block_finite_witness {h n q : ℕ} {m : Fin h → ℕ}
    {C : Data m n q} (H : C.Certificate) :
    StrictChordalCrossing (EuclideanSpace ℝ (Fin (n + q))) (C.threshold : ℝ) := by
  classical
  letI : Nonempty (Label (sizes m q)) := ⟨fun i => ⟨0, by
    by_cases hi : i.val < h
    · have hn := H.early_sizes ⟨i.val, hi⟩
      simpa [sizes, hi] using (show 0 < m ⟨i.val, hi⟩ by omega)
    · simp [sizes, hi]⟩⟩
  let T := PinnedSimplex.graph (sizes m q)
  let k := C.length - 1
  have hk : ((k : ℕ) : ℝ) + 1 = C.length := by
    exact_mod_cast (Nat.sub_add_cancel H.length_pos)
  have hgap := H.dual_corrected_ratio
  have hw : StrictChordalCrossing (Space n q) (C.threshold : ℝ) :=
    crossing_of_word_core_at T (graph_chordal _) (old_clique _) C.realGain
      C.realGain_skew H.old_gain_cap H.triangle_cap C.dualFlow C.dualFlow_skew
      H.dual_supported H.dual_balance C.dual_nonold H.dual_mass_pos k
      (by exact_mod_cast H.threshold_nonneg) (by simpa only [hk] using hgap)
  exact hw.isometryEquiv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv)

/-- The dimension-three certificate gives a finite residual above 1.2408. -/
theorem euclideanThree_pinned_crossing :
    StrictChordalCrossing (EuclideanSpace ℝ (Fin 3)) (12408 / 10000) ∧
      Real.sqrt (3 / 2) < (12408 / 10000 : ℝ) := by
  constructor
  · have h := last_block_finite_witness DimensionThree.certificate
    convert h using 1
    norm_num [DimensionThree.threshold_eq]
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 12408 / 10000)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num

/-- The dimension-eleven certificate exceeds 1.4145, and therefore also
exceeds twice the Hilbert Jung constant. -/
theorem euclideanEleven_pinned_crossing :
    StrictChordalCrossing (EuclideanSpace ℝ (Fin 11)) (14145 / 10000) ∧
      Real.sqrt 2 < (14145 / 10000 : ℝ) := by
  constructor
  · have h := last_block_finite_witness DimensionEleven.certificate
    convert h using 1
    norm_num [DimensionEleven.threshold_eq]
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0 : ℝ) ≤ 14145 / 10000)
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

end LastBlock

section FiniteLp

open PinnedLp

/-- Finite signed-pair sites give a chordal crossing for the upper range of
real exponents. The coordinates carry the finite ell-p norm. -/
theorem lp_signed_pair_pinned_crossing (p : ℝ) (hp : 2 ≤ p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    ∃ (D : Type) (_ : Fintype D),
      StrictChordalCrossing (Space p D) ((2 : ℝ) ^ (1 / min p (p / (p - 1)))) := by
  classical
  let q := p / (p - 1)
  have hp₁ : 1 < p := by linarith
  letI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp₁.le⟩
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp₁
  letI : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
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
  exact crossing_of_pinned_template G
    (PinnedElimination.isChordal_of_isPEO (PinnedLp.graph_isPEO (Fin r) (Fin r)))
    (old_isClique (Fin r) (Fin r)) (PinnedLp.gain Y Z) (PinnedLp.gain_skew Y Z)
    (gain_old_edge_cap (signedPair_gain_bounds hp hcard)) hcurl
    (flow f h t) (flow_skew f h t) (flow_supported f h t) hzero (flow_old_old f h t)
    (Real.rpow_nonneg (by norm_num) _) ((lt_div_iff₀ hM).mp hratio)

end FiniteLp


section Hilbert

open PinnedSimplex

private theorem crossing_of_simplex_certificate {h : ℕ} {C : Rational.Data h}
    (H : Rational.Certificate C) (ht : 0 ≤ C.threshold) (n : ℕ)
    (hgap : let b := Real.sqrt (((Fintype.card (Label C.sizes) : ℝ) - 1) / (n + 1))
      (C.threshold : ℝ) <
        (pairing H.flow H.gain - mass H.flow * b) / (mass H.flow + mass H.flow * b)) :
    StrictChordalCrossing (Ambient C.sizes) (C.threshold : ℝ) := by
  classical
  letI : Nonempty (Label C.sizes) := ⟨fun r => ⟨0, H.sizes_pos r⟩⟩
  obtain ⟨hg, hc, hcurl⟩ := H.normalized_gain
  exact crossing_of_word_core_at (PinnedSimplex.graph C.sizes)
    (graph_chordal C.sizes) (old_clique C.sizes) H.gain hg hc hcurl
    H.flow H.flow_skew H.flow_supported H.flow_fresh_zero H.flow_old_zero
    (H.flow_mass_pos ht) n (by exact_mod_cast ht) hgap

/-- A word core of length ten to the sixteenth over the height-three
orthogonal-simplex template gives a finite Hilbert crossing above three halves. -/
theorem hilbert_pinned_crossing_three_halves :
    StrictChordalCrossing (Ambient Rational.heightThree.sizes) (3 / 2) := by
  have hn : (((10 ^ 16 - 1 : ℕ) : ℝ) + 1) = 10 ^ 16 := by norm_num
  apply (crossing_of_simplex_certificate Rational.height_three_certificate
      (by norm_num [Rational.heightThree]) (10 ^ 16 - 1) ?_).mono
  · norm_num [Rational.heightThree]
  · have h := Rational.height_three_word_ratio
    dsimp only at h ⊢
    rw [hn]
    simpa only [show (Rational.heightThree.threshold : ℝ) = 7503 / 5000 by
      norm_num [Rational.heightThree]] using h

/-- A word core of length ten to the hundredth over the height-fourteen
orthogonal-simplex template gives a finite Hilbert crossing above 1.53225. -/
theorem hilbert_pinned_crossing_153225 :
    StrictChordalCrossing (Ambient Rational.heightFourteen.sizes) (153225 / 100000) := by
  have hn : (((10 ^ 100 - 1 : ℕ) : ℝ) + 1) = 10 ^ 100 := by norm_num
  have h := crossing_of_simplex_certificate Rational.height_fourteen_certificate
    (by norm_num [Rational.heightFourteen]) (10 ^ 100 - 1) (by
      have h := Rational.height_fourteen_word_ratio
      dsimp only at h ⊢
      rw [hn]
      simpa only [show (Rational.heightFourteen.threshold : ℝ) = 6129 / 4000 by
        norm_num [Rational.heightFourteen]] using h)
  convert h using 1
  norm_num [Rational.heightFourteen]

private theorem exists_height_two_weight {R : ℝ} (hR : 0 ≤ R)
    (h : R < heightTwoValue) :
    ∃ m : ℕ, 2 ≤ m ∧ R < Real.sqrt (1 - 1 / (m : ℝ)) * heightTwoValue := by
  have hq : 0 < heightTwoValue := hR.trans_lt h
  let t := R / heightTwoValue
  have ht₀ : 0 ≤ t := div_nonneg hR hq.le
  have ht₁ : t < 1 := (div_lt_iff₀ hq).mpr (by simpa using h)
  have hb : 0 < 1 - t ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr ht₁) (by positivity : 0 < 1 + t)]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - t ^ 2))
  let m := k + 2
  have hm : 2 ≤ m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hkm : (k : ℝ) < (m : ℝ) := by exact_mod_cast (show k < m by omega)
  have hlt : 1 / (m : ℝ) < 1 - t ^ 2 := by
    apply (div_lt_iff₀ hm').mpr
    have hh := (div_lt_iff₀ hb).mp (hk.trans hkm)
    linarith only [hh]
  have ht : t < Real.sqrt (1 - 1 / (m : ℝ)) := by
    apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by linarith only [hlt, sq_nonneg t])]
    linarith only [hlt]
  exact ⟨m, hm, (div_lt_iff₀ hq).mp ht⟩

/-- Every nonnegative threshold below the exact height-two scalar value is
crossed by a finite word-core copy of a height-two simplex template. -/
theorem height_two_simplex_limit_crossing {R : ℝ} (hR : 0 ≤ R) (h : R < heightTwoValue) :
    ∃ m : ℕ, 2 ≤ m ∧ StrictChordalCrossing (Ambient (fun _ : Fin 2 => m)) R := by
  classical
  obtain ⟨m, hm, hgap⟩ := exists_height_two_weight hR h
  let sizes : Fin 2 → ℕ := fun _ => m
  letI : Nonempty (Label sizes) := ⟨fun i => ⟨0, by change 0 < m; omega⟩⟩
  obtain ⟨g, φ, hg, hc, hcurl, hφ, hsupp, hzero, hoff, hpair⟩ :=
    height_two_template m hm hR hgap
  exact ⟨m, hm, crossing_of_pinned_template (PinnedSimplex.graph sizes)
    (graph_chordal sizes) (old_clique sizes) g hg hc hcurl φ hφ hsupp hzero hoff hR hpair⟩

end Hilbert


section AllFiniteLp

open PinnedLp

/-- Every real exponent strictly between one and infinity admits a finite
chordal crossing above the real Lp Jung threshold. -/
theorem lp_all_exponents_pinned_crossing (p : ℝ) (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
    ∃ (D : Type) (_ : Fintype D),
      StrictChordalCrossing (Space p D) ((2 : ℝ) ^ (1 / min p (p / (p - 1)))) := by
  classical
  by_cases hp₂ : 2 ≤ p
  · exact lp_signed_pair_pinned_crossing p hp₂
  let q := p / (p - 1)
  letI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  letI : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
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
  exact crossing_of_pinned_template G
    (PinnedElimination.isChordal_of_isPEO (PinnedLp.graph_isPEO _ _))
    (old_isClique _ _) (PinnedLp.gain Y Z) (PinnedLp.gain_skew Y Z) hc hcurl
    (flow f h t) (flow_skew f h t) (flow_supported f h t) hzero (flow_old_old f h t)
    (Real.rpow_nonneg (by norm_num) _) ((lt_div_iff₀ hM).mp hratio)

private theorem StrictChordalCrossing.of_retract {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℝ} (h : StrictChordalCrossing X R) (e : X →ₗᵢ[ℝ] Y)
    (P : Y →ₗ[ℝ] X) (hP : ∀ v, ‖P v‖ ≤ ‖v‖)
    (hleft : ∀ x, P (e x) = x) : StrictChordalCrossing Y R := by
  obtain ⟨m, T, g, Q, hRQ, hT, hg, hc, hu⟩ := h
  refine ⟨m, T, fun i j => e (g i j), Q, hRQ, hT, ?_, ?_, ?_⟩
  · intro i j
    change e (g j i) = -e (g i j)
    rw [hg i j, map_neg]
  · intro i j k ht
    change ‖e (g i j) + e (g j k) - e (g i k)‖ ≤ 1
    rw [← map_add, ← map_sub, e.norm_map]
    exact hc i j k ht
  · intro v
    obtain ⟨i, j, hij, hres⟩ := hu (P ∘ v)
    refine ⟨i, j, hij, hres.trans_le ?_⟩
    simpa only [Function.comp_apply, map_add, map_sub, hleft] using
      hP (e (g i j) + v i - v j)

/-- Finite step functions on the unit interval give the same strict crossings in real Lp. -/
theorem lp_unit_interval_pinned_crossing (p : ℝ) (hp : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
    StrictChordalCrossing (IntervalSpace p) ((2 : ℝ) ^ (1 / min p (p / (p - 1)))) := by
  classical
  letI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨D, instD, hD⟩ := lp_all_exponents_pinned_crossing p hp
  letI : Fintype D := instD
  have hne : Nonempty D := by
    by_contra! hn
    letI : IsEmpty D := hn
    obtain ⟨m, T, g, Q, hQ, _, _, _, hu⟩ := hD
    obtain ⟨i, j, _, hres⟩ := hu (fun _ => 0)
    have hzero : g i j = 0 := by
      apply PiLp.ext
      intro k
      exact isEmptyElim k
    simp only [hzero, add_zero, sub_zero, norm_zero] at hres
    exact hres.not_ge ((Real.rpow_nonneg (by norm_num) _).trans hQ.le)
  letI : Nonempty D := hne
  obtain ⟨e, P, hleft, hP⟩ := Step.exists_retract (D := D) hp.le
  exact hD.of_retract e P.toLinearMap hP hleft

end AllFiniteLp


end SimpleGraph
