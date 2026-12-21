/- GID: D5/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/MatchingLabelLimit
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Finset.Sort, mathlib/module/Mathlib.Analysis.SpecificLimits.Basic]
   utility: none
   digest: Finite label averages converge pointwise to the uniform equation (13) determinant average. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

open scoped BigOperators Topology Classical
open Filter Finset Function

namespace D5.S3.Combinatorics.Graph.Polynomials.MatchingLabelLimit

variable {V : Type*} [Fintype V]

/-- The edge entry is the sign of the column label minus the row label. -/
noncomputable def comparisonMatrix {k : ℕ} (G : SimpleGraph V)
    (f : V → Fin k) : Matrix V V ℂ :=
  fun u v => if G.Adj u v then
    if f u < f v then 1 else if f v < f u then -1 else 0
  else 0

variable [DecidableEq V] in
/-- Equation (13) at the complex evaluation point x and with s = I. -/
noncomputable def matchingEval {k : ℕ} (G : SimpleGraph V) (x : ℂ)
    (f : V → Fin k) : ℂ :=
  (Matrix.diagonal (fun _ : V => x) + Complex.I • comparisonMatrix G f).det

variable [DecidableEq V] in
noncomputable def finiteLabelAverage (G : SimpleGraph V) (m : ℕ) (x : ℂ) : ℂ :=
  (∑ f : V → Fin (m + 1), matchingEval G x f) /
    ((m + 1 : ℕ) : ℂ) ^ Fintype.card V

variable [DecidableEq V] in
private noncomputable def bijectiveLabelAverage (G : SimpleGraph V) (x : ℂ) : ℂ :=
  (∑ e : V ≃ Fin (Fintype.card V), matchingEval G x e) / (Fintype.card V).factorial

private noncomputable def injectiveLabels (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Finset (V → Fin k) :=
  univ.filter Function.Injective

private noncomputable def tiedLabels (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) :
    Finset (V → Fin k) :=
  univ \ injectiveLabels V k

private def labelImage {k : ℕ} (f : V → Fin k) : Finset (Fin k) := univ.image f

private theorem card_labelImage {k : ℕ} (f : V ↪ Fin k) :
    (labelImage f).card = Fintype.card V := by
  exact (card_image_of_injective univ f.injective).trans card_univ

private noncomputable def imageLabelsEquiv {k : ℕ} (f : V ↪ Fin k) : V ≃ labelImage f :=
  Equiv.ofBijective (fun v => ⟨f v, mem_image_of_mem f (mem_univ _)⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h), by
      intro b
      obtain ⟨v, _, hv⟩ := mem_image.mp b.property
      exact ⟨v, Subtype.ext hv⟩⟩

/-- The increasing rank of each vertex label inside the image of an injective map. -/
private noncomputable def labelRank {k : ℕ} (f : V ↪ Fin k) : V ≃ Fin (Fintype.card V) :=
  (imageLabelsEquiv f).trans
    ((labelImage f).orderIsoOfFin (card_labelImage f)).symm.toEquiv

private noncomputable def rankedEmbedding {k : ℕ}
    (s : {s : Finset (Fin k) // s.card = Fintype.card V})
    (e : V ≃ Fin (Fintype.card V)) : V ↪ Fin k :=
  e.toEmbedding.trans (s.val.orderEmbOfFin s.property).toEmbedding

private theorem order_embedding_rank {k : ℕ} (f : V ↪ Fin k) (v : V) :
    (labelImage f).orderEmbOfFin (card_labelImage f) (labelRank f v) = f v := by
  rw [← coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val
    (((labelImage f).orderIsoOfFin (card_labelImage f)).apply_symm_apply (imageLabelsEquiv f v))

private theorem image_rankedEmbedding {k : ℕ}
    (s : {s : Finset (Fin k) // s.card = Fintype.card V})
    (e : V ≃ Fin (Fintype.card V)) : labelImage (rankedEmbedding s e) = s.val := by
  ext b
  constructor
  · intro hb
    obtain ⟨v, _, rfl⟩ := mem_image.mp hb
    exact s.val.orderEmbOfFin_mem s.property (e v)
  · intro hb
    let i := (s.val.orderIsoOfFin s.property).symm ⟨b, hb⟩
    refine mem_image.mpr ⟨e.symm i, mem_univ _, ?_⟩
    change s.val.orderEmbOfFin s.property (e (e.symm i)) = b
    rw [e.apply_symm_apply, ← coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((s.val.orderIsoOfFin s.property).apply_symm_apply ⟨b, hb⟩)

private noncomputable def rankedEmbeddingEquiv (k : ℕ) :
    ({s : Finset (Fin k) // s.card = Fintype.card V} × (V ≃ Fin (Fintype.card V))) ≃
       (V ↪ Fin k) :=
  Equiv.ofBijective (fun p => rankedEmbedding p.1 p.2) ⟨by
    rintro ⟨s, e⟩ ⟨t, g⟩ h
    have hst : s = t := Subtype.ext
      ((image_rankedEmbedding s e).symm.trans
        ((congrArg (fun f : V ↪ Fin k => labelImage f) h).trans (image_rankedEmbedding t g)))
    subst t
    refine congrArg (fun h : V ≃ Fin (Fintype.card V) => (s, h)) ?_
    apply Equiv.ext
    intro v
    exact (s.val.orderEmbOfFin s.property).injective
      (DFunLike.congr_fun h v), by
    intro f
    refine ⟨⟨⟨labelImage f, card_labelImage f⟩, labelRank f⟩, ?_⟩
    apply Function.Embedding.ext
    intro v
    exact order_embedding_rank f v⟩

omit [Fintype V] in
private theorem comparisonMatrix_comp {k l : ℕ} (G : SimpleGraph V) (f : V → Fin k)
    (e : Fin k ↪o Fin l) :
    comparisonMatrix G (e ∘ f) = comparisonMatrix G f := by
  ext u v
  simp [comparisonMatrix]

private theorem comparisonMatrix_labelRank {k : ℕ} (G : SimpleGraph V) (f : V ↪ Fin k) :
    comparisonMatrix G f = comparisonMatrix G (labelRank f) := by
  rw [← comparisonMatrix_comp G (labelRank f)
    ((labelImage f).orderEmbOfFin (card_labelImage f))]
  exact congrArg (comparisonMatrix G) (funext (fun v => (order_embedding_rank f v).symm))


variable [DecidableEq V]

private noncomputable def embeddingEquivInjectiveLabels (k : ℕ) :
    (V ↪ Fin k) ≃ injectiveLabels V k where
  toFun f := ⟨f, mem_filter.mpr ⟨mem_univ _, f.injective⟩⟩
  invFun f := ⟨f, (mem_filter.mp f.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl


/-- This unnormalized identity holds even when there are no injective maps. -/
private theorem sum_injectiveLabels_eq_card_mul_bijectiveLabelAverage {k : ℕ}
    (G : SimpleGraph V) (x : ℂ) :
    (∑ f ∈ injectiveLabels V k, matchingEval G x f) =
      ((injectiveLabels V k).card : ℂ) * bijectiveLabelAverage G x := by
  let E := rankedEmbeddingEquiv (V := V) k |>.trans (embeddingEquivInjectiveLabels k)
  have hcard := Fintype.card_congr E
  rw [Fintype.card_prod, Fintype.card_coe] at hcard
  have hperm : Fintype.card (V ≃ Fin (Fintype.card V)) = (Fintype.card V).factorial := by
    exact Fintype.card_equiv (Fintype.equivFin V)
  rw [hperm] at hcard
  rw [← sum_attach]
  change (∑ f : injectiveLabels V k, matchingEval G x f.val) = _
  rw [← Fintype.sum_equiv E _ (fun f => matchingEval G x f.val) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]
  have hrank (p : {s : Finset (Fin k) // s.card = Fintype.card V})
      (e : V ≃ Fin (Fintype.card V)) :
      matchingEval G x (E (p, e)).val = matchingEval G x e := by
    change matchingEval G x ((p.val.orderEmbOfFin p.property) ∘ e) = matchingEval G x e
    simp only [matchingEval, comparisonMatrix_comp]
  simp only [hrank, sum_const, card_univ, nsmul_eq_mul, ← hcard, Nat.cast_mul,
    bijectiveLabelAverage]
  have hfactor : ((Fintype.card V).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- The conditional uniform average is the paper's uniform bijective-label average. -/


private theorem card_pair_collision {k : ℕ} {u v : V} (huv : u ≠ v) :
    (univ.filter (fun f : V → Fin k => f u = f v)).card = k ^ (Fintype.card V - 1) := by
  let s : Finset (V → Fin k) := univ.filter (fun f => f u = f v)
  let E : s ≃ ({w : V // w ≠ u} → Fin k) :=
    { toFun := fun f w => f.val w.val
      invFun := fun g => ⟨fun w => if h : w = u then g ⟨v, Ne.symm huv⟩ else g ⟨w, h⟩,
        mem_filter.mpr ⟨mem_univ _, by simp [Ne.symm huv]⟩⟩
      left_inv := by
        intro f
        apply Subtype.ext
        funext w
        by_cases h : w = u
        · subst w
          simpa using ((mem_filter.mp f.property).2).symm
        · simp [h]
      right_inv := by
        intro g
        funext w
        simp [w.property] }
  have h := Fintype.card_congr E
  have hc : Fintype.card {w : V // w ≠ u} = Fintype.card V - 1 := by
    simp
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hc] using h

private theorem card_tiedLabels_le (k : ℕ) :
    (tiedLabels V k).card ≤ (Fintype.card V).choose 2 * k ^ (Fintype.card V - 1) := by
  let pairs := (univ : Finset {p : Sym2 V // ¬ p.IsDiag})
  let collisions (p : {p : Sym2 V // ¬ p.IsDiag}) :=
    (univ : Finset (V → Fin k)).filter (fun f => (p.val.map f).IsDiag)
  have hsub : tiedLabels V k ⊆ pairs.biUnion collisions := by
    intro f hf
    have h : ¬ Function.Injective f := by simpa [injectiveLabels] using (mem_sdiff.mp hf).2
    unfold Function.Injective at h
    push Not at h
    obtain ⟨u, v, heq, hne⟩ := h
    exact mem_biUnion.mpr ⟨⟨s(u, v), fun h => hne (Sym2.mk_isDiag_iff.mp h)⟩, mem_univ _,
      mem_filter.mpr ⟨mem_univ _, Sym2.mk_isDiag_iff.mpr heq⟩⟩
  have hcard (p : Sym2 V) (hp : ¬ p.IsDiag) :
      (collisions ⟨p, hp⟩).card = k ^ (Fintype.card V - 1) := by
    induction p using Sym2.inductionOn with
    | _ u v =>
      have huv : u ≠ v := fun h => hp (Sym2.mk_isDiag_iff.mpr h)
      simpa [collisions, Sym2.mk_isDiag_iff] using (card_pair_collision (k := k) huv)
  calc
    _ ≤ (pairs.biUnion collisions).card := card_le_card hsub
    _ ≤ ∑ p ∈ pairs, (collisions p).card := card_biUnion_le
    _ = _ := by simp only [hcard, sum_const, nsmul_eq_mul, Nat.cast_id, pairs, card_univ, Sym2.card_subtype_not_diag]


/-- The fraction of label maps with a tie is bounded by one collision per unordered pair. -/
private theorem tieMass_le (m : ℕ) :
    ((tiedLabels V (m + 1)).card : ℝ) / ((m + 1 : ℕ) : ℝ) ^ Fintype.card V ≤
      ((Fintype.card V).choose 2 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  have h := card_tiedLabels_le (V := V) (m + 1)
  by_cases hn : Fintype.card V = 0
  · have hzero : (tiedLabels V (m + 1)).card = 0 := Nat.eq_zero_of_le_zero (by simpa [hn] using h)
    simp [hzero, hn]
  · have hk : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hpow : ((m + 1 : ℕ) : ℝ) ^ Fintype.card V =
        ((m + 1 : ℕ) : ℝ) ^ (Fintype.card V - 1) * ((m + 1 : ℕ) : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    calc
      _ ≤ (((Fintype.card V).choose 2 : ℝ) *
            ((m + 1 : ℕ) : ℝ) ^ (Fintype.card V - 1)) /
          ((m + 1 : ℕ) : ℝ) ^ Fintype.card V := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg hk.le _)
        exact_mod_cast h
      _ = _ := by rw [hpow]; field_simp

private noncomputable def evalBound (V : Type*) [Fintype V] (x : ℂ) : ℝ :=
  (Fintype.card V).factorial * (‖x‖ + 1) ^ Fintype.card V

private theorem norm_matchingEval_le {k : ℕ} (G : SimpleGraph V) (x : ℂ) (f : V → Fin k) :
    ‖matchingEval G x f‖ ≤ evalBound V x := by
  let A : Matrix V V ℂ := Matrix.diagonal (fun _ : V => x) + Complex.I • comparisonMatrix G f
  have hentry (u v : V) : ‖A u v‖ ≤ ‖x‖ + 1 := by
    have hd : ‖(Matrix.diagonal (fun _ : V => x) : Matrix V V ℂ) u v‖ ≤ ‖x‖ := by
      by_cases h : u = v <;> simp [Matrix.diagonal, h]
    have hc : ‖comparisonMatrix G f u v‖ ≤ 1 := by
      by_cases ha : G.Adj u v <;> by_cases hf : f u < f v <;>
        by_cases hr : f v < f u <;> simp [comparisonMatrix, ha, hf, hr]
    change ‖(Matrix.diagonal (fun _ : V => x) : Matrix V V ℂ) u v +
      Complex.I * comparisonMatrix G f u v‖ ≤ _
    exact (norm_add_le _ _).trans
      (add_le_add hd (by simpa only [norm_mul, Complex.norm_I, one_mul] using hc))
  change ‖A.det‖ ≤ _
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ _ : Equiv.Perm V, (‖x‖ + 1) ^ Fintype.card V := by
      apply norm_sum_le_of_le
      intro σ _
      have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [norm_mul, hsign, one_mul, norm_prod]
      simpa only [prod_const, card_univ] using
        (Finset.prod_le_prod₀ (s := (univ : Finset V))
          (g := fun _ => ‖x‖ + 1) (fun i _ => norm_nonneg (A (σ i) i))
          (fun i _ => hentry (σ i) i))
    _ = _ := by simp [evalBound, Fintype.card_perm]

private theorem norm_bijectiveLabelAverage_le (G : SimpleGraph V) (x : ℂ) :
    ‖bijectiveLabelAverage G x‖ ≤ evalBound V x := by
  have hperm := Fintype.card_equiv (Fintype.equivFin V)
  have hp : 0 < ((Fintype.card V).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card V)
  rw [bijectiveLabelAverage, norm_div, Complex.norm_natCast, div_le_iff₀ hp]
  calc
    _ ≤ ∑ _ : V ≃ Fin (Fintype.card V), evalBound V x :=
      norm_sum_le_of_le _ (fun e _ => norm_matchingEval_le G x e)
    _ = _ := by simp [hperm, mul_comm]

private theorem weighted_sub_div (a b sum p d : ℂ) (hd : d ≠ 0) (h : a + b = d) :
    (sum + a * p) / d - p = (sum - b * p) / d := by
  apply (eq_div_iff hd).mpr
  rw [sub_mul, div_mul_cancel₀ _ hd, ← h]
  ring

private theorem average_sub_eq_tied_sum (G : SimpleGraph V) (m : ℕ) (x : ℂ) :
    finiteLabelAverage G m x - bijectiveLabelAverage G x =
      (∑ f ∈ tiedLabels V (m + 1), (matchingEval G x f - bijectiveLabelAverage G x)) /
        ((m + 1 : ℕ) : ℂ) ^ Fintype.card V := by
  have hsub : injectiveLabels V (m + 1) ⊆ univ := subset_univ _
  have hsum : (∑ f ∈ tiedLabels V (m + 1), matchingEval G x f) +
      (∑ f ∈ injectiveLabels V (m + 1), matchingEval G x f) =
      ∑ f : V → Fin (m + 1), matchingEval G x f := sum_sdiff hsub
  have hcard : (injectiveLabels V (m + 1)).card + (tiedLabels V (m + 1)).card =
      (m + 1) ^ Fintype.card V := by
    rw [add_comm]
    simpa only [tiedLabels, card_univ, Fintype.card_fun, Fintype.card_fin]
      using card_sdiff_add_card_eq_card hsub
  have hcast : ((injectiveLabels V (m + 1)).card : ℂ) + ((tiedLabels V (m + 1)).card : ℂ) =
      ((m + 1 : ℕ) : ℂ) ^ Fintype.card V := by
    simpa only [Nat.cast_add, Nat.cast_pow] using congrArg (Nat.cast : ℕ → ℂ) hcard
  have hden : (((m + 1 : ℕ) : ℂ) ^ Fintype.card V) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  simp only [finiteLabelAverage, ← hsum, sum_injectiveLabels_eq_card_mul_bijectiveLabelAverage,
    sum_sub_distrib, sum_const, nsmul_eq_mul]
  exact weighted_sub_div _ _ _ _ _ hden hcast

/-- An explicit error bound for each evaluation, including the one-label average. -/
private theorem norm_finiteLabelAverage_sub_le (G : SimpleGraph V) (m : ℕ) (x : ℂ) :
    ‖finiteLabelAverage G m x - bijectiveLabelAverage G x‖ ≤
      (2 * ((Fintype.card V).factorial : ℝ) * (‖x‖ + 1) ^ Fintype.card V) *
        (((Fintype.card V).choose 2 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  have hb : 0 ≤ evalBound V x := by unfold evalBound; positivity
  rw [average_sub_eq_tied_sum, norm_div, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (((tiedLabels V (m + 1)).card : ℝ) * (2 * evalBound V x)) /
          ((m + 1 : ℕ) : ℝ) ^ Fintype.card V := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∑ _ ∈ tiedLabels V (m + 1), 2 * evalBound V x := by
          apply norm_sum_le_of_le
          intro f _
          exact (norm_sub_le _ _).trans
            (by linarith [norm_matchingEval_le G x f, norm_bijectiveLabelAverage_le G x])
        _ = _ := by simp
    _ = (2 * evalBound V x) *
          (((tiedLabels V (m + 1)).card : ℝ) / ((m + 1 : ℕ) : ℝ) ^ Fintype.card V) := by ring
    _ ≤ _ := by
      simpa only [evalBound, mul_assoc] using
        (mul_le_mul_of_nonneg_left (tieMass_le (V := V) m)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb))

private theorem finiteLabelAverage_tendsto (G : SimpleGraph V) (x : ℂ) :
    Tendsto (fun m : ℕ => finiteLabelAverage G m x) atTop (𝓝 (bijectiveLabelAverage G x)) := by
  have ht : Tendsto (fun m : ℕ => (2 * ((Fintype.card V).factorial : ℝ) *
      (‖x‖ + 1) ^ Fintype.card V) *
      (((Fintype.card V).choose 2 : ℝ) / ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h' := (h.const_mul ((Fintype.card V).choose 2 : ℝ)).const_mul
      (2 * ((Fintype.card V).factorial : ℝ) * (‖x‖ + 1) ^ Fintype.card V)
    simpa [div_eq_mul_inv, Nat.cast_add] using h'
  have hz := squeeze_zero_norm (fun m => norm_finiteLabelAverage_sub_le G m x) ht
  simpa only [sub_add_cancel, zero_add] using hz.add_const (bijectiveLabelAverage G x)


/-- Equation (13), with the rows and columns indexed in label order. -/
noncomputable def paperMatrix (G : SimpleGraph V) (x : ℂ)
    (e : V ≃ Fin (Fintype.card V)) :
    Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ :=
  fun i j => if i = j then x else if G.Adj (e.symm i) (e.symm j) then
    if i < j then Complex.I else -Complex.I
  else 0

private theorem matchingEval_eq_det_paperMatrix (G : SimpleGraph V) (x : ℂ)
    (e : V ≃ Fin (Fintype.card V)) : matchingEval G x e = (paperMatrix G x e).det := by
  let A : Matrix V V ℂ := Matrix.diagonal (fun _ : V => x) + Complex.I • comparisonMatrix G e
  change A.det = _
  rw [← Matrix.det_submatrix_equiv_self e.symm A]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    simp [A, Matrix.submatrix, comparisonMatrix, paperMatrix]
  · have hne : e.symm i ≠ e.symm j := fun he => h (e.symm.injective he)
    rcases lt_or_gt_of_ne h with hij | hji
    · simp [A, Matrix.submatrix, comparisonMatrix, paperMatrix, h, hne, hij]
    · simp [A, Matrix.submatrix, comparisonMatrix, paperMatrix, h, hne, hji, hji.not_gt]

/-- The limiting evaluation is exactly the paper's uniform average in label order. -/
theorem tendsto_paperMatrix_average (G : SimpleGraph V) (x : ℂ) :
    Tendsto (fun m : ℕ => finiteLabelAverage G m x) atTop
      (𝓝 ((∑ e : V ≃ Fin (Fintype.card V), (paperMatrix G x e).det) /
        (Fintype.card V).factorial)) := by
  simpa only [bijectiveLabelAverage, matchingEval_eq_det_paperMatrix] using
    finiteLabelAverage_tendsto G x



/-- The polynomial whose evaluation gives the corresponding labelled determinant. -/
private noncomputable def matchingPolynomial {k : ℕ} (G : SimpleGraph V) (f : V → Fin k) :
    Polynomial ℂ :=
  (-(Complex.I • comparisonMatrix G f)).charpoly



noncomputable def bijectiveLabelPolynomial (G : SimpleGraph V) : Polynomial ℂ :=
  (∑ e : V ≃ Fin (Fintype.card V), matchingPolynomial G e) *
    Polynomial.C (((Fintype.card V).factorial : ℂ)⁻¹)

@[simp] private theorem eval_matchingPolynomial {k : ℕ} (G : SimpleGraph V) (x : ℂ)
    (f : V → Fin k) : (matchingPolynomial G f).eval x = matchingEval G x f := by
  rw [matchingPolynomial, Matrix.eval_charpoly, Matrix.scalar_apply, sub_neg_eq_add, matchingEval]



@[simp] private theorem eval_bijectiveLabelPolynomial (G : SimpleGraph V) (x : ℂ) :
    (bijectiveLabelPolynomial G).eval x = bijectiveLabelAverage G x := by
  simp [bijectiveLabelPolynomial, bijectiveLabelAverage, div_eq_mul_inv, Polynomial.eval_finsetSum]

/-- The polynomial used in the limit has the paper's evaluation over all bijective labellings. -/
theorem eval_bijectiveLabelPolynomial_eq_paperAverage
    (G : SimpleGraph V) (x : ℂ) :
    (bijectiveLabelPolynomial G).eval x =
      (∑ e : V ≃ Fin (Fintype.card V), (paperMatrix G x e).det) /
        (Fintype.card V).factorial := by
  simp only [eval_bijectiveLabelPolynomial, bijectiveLabelAverage,
    matchingEval_eq_det_paperMatrix]

end D5.S3.Combinatorics.Graph.Polynomials.MatchingLabelLimit
