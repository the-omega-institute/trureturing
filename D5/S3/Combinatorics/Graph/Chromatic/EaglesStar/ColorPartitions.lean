/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/ColorPartitions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar/ColorPartitions
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: Color partitions and connected equality constraints express the lifted graph sum in power sums. -/

import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.Coloring
import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.WeightedStars
import Mathlib.Logic.Relation

/-! Color partitions and connected equality constraints express the lifted graph sum in power sums. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

variable {α σ : Type*} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]

def equalityPairs (α : Type*) [Fintype α] [DecidableEq α] : Finset (α × α) :=
  Finset.univ.filter fun ij => ij.1 ≠ ij.2

def ConstraintClass (links : Finset (α × α)) :=
  Quotient (Relation.EqvGen.setoid (fun i j => (i, j) ∈ links))

def toConstraintClass (links : Finset (α × α)) : α → ConstraintClass links :=
  Quotient.mk _

omit [Fintype α] [DecidableEq α] in
theorem toConstraintClass_surjective (links : Finset (α × α)) :
    Function.Surjective (toConstraintClass links) := Quotient.mk_surjective

instance (links : Finset (α × α)) : Fintype (ConstraintClass links) :=
  Fintype.ofSurjective _ (toConstraintClass_surjective links)

def respects (links : Finset (α × α)) (f : α → σ) : Prop :=
  ∀ ij ∈ links, f ij.1 = f ij.2

def weightInClass (w : α → ℕ) (links : Finset (α × α)) (c : ConstraintClass links) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => toConstraintClass links i = c), w i

private def constantOnClasses (links : Finset (α × α)) :
    {f : α → σ // respects links f} ≃ (ConstraintClass links → σ) where
  toFun f := Quotient.lift f.1 fun i j h => by
    induction h with
    | rel i j h => exact f.2 (i, j) h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  invFun g := ⟨g ∘ toConstraintClass links, fun ⟨i, j⟩ h =>
    congrArg g (Quotient.sound (Relation.EqvGen.rel i j h))⟩
  left_inv f := Subtype.ext rfl
  right_inv g := funext fun c => by
    obtain ⟨i, rfl⟩ := toConstraintClass_surjective links c
    rfl

omit [DecidableEq σ] in
theorem constantColorSum_eq_prod_psum (w : α → ℕ) (links : Finset (α × α)) :
    (∑ f : α → σ, if respects links f then ∏ i, X (f i) ^ w i else 0) =
      ∏ c : ConstraintClass links, psum σ ℚ (weightInClass w links c) := by
  classical
  rw [← Finset.sum_filter]
  let t : Finset (α → σ) := Finset.univ.filter (respects links)
  let f : (α → σ) → MvPolynomial σ ℚ := fun g => ∏ i, X (g i) ^ w i
  change (∑ g ∈ t, f g) = _
  rw [Finset.sum_subtype (p := respects links) t (fun g => by simp [t]) f]
  simp only [psum, Fintype.prod_sum]
  apply Fintype.sum_equiv (constantOnClasses links)
  intro g
  change (∏ i, X (g.1 i) ^ w i) =
    ∏ c, X (constantOnClasses links g c) ^ weightInClass w links c
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := toConstraintClass links) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (fun i => X (g.1 i) ^ w i)]
  apply Finset.prod_congr rfl
  intro c _
  rw [weightInClass, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  rw [← he]
  rfl

omit [Fintype σ] in
private theorem sum_eq_injective_test (f : α → σ) :
    (∑ links ∈ (equalityPairs α).powerset,
      if respects links f then (-1 : ℚ) ^ links.card else 0) =
        if Function.Injective f then 1 else 0 := by
  classical
  let bad := (equalityPairs α).filter (fun ij => f ij.1 = f ij.2)
  rw [← Finset.sum_filter]
  have hb :
      (equalityPairs α).powerset.filter (fun l => respects l f) = bad.powerset := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, hrespect⟩ i hi
      exact Finset.mem_filter.mpr ⟨hsub hi, hrespect i hi⟩
    · intro h
      exact ⟨fun i hi => (Finset.mem_filter.mp (h hi)).1,
        fun i hi => (Finset.mem_filter.mp (h hi)).2⟩
  rw [hb]
  have he : bad.card = 0 ↔ Function.Injective f := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hn i j hij
      by_contra hd
      exact hn (i,j) (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hij⟩)
    · intro hf i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        (hf (Finset.mem_filter.mp hi).2)
  have hs := Finset.sum_pow_mul_eq_add_pow (-1 : ℚ) 1 bad
  simp only [one_pow, mul_one, neg_add_cancel] at hs
  rw [hs]
  by_cases hi : Function.Injective f
  · rw [ite_eq_left hi, he.mpr hi, pow_zero]
  · rw [ite_eq_right hi, zero_pow (fun h => hi (he.mp h))]

/-- The actual distinct-color sum has a power-sum expression indexed by
equality constraints. The quotient classes are the resulting merged blocks. -/
theorem injectiveColorSum_eq_powerSum (w : α → ℕ) :
    (∑ f : α → σ, if Function.Injective f then ∏ i, X (f i) ^ w i else 0) =
      ∑ links ∈ (equalityPairs α).powerset, C ((-1 : ℚ) ^ links.card) *
        ∏ c : ConstraintClass links, psum σ ℚ (weightInClass w links c) := by
  classical
  simp_rw [← constantColorSum_eq_prod_psum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  let x : MvPolynomial σ ℚ := ∏ i, X (f i) ^ w i
  have h (l : Finset (α × α)) : C ((-1 : ℚ) ^ l.card) *
      (if respects l f then x else 0) =
      C (if respects l f then (-1 : ℚ) ^ l.card else 0) * x := by
    split_ifs <;> simp
  change (if Function.Injective f then x else 0) =
    ∑ l ∈ (equalityPairs α).powerset, C ((-1 : ℚ) ^ l.card) *
      (if respects l f then x else 0)
  simp_rw [h]
  rw [← Finset.sum_mul, ← map_sum, sum_eq_injective_test]
  split_ifs <;> simp


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

variable {α σ : Type*} [Fintype α] [DecidableEq α] [Fintype σ] [DecidableEq σ]

private instance : Fintype (Setoid α) :=
  Fintype.ofInjective (fun s : Setoid α => Finset.univ.filter (fun ij : α × α => s.r ij.1 ij.2))
    (fun s r h => Setoid.ext fun i j => by
      have he := congrArg (fun l : Finset (α × α) => (i,j) ∈ l) h
      simpa using he)

private instance quotientFintype (s : Setoid α) : Fintype (Quotient s) :=
  Fintype.ofSurjective _ Quotient.mk_surjective

private def kernelColorEquiv (s : Setoid α) :
    {f : α → σ // Setoid.ker f = s} ≃ (Quotient s ↪ σ) where
  toFun f := ⟨Quotient.lift f.1 (fun i j h => by
    rw [← f.2] at h
    exact h), by
    intro c d h
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective c
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective d
    apply Quotient.sound
    rw [← f.2]
    exact h⟩
  invFun g := ⟨g ∘ Quotient.mk s, Setoid.ext fun i j => by
    change g (Quotient.mk s i) = g (Quotient.mk s j) ↔ s.r i j
    exact ⟨fun h => Quotient.exact (g.injective h), fun h => congrArg g (Quotient.sound h)⟩⟩
  left_inv f := Subtype.ext rfl
  right_inv g := by
    apply Function.Embedding.ext
    intro c
    obtain ⟨i, rfl⟩ := Quotient.mk_surjective c
    rfl

def partitionWeights (s : Setoid α) (w : α → ℕ) (q : Quotient s) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => Quotient.mk s i = q), w i

def distinctColorTerm (σ : Type*) [Fintype σ] [DecidableEq σ] (s : Setoid α) (w : α → ℕ) :
    MvPolynomial σ ℚ :=
  ∑ f : Quotient s ↪ σ, ∏ q, X (f q) ^ partitionWeights s w q

private theorem colorsByKernel (w : α → ℕ) (s : Setoid α) :
    (∑ f : {f : α → σ // Setoid.ker f = s}, ∏ i, X (f.1 i) ^ w i) =
      distinctColorTerm σ s w := by
  unfold distinctColorTerm
  apply Fintype.sum_equiv (kernelColorEquiv s)
  intro f
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := Quotient.mk s) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    (fun i => X (f.1 i) ^ w i)]
  apply Finset.prod_congr rfl
  intro q _
  rw [partitionWeights, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← (Finset.mem_filter.mp hi).2]
  rfl

/-- Group weighted colorings by their actual equality partition. The cutoff
here follows from the number of colors in the target alphabet. -/
theorem allowedColorings_eq_distinctColorTerms (w : α → ℕ) (P : Setoid α → Prop) :
    (∑ f : α → σ, if P (Setoid.ker f) then ∏ i, X (f i) ^ w i else 0) =
      ∑ s : Setoid α, if P s ∧ Fintype.card (Quotient s) ≤ Fintype.card σ then
        distinctColorTerm σ s w else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : α → σ => Setoid.ker f)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hP : P s
  · have hsum : (∑ f ∈ Finset.univ.filter (fun f : α → σ => Setoid.ker f = s),
      if P (Setoid.ker f) then ∏ i, (X (f i) : MvPolynomial σ ℚ) ^ w i else 0) =
        ∑ f : {f : α → σ // Setoid.ker f = s}, ∏ i, X (f.1 i) ^ w i := by
      rw [← Finset.sum_subtype (p := fun f : α → σ => Setoid.ker f = s)
        (Finset.univ.filter (fun f : α → σ => Setoid.ker f = s)) (fun f => by simp)
        (fun f => ∏ i, (X (f i) : MvPolynomial σ ℚ) ^ w i)]
      apply Finset.sum_congr rfl
      intro f hf
      rw [(Finset.mem_filter.mp hf).2, ite_eq_left hP]
    rw [hsum, colorsByKernel]
    by_cases hcard : Fintype.card (Quotient s) ≤ Fintype.card σ
    · rw [ite_eq_left ⟨hP, hcard⟩]
    · rw [ite_eq_right (fun h => hcard h.2)]
      unfold distinctColorTerm
      have hEmpty : IsEmpty (Quotient s ↪ σ) := ⟨fun f => hcard (Fintype.card_le_of_injective f f.injective)⟩
      simp
  · rw [ite_eq_right (fun h => hP h.1)]
    exact Finset.sum_eq_zero fun f hf => by
      rw [(Finset.mem_filter.mp hf).2, ite_eq_right hP]

omit [DecidableEq α] in
theorem weightInClass_positive (s : Setoid α) (w : α → ℕ) (hw : ∀ i, 0 < w i)
    (q : Quotient s) : 0 < partitionWeights s w q := by
  obtain ⟨i, rfl⟩ := Quotient.mk_surjective q
  unfold partitionWeights
  exact (hw i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

omit [DecidableEq α] in
theorem specialize_distinctColorTerm {τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : σ ↪ τ) (s : Setoid α) (w : α → ℕ) (hw : ∀ i, 0 < w i) :
    specialize e (distinctColorTerm τ s w) = distinctColorTerm σ s w := by
  classical
  unfold distinctColorTerm
  simp only [map_sum, map_prod, map_pow]
  let transport : (Quotient s ↪ σ) ↪ (Quotient s ↪ τ) :=
    ⟨fun f => f.trans e, fun f g h => Function.Embedding.ext fun q =>
      e.injective (congrArg (fun k : Quotient s ↪ τ => k q) h)⟩
  have hrange (f : Quotient s ↪ τ) :
      f ∈ Set.range transport ↔ ∀ q, f q ∈ Set.range e := by
    constructor
    · rintro ⟨g, rfl⟩ q
      exact ⟨g q, rfl⟩
    · intro h
      let g : Quotient s → σ := fun q => (h q).choose
      have hg (q : Quotient s) : e (g q) = f q := (h q).choose_spec
      exact ⟨⟨g, fun q r he => f.injective ((hg q).symm.trans ((congrArg e he).trans (hg r)))⟩,
        Function.Embedding.ext hg⟩
  have hmap : (Finset.univ : Finset (Quotient s ↪ σ)).map transport =
      (Finset.univ : Finset (Quotient s ↪ τ)).filter (fun f => f ∈ Set.range transport) := by
    ext f
    simp
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Quotient s ↪ τ))
    (fun f => f ∈ Set.range transport)]
  have hz : ∑ f ∈ (Finset.univ : Finset (Quotient s ↪ τ)).filter (fun f => f ∉ Set.range transport),
      ∏ q, specialize e (X (f q)) ^ partitionWeights s w q = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have hn := (Finset.mem_filter.mp hf).2
    rw [hrange] at hn
    push Not at hn
    obtain ⟨q, hq⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ q)
    rw [specialize_X_outside e _ hq, zero_pow (weightInClass_positive s w hw q).ne']
  rw [hz, add_zero, ← hmap, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.prod_congr rfl
  intro q _
  exact congrArg (fun P : MvPolynomial σ ℚ => P ^ partitionWeights s w q)
    (specialize_X_image e (f q))

/-- The terms corresponding to an arbitrary allowed family of partitions, with
an explicit cutoff on their number of blocks. -/
def cutoffTerms (σ : Type*) [Fintype σ] [DecidableEq σ] (w : α → ℕ)
    (P : Setoid α → Prop) (L : ℕ) : MvPolynomial σ ℚ :=
  ∑ s : Setoid α, if P s ∧ Fintype.card (Quotient s) ≤ L then distinctColorTerm σ s w else 0

theorem allowedColorings_eq_cutoffTerms (w : α → ℕ) (P : Setoid α → Prop) :
    (∑ f : α → σ, if P (Setoid.ker f) then ∏ i, X (f i) ^ w i else 0) =
      cutoffTerms σ w P (Fintype.card σ) :=
  allowedColorings_eq_distinctColorTerms w P

omit [DecidableEq α] in
theorem specialize_cutoffTerms {τ : Type*} [Fintype τ] [DecidableEq τ]
    (e : σ ↪ τ) (w : α → ℕ) (hw : ∀ i, 0 < w i) (P : Setoid α → Prop) (L : ℕ) :
    specialize e (cutoffTerms τ w P L) = cutoffTerms σ w P L := by
  unfold cutoffTerms
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp [specialize_distinctColorTerm e s w hw]

omit [DecidableEq α] in
theorem cutoffTerms_symmetric (w : α → ℕ) (P : Setoid α → Prop) (L : ℕ) :
    (cutoffTerms σ w P L).IsSymmetric := by
  intro e
  unfold cutoffTerms
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · unfold distinctColorTerm
    simp only [map_sum, map_prod, map_pow, rename_X]
    let relabel : (Quotient s ↪ σ) ≃ (Quotient s ↪ σ) :=
      ⟨fun f => f.trans e.toEmbedding, fun f => f.trans e.symm.toEmbedding,
        fun f => Function.Embedding.ext fun x => e.symm_apply_apply (f x),
        fun f => Function.Embedding.ext fun x => e.apply_symm_apply (f x)⟩
    exact Fintype.sum_equiv relabel _ _ (fun _ => rfl)
  · simp

omit [DecidableEq α] in
theorem partitionWeights_sum (s : Setoid α) (w : α → ℕ) :
    ∑ c, partitionWeights s w c = ∑ i, w i := by
  exact Finset.sum_fiberwise_of_maps_to (g := Quotient.mk s) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) w

omit [DecidableEq α] in
theorem cutoffTerms_degree (w : α → ℕ) (P : Setoid α → Prop) (L : ℕ)
    (d : σ →₀ ℕ) (hd : exponentDegree d ≠ ∑ i, w i) :
    (cutoffTerms σ w P L).coeff d = 0 := by
  unfold cutoffTerms
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro s _
  split_ifs
  · unfold distinctColorTerm
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro f _
    simp_rw [X_pow_eq_monomial]
    rw [← monomial_sum_one, MvPolynomial.coeff_monomial]
    apply ite_eq_right
    intro h
    apply hd
    rw [← h]
    exact (weightedExponent_degree _ f).trans (partitionWeights_sum s w)
  · simp

omit [DecidableEq α] in
theorem cutoffTerms_support (w : α → ℕ) (hw : ∀ i, 0 < w i) (P : Setoid α → Prop) (L : ℕ)
    (d : σ →₀ ℕ) (hd : L < d.support.card) :
    (cutoffTerms σ w P L).coeff d = 0 := by
  unfold cutoffTerms
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro s _
  split_ifs with hs
  · unfold distinctColorTerm
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro f _
    simp_rw [X_pow_eq_monomial]
    rw [← monomial_sum_one, MvPolynomial.coeff_monomial]
    apply ite_eq_right
    intro h
    have hc : d.support.card = Fintype.card (Quotient s) := by
      rw [← h]
      change (weightedExponent (partitionWeights s w) f).support.card = _
      rw [weightedExponent_support _ (weightInClass_positive s w hw), Finset.card_image_of_injective
        _ f.injective, Finset.card_univ]
    omega
  · simp

/-- The ordinary monomial lift of a family of finite colorings is the
same sum of injective block-coloring terms in a larger alphabet. -/
theorem lift_cutoffTerms {n L m : ℕ} (w : α → ℕ) (hw : ∀ i, 0 < w i)
    (hn : ∑ i, w i = n) (P : Setoid α → Prop) :
    liftPolynomial (n := n) (cutoffTerms (Fin L) w P L) (Fin m) =
      cutoffTerms (Fin m) w P L := by
  let A := max L m
  let large := cutoffTerms (Fin A) w P L
  let a : n.Partition → ℚ := monomialCoordinates large
  have he : ofMonomialCoordinates a (Fin A) = large := by
    apply ofMonomialCoordinates_eq _ (cutoffTerms_symmetric w P L)
    intro d hd
    apply cutoffTerms_degree w P L d
    rwa [hn]
  have hg (k : ℕ) (hk : k ≤ A) :
      ofMonomialCoordinates a (Fin k) = cutoffTerms (Fin k) w P L := by
    simpa only [large, specialize_ofMonomialCoordinates, specialize_cutoffTerms _ w hw P L] using
      congrArg (specialize (Fin.castLEEmb hk)) he
  have hi : truncateCoordinates L a = a := by
    funext p
    by_cases hp : p.parts.card ≤ L
    · exact ite_eq_left hp
    · unfold truncateCoordinates a monomialCoordinates
      rw [ite_eq_right hp]
      split_ifs with h
      · have hh : L < (representative p h).support.card := by
          rw [← exponentParts_card, representative_parts]
          omega
        exact (cutoffTerms_support w hw P L _ hh).symm
      · rfl
  rw [← hg L (le_max_left _ _), lift_after_specialization, hi, hg m (le_max_right _ _)]



end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

def starWeight (a b : ℕ) : Option (Fin b) → ℕ
  | none => a
  | some _ => 1

def singletonCenter {b : ℕ} (s : Setoid (Option (Fin b))) : Prop :=
  ∀ i : Fin b, ¬ s.r none (some i)

private theorem allowedColorings_weightedStar {m a b : ℕ} :
    (∑ f : Option (Fin b) → Fin m, if singletonCenter (Setoid.ker f) then
      ∏ i, X (f i) ^ starWeight a b i else 0) = weightedStar (Fin m) a b := by
  let e : (Option (Fin b) → Fin m) ≃ (Fin m × (Fin b → Fin m)) := Equiv.piOptionEquivProd
  let term : (Fin m × (Fin b → Fin m)) → MvPolynomial (Fin m) ℚ := fun c =>
    if ∀ j, c.1 ≠ c.2 j then X c.1 ^ a * (∏ j, X (c.2 j)) else 0
  have he : (∑ f : Option (Fin b) → Fin m, if singletonCenter (Setoid.ker f) then
      ∏ i, X (f i) ^ starWeight a b i else 0) = ∑ c, term c := by
    apply Fintype.sum_equiv e
    intro f
    by_cases hf : ∀ j, f none ≠ f (some j)
    · rw [ite_eq_left (show singletonCenter (Setoid.ker f) from hf)]
      simp [term, e, starWeight, Fintype.prod_option, hf]
    · rw [ite_eq_right (show ¬ singletonCenter (Setoid.ker f) from hf)]
      simp [term, e, hf]
  rw [he, Fintype.sum_prod_type]
  unfold weightedStar
  apply Finset.sum_congr rfl
  intro i _
  let P : (Fin b → Fin m) → Prop := fun f => ∀ j, i ≠ f j
  have hh : ∑ f : Fin b → Fin m, term (i, f) =
      X i ^ a * ∑ f : {f : Fin b → Fin m // P f}, ∏ j, X (f.1 j) := by
    unfold term
    simp only
    rw [Finset.mul_sum, ← Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun f => by simp)
      (fun f => X i ^ a * ∏ j, (X (f j) : MvPolynomial (Fin m) ℚ))]
    rw [Finset.sum_filter]
  rw [hh]
  congr 1
  let e' : {f : Fin b → Fin m // P f} ≃ (Fin b → {j : Fin m // j ≠ i}) :=
    { toFun := fun f j => ⟨f.1 j, (f.2 j).symm⟩
      invFun := fun f => ⟨fun j => (f j).1, fun j => (f j).2.symm⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  calc
    (∑ f : {f : Fin b → Fin m // P f}, ∏ j, X (f.1 j)) =
      ∑ f : Fin b → {j : Fin m // j ≠ i}, ∏ j, X (f j).1 :=
      Fintype.sum_equiv e' _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Fintype.prod_sum (fun _ : Fin b => fun j : {j : Fin m // j ≠ i} =>
        (X j.1 : MvPolynomial (Fin m) ℚ))]
      have hset : ∑ j : {j : Fin m // j ≠ i}, (X j.1 : MvPolynomial (Fin m) ℚ) =
          ∑ j ∈ Finset.univ.erase i, X j :=
        (Finset.sum_subtype _ (fun j => by simp) X).symm
      rw [hset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem weightedStar_eq_cutoffTerms (m a b : ℕ) :
    weightedStar (Fin m) a b = cutoffTerms (Fin m) (starWeight a b) singletonCenter m := by
  rw [← allowedColorings_weightedStar]
  simpa only [Fintype.card_fin] using
    (allowedColorings_eq_cutoffTerms (σ := Fin m) (starWeight a b) singletonCenter)

/-- The truncated weighted-star polynomial is an exact sum over equality
partitions whose center is a singleton and whose block count is at most `L`. -/
theorem lift_weightedStar_eq_cutoffTerms {a b n : ℕ} (ha : 0 < a) (hn : a + b = n)
    (L m : ℕ) :
    liftPolynomial (n := n) (weightedStar (Fin L) a b) (Fin m) =
      cutoffTerms (Fin m) (starWeight a b) singletonCenter L := by
  rw [weightedStar_eq_cutoffTerms]
  apply lift_cutoffTerms
  · intro i
    cases i <;> simp [starWeight, ha]
  · simpa [Fintype.sum_option, starWeight] using hn

private theorem monomialCoordinates_sum {I : Type*} [Fintype I] {n L : ℕ}
    (f : I → MvPolynomial (Fin L) ℚ) :
    monomialCoordinates (n := n) (∑ i, f i) = fun p => ∑ i, monomialCoordinates (f i) p := by
  funext p
  unfold monomialCoordinates
  split_ifs
  · rw [MvPolynomial.coeff_sum]
  · simp

private theorem monomialCoordinates_C_mul {n L : ℕ} (r : ℚ) (f : MvPolynomial (Fin L) ℚ) :
    monomialCoordinates (n := n) (C r * f) = fun p => r * monomialCoordinates f p := by
  funext p
  unfold monomialCoordinates
  split_ifs
  · rw [MvPolynomial.coeff_C_mul]
  · simp

theorem liftPolynomial_C_mul {n L m : ℕ} (r : ℚ) (f : MvPolynomial (Fin L) ℚ) :
    liftPolynomial (n := n) (C r * f) (Fin m) = C r * liftPolynomial (n := n) f (Fin m) := by
  unfold liftPolynomial
  rw [monomialCoordinates_C_mul]
  simp only [ofMonomialCoordinates, map_mul, Finset.mul_sum, mul_assoc]

private theorem liftPolynomial_sum {I : Type*} [Fintype I] {n L m : ℕ}
    (f : I → MvPolynomial (Fin L) ℚ) :
    liftPolynomial (n := n) (∑ i, f i) (Fin m) = ∑ i, liftPolynomial (n := n) (f i) (Fin m) := by
  unfold liftPolynomial
  rw [monomialCoordinates_sum]
  simp only [ofMonomialCoordinates, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem centerSize_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∃ v w, G.Adj v w) (c : G →g (⊤ : SimpleGraph Bool)) :
    0 < centerSize G c ∧ centerSize G c ≤ Fintype.card V := by
  obtain ⟨v, w, h⟩ := hG
  have he : c v ≠ c w := c.map_rel' h
  have hpos : c v = true ∨ c w = true := by
    cases hv : c v <;> cases hw : c w <;> simp_all
  unfold centerSize
  refine ⟨Finset.card_pos.mpr ?_, Finset.card_le_univ _⟩
  rcases hpos with hv | hw
  · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩

/-- The actual lifted graph polynomial as the normalized stable-partition
sum in the finite-star proof. -/
theorem chromatic_eq_cutoffTerms {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∃ v w, G.Adj v w) (l m : ℕ) :
    letI := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
    chromatic G (star l) (Fin m) =
      C (l.factorial : ℚ) * ∑ c : G →g (⊤ : SimpleGraph Bool),
        cutoffTerms (Fin m) (starWeight (centerSize G c) (Fintype.card V - centerSize G c))
          singletonCenter (l + 1) := by
  let := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  unfold chromatic
  rw [finiteLabelSum_weightedStar, liftPolynomial_C_mul, liftPolynomial_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  obtain ⟨ha, hb⟩ := centerSize_bounds G hG c
  exact lift_weightedStar_eq_cutoffTerms ha (by omega) _ _


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ]

private theorem distinctColorTerm_eq_injective (s : Setoid α) (w : α → ℕ) :
    distinctColorTerm σ s w =
      ∑ f : Quotient s → σ, if Function.Injective f then
        ∏ q, X (f q) ^ partitionWeights s w q else 0 := by
  unfold distinctColorTerm
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := Function.Injective)
    (Finset.univ.filter Function.Injective) (fun f => by simp)]
  let e : (Quotient s ↪ σ) ≃ {f : Quotient s → σ // Function.Injective f} :=
    ⟨fun f => ⟨f, f.injective⟩, fun f => ⟨f.1, f.2⟩,
      fun f => by cases f; rfl, fun f => by cases f; rfl⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- The distinct choices of block colors expand into power sums by inclusion
and exclusion over equalities of block colors. -/
theorem distinctColorTerm_eq_constraints (s : Setoid α) (w : α → ℕ) :
    distinctColorTerm σ s w =
      ∑ links ∈ (equalityPairs (Quotient s)).powerset, C ((-1 : ℚ) ^ links.card) *
        ∏ c : ConstraintClass links, psum σ ℚ (weightInClass (partitionWeights s w) links c) := by
  rw [distinctColorTerm_eq_injective, injectiveColorSum_eq_powerSum]

/-- The constraint sum after enforcing the actual star's finite cutoff. -/
theorem cutoffTerms_eq_constraints (w : α → ℕ) (P : Setoid α → Prop) (L : ℕ) :
    cutoffTerms σ w P L =
      ∑ s : Setoid α, if P s ∧ Fintype.card (Quotient s) ≤ L then
        ∑ links ∈ (equalityPairs (Quotient s)).powerset, C ((-1 : ℚ) ^ links.card) *
          ∏ c : ConstraintClass links, psum σ ℚ (weightInClass (partitionWeights s w) links c)
        else 0 := by
  unfold cutoffTerms
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · exact distinctColorTerm_eq_constraints s w
  · rfl




end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

variable {α : Type*} [Fintype α]

private theorem constraintWeights_sum (links : Finset (α × α)) (w : α → ℕ) :
    ∑ c, weightInClass w links c = ∑ i, w i :=
  Finset.sum_fiberwise_of_maps_to (g := toConstraintClass links) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) w

private theorem constraintWeights_pos (links : Finset (α × α)) (w : α → ℕ)
    (hw : ∀ i, 0 < w i) (c : ConstraintClass links) : 0 < weightInClass w links c := by
  obtain ⟨i,rfl⟩ := toConstraintClass_surjective links c
  unfold weightInClass
  exact (hw i).trans_le
    (Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩))

/-- The integer partition of total weights of the merged blocks. -/
def constraintParts (s : Setoid α) (w : α → ℕ) (links : Finset (Quotient s × Quotient s)) :
    Multiset ℕ :=
  Finset.univ.val.map (weightInClass (partitionWeights s w) links)

private def constraintPartition {n : ℕ} (s : Setoid α) (w : α → ℕ) (hw : ∀ i, 0 < w i)
    (hn : ∑ i, w i = n) (links : Finset (Quotient s × Quotient s)) : n.Partition where
  parts := constraintParts s w links
  parts_pos := by
    intro k hk
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hk
    exact constraintWeights_pos links _ (weightInClass_positive s w hw) c
  parts_sum := (constraintWeights_sum links _).trans ((partitionWeights_sum s w).trans hn)

/-- The rational sum of the signed equality constraints giving the requested
partition of weight. -/
def constraintCoefficient {n : ℕ} (w : α → ℕ) (P : Setoid α → Prop) (L : ℕ)
    (p : n.Partition) : ℚ :=
  ∑ s : Setoid α, if P s ∧ Fintype.card (Quotient s) ≤ L then
    ∑ links ∈ (equalityPairs (Quotient s)).powerset,
      if constraintParts s w links = p.parts then (-1 : ℚ) ^ links.card else 0
    else 0

theorem cutoffTerms_expansion {n m : ℕ} (w : α → ℕ) (hw : ∀ i, 0 < w i)
    (hn : ∑ i, w i = n) (P : Setoid α → Prop) (L : ℕ) :
    (∑ p : n.Partition, C (constraintCoefficient w P L p) * psumPart (Fin m) ℚ p) =
      cutoffTerms (Fin m) w P L := by
  rw [cutoffTerms_eq_constraints]
  unfold constraintCoefficient
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : P s ∧ Fintype.card (Quotient s) ≤ L
  · simp only [ite_eq_left hs, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro links _
    let p := constraintPartition s w hw hn links
    rw [Finset.sum_eq_single p]
    · simp only [p, constraintPartition, ite_true, psumPart, constraintParts, Multiset.map_map]
      rfl
    · intro q _ hq
      have hn : constraintParts s w links ≠ q.parts := fun h => hq (Nat.Partition.ext h.symm)
      simp [hn]
    · simp
  · simp [hs]

/-- Actual power-sum coefficients of the star-target function, as an exact
finite sum over bipartitions, color partitions and equality constraints. -/
theorem starPowerCoeff_eq_constraintCoefficient {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : ∃ v w, G.Adj v w) (l : ℕ) :
    letI := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
    starPowerCoeff G l = fun p => (l.factorial : ℚ) * ∑ f : G →g (⊤ : SimpleGraph Bool),
      constraintCoefficient (starWeight (centerSize G f) (Fintype.card V - centerSize G f))
        singletonCenter (l + 1) p := by
  let := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  symm
  apply starPowerCoeff_unique
  simp only [map_mul, map_sum, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [chromatic_eq_cutoffTerms G hG, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  obtain ⟨ha, hb⟩ := centerSize_bounds G hG f
  apply cutoffTerms_expansion
  · intro i
    cases i <;> simp [starWeight, ha]
  · simp [Fintype.sum_option, starWeight, Nat.add_sub_of_le hb]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators Classical

noncomputable section

private def botHomEquiv {V W : Type*} (H : SimpleGraph W) :
    ((⊥ : SimpleGraph V) →g H) ≃ (V → W) where
  toFun f := f
  invFun f := ⟨f, fun h => h.elim⟩
  left_inv f := by cases f; rfl
  right_inv _ := rfl

/-- The labeling sum for an edgeless graph is the factorial times the
polynomial for unrestricted colorings. -/
theorem finiteLabelSum_bot {V : Type*} [Fintype V] {L : ℕ} (H : SimpleGraph (Fin L)) :
    finiteLabelSum (⊥ : SimpleGraph V) H =
      C (L.factorial : ℚ) * (psum (Fin L) ℚ 1) ^ Fintype.card V := by
  let := Fintype.ofFinite ((⊥ : SimpleGraph V) →g H)
  unfold finiteLabelSum
  rw [Finset.sum_comm]
  have h (e : Equiv.Perm (Fin L)) :
      (∑ f : (⊥ : SimpleGraph V) →g H, ∏ v, X (e (f v))) =
        (psum (Fin L) ℚ 1) ^ Fintype.card V := by
    calc
      _ = ∑ g : V → Fin L, ∏ v, X (g v) :=
        Fintype.sum_equiv ((botHomEquiv H).trans (Equiv.piCongrRight (fun _ => e)))
          _ _ (fun _ => rfl)
      _ = _ := by
        rw [← Fintype.prod_sum (fun _ : V => (X (R := ℚ) : Fin L → MvPolynomial (Fin L) ℚ)),
          ← psum_one, Finset.prod_const, Finset.card_univ]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  simp

/-- The actual graph function truncates the unrestricted colorings by their
number of colors. All equality partitions of an edgeless graph are allowed. -/
theorem chromatic_bot_eq_cutoffTerms {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}
    (H : SimpleGraph (Fin L)) (m : ℕ) :
    chromatic (⊥ : SimpleGraph V) H (Fin m) =
      C (L.factorial : ℚ) * cutoffTerms (Fin m) (fun _ : V => 1) (fun _ => True) L := by
  have h :
      (psum (Fin L) ℚ 1) ^ Fintype.card V =
        cutoffTerms (Fin L) (fun _ : V => 1) (fun _ => True) L := by
    rw [psum_one, ← Finset.card_univ, ← Finset.prod_const]
    rw [Fintype.prod_sum (fun _ : V => (X (R := ℚ) : Fin L → MvPolynomial (Fin L) ℚ))]
    have he := allowedColorings_eq_cutoffTerms (σ := Fin L) (fun _ : V => 1) (fun _ => True)
    simpa only [Fintype.card_fin, ite_true, pow_one] using he
  unfold chromatic
  rw [finiteLabelSum_bot, h]
  have he := lift_cutoffTerms (L := L) (m := m) (n := Fintype.card V)
    (fun _ : V => 1) (fun _ => Nat.zero_lt_one) (by simp) (fun _ => True)
  rw [liftPolynomial_C_mul, he]

def onesPartition (n : ℕ) : n.Partition :=
  ⟨Multiset.replicate n 1, fun h => by rw [Multiset.eq_of_mem_replicate h]; decide, by simp⟩

private theorem onesPartition_psum (m n : ℕ) :
    psumPart (Fin m) ℚ (onesPartition n) = (psum (Fin m) ℚ 1) ^ n := by
  simp [psumPart, onesPartition, Multiset.map_replicate, Multiset.prod_replicate]

theorem starPowerCoeff_bot_wide {V : Type*} [Fintype V] [DecidableEq V] (l : ℕ)
    (hl : Fintype.card V ≤ l + 1) :
    starPowerCoeff (⊥ : SimpleGraph V) l =
      fun p => if p = onesPartition (Fintype.card V) then ((l + 1).factorial : ℚ) else 0 := by
  symm
  apply starPowerCoeff_unique
  rw [Finset.sum_eq_single (onesPartition (Fintype.card V))]
  · rw [ite_eq_left rfl, onesPartition_psum, chromatic_bot_eq_cutoffTerms]
    have hcut : cutoffTerms (Fin (Fintype.card V)) (fun _ : V => 1) (fun _ => True) (l + 1) =
        cutoffTerms (Fin (Fintype.card V)) (fun _ : V => 1) (fun _ => True) (Fintype.card V) := by
      unfold cutoffTerms
      apply Finset.sum_congr rfl
      intro s _
      have hs : Fintype.card (Quotient s) ≤ Fintype.card V :=
        Fintype.card_le_of_surjective (Quotient.mk s) Quotient.mk_surjective
      rw [ite_eq_left ⟨trivial, hs.trans hl⟩, ite_eq_left ⟨trivial, hs⟩]
    rw [hcut]
    congr 1
    have he := allowedColorings_eq_cutoffTerms (σ := Fin (Fintype.card V))
      (fun _ : V => 1) (fun _ => True)
    simp only [Fintype.card_fin, ite_true, pow_one] at he
    rw [← he, ← Fintype.prod_sum (fun _ : V => X (R := ℚ) (σ := Fin (Fintype.card V)))]
    rw [psum_one, Finset.prod_const, Finset.card_univ]
  · intro q _ hq
    simp [hq]
  · simp

theorem omegaCoeff_bot_wide_nonneg {V : Type*} [Fintype V] [DecidableEq V] (l : ℕ)
    (hl : Fintype.card V ≤ l + 1) (p : (Fintype.card V).Partition) :
    0 ≤ omegaCoeff (⊥ : SimpleGraph V) l p := by
  unfold omegaCoeff
  rw [starPowerCoeff_bot_wide l hl]
  by_cases h : p = onesPartition (Fintype.card V)
  · subst p
    simp [onesPartition]
  · simp [h]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
