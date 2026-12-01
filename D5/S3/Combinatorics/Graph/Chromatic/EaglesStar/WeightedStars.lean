/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/WeightedStars
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar/WeightedStars
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: The target cutoff restricts the number of colors in each weighted star term. -/

import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.Coloring
import Mathlib.Data.Nat.Choose.Sum

/-! The target cutoff restricts the number of colors in each weighted star term. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V]

abbrev CenterColor (l : ℕ) (b : Bool) :=
  {i : Fin (l + 1) // decide (i = 0) = b}

/-- Each valid center preimage is a bipartition. Colors within its leaf side
can be chosen independently. -/
def starHomEquiv (G : SimpleGraph V) (l : ℕ) :
    (G →g star l) ≃
      (Σ c : G →g (⊤ : SimpleGraph Bool), (v : V) → CenterColor l (c v)) where
  toFun f := ⟨⟨fun v => decide (f v = 0), fun h => f.map_rel' h⟩, fun v => ⟨f v, rfl⟩⟩
  invFun p := ⟨fun v => (p.2 v).1, by
    intro v w h
    change decide ((p.2 v).1 = 0) ≠ decide ((p.2 w).1 = 0)
    rw [(p.2 v).2, (p.2 w).2]
    exact p.1.map_rel' h⟩
  left_inv f := by
    ext
    rfl
  right_inv p := by
    rcases p with ⟨c, f⟩
    let c' : G →g (⊤ : SimpleGraph Bool) :=
      ⟨fun v => decide ((f v).1 = 0), fun {v w} h => by
        change decide ((f v).1 = 0) ≠ decide ((f w).1 = 0)
        rw [(f v).2, (f w).2]
        exact c.map_rel' h⟩
    let f' : (v : V) → CenterColor l (c' v) := fun v => ⟨(f v).1, rfl⟩
    change (⟨c', f'⟩ : Σ c : G →g (⊤ : SimpleGraph Bool), (v : V) → CenterColor l (c v)) = ⟨c, f⟩
    have hc : c' = c := RelHom.ext fun v => (f v).2
    have transport (d e : G →g (⊤ : SimpleGraph Bool)) (h : d = e)
        (g : (v : V) → CenterColor l (d v)) (f : (v : V) → CenterColor l (e v))
        (hv : ∀ v, (g v).1 = (f v).1) : HEq g f := by
      subst e
      exact heq_of_eq (funext fun v => Subtype.ext (hv v))
    exact Sigma.ext hc (transport c' c hc f' f (fun _ => rfl))

def centerSize (G : SimpleGraph V) (c : G →g (⊤ : SimpleGraph Bool)) : ℕ :=
  (Finset.univ.filter fun v => c v = true).card

private theorem sum_centerColor_true (l : ℕ) (e : Equiv.Perm (Fin (l + 1))) :
    (∑ i : CenterColor l true, (X (e i.1) : MvPolynomial (Fin (l + 1)) ℚ)) =
      X (e 0) := by
  classical
  let z : CenterColor l true := ⟨0, by simp⟩
  refine Finset.sum_eq_single_of_mem z (Finset.mem_univ _) ?_
  intro i _ hi
  exact (hi (Subtype.ext (of_decide_eq_true i.2))).elim

private theorem sum_centerColor_false (l : ℕ) (e : Equiv.Perm (Fin (l + 1))) :
    (∑ i : CenterColor l false, (X (e i.1) : MvPolynomial (Fin (l + 1)) ℚ)) =
      ∑ i ∈ Finset.univ.erase (e 0), X i := by
  classical
  let k : CenterColor l false ↪ Fin (l + 1) :=
    ⟨fun i => e i.1, fun _ _ h => Subtype.ext (e.injective h)⟩
  have h : Finset.univ.map k = Finset.univ.erase (e 0) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    obtain ⟨j, rfl⟩ := e.surjective i
    constructor
    · rintro ⟨a, ha⟩
      exact fun h => of_decide_eq_false a.2 ((e.injective ha).trans (e.injective h))
    · intro hn
      exact ⟨⟨j, decide_eq_false (fun h => hn (congrArg e h))⟩, rfl⟩
  rw [← h, Finset.sum_map]
  rfl

/-- The graph labeling sum is a sum of weighted-star polynomials, once for
each bipartition and each target permutation. -/
theorem finiteLabelSum_star_center (G : SimpleGraph V) (l : ℕ) :
    letI := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
    finiteLabelSum G (star l) =
      ∑ e : Equiv.Perm (Fin (l + 1)),
        ∑ c : G →g (⊤ : SimpleGraph Bool),
          X (e 0) ^ centerSize G c *
            (∑ i ∈ Finset.univ.erase (e 0), X i) ^ (Fintype.card V - centerSize G c) := by
  classical
  let := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  let := Fintype.ofFinite (G →g star l)
  unfold finiteLabelSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  let f : (G →g star l) → MvPolynomial (Fin (l + 1)) ℚ :=
    fun f => ∏ v, X (e (f v))
  change ∑ x, f x = _
  calc
    (∑ x, f x) = ∑ p, f ((starHomEquiv G l).symm p) :=
      ((starHomEquiv G l).symm.sum_comp f).symm
    _ = _ := ?_

  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ y : (v : V) → CenterColor l (c v), ∏ v, X (e (y v).1)) = _
  rw [← Fintype.prod_sum (fun v (i : CenterColor l (c v)) =>
    (X (e i.1) : MvPolynomial (Fin (l + 1)) ℚ))]
  have hcolor (v : V) : (∑ i : CenterColor l (c v), (X (e i.1) : MvPolynomial (Fin (l + 1)) ℚ)) =
      if c v = true then X (e 0) else ∑ i ∈ Finset.univ.erase (e 0), X i := by
    cases hc : c v <;> simp [sum_centerColor_true, sum_centerColor_false]
  simp_rw [hcolor]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset V)
    (fun v => c v = true) (fun v =>
      if c v = true then X (e 0) else ∑ i ∈ Finset.univ.erase (e 0), X i)]
  congr 1
  · rw [centerSize, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv => ite_eq_left (Finset.mem_filter.mp hv).2
  · have hcard :
        (Finset.univ.filter fun v => ¬ c v = true).card = Fintype.card V - centerSize G c := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset V)) (p := fun v => c v = true)
      simp only [centerSize, Finset.card_univ] at *
      omega
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun v hv => ite_eq_right (Finset.mem_filter.mp hv).2


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

private def centerFixEquiv (l : ℕ) :
    {e : Equiv.Perm (Fin (l + 1)) // e 0 = 0} ≃ Equiv.Perm {i : Fin (l + 1) // i ≠ 0} where
  toFun e := e.1.subtypePerm (fun i => by
    exact not_congr ⟨fun h => e.1.injective (h.trans e.2.symm),
      fun h => h ▸ e.2⟩)
  invFun e := ⟨e.ofSubtype, e.ofSubtype_apply_of_not_mem (by simp)⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    by_cases hi : i = 0
    · subst i
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), e.2]
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun i : Fin (l + 1) => i ≠ 0) _ hi]
      rfl
  right_inv e := by
    apply Equiv.ext
    intro i
    apply Subtype.ext
    simp only [Equiv.Perm.subtypePerm_apply]
    exact Equiv.Perm.ofSubtype_apply_of_mem e i.2

private def centerFiberEquiv {l : ℕ} (i : Fin (l + 1)) :
    {e : Equiv.Perm (Fin (l + 1)) // e 0 = i} ≃
      {e : Equiv.Perm (Fin (l + 1)) // e 0 = 0} where
  toFun e := ⟨e.1.trans (Equiv.swap i 0), by simp [e.2]⟩
  invFun e := ⟨e.1.trans (Equiv.swap i 0), by simp [e.2]⟩
  left_inv e := Subtype.ext (Equiv.ext fun x => by simp)
  right_inv e := Subtype.ext (Equiv.ext fun x => by simp)

private theorem card_centerFiber {l : ℕ} (i : Fin (l + 1)) :
    Fintype.card {e : Equiv.Perm (Fin (l + 1)) // e 0 = i} = l.factorial := by
  rw [Fintype.card_congr ((centerFiberEquiv i).trans (centerFixEquiv l)), Fintype.card_perm]
  rw [← Fintype.card_congr (finSuccAboveEquiv (0 : Fin (l + 1))), Fintype.card_fin]

/-- The evaluation of the weighted-star function in a finite alphabet. -/
def weightedStar (σ : Type*) [Fintype σ] [DecidableEq σ] (a b : ℕ) :
    MvPolynomial σ ℚ :=
  ∑ i : σ, X i ^ a * (∑ j ∈ Finset.univ.erase i, X j) ^ b

theorem finiteLabelSum_weightedStar {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) :
    letI := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
    finiteLabelSum G (star l) =
      C (l.factorial : ℚ) * ∑ c : G →g (⊤ : SimpleGraph Bool),
        weightedStar (Fin (l + 1)) (centerSize G c) (Fintype.card V - centerSize G c) := by
  classical
  let := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  rw [finiteLabelSum_star_center, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  let f : Fin (l + 1) → MvPolynomial (Fin (l + 1)) ℚ := fun i =>
    X i ^ centerSize G c * (∑ j ∈ Finset.univ.erase i, X j) ^ (Fintype.card V - centerSize G c)
  change (∑ e : Equiv.Perm (Fin (l + 1)), f (e 0)) = C (l.factorial : ℚ) * ∑ i, f i
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Equiv.Perm (Fin (l + 1)) => e 0)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _) (fun e => f (e 0)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h :
      ∑ e ∈ (Finset.univ.filter fun e : Equiv.Perm (Fin (l + 1)) => e 0 = i), f (e 0) =
        ∑ _ ∈ (Finset.univ.filter fun e : Equiv.Perm (Fin (l + 1)) => e 0 = i), f i :=
    Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  rw [h, Finset.sum_const, ← Fintype.card_subtype, card_centerFiber, nsmul_eq_mul]
  simp

/-- The untruncated weighted-star polynomial has only hook terms. This
identity holds in every finite alphabet and includes the full binomial signs. -/
theorem weightedStar_powerSum (σ : Type*) [Fintype σ] [DecidableEq σ] (a b : ℕ) :
    weightedStar σ a b =
      ∑ h ∈ range (b + 1), C ((-1 : ℚ) ^ h * (b.choose h : ℚ)) *
        (psum σ ℚ (a + h) * (psum σ ℚ 1) ^ (b - h)) := by
  classical
  unfold weightedStar
  simp only [psum_one]
  have herase (i : σ) : ∑ j ∈ Finset.univ.erase i, (X j : MvPolynomial σ ℚ) =
      (∑ j : σ, X j) - X i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  simp_rw [herase, sub_eq_add_neg, add_comm (∑ j : σ, (X j : MvPolynomial σ ℚ)) (-X _),
    add_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [psum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← neg_one_mul (X i : MvPolynomial σ ℚ), mul_pow, pow_add]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

/-- Ordinary monomial truncation at target order `L`. -/
def truncateCoordinates {n : ℕ} (L : ℕ) (a : n.Partition → ℚ) (p : n.Partition) : ℚ :=
  if p.parts.card ≤ L then a p else 0

theorem monomialCoordinates_ofMonomialCoordinates {n L : ℕ} (a : n.Partition → ℚ) :
    monomialCoordinates (ofMonomialCoordinates a (Fin L)) = truncateCoordinates L a := by
  funext p
  unfold monomialCoordinates truncateCoordinates
  split_ifs with h
  · rw [coeff_ofMonomialCoordinates, dite_eq_left (representative_degree p h)]
    apply congrArg a
    apply Nat.Partition.ext
    exact representative_parts p h
  · rfl

/-- Restrict to `L` variables and then perform the paper's lift. The result
keeps exactly the monomial terms with at most `L` parts. -/
theorem lift_after_specialization {n L : ℕ} (a : n.Partition → ℚ) (σ : Type*) [Fintype σ]
    [DecidableEq σ] :
    liftPolynomial (n := n) (ofMonomialCoordinates a (Fin L)) σ =
      ofMonomialCoordinates (truncateCoordinates L a) σ := by
  unfold liftPolynomial
  rw [monomialCoordinates_ofMonomialCoordinates]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

variable {σ τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

def specialize (e : σ ↪ τ) : MvPolynomial τ ℚ →+* MvPolynomial σ ℚ :=
  MvPolynomial.eval₂Hom C fun j =>
    if h : j ∈ Set.range e then X h.choose else 0

omit [DecidableEq σ] [Fintype τ] in
theorem specialize_X_image (e : σ ↪ τ) (i : σ) : specialize e (X (e i)) = X i := by
  have hi : e i ∈ Set.range e := ⟨i, rfl⟩
  rw [specialize, eval₂Hom_X', dite_eq_left hi]
  congr
  exact e.injective hi.choose_spec

omit [DecidableEq σ] [Fintype τ] in
theorem specialize_X_outside (e : σ ↪ τ) (j : τ) (hj : j ∉ Set.range e) :
    specialize e (X j) = 0 := by
  rw [specialize, eval₂Hom_X', dite_eq_right hj]

omit [DecidableEq σ] [Fintype τ] in
theorem specialize_C (e : σ ↪ τ) (r : ℚ) : specialize e (C r) = C r := by
  rw [specialize, eval₂Hom_C]

omit [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
private theorem exponentParts_mapDomain (e : σ ↪ τ) (d : σ →₀ ℕ) :
    exponentParts (d.mapDomain e) = exponentParts d := by
  unfold exponentParts
  rw [Finsupp.support_mapDomain_embedding, Finset.map_val, Multiset.map_map]
  congr 1
  funext i
  exact Finsupp.mapDomain_apply_of_injective e.injective d i

private def shapeMap {n : ℕ} (e : σ ↪ τ) (p : n.Partition) :
    Shape σ n p ↪ Shape τ n p where
  toFun d := ⟨d.1.mapDomain e, by
    have he := exponentParts_mapDomain e d.1
    exact ⟨by rw [← exponentParts_sum, he, exponentParts_sum]; exact d.2.1,
      he.trans d.2.2⟩⟩
  inj' := by
    intro d d' h
    apply Subtype.ext
    ext i
    exact (Finsupp.mapDomain_apply_of_injective e.injective d.1 i).symm.trans
      ((congrArg (fun a : Shape τ n p => a.1 (e i)) h).trans
        (Finsupp.mapDomain_apply_of_injective e.injective d'.1 i))

omit [DecidableEq σ] [Fintype τ] in
private theorem mem_shapeMap_range {n : ℕ} (e : σ ↪ τ) (p : n.Partition) (d : Shape τ n p) :
    d ∈ Set.range (shapeMap e p) ↔ ∀ j ∈ d.1.support, j ∈ Set.range e := by
  classical
  constructor
  · rintro ⟨a, rfl⟩ j hj
    change j ∈ (a.1.mapDomain e).support at hj
    rw [Finsupp.support_mapDomain_embedding] at hj
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨x, rfl⟩
  · intro h
    let a : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (d.1 ∘ e)
    have ha : a.mapDomain e = d.1 := by
      rw [← Finsupp.embDomain_eq_mapDomain]
      ext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [Finsupp.embDomain_apply_self]
        rfl
      · rw [Finsupp.embDomain_apply, dite_eq_right (show ¬ ∃ i, e i = j from hj)]
        exact (Finsupp.notMem_support_iff.mp fun hm => hj (h j hm)).symm
    have hparts : exponentParts a = p.parts := by
      rw [← exponentParts_mapDomain e a, ha]
      exact d.2.2
    refine ⟨⟨a, (exponentParts_sum a).symm.trans ((congrArg Multiset.sum hparts).trans p.parts_sum), hparts⟩, ?_⟩
    exact Subtype.ext ha

omit [DecidableEq σ] [Fintype τ] in
private theorem specialize_monomial_outside (e : σ ↪ τ) (d : τ →₀ ℕ) (j : τ)
    (hj : j ∈ d.support) (he : j ∉ Set.range e) :
    specialize e (monomial d 1) = 0 := by
  unfold specialize
  rw [eval₂Hom_monomial, map_one, one_mul, Finsupp.prod]
  apply Finset.prod_eq_zero hj
  have hh : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
  rw [dite_eq_right he, zero_pow hh]

omit [DecidableEq σ] [Fintype τ] in
private theorem specialize_rename (e : σ ↪ τ) (P : MvPolynomial σ ℚ) :
    specialize e (rename e P) = P := by
  have h : (specialize e).comp (rename e).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [specialize_C]
    · intro i
      simp [specialize_X_image]
  exact DFunLike.congr_fun h P

theorem specialize_msymm (e : σ ↪ τ) {n : ℕ} (p : n.Partition) :
    specialize e (msymm τ ℚ p) = msymm σ ℚ p := by
  classical
  rw [msymm_eq_sum, msymm_eq_sum, map_sum]
  have hmap : (Finset.univ : Finset (Shape σ n p)).map (shapeMap e p) =
      (Finset.univ : Finset (Shape τ n p)).filter (fun d => d ∈ Set.range (shapeMap e p)) := by
    ext d
    simp
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Shape τ n p))
    (fun d => d ∈ Set.range (shapeMap e p))]
  have hzero : ∑ d ∈ Finset.univ.filter (fun d : Shape τ n p => d ∉ Set.range (shapeMap e p)),
      specialize e (monomial d.1 1) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    have hn := (Finset.mem_filter.mp hd).2
    rw [mem_shapeMap_range] at hn
    push Not at hn
    obtain ⟨j, hj, he⟩ := hn
    exact specialize_monomial_outside e d.1 j hj he
  rw [hzero, add_zero, ← hmap, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro d _
  change specialize e (monomial (d.1.mapDomain e) 1) = _
  rw [← rename_monomial]
  exact specialize_rename e _

/-- The actual evaluation at zero in the extra variables preserves every
ordinary monomial term that fits in the smaller alphabet. -/
theorem specialize_ofMonomialCoordinates (e : σ ↪ τ) {n : ℕ} (a : n.Partition → ℚ) :
    specialize e (ofMonomialCoordinates a τ) = ofMonomialCoordinates a σ := by
  simp only [ofMonomialCoordinates, map_sum, map_mul, specialize_C, specialize_msymm]

omit [DecidableEq σ] in
theorem specialize_psum (e : σ ↪ τ) (k : ℕ) (hk : 0 < k) :
    specialize e (psum τ ℚ k) = psum σ ℚ k := by
  classical
  unfold psum
  simp only [map_sum, map_pow]
  have hmap : (Finset.univ : Finset σ).map e =
      (Finset.univ : Finset τ).filter (fun j => j ∈ Set.range e) := by
    ext j
    simp
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset τ)
    (fun j => j ∈ Set.range e)]
  have hzero : ∑ j ∈ (Finset.univ : Finset τ).filter (fun j => j ∉ Set.range e),
      specialize e (X j) ^ k = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [specialize_X_outside e j (Finset.mem_filter.mp hj).2, zero_pow hk.ne']
  rw [hzero, add_zero, ← hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [specialize_X_image]

theorem specialize_weightedStar (e : σ ↪ τ) (a b : ℕ) (ha : 0 < a) :
    specialize e (weightedStar τ a b) = weightedStar σ a b := by
  rw [weightedStar_powerSum, weightedStar_powerSum, map_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [map_mul, map_pow, specialize_C, specialize_psum _ _ (by omega : 0 < a + h),
    specialize_psum _ _ Nat.zero_lt_one]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

private def hookPartition {n : ℕ} (a b h : ℕ) (ha : 0 < a) (hh : h ≤ b)
    (hn : a + b = n) : n.Partition where
  parts := (a + h) ::ₘ Multiset.replicate (b - h) 1
  parts_pos := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    · rw [Multiset.eq_of_mem_replicate hx]
      omega
  parts_sum := by
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

private theorem psumPart_hook (σ : Type*) [Fintype σ] [DecidableEq σ]
    {n a b h : ℕ} (ha : 0 < a) (hh : h ≤ b) (hn : a + b = n) :
    psumPart σ ℚ (hookPartition a b h ha hh hn) =
      psum σ ℚ (a + h) * (psum σ ℚ 1) ^ (b - h) := by
  simp [psumPart, hookPartition, Multiset.map_replicate, Multiset.prod_replicate]

private theorem weightedStar_symmetric {m a b : ℕ} :
    (weightedStar (Fin m) a b).IsSymmetric := by
  rw [weightedStar_powerSum]
  intro e
  simp only [map_sum, map_mul, rename_C, rename_psum, map_pow]

private theorem weightedStar_degree {n m a b : ℕ} (ha : 0 < a) (hn : a + b = n)
    (d : Fin m →₀ ℕ) (hd : exponentDegree d ≠ n) :
    (weightedStar (Fin m) a b).coeff d = 0 := by
  rw [weightedStar_powerSum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro h hh
  have hhb : h ≤ b := Finset.mem_range_succ_iff.mp hh
  rw [← psumPart_hook _ ha hhb hn, MvPolynomial.coeff_C_mul, psumPart_degree _ _ hd, mul_zero]

/-- Coordinates of the unrestricted weighted star in degree `n`. -/
def weightedStarCoordinates (n a b : ℕ) : n.Partition → ℚ :=
  monomialCoordinates (weightedStar (Fin n) a b)

theorem weightedStar_realize {n m a b : ℕ} (ha : 0 < a) (hn : a + b = n) :
    ofMonomialCoordinates (weightedStarCoordinates n a b) (Fin m) =
      weightedStar (Fin m) a b := by
  by_cases h : m ≤ n
  · have he := congrArg (specialize (Fin.castLEEmb h))
      (ofMonomialCoordinates_eq (n := n) (weightedStar (Fin n) a b)
        weightedStar_symmetric (weightedStar_degree ha hn))
    simpa only [specialize_ofMonomialCoordinates, specialize_weightedStar _ _ _ ha,
      weightedStarCoordinates] using he
  · have h' : n ≤ m := Nat.le_of_not_ge h
    let a' : n.Partition → ℚ := monomialCoordinates (weightedStar (Fin m) a b)
    have he : ofMonomialCoordinates a' (Fin m) = weightedStar (Fin m) a b :=
      ofMonomialCoordinates_eq _ weightedStar_symmetric (weightedStar_degree ha hn)
    have hs := congrArg (specialize (Fin.castLEEmb h')) he
    rw [specialize_ofMonomialCoordinates, specialize_weightedStar _ _ _ ha] at hs
    have hc := congrArg (monomialCoordinates (n := n)) hs
    rw [monomialCoordinates_ofMonomialCoordinates] at hc
    have hid : truncateCoordinates n a' = a' := by
      funext p
      exact ite_eq_left (parts_card_le_degree p)
    rw [hid] at hc
    rw [weightedStarCoordinates, ← hc, he]

private theorem centerSize_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G →g (⊤ : SimpleGraph Bool)) : centerSize G c ≤ Fintype.card V := by
  unfold centerSize
  exact Finset.card_le_univ _

private theorem centerSize_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∃ v w, G.Adj v w) (c : G →g (⊤ : SimpleGraph Bool)) : 0 < centerSize G c := by
  obtain ⟨v, w, h⟩ := hG
  have he : c v ≠ c w := c.map_rel' h
  have hpos : c v = true ∨ c w = true := by
    cases hv : c v <;> cases hw : c w <;> simp_all
  unfold centerSize
  apply Finset.card_pos.mpr
  rcases hpos with hv | hw
  · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩

private theorem ofMonomialCoordinates_sum {ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → n.Partition → ℚ) (m : ℕ) :
    ofMonomialCoordinates (fun p => ∑ i, a i p) (Fin m) =
      ∑ i, ofMonomialCoordinates (a i) (Fin m) := by
  simp only [ofMonomialCoordinates, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem ofMonomialCoordinates_scale {n : ℕ} (a : n.Partition → ℚ)
    (s : ℚ) (m : ℕ) :
    ofMonomialCoordinates (fun p => s * a p) (Fin m) =
      C s * ofMonomialCoordinates a (Fin m) := by
  simp only [ofMonomialCoordinates, map_mul, Finset.mul_sum, mul_assoc]

/-- The coefficients of the unrestricted weighted-star sum, including the
`l!` labelings of the leaves for each prescribed center label. -/
def weightedGraphCoordinates {V : Type*} [Fintype V] (G : SimpleGraph V) (l : ℕ) :
    (Fintype.card V).Partition → ℚ :=
  letI := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  fun p => (l.factorial : ℚ) * ∑ c : G →g (⊤ : SimpleGraph Bool),
    weightedStarCoordinates (Fintype.card V) (centerSize G c)
      (Fintype.card V - centerSize G c) p

/-- For an edge-bearing graph the coefficients of the original labeling
sum are precisely the truncated coordinates of the weighted-star sum. -/
theorem monomialCoordinates_star_truncation {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∃ v w, G.Adj v w) (l : ℕ) :
    monomialCoordinates (n := Fintype.card V) (finiteLabelSum G (star l)) =
      truncateCoordinates (l + 1) (weightedGraphCoordinates G l) := by
  let := Fintype.ofFinite (G →g (⊤ : SimpleGraph Bool))
  have he : ofMonomialCoordinates (weightedGraphCoordinates G l) (Fin (l + 1)) =
      finiteLabelSum G (star l) := by
    unfold weightedGraphCoordinates
    rw [ofMonomialCoordinates_scale, ofMonomialCoordinates_sum,
      finiteLabelSum_weightedStar]
    congr 1
    exact Finset.sum_congr rfl fun c _ =>
      weightedStar_realize (centerSize_pos G hG c) (by have := centerSize_le G c; omega)
  rw [← he, monomialCoordinates_ofMonomialCoordinates]

/-- The actual source coefficients to which the partition-refinement formula
must be applied. -/
theorem starPowerCoeff_truncated_weighted {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∃ v w, G.Adj v w) (l : ℕ) :
    starPowerCoeff G l =
      powerCoordinates (truncateCoordinates (l + 1) (weightedGraphCoordinates G l)) := by
  rw [starPowerCoeff, monomialCoordinates_star_truncation G hG]


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
