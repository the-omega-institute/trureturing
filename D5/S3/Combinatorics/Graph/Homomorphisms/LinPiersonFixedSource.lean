/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/LinPiersonFixedSource
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Loop-permitted H-chromatic functions and the isolated-source obstruction. -/

module

public import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonSpanning
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Lin–Pierson fixed-source spanning

For a fixed source, Question 4.3.6 varies the target in the sum of
homomorphism monomials over all bijective target labelings
([arXiv:2511.08665v1](https://arxiv.org/html/2511.08665v1#S4.SS3.Thmtheorem6)).
Adjacency is symmetric and may hold on the diagonal.
-/

@[expose] public section

namespace D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource

open PointDeterminingBlowup
open MvPolynomial
open scoped BigOperators

/-- An undirected graph with possible loops and without parallel edges. -/
structure LoopedGraph (V : Type*) where
  Adj : V → V → Prop
  symm : ∀ ⦃x y⦄, Adj x y → Adj y x

/-- Maps preserving every adjacent pair, including loops. -/
abbrev Hom {V W : Type*} (G : LoopedGraph V) (H : LoopedGraph W) := G.Adj →r H.Adj

/-- An isolated vertex has no incident pair, including its diagonal. -/
def IsIsolated {V : Type*} (G : LoopedGraph V) (v : V) : Prop := ∀ w, ¬ G.Adj v w

/-- The induced graph on a subset of the vertices. -/
def LoopedGraph.induce {V : Type*} (G : LoopedGraph V) (s : Set V) : LoopedGraph s where
  Adj x y := G.Adj x y
  symm := fun {_ _} h ↦ G.symm h

noncomputable section

variable {V W : Type*} {n : ℕ}

/-- The H-chromatic labeling sum over homomorphisms and bijections to the variables. -/
def hChromatic [Fintype V] (G : LoopedGraph V) (H : LoopedGraph (Fin n)) :
    MvPolynomial (Fin n) ℚ := by
  classical
  letI := Fintype.ofFinite (Hom G H)
  exact ∑ f : Hom G H, ∑ e : Equiv.Perm (Fin n), ∏ v : V, X (e (f v))

/-- The degree-n symmetric subspace in n variables. -/
def symmetricDegree (n : ℕ) : Submodule ℚ (MvPolynomial (Fin n) ℚ) :=
  (symmetricSubalgebra (Fin n) ℚ).toSubmodule ⊓ homogeneousSubmodule (Fin n) ℚ n

/-- A family uses one n-vertex target for each degree-n partition. -/
def HasSpanningFamily (G : LoopedGraph (Fin n)) : Prop :=
  ∃ H : n.Partition → LoopedGraph (Fin n),
    Submodule.span ℚ (Set.range (fun p ↦ hChromatic G (H p))) = symmetricDegree n

private theorem hChromatic_symmetric [Fintype V] (G : LoopedGraph V) (H : LoopedGraph (Fin n)) :
    (hChromatic G H).IsSymmetric := by
  classical
  intro π
  unfold hChromatic
  simp only [map_sum, map_prod, rename_X]
  apply Finset.sum_congr rfl
  intro f _
  exact Fintype.sum_equiv (Equiv.mulLeft π) _ _ (fun _ ↦ rfl)

private theorem hChromatic_homogeneous [Fintype V] (G : LoopedGraph V) (H : LoopedGraph (Fin n)) :
    (hChromatic G H).IsHomogeneous (Fintype.card V) := by
  classical
  unfold hChromatic
  apply IsHomogeneous.sum
  intro f _
  apply IsHomogeneous.sum
  intro e _
  simpa using IsHomogeneous.prod Finset.univ (fun v : V ↦ X (R := ℚ) (e (f v)))
    (fun _ ↦ 1) (fun v _ ↦ isHomogeneous_X ℚ (e (f v)))

/-- Every labeling sum of an n-vertex source lies in the degree-n symmetric subspace. -/
theorem hChromatic_mem_symmetricDegree (G H : LoopedGraph (Fin n)) :
    hChromatic G H ∈ symmetricDegree n :=
  ⟨hChromatic_symmetric G H, by simpa using hChromatic_homogeneous G H⟩

private def deleteEquiv [DecidableEq V] {G : LoopedGraph V} {H : LoopedGraph W} {v : V}
    (hv : IsIsolated G v) : Hom G H ≃ Hom (G.induce {w | w ≠ v}) H × W where
  toFun f := (⟨fun w ↦ f w, fun h ↦ f.map_rel h⟩, f v)
  invFun q := ⟨fun w ↦ if hw : w = v then q.2 else q.1 ⟨w, hw⟩, by
    intro x y hxy
    have hx : x ≠ v := fun h ↦ hv y (h ▸ hxy)
    have hy : y ≠ v := fun h ↦ hv x (h ▸ G.symm hxy)
    simpa only [dite_eq_right hx, dite_eq_right hy] using q.1.map_rel (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) hxy⟩
  left_inv f := by
    ext w
    by_cases hw : w = v
    · subst w
      simp
    · simp [hw]
  right_inv q := by
    apply Prod.ext
    · ext w
      simp [show (w : V) ≠ v from w.property]
    · simp

/-- Removing an isolated source vertex extracts one factor of the first power sum. -/
theorem hChromatic_of_isolated [Fintype V] (G : LoopedGraph V) (H : LoopedGraph (Fin n))
    (v : V) (hv : IsIsolated G v) [DecidableEq V] :
    hChromatic G H = psum (Fin n) ℚ 1 * hChromatic (G.induce {w | w ≠ v}) H := by
  classical
  let G' := G.induce {w | w ≠ v}
  let e := deleteEquiv (H := H) hv
  let := Fintype.ofFinite (Hom G H)
  let := Fintype.ofFinite (Hom G' H)
  calc
    hChromatic G H = ∑ q : Hom G' H × Fin n, ∑ l : Equiv.Perm (Fin n),
        X (l q.2) * ∏ w : {w // w ≠ v}, X (l (q.1 w)) := by
      unfold hChromatic
      apply Fintype.sum_equiv e
      intro f
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.mul_prod_erase Finset.univ (fun w : V ↦ X (R := ℚ) (l (f w)))
        (Finset.mem_univ v)]
      congr 1
      exact Finset.prod_subtype _ (by simp) _
    _ = psum (Fin n) ℚ 1 * hChromatic G' H := by
      unfold hChromatic
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), ← Finset.sum_mul]
      simp only [psum, pow_one, Equiv.sum_comp, Finset.mul_sum]
      rfl

private def zeroSumPoint (n : ℕ) (i : Fin n) : ℚ :=
  if i.val < 2 then 1 else if i.val = 2 then -2 else 0

private theorem sum_zeroSumPoint_pow {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk : 0 < k) :
    ∑ i : Fin n, zeroSumPoint n i ^ k = 2 + (-2 : ℚ) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp [Fin.sum_univ_succ, zeroSumPoint, hk.ne']
  ring

/-- An isolated vertex prevents a fixed source from spanning in every order at least three. -/
theorem not_hasSpanningFamily_of_isolated {G : LoopedGraph (Fin n)} (hn : 3 ≤ n)
    {v : Fin n} (hv : IsIsolated G v) : ¬ HasSpanningFamily G := by
  rintro ⟨H, hspan⟩
  let evalAt := (aeval (R := ℚ) (zeroSumPoint n)).toLinearMap
  have hzero (p : n.Partition) : evalAt (hChromatic G (H p)) = 0 := by
    change aeval (zeroSumPoint n) (hChromatic G (H p)) = 0
    rw [hChromatic_of_isolated _ _ v hv, map_mul, psum, map_sum]
    simp only [map_pow, aeval_X]
    rw [sum_zeroSumPoint_pow hn (by decide : 0 < 1)]
    norm_num
  have hle : symmetricDegree n ≤ LinearMap.ker evalAt := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact hzero p
  have hmem : psum (Fin n) ℚ n ∈ symmetricDegree n := by
    refine ⟨psum_isSymmetric _ _ _, ?_⟩
    exact IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i n
  have heval := hle hmem
  change aeval (zeroSumPoint n) (psum (Fin n) ℚ n) = 0 at heval
  rw [psum, map_sum] at heval
  simp only [map_pow, aeval_X] at heval
  rw [sum_zeroSumPoint_pow hn (by omega : 0 < n)] at heval
  have heq : (-2 : ℚ) ^ n = -2 := by linarith
  have habs := congrArg abs heq
  rw [abs_pow] at habs
  norm_num at habs
  have hlt : (2 : ℚ) ^ 1 < 2 ^ n := pow_lt_pow_right₀ (by norm_num) (by omega)
  norm_num at hlt
  linarith


open LinPiersonSpanning (fiberExponent exponentMultiset count_exponentMultiset paddedParts
  exponentMultiset_card eq_paddedParts_iff partitionExponent exponentMultiset_partitionExponent
  exponentMultiset_fiberExponent_iff exponentLabelings exponentMultiset_eq_of_labeling
  monomialScale monomialScale_ne_zero card_labelings coeff_labelingTerm)
open Finset

/-- A representative exponent vector with the prescribed positive parts. -/
@[no_expose] def representativeExponent (m : ℕ) (hm : n ≤ m) (p : n.Partition) : Fin m → ℕ :=
  partitionExponent m hm p

/-- Homomorphism counts by the multiset of nonempty fiber sizes. -/
def fiberRow [Finite W] (G : LoopedGraph (Fin n)) (H : LoopedGraph W) (p : n.Partition) : ℚ :=
  Nat.card {f : Fin n → W //
    (∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) ∧ fiberSizes f = p.parts}

private def labelingCount (G H : LoopedGraph (Fin n)) (p : n.Partition) : ℚ :=
  Nat.card (Σ f : Hom G H,
    {e : Equiv.Perm (Fin n) //
      ∀ w, partitionExponent n le_rfl p (e w) = fiberExponent (f : Fin n → Fin n) w})

private theorem labelingCount_eq_scale_mul_homRow (G H : LoopedGraph (Fin n)) (p : n.Partition) :
    labelingCount G H p = monomialScale n p * fiberRow G H p := by
  classical
  let Counted := {f : Fin n → Fin n // (∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) ∧ fiberSizes f = p.parts}
  let L (f : Fin n → Fin n) := exponentLabelings (fiberExponent f) (partitionExponent n le_rfl p)
  let pairs : (Σ f : Hom G H, L (f : Fin n → Fin n)) ≃ (Σ f : Counted, L f.val) :=
    { toFun := fun ⟨f, e⟩ => ⟨⟨f, fun _ _ h => f.map_rel h,
        (exponentMultiset_fiberExponent_iff (f : Fin n → Fin n) p).mp
          (by rw [Fintype.card_fin]
              exact (exponentMultiset_eq_of_labeling e).trans
                (exponentMultiset_partitionExponent n le_rfl p))⟩, e⟩
      invFun := fun ⟨f, e⟩ => ⟨⟨f.val, fun h => f.property.1 h⟩, e⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  change (Nat.card (Σ f : Hom G H, L (f : Fin n → Fin n)) : ℚ) = _
  let _ := Fintype.ofFinite Counted
  rw [Nat.card_congr pairs, Nat.card_sigma, Nat.cast_sum]
  have hlabel (f : Counted) : (Nat.card (L f.val) : ℚ) =
      monomialScale n p := by
    have h := card_labelings f.val p
    generalize hm : Fintype.card (Fin n) = m at h
    rw [Fintype.card_fin] at hm
    subst m
    exact h le_rfl f.property.2
  simp only [hlabel]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card Counted : ℚ) * monomialScale n p =
    monomialScale n p * (Nat.card Counted : ℚ)
  rw [Nat.card_eq_fintype_card, mul_comm]


private theorem coeff_hChromatic (G H : LoopedGraph (Fin n)) (p : n.Partition) :
    (hChromatic G H).coeff
        (Finsupp.equivFunOnFinite.symm (partitionExponent n le_rfl p)) = labelingCount G H p := by
  classical
  let _ := Fintype.ofFinite (Hom G H)
  unfold hChromatic labelingCount
  have hterm := coeff_labelingTerm (W := Fin n) (n := n)
  generalize hm : Fintype.card (Fin n) = m at hterm
  rw [Fintype.card_fin] at hm
  subst m
  simp only [MvPolynomial.coeff_sum]
  rw [Nat.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : ∀ w, partitionExponent n le_rfl p (e w) = fiberExponent (f : Fin n → Fin n) w
  · simp only [hterm, if_pos h]
  · simp only [hterm, if_neg h]

/-- A coefficient of the original labeling sum is the homomorphism fiber count
times the factorials for the unused labels and the equal positive exponents. -/
theorem coeff_hChromatic_eq_scale_mul_fiberRow (G H : LoopedGraph (Fin n)) (p : n.Partition) :
    (hChromatic G H).coeff (Finsupp.equivFunOnFinite.symm (representativeExponent n le_rfl p)) =
      monomialScale n p * fiberRow G H p :=
  (coeff_hChromatic G H p).trans (labelingCount_eq_scale_mul_homRow G H p)


private abbrev DegreeExponents (n : ℕ) := {a : Fin n →₀ ℕ // a.degree = n}

private noncomputable instance degreeExponentsFintype (n : ℕ) : Fintype (DegreeExponents n) :=
  Fintype.ofEquiv (Sym (Fin n) n) (Sym.equivNatSum _ n)

private def shape (a : DegreeExponents n) : n.Partition :=
  Nat.Partition.ofSums n (exponentMultiset a.val) (by
    rw [exponentMultiset, Finset.sum_map_val, ← Finsupp.degree_eq_sum]
    exact a.property)

private def representative (p : n.Partition) : DegreeExponents n :=
  ⟨Finsupp.equivFunOnFinite.symm (partitionExponent n le_rfl p), by
    rw [Finsupp.degree_eq_sum]
    change ∑ i, partitionExponent n le_rfl p i = n
    rw [← Finset.sum_map_val, ← exponentMultiset, exponentMultiset_partitionExponent,
      paddedParts, Multiset.sum_add, Multiset.sum_replicate, smul_zero, zero_add, p.parts_sum]⟩

private theorem shape_representative (p : n.Partition) : shape (representative p) = p := by
  apply Nat.Partition.ext
  change (exponentMultiset (partitionExponent n le_rfl p)).filter (· ≠ 0) = _
  simpa [Nat.pos_iff_ne_zero] using
    (eq_paddedParts_iff (exponentMultiset_card (partitionExponent n le_rfl p))).mp
      (by rw [Fintype.card_fin]; exact exponentMultiset_partitionExponent n le_rfl p)

private theorem exists_representative_relabel (a : DegreeExponents n) :
    ∃ e : Equiv.Perm (Fin n), (representative (shape a)).val.mapDomain e = a.val := by
  classical
  let b := (representative (shape a)).val
  have ha : exponentMultiset a.val = paddedParts n (shape a) := by
    have hc := exponentMultiset_card (⇑a.val)
    rw [Fintype.card_fin] at hc
    apply (eq_paddedParts_iff hc).mpr
    simp [shape, Nat.pos_iff_ne_zero]
  have hb : exponentMultiset b = paddedParts n (shape a) :=
    exponentMultiset_partitionExponent n le_rfl (shape a)
  have hcard (j : ℕ) : Nat.card {x // b x = j} = Nat.card {x // a.val x = j} := by
    rw [← count_exponentMultiset, ← count_exponentMultiset, hb, ha]
  let e : Equiv.Perm (Fin n) := Equiv.ofFiberEquiv fun j =>
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard j)
  refine ⟨e, ?_⟩
  ext i
  obtain ⟨i, rfl⟩ := e.surjective i
  rw [Finsupp.mapDomain_apply_of_injective e.injective]
  exact (Equiv.ofFiberEquiv_map _ i).symm

private def relabelExponents (e : Equiv.Perm (Fin n)) : DegreeExponents n ≃ DegreeExponents n :=
  (Finsupp.domCongr e).toEquiv.subtypeEquiv (fun a ↦ by
    change a.degree = n ↔ (Finsupp.domCongr e a).degree = n
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.degree_mapDomain])

private theorem shape_relabel (e : Equiv.Perm (Fin n)) (a : DegreeExponents n) :
    shape (relabelExponents e a) = shape a := by
  classical
  have h (x : Fin n) : (relabelExponents e a).val (e x) = a.val x := by
    change (Finsupp.domCongr e a.val) (e x) = a.val x
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  apply Nat.Partition.ext
  change (exponentMultiset (relabelExponents e a).val).filter (· ≠ 0) =
    (exponentMultiset a.val).filter (· ≠ 0)
  rw [exponentMultiset_eq_of_labeling (a := ⇑a.val) (b := ⇑(relabelExponents e a).val) ⟨e, h⟩]

/-- Read one coefficient for each degree-n partition. -/
@[no_expose] def partitionCoefficients (n : ℕ) : symmetricDegree n →ₗ[ℚ] (n.Partition → ℚ) :=
  LinearMap.pi fun p ↦ (lcoeff ℚ (representative p).val).comp (symmetricDegree n).subtype

private theorem partitionCoefficients_injective (n : ℕ) :
    Function.Injective (partitionCoefficients n) := by
  intro f g h
  have hf : f.val.IsSymmetric ∧ f.val.IsHomogeneous n := f.property
  have hg : g.val.IsSymmetric ∧ g.val.IsHomogeneous n := g.property
  apply Subtype.ext
  ext a
  by_cases ha : a.degree = n
  · obtain ⟨e, he⟩ := exists_representative_relabel (⟨a, ha⟩ : DegreeExponents n)
    change _ = a at he
    have hc := congrFun h (shape (⟨a, ha⟩ : DegreeExponents n))
    unfold partitionCoefficients at hc
    change f.val.coeff _ = g.val.coeff _ at hc
    calc
      f.val.coeff a = f.val.coeff _ := by
        simpa only [hf.1 e, he] using
          (coeff_rename_mapDomain e e.injective f.val (representative (shape (⟨a, ha⟩ : DegreeExponents n))).val)
      _ = g.val.coeff _ := hc
      _ = g.val.coeff a := by
        symm
        simpa only [hg.1 e, he] using
          (coeff_rename_mapDomain e e.injective g.val (representative (shape (⟨a, ha⟩ : DegreeExponents n))).val)
  · rw [hf.2.coeff_eq_zero ha, hg.2.coeff_eq_zero ha]

private theorem partitionCoefficients_surjective (n : ℕ) :
    Function.Surjective (partitionCoefficients n) := by
  classical
  intro c
  let P : MvPolynomial (Fin n) ℚ := ∑ a : DegreeExponents n, monomial a.val (c (shape a))
  have hSymm : P.IsSymmetric := by
    intro e
    unfold P
    simp only [map_sum, rename_monomial]
    apply Fintype.sum_equiv (relabelExponents e)
    intro a
    rw [shape_relabel]
    change monomial (a.val.mapDomain e) (c (shape a)) =
      monomial (Finsupp.domCongr e a.val) (c (shape a))
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]
  have hHom : P.IsHomogeneous n :=
    IsHomogeneous.sum _ _ _ fun a _ ↦ isHomogeneous_monomial _ a.property
  refine ⟨⟨P, hSymm, hHom⟩, ?_⟩
  ext q
  unfold partitionCoefficients
  change P.coeff (representative q).val = _
  simp only [P, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single (representative q)]
  · simp [shape_representative]
  · intro a _ hne
    exact ite_eq_right (fun h ↦ hne (Subtype.ext h))
  · simp

/-- The ordinary monomial coefficients identify the degree-n symmetric space with
one rational coordinate for each partition of n. -/
@[no_expose] def partitionCoordinateEquiv (n : ℕ) : symmetricDegree n ≃ₗ[ℚ] (n.Partition → ℚ) :=
  LinearEquiv.ofBijective (partitionCoefficients n)
    ⟨partitionCoefficients_injective n, partitionCoefficients_surjective n⟩

/-- Spanning the actual labeling polynomials is equivalent to spanning in raw fiber counts. -/
theorem hasSpanningFamily_iff_fiberRow (G : LoopedGraph (Fin n)) :
    HasSpanningFamily G ↔
      ∃ H : n.Partition → LoopedGraph (Fin n),
        Submodule.span ℚ (Set.range (fun p ↦ fiberRow G (H p))) = ⊤ := by
  let scale : (n.Partition → ℚ) ≃ₗ[ℚ] (n.Partition → ℚ) :=
    LinearEquiv.piCongrRight fun p ↦
      LinearEquiv.smulOfNeZero ℚ ℚ (monomialScale n p) (monomialScale_ne_zero n p)
  let E := partitionCoordinateEquiv n
  change (∃ H, _) ↔ (∃ H, _)
  apply exists_congr
  intro H
  let P (p : n.Partition) : symmetricDegree n := ⟨_, hChromatic_mem_symmetricDegree G (H p)⟩
  have hP : Set.range (fun p ↦ hChromatic G (H p)) =
      (symmetricDegree n).subtype '' Set.range P := by
    rw [← Set.range_comp]
    rfl
  have hE : Set.range (fun p ↦ E (P p)) = scale '' Set.range (fun p ↦ fiberRow G (H p)) := by
    rw [← Set.range_comp]
    congr 1
    funext p q
    unfold E partitionCoordinateEquiv partitionCoefficients
    exact coeff_hChromatic_eq_scale_mul_fiberRow G (H p) q
  let S := Submodule.span ℚ (Set.range P)
  let T := Submodule.span ℚ (Set.range (fun p ↦ fiberRow G (H p)))
  calc
    _ ↔ S.map (symmetricDegree n).subtype = symmetricDegree n := by
      rw [hP, ← Submodule.map_span]
    _ ↔ S = ⊤ := by
      have ht : (⊤ : Submodule ℚ (symmetricDegree n)).map (symmetricDegree n).subtype =
          symmetricDegree n := by
        rw [Submodule.map_top, Submodule.range_subtype]
      exact Iff.trans (congrArg (S.map (symmetricDegree n).subtype = ·) ht.symm).to_iff
        (Submodule.map_injective_of_injective (symmetricDegree n).subtype_injective).eq_iff
    _ ↔ S.map E.toLinearMap = ⊤ := (Submodule.map_eq_top_iff (e := E)).symm
    _ ↔ T.map scale.toLinearMap = ⊤ := by
      change (Submodule.span ℚ (Set.range P)).map E.toLinearMap = ⊤ ↔ _
      rw [Submodule.map_span]
      change Submodule.span ℚ (E '' Set.range P) = ⊤ ↔ _
      rw [← Set.range_comp, Function.comp_def, hE]
      change _ ↔ (Submodule.span ℚ (Set.range fun p ↦ fiberRow G (H p))).map scale.toLinearMap = ⊤
      rw [Submodule.map_span]
      rfl
    _ ↔ T = ⊤ := Submodule.map_eq_top_iff (e := scale)

end

end D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
