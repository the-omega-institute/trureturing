import D5.S3.Combinatorics.Graph.UniDomination.PackingValue
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The projective-plane witness in Goddard, Oellermann, Slater and Swart,
*Bounds on the Total Redundance and Efficiency of a Graph*, pp. 134–135.
Its packing value supplies the premise of the first-crossing transfer for
Foucaud et al., *Full-Cover and Non-Overlapping Uni-domination*, §§3 and 5. -/

namespace GraphDomination45946

open scoped BigOperators LinearAlgebra.Projectivization

section LinearAlgebra

variable {K : Type*} [Field K]

/-- The kernel of the dot product with a fixed representative. -/
def perpendicular (v : Fin 3 → K) : Submodule K (Fin 3 → K) :=
  LinearMap.ker (dotProductEquiv K (Fin 3) v)

theorem finrank_perpendicular {v : Fin 3 → K} (hv : v ≠ 0) :
    Module.finrank K (perpendicular v) = 2 := by
  have hnonzero : dotProductEquiv K (Fin 3) v ≠ 0 := by
    intro h
    apply hv
    apply (dotProductEquiv K (Fin 3)).injective
    simpa only [map_zero] using h
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hnonzero
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  change Module.finrank K (perpendicular v) + 1 = 3 at hdim
  omega

theorem dotProduct_smul_smul_eq_zero_iff {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (v w : Fin 3 → K) : (a • v) ⬝ᵥ (b • w) = 0 ↔ v ⬝ᵥ w = 0 := by
  rw [smul_dotProduct, dotProduct_smul]
  simp [smul_eq_mul, mul_eq_zero, ha, hb]

private theorem orthogonal_iff_rep {v w : ℙ K (Fin 3 → K)} :
    v.orthogonal w ↔ v.rep ⬝ᵥ w.rep = 0 := by
  simpa only [Projectivization.mk_rep] using
    (Projectivization.orthogonal_mk v.rep_nonzero w.rep_nonzero)

/-- Inclusion of the perpendicular plane identifies precisely the orthogonal points. -/
noncomputable def perpendicularPointEquiv (v : ℙ K (Fin 3 → K)) :
    ℙ K (perpendicular v.rep) ≃ {w : ℙ K (Fin 3 → K) // v.orthogonal w} := by
  let p := perpendicular v.rep
  let includePoint := Projectivization.map p.subtype p.injective_subtype
  have horthogonal (z : ℙ K p) : v.orthogonal (includePoint z) := by
    induction z with
    | h z hz =>
      change v.orthogonal (Projectivization.map p.subtype p.injective_subtype
        (Projectivization.mk K z hz))
      rw [Projectivization.map_mk]
      simpa only [Projectivization.mk_rep] using
        (Projectivization.orthogonal_mk v.rep_nonzero
          (show p.subtype z ≠ 0 by simpa only [map_zero] using p.injective_subtype.ne hz)).2
          (show v.rep ⬝ᵥ p.subtype z = 0 from z.property)
  refine Equiv.ofBijective (fun z => ⟨includePoint z, horthogonal z⟩) ⟨?_, ?_⟩
  · intro a b hab
    exact Projectivization.map_injective p.subtype p.injective_subtype
      (congrArg Subtype.val hab)
  · rintro ⟨w, hw⟩
    let z : p := ⟨w.rep, orthogonal_iff_rep.mp hw⟩
    have hz : z ≠ 0 := fun he => w.rep_nonzero (congrArg Subtype.val he)
    refine ⟨Projectivization.mk K z hz, Subtype.ext ?_⟩
    change Projectivization.map p.subtype p.injective_subtype
      (Projectivization.mk K z hz) = w
    rw [Projectivization.map_mk]
    exact w.mk_rep

end LinearAlgebra

section PolarityGraph

variable {q : ℕ} [Fact q.Prime]

open Classical

private noncomputable def orthogonalFinset (v : PolarityPoint q) : Finset (PolarityPoint q) :=
  Finset.univ.filter v.orthogonal

@[simp] private theorem mem_orthogonalFinset (v w : PolarityPoint q) :
    w ∈ orthogonalFinset v ↔ v.orthogonal w := by
  simp [orthogonalFinset]

theorem card_orthogonal_points (v : PolarityPoint q) :
    Nat.card {w : PolarityPoint q // v.orthogonal w} = q + 1 := by
  have hq : Nat.card (ZMod q) = q := by rw [← Fintype.card_eq_nat_card, ZMod.card]
  rw [← Nat.card_congr (perpendicularPointEquiv v),
    Projectivization.card_of_finrank_two _ _ (finrank_perpendicular v.rep_nonzero), hq]

private theorem card_orthogonalFinset (v : PolarityPoint q) :
    (orthogonalFinset v).card = q + 1 := by
  rw [← Fintype.card_coe, Fintype.card_eq_nat_card,
    Nat.card_congr (Equiv.subtypeEquivRight (mem_orthogonalFinset v))]
  exact card_orthogonal_points v

private theorem polarity_neighborFinset (v : PolarityPoint q) :
    (polarityGraph q).neighborFinset v = (orthogonalFinset v).erase v := by
  ext w
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, mem_orthogonalFinset]
  change (v ≠ w ∧ v.orthogonal w) ↔ (w ≠ v ∧ v.orthogonal w)
  rw [ne_comm]

theorem polarity_degree_le (v : PolarityPoint q) : (polarityGraph q).degree v ≤ q + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, polarity_neighborFinset,
    ← card_orthogonalFinset v]
  exact Finset.card_erase_le

theorem polarity_degree_of_not_self_orthogonal (v : PolarityPoint q)
    (hv : ¬v.orthogonal v) : (polarityGraph q).degree v = q + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, polarity_neighborFinset,
    Finset.erase_eq_of_notMem (fun h => hv ((mem_orthogonalFinset v v).mp h)),
    card_orthogonalFinset]

/-- The standard point with homogeneous coordinates [1:0:0]. -/
def standardPolarityPoint (q : ℕ) [Fact q.Prime] : PolarityPoint q :=
  Projectivization.mk (ZMod q) (Pi.single (0 : Fin 3) 1) (by
    intro h
    have hzero := congrFun h (0 : Fin 3)
    simp at hzero)

theorem standardPolarityPoint_nonisotropic (q : ℕ) [Fact q.Prime] :
    ¬(standardPolarityPoint q).orthogonal (standardPolarityPoint q) := by
  rw [standardPolarityPoint, Projectivization.orthogonal_mk, dotProduct_single_one]
  simp

theorem polarity_degree_standard (q : ℕ) [Fact q.Prime] :
    (polarityGraph q).degree (standardPolarityPoint q) = q + 1 :=
  polarity_degree_of_not_self_orthogonal _ (standardPolarityPoint_nonisotropic q)

theorem polarity_common_neighbor {v w : PolarityPoint q} (hne : v ≠ w)
    (hnadj : ¬(polarityGraph q).Adj v w) :
    ∃ z, (polarityGraph q).Adj v z ∧ (polarityGraph q).Adj w z := by
  have hno : ¬v.orthogonal w := fun ho => hnadj ⟨hne, ho⟩
  let z := v.cross w
  have hv : v.orthogonal z := Projectivization.orthogonal_cross_left hne
  have hw : w.orthogonal z := Projectivization.orthogonal_cross_right hne
  refine ⟨z, ⟨?_, hv⟩, ⟨?_, hw⟩⟩
  · intro he
    exact hno (Projectivization.orthogonal_comm.mp (he ▸ hw))
  · intro he
    exact hno (he ▸ hv)

theorem polarity_twoPacking_card_le_one {S : Finset (PolarityPoint q)}
    (hS : IsTwoPacking (polarityGraph q) S) : S.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro v hv w hw
  by_contra hne
  have hd := Finset.disjoint_left.mp (hS hv hw hne)
  by_cases ha : (polarityGraph q).Adj v w
  · exact hd (mem_closedNeighborhood.mpr (Or.inr ha))
      (mem_closedNeighborhood.mpr (Or.inl rfl))
  · obtain ⟨z, hvz, hwz⟩ := polarity_common_neighbor hne ha
    exact hd (mem_closedNeighborhood.mpr (Or.inr hvz)) (mem_closedNeighborhood.mpr (Or.inr hwz))

private theorem card_closedNeighborhood_polarity (v : PolarityPoint q) :
    (closedNeighborhood (polarityGraph q) v).card = (polarityGraph q).degree v + 1 := by
  unfold closedNeighborhood
  rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self _ _),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The maximum weight of a 2-packing is attained at the standard point. -/
theorem packingValue_polarityGraph (q : ℕ) [Fact q.Prime] :
    packingValue (polarityGraph q) = q + 2 := by
  apply le_antisymm
  · obtain ⟨S, hS, hmax⟩ := exists_maximizing_packing (polarityGraph q)
    rw [← hmax]
    calc
      packingWeight (polarityGraph q) S ≤ ∑ _v ∈ S, (q + 2) := by
        apply Finset.sum_le_sum
        intro v _
        rw [card_closedNeighborhood_polarity]
        exact Nat.add_le_add_right (polarity_degree_le v) 1
      _ = S.card * (q + 2) := by simp
      _ ≤ q + 2 := by
        simpa only [one_mul] using
          Nat.mul_le_mul_right (q + 2) (polarity_twoPacking_card_le_one hS)
  · have hsingle : IsTwoPacking (polarityGraph q) {standardPolarityPoint q} := by
      intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      exact (hab (ha.trans hb.symm)).elim
    have h := packingWeight_le_value hsingle
    simpa only [packingWeight, Finset.sum_singleton, card_closedNeighborhood_polarity,
      polarity_degree_standard] using h

end PolarityGraph

/-- Apply the compiled first crossing and threshold transfer with the exact polarity value. -/
theorem exists_polarity_padding_exact {V : Type*} [Fintype V] (H : SimpleGraph V)
    {c : ℚ} (hc : 1 < c) (hc4 : c < 4) :
    ∃ (q : ℕ) (hp : q.Prime) (t : ℕ),
      let _ : Fact q.Prime := ⟨hp⟩
      let m := Fintype.card V
      let G := (H.sum (polarityGraph q)).sum (⊥ : SimpleGraph (Fin t))
      primeSearchBound c m < q ∧ q ≤ 2 * primeSearchBound c m ∧
      0 < t ∧ t ≤ 8 * q ∧ Crosses c m q t ∧ (∀ s < t, ¬ Crosses c m q s) ∧
      ⌈targetThreshold c (Fintype.card ((V ⊕ PolarityPoint q) ⊕ Fin t))⌉₊ =
        paddedCutoff m q t ∧
      (targetThreshold c (Fintype.card ((V ⊕ PolarityPoint q) ⊕ Fin t)) ≤
        (packingValue G : ℝ) ↔ 4 * Real.sqrt (m : ℝ) ≤ (packingValue H : ℝ)) := by
  obtain ⟨q, hp, t, hlo, hhi, ht, hbound, hcross, hmin, hceil, htransfer⟩ :=
    exists_polarity_padding H hc hc4
  let _ : Fact q.Prime := ⟨hp⟩
  exact ⟨q, hp, t, hlo, hhi, ht, hbound, hcross, hmin, hceil,
    htransfer (packingValue_polarityGraph q)⟩

#print axioms finrank_perpendicular
#print axioms dotProduct_smul_smul_eq_zero_iff
#print axioms card_orthogonal_points
#print axioms polarity_degree_le
#print axioms standardPolarityPoint_nonisotropic
#print axioms polarity_degree_standard
#print axioms polarity_common_neighbor
#print axioms packingValue_polarityGraph
#print axioms exists_polarity_padding_exact

end GraphDomination45946
