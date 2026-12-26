/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/SubsetCrossCeilingNewton
   mirror-E: none(waiver:ordered-feasible-cross-ceiling-newton)
   anchors: []
   utility: none
   digest: Exact finite Newton cone with a degree cutoff for different source and target ceilings and ordered feasible minima. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetCeilingGarbling
import D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetNewtonGarbling
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetCrossCeilingNewton
open Function Polynomial
open D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetCeilingGarbling
open D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetNewtonGarbling
noncomputable section

variable {α : Type*} [DecidableEq α]

/-- At unavailable low source sizes the weighted equations have
zero source mass. Their unique useful extension is to put the
normalization ratio at zero there. No fictitious conditional
probability distribution is asserted at those sizes. -/
def completedRatio (A : ℕ) (r : ℕ→ℝ) (s : ℕ) : ℝ :=
  if s<A then 0 else r s

def crossCoefficient (A B : ℕ) (r : ℕ→ℝ) (k : ℕ) : ℝ :=
  (fwdDiff 1)^[k] (completedRatio A r) B

private theorem completed_normalization (X : Finset α) (a b r : ℕ→ℝ) (A : ℕ)
    (ha0 : ∀ u<A,a u=0)
    (hrel : ∀ S⊆X,A≤S.card→subsetWeight a S=r S.card*subsetWeight b S) :
    ∀ S⊆X,subsetWeight a S=completedRatio A r S.card*subsetWeight b S := by
  intro S hS
  by_cases hs : A≤S.card
  · simpa [completedRatio,Nat.not_lt.mpr hs] using hrel S hS hs
  · rw [completedRatio,if_pos (Nat.lt_of_not_ge hs),zero_mul]
    unfold subsetWeight
    apply Finset.sum_eq_zero
    intro U hU
    have hcard:=Finset.card_le_card (Finset.mem_powerset.mp hU)
    exact ha0 _ (by omega)

private theorem completed_garble (X : Finset α) (a b r : ℕ→ℝ) (A : ℕ)
    (ha0 : ∀ u<A,a u=0) (K : Finset α→Finset α→ℝ) :
    FeasibleStochasticGarbling X a b r A K ↔
      StochasticGarbling X a b (completedRatio A r) K := by
  constructor
  · intro hK
    refine ⟨hK.1,hK.2.1,?_⟩
    intro S hS V hV
    by_cases hs : A≤S.card
    · simpa [completedRatio,Nat.not_lt.mpr hs] using hK.2.2 S hS hs V hV
    · have hz : (∑ U∈S.powerset,a U.card*K U V)=0 := by
        apply Finset.sum_eq_zero
        intro U hU
        have hcard:=Finset.card_le_card (Finset.mem_powerset.mp hU)
        rw [ha0 _ (by omega),zero_mul]
      rw [hz,completedRatio,if_pos (Nat.lt_of_not_ge hs),mul_zero]
      split <;> rfl
  · intro hK
    refine ⟨hK.1,hK.2.1,?_⟩
    intro S hS hs V hV
    simpa [completedRatio,Nat.not_lt.mpr hs] using hK.2.2 S hS V hV

private theorem zero_weighted_difference (X : Finset α) (a b R : ℕ→ℝ)
    (d : Finset α→Finset α→ℝ) (hd : WeightedGarbling X a b R d)
    (u v : ℕ) (hvu : v≤u) (huX : u≤X.card) (ha : a u=0) (hb : 0<b v) :
    (fwdDiff 1)^[u-v] R v=0 := by
  classical
  obtain ⟨U,hUX,hUcard⟩:=Finset.exists_subset_card_eq (s:=X) (n:=u) huX
  obtain ⟨V,hVU,hVcard⟩:=Finset.exists_subset_card_eq (s:=U) (n:=v) (by omega)
  have hVX:=hVU.trans hUX
  have hle : d U V≤∑ W∈X.powerset,d U W :=
    Finset.single_le_sum (fun W hW=>hd.1 U hUX W (Finset.mem_powerset.mp hW))
      (Finset.mem_powerset.mpr hVX)
  rw [hd.2.2.1 U hUX,hUcard,ha] at hle
  have hz : d U V=0 := le_antisymm hle (hd.1 U hUX V hVX)
  rw [weighted_garbling_unique X a b R d hd U V hUX hVX,
    newtonMass,if_pos hVU,hUcard,hVcard] at hz
  exact (mul_eq_zero.mp hz).resolve_left hb.ne'

/-- The exact finite Newton criterion under the ordered source/target
support bounds. The common feasible latent minimum is A, while the
Newton base is the target minimum B. The two support-order necessities
for arbitrary unequal minima are separate labelled subset arguments.
All higher coefficients are forced to vanish by the actual source
ceiling, not merely discarded by a polynomial ansatz. -/
theorem actual_ordered_cross_ceiling_newton_iff
    (X : Finset α) (a b r : ℕ→ℝ) (A B D E : ℕ)
    (hBA : B≤A) (hAD : A≤D) (hBE : B≤E) (hED : E≤D) (hDX : D<X.card)
    (ha : ∀ u,0≤a u) (ha0 : ∀ u<A,a u=0) (haZ : ∀ u>D,a u=0)
    (hb : ∀ v,0≤b v) (hb0 : ∀ v<B,b v=0) (hbB : 0<b B) (hbE : 0<b E)
    (hrel : ∀ S⊆X,A≤S.card→subsetWeight a S=r S.card*subsetWeight b S) :
    (∃ K,FeasibleStochasticGarbling X a b r A K) ↔
      (∀ k≤D-E,0≤crossCoefficient A B r k) ∧
      (∀ k≤X.card-B,D-E<k→crossCoefficient A B r k=0) := by
  classical
  let R := completedRatio A r
  have hBX : B≤X.card := by omega
  have hnorm : ∀ S⊆X,subsetWeight a S=R S.card*subsetWeight b S :=
    completed_normalization X a b r A ha0 hrel
  have hfull :
      (∃ K,StochasticGarbling X a b R K) ↔
      ∀ k≤X.card-B,0≤crossCoefficient A B r k :=
    subset_stochastic_garbling_iff X a b R B hBX ha hb hb0 hbB hnorm
  have hweighted :
      (∃ d,WeightedGarbling X a b R d) ↔
      ∀ k≤X.card-B,0≤crossCoefficient A B r k :=
    weighted_subset_garbling_iff X a b R B hBX hb hb0 hbB hnorm
  constructor
  · rintro ⟨K,hK⟩
    have hc := hfull.mp ⟨K,(completed_garble X a b r A ha0 K).mp hK⟩
    obtain ⟨d,hd⟩ := hweighted.mpr hc
    have htop := zero_weighted_difference X a b R d hd (D+1) E
      (by omega) (by omega) (haZ _ (by omega)) hbE
    let p := D-E+1
    have hpe : D+1-E=p := by dsimp [p]; omega
    rw [hpe] at htop
    have hshift : (fwdDiff 1)^[p] R E=
        ∑ i∈Finset.range (E-B+1),((E-B).choose i:ℝ)*crossCoefficient A B r (i+p) := by
      have h := shift_eq_sum_fwdDiff_iter 1 ((fwdDiff 1)^[p] R) (E-B) B
      have he : B+(E-B)=E := by omega
      simp only [nsmul_eq_mul,mul_one,←Function.iterate_add_apply] at h
      change (fwdDiff 1)^[p] R (B+(E-B)) =
        ∑ i∈Finset.range (E-B+1),((E-B).choose i:ℝ)*crossCoefficient A B r (i+p) at h
      rw [he] at h
      exact h
    rw [hshift] at htop
    refine ⟨fun k hk=>hc k (by omega),?_⟩
    intro k hk hkp
    by_cases hlarge : D-B<k
    · have hz:=zero_weighted_difference X a b R d hd (B+k) B
        (by omega) (by omega) (haZ _ (by omega)) hbB
      simpa [crossCoefficient,R] using hz
    · let i := k-p
      have hip : i+p=k := by dsimp [i,p]; omega
      have hi : i≤E-B := by dsimp [i,p]; omega
      have htermnon (j : ℕ) (hj : j∈Finset.range (E-B+1)) :
          0≤((E-B).choose j:ℝ)*crossCoefficient A B r (j+p) := by
        have hh:=Finset.mem_range.mp hj
        exact mul_nonneg (by positivity) (hc _ (by dsimp [p]; omega))
      have hle : ((E-B).choose i:ℝ)*crossCoefficient A B r (i+p)≤
          ∑ j∈Finset.range (E-B+1),((E-B).choose j:ℝ)*crossCoefficient A B r (j+p) :=
        Finset.single_le_sum htermnon (Finset.mem_range.mpr (by omega))
      rw [htop,hip] at hle
      have hpos : 0<((E-B).choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (hc k hk)
  · rintro ⟨hpos,hzero⟩
    have hc : ∀ k≤X.card-B,0≤crossCoefficient A B r k := by
      intro k hk
      by_cases h : k≤D-E
      · exact hpos k h
      · rw [hzero k hk (Nat.lt_of_not_ge h)]
    obtain ⟨K,hK⟩ := hfull.mpr hc
    exact ⟨K,(completed_garble X a b r A ha0 K).mpr hK⟩

/-- Explicit finite Newton polynomial of the quotient candidate. -/
def quotientPoly (A B m : ℕ) (r : ℕ→ℝ) : ℝ[X] :=
  ∑ k∈Finset.range (m+1),C (crossCoefficient A B r k/(k.factorial:ℝ))*
    (descPochhammer ℝ k).comp (X-C (B:ℝ))

private theorem quotient_degree_le (A B m : ℕ) (r : ℕ→ℝ) :
    (quotientPoly A B m r).natDegree≤m := by
  unfold quotientPoly
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hdeg : (descPochhammer ℝ k).natDegree=k := descPochhammer_natDegree ℝ k
  have hlin : (X-C (B:ℝ) : ℝ[X]).natDegree≤1 := by
    apply (natDegree_sub_le _ _).trans
    simp
  refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
  rw [hdeg]
  exact (Nat.mul_le_mul_left k hlin).trans (by have hh:=Finset.mem_range.mp hk; omega)

private theorem quotient_eval (A B m : ℕ) (r : ℕ→ℝ) (N s : ℕ)
    (hBs : B≤s) (hsN : s≤N)
    (hzero : ∀ k≤N-B,m<k→crossCoefficient A B r k=0) :
    (quotientPoly A B m r).eval (s:ℝ)=completedRatio A r s := by
  classical
  unfold quotientPoly
  rw [eval_finsetSum]
  simp only [eval_mul,eval_C,eval_comp,eval_sub,eval_X]
  have hdiff : (s:ℝ)-(B:ℝ)=((s-B:ℕ):ℝ) := by
    rw [Nat.cast_sub hBs]
  simp_rw [hdiff]
  have ht (k : ℕ) :
      crossCoefficient A B r k/(k.factorial:ℝ)*
        (descPochhammer ℝ k).eval ((s-B:ℕ):ℝ)=
      ((s-B).choose k:ℝ)*crossCoefficient A B r k := by
    rw [Nat.cast_choose_eq_descPochhammer_div]
    ring
  simp_rw [ht]
  have hn := shift_eq_sum_fwdDiff_iter 1 (completedRatio A r) (s-B) B
  have he : B+(s-B)=s := by omega
  simp only [nsmul_eq_mul,mul_one] at hn
  change completedRatio A r (B+(s-B))=∑ k∈Finset.range (s-B+1),((s-B).choose k:ℝ)*crossCoefficient A B r k at hn
  rw [he] at hn
  rw [hn]
  let f (k : ℕ) : ℝ := ((s-B).choose k:ℝ)*crossCoefficient A B r k
  change (∑ k∈Finset.range (m+1),f k)=∑ k∈Finset.range (s-B+1),f k
  by_cases hm : m≤s-B
  · apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro k hk hn
    have hk' := Finset.mem_range.mp hk
    have hm' : m<k := by simp only [Finset.mem_range] at hn; omega
    simp [f,hzero k (by omega) hm']
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro k hk hn
    have hlt : s-B<k := by simp only [Finset.mem_range] at hn; omega
    simp [f,Nat.choose_eq_zero_of_lt hlt]

/-- In an actual feasible cross-ceiling comparison, the normalization
ratio is exactly a polynomial of degree at most the ceiling
difference at every target-feasible cardinality, including the
zero-mass source-infeasible sizes. This is the finite polynomial
witness used by the separate exact divisibility proof. -/
theorem actual_ordered_cross_ceiling_quotient_witness
    (X : Finset α) (a b r : ℕ→ℝ) (A B D E : ℕ)
    (hBA : B≤A) (hAD : A≤D) (hBE : B≤E) (hED : E≤D) (hDX : D<X.card)
    (ha : ∀ u,0≤a u) (ha0 : ∀ u<A,a u=0) (haZ : ∀ u>D,a u=0)
    (hb : ∀ v,0≤b v) (hb0 : ∀ v<B,b v=0) (hbB : 0<b B) (hbE : 0<b E)
    (hrel : ∀ S⊆X,A≤S.card→subsetWeight a S=r S.card*subsetWeight b S)
    (hK : ∃ K,FeasibleStochasticGarbling X a b r A K) :
    (quotientPoly A B (D-E) r).natDegree≤D-E ∧
    ∀ S⊆X,subsetWeight a S=
      (quotientPoly A B (D-E) r).eval (S.card:ℝ)*subsetWeight b S := by
  have hh := (actual_ordered_cross_ceiling_newton_iff X a b r A B D E
    hBA hAD hBE hED hDX ha ha0 haZ hb hb0 hbB hbE hrel).mp hK
  refine ⟨quotient_degree_le A B (D-E) r,?_⟩
  intro S hSX
  have hSN := Finset.card_le_card hSX
  by_cases hs : B≤S.card
  · rw [quotient_eval A B (D-E) r X.card S.card hs hSN hh.2]
    exact completed_normalization X a b r A ha0 hrel S hSX
  · have haS : subsetWeight a S=0 := by
      unfold subsetWeight
      apply Finset.sum_eq_zero
      intro U hU
      have hcard:=Finset.card_le_card (Finset.mem_powerset.mp hU)
      exact ha0 _ (by omega)
    have hbS : subsetWeight b S=0 := by
      unfold subsetWeight
      apply Finset.sum_eq_zero
      intro U hU
      have hcard:=Finset.card_le_card (Finset.mem_powerset.mp hU)
      exact hb0 _ (by omega)
    rw [haS,hbS,mul_zero]

/-- Cardinal weight polynomial of an actual labelled subset
experiment. The binomial polynomial is expressed in the protected
falling-Pochhammer basis rather than a new factorial definition. -/
def cardinalWeightPoly (a : ℕ→ℝ) (D : ℕ) : ℝ[X] :=
  ∑ k∈Finset.range (D+1),C (a k/(k.factorial:ℝ))*descPochhammer ℝ k

private theorem cardinalWeightPoly_eval (a : ℕ→ℝ) (D : ℕ)
    (haZ : ∀ k>D,a k=0) (S : Finset α) :
    (cardinalWeightPoly a D).eval (S.card:ℝ)=subsetWeight a S := by
  unfold cardinalWeightPoly subsetWeight
  rw [eval_finsetSum,Finset.sum_powerset_apply_card a]
  simp only [eval_mul,eval_C,nsmul_eq_mul]
  have ht (k : ℕ) :
      a k/(k.factorial:ℝ)*(descPochhammer ℝ k).eval (S.card:ℝ)=
      (S.card.choose k:ℝ)*a k := by
    rw [Nat.cast_choose_eq_descPochhammer_div]
    ring
  simp_rw [ht]
  by_cases hd : D≤S.card
  · apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j hj hn
    have hlt : D<j := by simp only [Finset.mem_range] at hn; omega
    rw [haZ _ hlt,mul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega))
    intro j hj hn
    have hlt : S.card<j := by simp only [Finset.mem_range] at hn; omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private theorem cardinalWeightPoly_degree_le (a : ℕ→ℝ) (D : ℕ) :
    (cardinalWeightPoly a D).natDegree≤D := by
  unfold cardinalWeightPoly
  apply natDegree_sum_le_of_forall_le
  intro k hk
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]
  have hh:=Finset.mem_range.mp hk
  omega

/-- Exact polynomial divisibility of the actual finite labelled
normalizers is necessary for ordered-feasibility cross-ceiling
Blackwell dominance. The quotient is the explicit finite Newton
polynomial of degree at most the ceiling difference. -/
theorem actual_ordered_cross_ceiling_polynomial_quotient
    (X : Finset α) (a b r : ℕ→ℝ) (A B D E : ℕ)
    (hBA : B≤A) (hAD : A≤D) (hBE : B≤E) (hED : E≤D) (hDX : D<X.card)
    (ha : ∀ u,0≤a u) (ha0 : ∀ u<A,a u=0) (haZ : ∀ u>D,a u=0)
    (hb : ∀ v,0≤b v) (hb0 : ∀ v<B,b v=0) (hbB : 0<b B) (hbE : 0<b E)
    (hbZ : ∀ v>E,b v=0)
    (hrel : ∀ S⊆X,A≤S.card→subsetWeight a S=r S.card*subsetWeight b S)
    (hK : ∃ K,FeasibleStochasticGarbling X a b r A K) :
    cardinalWeightPoly a D=cardinalWeightPoly b E*quotientPoly A B (D-E) r := by
  have hh := actual_ordered_cross_ceiling_quotient_witness X a b r A B D E
    hBA hAD hBE hED hDX ha ha0 haZ hb hb0 hbB hbE hrel hK
  apply eq_of_natDegree_lt_card_of_eval_eq (ι:=Fin (X.card+1))
    (f:=fun s=>(s.val:ℝ)) _ _ (by intro i j h; apply Fin.ext; change (i.val:ℝ)=(j.val:ℝ) at h; exact_mod_cast h)
  · intro s
    obtain ⟨S,hSX,hScard⟩:=Finset.exists_subset_card_eq (s:=X) (n:=s.val)
      (by have h:=s.isLt; omega)
    rw [eval_mul,←hScard,cardinalWeightPoly_eval a D haZ S,
      cardinalWeightPoly_eval b E hbZ S,hh.2 S hSX,mul_comm]
  · rw [Fintype.card_fin]
    apply lt_of_le_of_lt _ (by omega : D<X.card+1)
    refine max_le (cardinalWeightPoly_degree_le a D) (natDegree_mul_le.trans ?_)
    exact (Nat.add_le_add (cardinalWeightPoly_degree_le b E) hh.1).trans (by omega)

#print axioms actual_ordered_cross_ceiling_polynomial_quotient
#print axioms actual_ordered_cross_ceiling_newton_iff
#print axioms actual_ordered_cross_ceiling_quotient_witness
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.SubsetCrossCeilingNewton
