/- GID: D5/S3/VertexAlgebra/Modules/RankOne/RankOneJetProduct
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Modules/RankOne/RankOneJetProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The length of the contracted part of an actual neutral word acting on one jet. -/

import D5.S3.VertexAlgebra.Modules.RankOne.RankOneTwistedParity
import D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneOddZhu

/-! Oscillator lengths in the actual neutral lattice modes with a single jet as input. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace D5.S3.VertexAlgebra.RankOneJetProduct

open LatticeGeneratingFieldLocality LatticeFiniteNegativeGeneration
open LatticeAllStateField LatticeAllStateReconstruction LatticeActualStateFieldCalculus
open RankOneTwistedParity (coordinateWord)
open FieldNormalProduct MvPolynomial
open scoped VertexOperator

open private derivative_modes derivative_creation derivative_creativity from
  D5.S3.VertexAlgebra.LatticeAllStateField
open private X_field current_negative current_zero current_positive_X from
  D5.S3.VertexAlgebra.Modules.RankOne.ActualRankOneOddZhu
open private signed_derivative_choose from D5.S3.VertexAlgebra.Sewing.CanonicalOccupationRow

noncomputable section

variable {D : LatticeData} {i : Fin D.rank}

private abbrev word (i : Fin D.rank) (w : List ℕ) : Carrier D :=
  Finsupp.single 0 (coordinateWord D i w)

private abbrev jet (i : Fin D.rank) (r : ℕ) :=
  dividedDerivative r (neutralField D i)

/-- The span of charge-zero words in a single coordinate with exactly `k` oscillators. -/
def coordinateLength (D : LatticeData) (i : Fin D.rank) (k : ℕ) : Submodule ℂ (Carrier D) :=
  Submodule.span ℂ {v | ∃ w : List ℕ, w.length = k ∧ v = word i w}

private theorem jet_create (r j : ℕ) (p : Oscillator D) :
    ((jet i r)[[-(j : ℤ) - 1]]) (Finsupp.single 0 p) =
      ((j + r).choose r : ℂ) • Finsupp.single 0 (X (i, j + r) * p) := by
  rw [derivative_modes D (i,r), LinearMap.smul_apply, current_negative _ _ (by omega)]
  rw [show -(-(j : ℤ) - 1) - 1 + r = ((j + r : ℕ) : ℤ) by omega, Ring.choose_natCast]
  rw [show (-(-(j : ℤ) - 1 - r) - 1).toNat = j + r by omega]
  simp

private theorem jet_create_mem (r j k : ℕ) {v : Carrier D}
    (hv : v ∈ coordinateLength D i k) :
    ((jet i r)[[-(j : ℤ) - 1]]) v ∈ coordinateLength D i (k + 1) := by
  change v ∈ (coordinateLength D i (k + 1)).comap ((jet i r)[[-(j : ℤ) - 1]])
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨w, hw, rfl⟩
  change ((jet i r)[[-(j : ℤ) - 1]]) (word i w) ∈ coordinateLength D i (k + 1)
  rw [jet_create]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j + r) :: w, by simp [hw], rfl⟩)

private theorem jet_contract (r j s : ℕ) :
    ∃ c : ℂ, ((jet i r)[[(j : ℤ)]]) (word i [s]) = c • vacuum D := by
  have single : word i [s] = Finsupp.single 0 (X (i,s)) :=
    congrArg (Finsupp.single (0 : Charge D)) (mul_one (X (i,s) : Oscillator D))
  rw [single]
  rw [derivative_modes D (i,r), LinearMap.smul_apply, signed_derivative_choose]
  rcases lt_trichotomy j r with h | rfl | h
  · exact ⟨0, by simp [Nat.choose_eq_zero_of_lt h]⟩
  · refine ⟨0, ?_⟩
    rw [sub_self, current_zero, smul_zero, zero_smul]
  · rw [current_positive_X _ _ (by omega)]
    split_ifs
    · exact ⟨_, by rw [smul_smul]; rfl⟩
    · exact ⟨0, by simp⟩

private theorem cons_modes (r : ℕ) (w : List ℕ) (m : ℤ) (v : Carrier D) :
    let first (j : ℕ) := ((jet i r)[[-(j : ℤ) - 1]]) (mu D (word i w) (m + j) v)
    let second (j : ℕ) := mu D (word i w) (m - j - 1) (((jet i r)[[(j : ℤ)]]) v)
    Function.HasFiniteSupport first ∧ Function.HasFiniteSupport second ∧
      mu D (word i (r :: w)) m v = (∑ᶠ j, first j) + (∑ᶠ j, second j) := by
  have field : Y D (Finsupp.single 0 (X (i,r))) = jet i r := X_field i r
  have insert : mu D (Finsupp.single 0 (X (i,r))) (-1) (word i w) = word i (r :: w) := by
    rw [mu, field, derivative_creation D (i,r)]
    rfl
  have h := stateField_iterate D (Finsupp.single 0 (X (i,r))) (word i w) v (-1) m
  dsimp only at h
  change _ ∧ _ ∧ mu D (mu D (Finsupp.single 0 (X (i,r))) (-1) (word i w)) m v = _ at h
  rw [insert] at h
  simp_rw [show ∀ j : ℕ, (-1 : ℂ)^j * ((Ring.choose (-1) j : ℤ) : ℂ) = 1
    by intro j; exact minus_one_binomial j] at h
  simpa only [mu, one_smul, show (-1 : ℂ)^(-1 : ℤ) = -1 by norm_num, neg_one_smul,
    sub_neg_eq_add, show ∀ j : ℕ, (-1 : ℤ) - j = -(j : ℤ) - 1 by intro j; omega,
    show ∀ j : ℕ, (-1 : ℤ) + m - j = m - j - 1 by intro j; omega,
    field] using h

private theorem nil_mode (m : ℤ) (v : Carrier D) :
    mu D (word i []) m v = if m = -1 then v else 0 := by
  change ((Y D (vacuum D))[[m]]) v = _
  rw [stateField_vacuum, identity_modes]
  split_ifs <;> simp

private theorem vacuum_modes_mem (w : List ℕ) (m : ℤ) :
    mu D (word i w) m (vacuum D) ∈ coordinateLength D i w.length := by
  induction w generalizing m with
  | nil =>
    rw [nil_mode]
    split_ifs
    · exact Submodule.subset_span ⟨[], rfl, rfl⟩
    · exact Submodule.zero_mem _
  | cons r w ih =>
    obtain ⟨hf, _, h⟩ := cons_modes (i := i) r w m (vacuum D)
    have hz (j : ℕ) : mu D (word i w) (m - j - 1) (((jet i r)[[(j : ℤ)]]) (vacuum D)) = 0 := by
      rw [derivative_creativity D (i,r) j (by omega), mu, map_zero]
    simp only [hz, finsum_zero, add_zero] at h
    rw [h, finsum_eq_sum _ hf]
    exact Submodule.sum_mem _ (fun j _ => jet_create_mem r j _ (ih (m + j)))

/-- At modes `m ≥ -1` a neutral coordinate word acting on one jet has just the
concatenation at `m = -1` and a linear combination of words two oscillators shorter. -/
theorem word_mode_jet_sub_mem_coordinateLength (w : List ℕ) (s : ℕ) (m : ℤ)
    (hm : -1 ≤ m) :
    mu D (word i w) m (word i [s]) - (if m = -1 then word i (w ++ [s]) else 0) ∈
      coordinateLength D i (w.length - 1) := by
  classical
  induction w generalizing m with
  | nil =>
    rw [nil_mode, List.nil_append, sub_self]
    exact Submodule.zero_mem _
  | cons r w ih =>
    let first (j : ℕ) := ((jet i r)[[-(j : ℤ) - 1]]) (mu D (word i w) (m + j) (word i [s]))
    let second (j : ℕ) := mu D (word i w) (m - j - 1) (((jet i r)[[(j : ℤ)]]) (word i [s]))
    obtain ⟨hf, hs, h⟩ : Function.HasFiniteSupport first ∧ Function.HasFiniteSupport second ∧
        mu D (word i (r :: w)) m (word i [s]) = (∑ᶠ j, first j) + ∑ᶠ j, second j :=
      cons_modes r w m (word i [s])
    let N := coordinateLength D i w.length
    have hsecond (j : ℕ) : second j ∈ N := by
      obtain ⟨c, hc⟩ := jet_contract (i := i) r j s
      change mu D _ _ (((jet i r)[[(j : ℤ)]]) (word i [s])) ∈ N
      rw [hc, mu, map_smul]
      exact N.smul_mem c (vacuum_modes_mem w _)
    have hfirst (j : ℕ) :
        N.mkQ (first j) = if j = 0 ∧ m = -1 then N.mkQ (word i ((r :: w) ++ [s])) else 0 := by
      let lead := if m + j = -1 then word i (w ++ [s]) else 0
      let create := (jet i r)[[-(j : ℤ) - 1]]
      have hrem : create (mu D (word i w) (m + j) (word i [s]) - lead) ∈ N := by
        cases w with
        | nil => simp [nil_mode, lead]
        | cons t w => exact jet_create_mem r j _ (ih (m + j) (by omega))
      have heq := (Submodule.Quotient.mk_eq_zero (p := N)).mpr hrem
      change N.mkQ (create (mu D (word i w) (m + j) (word i [s]) - lead)) = 0 at heq
      rw [map_sub, map_sub] at heq
      rw [sub_eq_zero.mp heq]
      by_cases hl : m + j = -1
      · have hj : j = 0 := by omega
        have hm' : m = -1 := by omega
        subst j
        subst m
        change N.mkQ (((jet i r)[[-1]]) (word i (w ++ [s]))) = _
        rw [derivative_creation D (i,r)]
        simp only [true_and, ite_true]
        rfl
      · have hn : ¬ (j = 0 ∧ m = -1) := by omega
        simp [lead, hl, hn]
    change _ ∈ N
    apply (Submodule.Quotient.mk_eq_zero (p := N)).mp
    change N.mkQ (_ - _) = 0
    rw [h, map_sub, map_add, map_finsum N.mkQ hf]
    rw [finsum_eq_single _ 0 (fun j hj => by simp [hfirst, hj])]
    have hz : N.mkQ (∑ᶠ j, second j) = 0 := by
      rw [map_finsum N.mkQ hs]
      have hterm (j : ℕ) : N.mkQ (second j) = 0 :=
        (Submodule.Quotient.mk_eq_zero (p := N)).mpr (hsecond j)
      simp only [hterm, finsum_zero]
    rw [hz, add_zero, hfirst]
    by_cases hm' : m = -1 <;> simp [hm']

#print axioms word_mode_jet_sub_mem_coordinateLength

end
end D5.S3.VertexAlgebra.RankOneJetProduct
