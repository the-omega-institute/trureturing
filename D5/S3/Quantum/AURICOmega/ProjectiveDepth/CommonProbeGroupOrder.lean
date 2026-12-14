/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/CommonProbeGroupOrder
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact possible orders of the common Hurwitz group of a nonzero probe. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber

/-!
Omega original.

The common group has order dividing twelve. An order-four subgroup would
preserve all three coordinate axes. Its signed permutation of the axes also
permutes the eight signed half rotors, forcing all twelve labels to match.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeGroupOrder

private def coordinateAxis (i : Fin 3) : ℍ[ℚ] := projectiveHurwitz (.inl i.succ)

private def signedVector (u : Bool) (v : ℍ[ℚ]) : ℍ[ℚ] := if u then v else -v

private def halfRotor (u : Fin 3 → Bool) : ℍ[ℚ] :=
  (1/2 : ℚ) • (1 + ∑ i : Fin 3, signedVector (u i) (coordinateAxis i))

private def trigramSigns (j : Fin 8) : Fin 3 → Bool :=
  ![j.val / 4 != 0,j.val / 2 % 2 != 0,j.val % 2 != 0]

private theorem trigram_half : ∀ j : Fin 8, trigram j = halfRotor (trigramSigns j) := by
  have h : ∀ j : Fin 8, let a := trigram j; let b := halfRotor (trigramSigns j)
      a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK := by decide +kernel
  intro j
  obtain ⟨hr,hi,hj,hk⟩ := h j
  exact Quaternion.ext _ _ hr hi hj hk

private theorem half_trigram : ∀ u : Fin 3 → Bool, ∃ j : Fin 8, halfRotor u = trigram j := by
  have h : ∀ u : Fin 3 → Bool, ∃ j : Fin 8, let a := halfRotor u; let b := trigram j
      a.re = b.re ∧ a.imI = b.imI ∧ a.imJ = b.imJ ∧ a.imK = b.imK := by decide +kernel
  intro u
  obtain ⟨j,hr,hi,hj,hk⟩ := h u
  exact ⟨j,Quaternion.ext _ _ hr hi hj hk⟩

/-- If a nonzero probe preserves all three coordinate-axis classes, it normalizes all
projective Hurwitz labels, including the eight signed half rotors. -/
private theorem commonGroup_full_of_axes {q : ℍ[ℚ]} (hq : q ≠ 0)
    (axes : ∀ i : Fin 3, Sum.inl i.succ ∈ commonGroup q) : (commonGroup q).card = 12 := by
  have moveAxis (i : Fin 3) : ∃ j : Fin 3,
      sameProjectiveClass (q * coordinateAxis i) (coordinateAxis j * q) :=
    common_axis_match hq (axes i)
  choose index hm using moveAxis
  have inj : Function.Injective index := by
    intro i j he
    have h₂ := hm j
    rw [← he] at h₂
    have h : (Sum.inl i.succ : Side) = .inl j.succ := right_match_unique hq (hm i) h₂
    exact Fin.succ_injective _ (Sum.inl.inj h)
  let perm := Equiv.ofBijective index ⟨inj,Finite.surjective_of_injective inj⟩
  have chooseSign (i : Fin 3) : ∃ flag : Bool,
      q*coordinateAxis i = signedVector flag (coordinateAxis (perm i))*q := by
    have h : q*coordinateAxis i = coordinateAxis (index i)*q ∨
      q*coordinateAxis i = -(coordinateAxis (index i)*q) := of_decide_eq_true (hm i)
    rcases h with h | h
    · refine ⟨true, ?_⟩
      change q*coordinateAxis i = coordinateAxis (index i)*q
      exact h
    · refine ⟨false, ?_⟩
      change q*coordinateAxis i = (-coordinateAxis (index i))*q
      rw [neg_mul]
      exact h
  choose sign hs using chooseSign
  apply le_antisymm
  · have hle := card_le_card (subset_univ (commonGroup q))
    have hc : (univ : Finset Side).card = 12 := by decide +kernel
    rwa [hc] at hle
  · suffices he : commonGroup q = univ by rw [he]; decide
    apply Finset.eq_univ_of_forall
    intro j
    cases j with
    | inl j =>
      refine Fin.cases ?_ (fun i => axes i) j
      exact common_identity_mem q
    | inr j =>
      let u := trigramSigns j
      let v (i : Fin 3) := u (perm.symm i) == sign (perm.symm i)
      have each (i : Fin 3) : q * signedVector (u i) (coordinateAxis i) =
          signedVector (v (perm i)) (coordinateAxis (perm i)) * q := by
        have h := hs i
        have hflag : v (perm i) = (u i == sign i) := by simp [v]
        cases hu : u i <;> cases hv : sign i <;>
          simp [signedVector,hu,hv,hflag] at h ⊢ <;> simp [h]
      have hall : q*halfRotor u = halfRotor v*q := by
        simp only [halfRotor,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_add,add_mul,
          mul_one,one_mul,Finset.mul_sum,Finset.sum_mul]
        congr 2
        calc
          _ = ∑ i : Fin 3, signedVector (v (perm i)) (coordinateAxis (perm i)) * q :=
            Finset.sum_congr rfl (fun i _ => each i)
          _ = _ := perm.sum_comp (fun i => signedVector (v i) (coordinateAxis i)*q)
      obtain ⟨k,hk⟩ := half_trigram v
      have h : q*trigram j = trigram k*q := by rw [trigram_half j,← hk]; exact hall
      exact mem_filter.mpr ⟨mem_univ _,.inr k,decide_eq_true (Or.inl h)⟩

/-- A nonzero rational quaternion probe has common group of order 1, 2, 3, or 12. -/
theorem commonGroup_card_cases {q : ℍ[ℚ]} (hq : q ≠ 0) :
    let a := (commonGroup q).card
    a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 12 := by
  let a := (commonGroup q).card
  have ha : a ∣ 12 := commonGroup_card_dvd_twelve q
  have hrange : a < 13 := Nat.lt_succ_iff.mpr (Nat.le_of_dvd (by decide) ha)
  have each : ∀ i : Fin 13, (i : ℕ) ∣ 12 →
      (i : ℕ) = 1 ∨ (i : ℕ) = 2 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 4 ∨ (i : ℕ) = 6 ∨ (i : ℕ) = 12 := by
    decide +kernel
  rcases each ⟨a,hrange⟩ ha with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · have h4 : (commonGroup q).card = 4 := h
    have h12 := commonGroup_full_of_axes hq (commonGroup_card_four_axes q h4)
    exact False.elim (by rw [h4] at h12; contradiction)
  · exact (commonGroup_card_ne_six q h).elim
  · exact Or.inr (Or.inr (Or.inr h))

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeGroupOrder
