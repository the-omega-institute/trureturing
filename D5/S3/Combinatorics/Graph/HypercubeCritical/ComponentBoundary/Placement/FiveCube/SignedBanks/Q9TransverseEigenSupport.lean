/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenSupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9TransverseEigenSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exterior cancellation is equivalent to coverage by minimal Huang eigenvector supports. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeRowCovariance

/-! The transverse Huang involution modulo three and its minimal eigenvector supports. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseEigenSupport

open Finset
open BalancedCriticalSpectrum (Q flip)
open Q9IsotropicHuang (flipSign)
open Q9ModThreeRowCovariance (RowSupported huangRow)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "𝔽₃" => ZMod 3

private def coefficient (p q : Q 4) : 𝔽₃ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if flip (flip p i) j = q then
    (flipSign i p : 𝔽₃) * (flipSign j (flip p i) : 𝔽₃) else 0

private theorem coefficient_eq : ∀ p q, coefficient p q = if p = q then 1 else 0 := by
  decide +kernel

private theorem huang_square (f : Q 4 → 𝔽₃) (p : Q 4) :
    huangRow (huangRow f) p = f p := by
  rw [huangRow]
  simp only [huangRow, mul_sum, ← mul_assoc]
  have hterm (i j : Fin 4) :
      ((flipSign i p : 𝔽₃) * (flipSign j (flip p i) : 𝔽₃)) * f (flip (flip p i) j) =
        ∑ q : Q 4, (if flip (flip p i) j = q then
          (flipSign i p : 𝔽₃) * (flipSign j (flip p i) : 𝔽₃) else 0) * f q := by
    classical
    simp [ite_mul, eq_comm (a := flip (flip p i) j)]
  simp_rw [hterm]
  let a (i j : Fin 4) (q : Q 4) : 𝔽₃ := if flip (flip p i) j = q then
    (flipSign i p : 𝔽₃) * (flipSign j (flip p i) : 𝔽₃) else 0
  change (∑ i : Fin 4, ∑ j : Fin 4, ∑ q : Q 4, a i j q * f q) = f p
  classical
  calc
    (∑ i : Fin 4, ∑ j : Fin 4, ∑ q : Q 4, a i j q * f q) =
        ∑ i : Fin 4, ∑ q : Q 4, ∑ j : Fin 4, a i j q * f q :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ q : Q 4, ∑ i : Fin 4, ∑ j : Fin 4, a i j q * f q := sum_comm
    _ = ∑ q : Q 4, coefficient p q * f q := by
      apply sum_congr rfl
      intro q _
      simp only [coefficient, a, sum_mul]
    _ = f p := by simp [coefficient_eq, ite_mul, eq_comm (a := p)]

private def paritySign (p : Q 4) : 𝔽₃ := if cubeParity p then -1 else 1

private theorem paritySign_flip : ∀ (p : Q 4) (i : Fin 4),
    paritySign (flip p i) = -paritySign p := by
  decide +kernel

private theorem huang_add (f g : Q 4 → 𝔽₃) (p : Q 4) :
    huangRow (fun q => f q + g q) p = huangRow f p + huangRow g p := by
  simp only [huangRow, mul_add, sum_add_distrib]

private theorem huang_sub (f g : Q 4 → 𝔽₃) (p : Q 4) :
    huangRow (fun q => f q - g q) p = huangRow f p - huangRow g p := by
  simp only [huangRow, mul_sub, sum_sub_distrib]

private theorem huang_smul (c : 𝔽₃) (f : Q 4 → 𝔽₃) (p : Q 4) :
    huangRow (fun q => c * f q) p = c * huangRow f p := by
  simp only [huangRow, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem huang_parity (f : Q 4 → 𝔽₃) (p : Q 4) :
    huangRow (fun q => paritySign q * f q) p = -paritySign p * huangRow f p := by
  simp only [huangRow, paritySign_flip, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- An exterior row witness can be replaced by a positive Huang eigenvector with
the same support restriction and a nonzero coefficient at the designated word. -/
theorem rowSupported_iff_eigen (S : Finset (Q 4)) :
    RowSupported S ↔ ∀ q ∈ S, ∃ f : Q 4 → 𝔽₃, f q ≠ 0 ∧
      (∀ p ∉ S, f p = 0) ∧ ∀ p, huangRow f p = f p := by
  constructor
  · intro h q hq
    obtain ⟨f, hf, hz, hh⟩ := h q hq
    by_cases hplus : f q + huangRow f q = 0
    · have hminus : f q - huangRow f q ≠ 0 := by
        intro hm
        have ht : (2 : 𝔽₃) * f q = 0 := by linear_combination hplus + hm
        exact hf ((mul_eq_zero.mp ht).resolve_left (by decide))
      refine ⟨fun p => paritySign p * (f p - huangRow f p), ?_, ?_, ?_⟩
      · exact mul_ne_zero (by unfold paritySign; split <;> decide) hminus
      · intro p hp
        simp [hz p hp, hh p hp]
      · intro p
        rw [huang_parity, huang_sub, huang_square]
        ring
    · refine ⟨fun p => f p + huangRow f p, hplus, ?_, ?_⟩
      · intro p hp
        simp [hz p hp, hh p hp]
      · intro p
        rw [huang_add, huang_square, add_comm]
  · intro h q hq
    obtain ⟨f, hf, hz, he⟩ := h q hq
    exact ⟨f, hf, hz, fun p hp => (he p).trans (hz p hp)⟩

/-- The nonzero coordinates of a transverse label. -/
def support (f : Q 4 → 𝔽₃) : Finset (Q 4) :=
  univ.filter fun p => f p ≠ 0

private theorem mem_support {f : Q 4 → 𝔽₃} {p : Q 4} :
    p ∈ support f ↔ f p ≠ 0 := by
  simp [support]

open Classical in
/-- Every supported coordinate lies on an inclusion-minimal nonzero eigenvector
support inside the prescribed set. Cancellation of a shared coordinate turns a
smaller witness missing the designated coordinate into a smaller one retaining it. -/
theorem exists_minimal_eigen_support {S : Finset (Q 4)} (hS : RowSupported S)
    {q : Q 4} (hq : q ∈ S) :
    ∃ g : Q 4 → 𝔽₃, q ∈ support g ∧ support g ⊆ S ∧ (∀ p, huangRow g p = g p) ∧
      ∀ f : Q 4 → 𝔽₃, f ≠ 0 → (∀ p, huangRow f p = f p) →
        support f ⊆ support g → support f = support g := by
  let P (n : ℕ) := ∃ g : Q 4 → 𝔽₃, q ∈ support g ∧ support g ⊆ S ∧
    (∀ p, huangRow g p = g p) ∧ (support g).card = n
  have hex : ∃ n, P n := by
    obtain ⟨g, hg, hz, he⟩ := (rowSupported_iff_eigen S).mp hS q hq
    exact ⟨_, g, mem_support.mpr hg,
      fun p hp => by by_contra hn; exact (mem_support.mp hp) (hz p hn), he, rfl⟩
  obtain ⟨g, hqg, hgS, heg, hgn⟩ := Nat.find_spec hex
  refine ⟨g, hqg, hgS, heg, fun f hf hef hfg => ?_⟩
  by_contra hne
  have hlt : (support f).card < (support g).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hfg, hne⟩)
  by_cases hqf : q ∈ support f
  · have hmin := Nat.find_min' hex (show P (support f).card from
      ⟨f, hqf, hfg.trans hgS, hef, rfl⟩)
    omega
  · obtain ⟨p, hp⟩ : ∃ p, p ∈ support f := by
      by_contra! hn
      apply hf
      funext p
      exact not_not.mp fun h => hn p (mem_support.mpr h)
    let c := g p / f p
    let k : Q 4 → 𝔽₃ := fun r => g r - c * f r
    have hek (r : Q 4) : huangRow k r = k r := by
      simp [k, huang_sub, huang_smul, heg, hef]
    have hsub : support k ⊆ support g := by
      intro r hr
      by_contra hn
      have hgz : g r = 0 := not_not.mp (fun h => hn (mem_support.mpr h))
      have hfz : f r = 0 := not_not.mp (fun h => hn (hfg (mem_support.mpr h)))
      exact (mem_support.mp hr) (by simp [k, hgz, hfz])
    have hkq : q ∈ support k := by
      have hfz : f q = 0 := not_not.mp (fun h => hqf (mem_support.mpr h))
      rwa [mem_support, show k q = g q by simp [k, hfz], ← mem_support]
    have hkp : p ∉ support k := by
      simp [mem_support, k, c, div_mul_cancel₀ _ (mem_support.mp hp)]
    have hproper : support k ⊂ support g :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hkp (he ▸ hfg hp)⟩
    have hmin := Nat.find_min' hex (show P (support k).card from
      ⟨k, hkq, hsub.trans hgS, hek, rfl⟩)
    have hlt' := card_lt_card hproper
    omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TransverseEigenSupport
