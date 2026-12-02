/- GID: D5/S3/VertexAlgebra/GenusFive/WardPencilReconstruction
   generality: G
   mirror-B: D5/B/S3/VertexAlgebra/GenusFive/WardPencilReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bézout remaindering and one smooth value reconstruct a bounded Ward pencil section. -/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.RingTheory.Coprime.Basic
import Batteries.Tactic.OpenPrivate
import all D5.S3.VertexAlgebra.GenusFive.WardTwoJetInterpolation
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

/-!
# Bounded Ward pencil reconstruction

Two monic congruences leave one scalar undetermined at the product degree.
A prescribed value off both moduli fixes this scalar. For a simple-node
discriminant the three residual Hasse jets supply the cubic congruence,
while the central Taylor residue is prescribed modulo a power of \(X\).
-/

public section

namespace D5.S3.VertexAlgebra.GenusFive

open Polynomial

open private twoJet_modByMonic_eq_iff hasseDeriv_two_mul
  from D5.S3.VertexAlgebra.GenusFive.WardTwoJetInterpolation

set_option autoImplicit false

variable {K : Type*} [Field K]

/-- The reduced Bézout combination has both prescribed residues. At the
product degree, the displayed scalar correction gives the entire solution
set for each prescribed off-modulus value. -/
theorem bounded_pencil_reconstruction {M N : K[X]} (hM : M.Monic) (hN : N.Monic)
    (hcop : IsCoprime M N) (R S : K[X]) :
    ∃ U V : K[X], U * M + V * N = 1 ∧
      let Q₀ := (U * M * S + V * N * R) %ₘ (M * N)
      Q₀.degree < (M * N).degree ∧ Q₀ %ₘ M = R %ₘ M ∧ Q₀ %ₘ N = S %ₘ N ∧
        ∀ (a v : K), M.eval a ≠ 0 → N.eval a ≠ 0 → ∀ P : K[X],
          (P.degree ≤ (M * N).degree ∧ P %ₘ M = R %ₘ M ∧ P %ₘ N = S %ₘ N ∧
            P.eval a = v) ↔
          P = Q₀ + C ((v - Q₀.eval a) / (M.eval a * N.eval a)) * (M * N) := by
  obtain ⟨U, V, hUV⟩ := hcop
  let T := U * M * S + V * N * R
  let Q₀ := T %ₘ (M * N)
  have hMN := hM.mul hN
  have hTQ : T - Q₀ = (M * N) * (T /ₘ (M * N)) := by
    rw [show Q₀ = T %ₘ (M * N) from rfl, modByMonic_eq_sub_mul_div, sub_sub_cancel]
  have hTR : M ∣ T - R := by
    refine ⟨U * (S - R), ?_⟩
    calc
      T - R = T - (U * M + V * N) * R := by rw [hUV, one_mul]
      _ = _ := by dsimp [T]; ring
  have hTS : N ∣ T - S := by
    refine ⟨V * (R - S), ?_⟩
    calc
      T - S = T - (U * M + V * N) * S := by rw [hUV, one_mul]
      _ = _ := by dsimp [T]; ring
  have hQ₀ : Q₀.degree < (M * N).degree := degree_modByMonic_lt _ hMN
  have hQ₀M : Q₀ %ₘ M = R %ₘ M :=
    (modByMonic_eq_of_dvd_sub hM (hTQ ▸ (dvd_mul_right M N).trans (dvd_mul_right _ _))).symm.trans
      (modByMonic_eq_of_dvd_sub hM hTR)
  have hQ₀N : Q₀ %ₘ N = S %ₘ N :=
    (modByMonic_eq_of_dvd_sub hN (hTQ ▸ (dvd_mul_left N M).trans (dvd_mul_right _ _))).symm.trans
      (modByMonic_eq_of_dvd_sub hN hTS)
  refine ⟨U, V, hUV, hQ₀, hQ₀M, hQ₀N, ?_⟩
  intro a v haM haN P
  let c := (v - Q₀.eval a) / (M.eval a * N.eval a)
  let Q := Q₀ + C c * (M * N)
  have ha : M.eval a * N.eval a ≠ 0 := mul_ne_zero haM haN
  have hdQ : Q.degree ≤ (M * N).degree := by
    apply (degree_add_le _ _).trans
    refine max_le hQ₀.le ?_
    rw [degree_mul]
    exact add_le_of_nonpos_left degree_C_le
  have hQM : Q %ₘ M = R %ₘ M := by
    have hd : M ∣ Q - Q₀ := by
      dsimp [Q]
      rw [add_sub_cancel_left]
      exact (dvd_mul_right M N).trans (dvd_mul_left _ _)
    exact (modByMonic_eq_of_dvd_sub hM hd).trans hQ₀M
  have hQN : Q %ₘ N = S %ₘ N := by
    have hd : N ∣ Q - Q₀ := by
      dsimp [Q]
      rw [add_sub_cancel_left]
      exact (dvd_mul_left N M).trans (dvd_mul_left _ _)
    exact (modByMonic_eq_of_dvd_sub hN hd).trans hQ₀N
  have heQ : Q.eval a = v := by
    dsimp [Q, c]
    rw [eval_add, eval_mul, eval_C, eval_mul, div_mul_cancel₀ _ ha, add_sub_cancel]
  change (_ ↔ P = Q)
  constructor
  · rintro ⟨hdP, hPM, hPN, heP⟩
    have hdiv : M * N ∣ P - Q := by
      apply IsCoprime.mul_dvd ⟨U, V, hUV⟩
      · rwa [← modByMonic_eq_zero_iff_dvd hM, sub_modByMonic, sub_eq_zero, hQM]
      · rwa [← modByMonic_eq_zero_iff_dvd hN, sub_modByMonic, sub_eq_zero, hQN]
    obtain ⟨B, hB⟩ := hdiv
    have hdeg : (P - Q).degree ≤ (M * N).degree :=
      (degree_sub_le _ _).trans (max_le hdP hdQ)
    have hdeg' : (M * N).degree + B.degree ≤ (M * N).degree + 0 := by
      simpa only [hB, degree_mul, add_zero] using hdeg
    have hdB := (WithBot.add_le_add_iff_left (degree_ne_bot.mpr hMN.ne_zero)).mp hdeg'
    have heB : B.eval a = 0 := by
      have h : (P - Q).eval a = 0 := by rw [eval_sub, heP, heQ, sub_self]
      rwa [hB, eval_mul, eval_mul, mul_eq_zero, or_iff_right ha] at h
    have hzero : B = 0 := by
      rw [eq_C_of_degree_le_zero hdB, eval_C] at heB
      rw [eq_C_of_degree_le_zero hdB, heB, C_0]
    exact sub_eq_zero.mp (by rw [hB, hzero, mul_zero])
  · rintro rfl
    exact ⟨hdQ, hQM, hQN, heQ⟩

/-- Triangular lifting of arbitrary representatives of the three jet residues. -/
private theorem realize_twoJet {D : K[X]} (hD : D.Monic) (hcop : IsCoprime D D.derivative)
    (A₀ A₁ A₂ : K[X]) :
    ∃ R : K[X], R %ₘ D = A₀ %ₘ D ∧ R.derivative %ₘ D = A₁ %ₘ D ∧
      hasseDeriv 2 R %ₘ D = A₂ %ₘ D := by
  obtain ⟨U, V, hUV⟩ := hcop
  let T := A₀ + D * (V * (A₁ - A₀.derivative))
  let L := V ^ 2 * (A₂ - hasseDeriv 2 T)
  let R := T + D * (D * L)
  have hInv : D ∣ D.derivative * V - 1 := by
    refine ⟨-U, ?_⟩
    rw [← hUV]
    ring
  have hInvSq : D ∣ D.derivative ^ 2 * V ^ 2 - 1 := by
    rw [show D.derivative ^ 2 * V ^ 2 - 1 =
      (D.derivative * V - 1) * (D.derivative * V + 1) by ring]
    exact dvd_mul_of_dvd_left hInv _
  refine ⟨R, modByMonic_eq_of_dvd_sub hD ?_, modByMonic_eq_of_dvd_sub hD ?_,
    modByMonic_eq_of_dvd_sub hD ?_⟩
  · dsimp [R, T]
    rw [show A₀ + D * (V * (A₁ - A₀.derivative)) + D * (D * L) - A₀ =
      D * (V * (A₁ - A₀.derivative) + D * L) by ring]
    exact dvd_mul_right _ _
  · rw [show R.derivative - A₁ =
      D * ((V * (A₁ - A₀.derivative)).derivative +
        D.derivative * L + (D * L).derivative) +
      (D.derivative * V - 1) * (A₁ - A₀.derivative) by
        dsimp only [R, T]
        simp only [derivative_add, derivative_mul]
        ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hInv _)
  · rw [show hasseDeriv 2 R - A₂ =
      D * (hasseDeriv 2 (D * L) + D.derivative * L.derivative + hasseDeriv 2 D * L) +
      (D.derivative ^ 2 * V ^ 2 - 1) * (A₂ - hasseDeriv 2 T) by
        dsimp only [R]
        rw [(hasseDeriv 2).map_add, hasseDeriv_two_mul, derivative_mul]
        dsimp only [L]
        ring]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hInvSq _)

/-- Arbitrary residual jets and a central Taylor residue determine a unique
section through an off-modulus value at the product degree. -/
theorem ward_pencil_reconstruction {D : K[X]} (hD : D.Monic)
    (hSquarefree : IsCoprime D D.derivative) (k : ℕ) (hCentral : k = 0 ∨ D.eval 0 ≠ 0)
    (A₀ A₁ A₂ S : K[X]) :
    ∃ Q₀ : K[X], Q₀.degree < (D ^ 3 * X ^ k).degree ∧
      Q₀ %ₘ D = A₀ %ₘ D ∧ Q₀.derivative %ₘ D = A₁ %ₘ D ∧
      hasseDeriv 2 Q₀ %ₘ D = A₂ %ₘ D ∧ Q₀ %ₘ (X ^ k) = S %ₘ (X ^ k) ∧
      ∀ (a v : K), D.eval a ≠ 0 → a ^ k ≠ 0 → ∀ P : K[X],
        (P.degree ≤ (D ^ 3 * X ^ k).degree ∧
          P %ₘ D = A₀ %ₘ D ∧ P.derivative %ₘ D = A₁ %ₘ D ∧
          hasseDeriv 2 P %ₘ D = A₂ %ₘ D ∧ P %ₘ (X ^ k) = S %ₘ (X ^ k) ∧
          P.eval a = v) ↔
        P = Q₀ + C ((v - Q₀.eval a) / (D.eval a ^ 3 * a ^ k)) * (D ^ 3 * X ^ k) := by
  have hcop : IsCoprime (D ^ 3) ((X : K[X]) ^ k) := by
    rcases hCentral with rfl | hD₀
    · simpa using (isCoprime_one_right (x := D ^ 3))
    · have hX : IsCoprime (X : K[X]) D :=
        (EuclideanDomain.dvd_or_coprime X D irreducible_X).resolve_left
          (by simpa only [X_dvd_iff, coeff_zero_eq_eval_zero] using hD₀)
      exact hX.symm.pow_left.pow_right
  obtain ⟨R, hR₀, hR₁, hR₂⟩ := realize_twoJet hD hSquarefree A₀ A₁ A₂
  obtain ⟨U, V, -, hd, hM, hN, hP⟩ :=
    bounded_pencil_reconstruction (hD.pow 3) (monic_X.pow k) hcop R S
  let Q₀ := (U * D ^ 3 * S + V * X ^ k * R) %ₘ (D ^ 3 * X ^ k)
  have hJets (P : K[X]) :
      (P %ₘ D = A₀ %ₘ D ∧ P.derivative %ₘ D = A₁ %ₘ D ∧
        hasseDeriv 2 P %ₘ D = A₂ %ₘ D) ↔ P %ₘ (D ^ 3) = R %ₘ (D ^ 3) := by
    rw [← hR₀, ← hR₁, ← hR₂]
    exact twoJet_modByMonic_eq_iff hD hSquarefree
  obtain ⟨h₀, h₁, h₂⟩ := (hJets Q₀).mpr hM
  refine ⟨Q₀, hd, h₀, h₁, h₂, hN, ?_⟩
  intro a v ha haX P
  have hD₃ : (D ^ 3).eval a ≠ 0 := by simpa only [eval_pow] using pow_ne_zero 3 ha
  have hXk : ((X : K[X]) ^ k).eval a ≠ 0 := by simpa only [eval_pow, eval_X] using haX
  rw [← (by simpa only [eval_pow, eval_X] using hP a v hD₃ hXk P :
    (_ ↔ P = Q₀ + C ((v - Q₀.eval a) / (D.eval a ^ 3 * a ^ k)) * (D ^ 3 * X ^ k)))]
  constructor
  · rintro ⟨hdeg, h₀, h₁, h₂, hN, hv⟩
    exact ⟨hdeg, (hJets P).mp ⟨h₀, h₁, h₂⟩, hN, hv⟩
  · rintro ⟨hdeg, hM, hN, hv⟩
    obtain ⟨h₀, h₁, h₂⟩ := (hJets P).mpr hM
    exact ⟨hdeg, h₀, h₁, h₂, hN, hv⟩

end D5.S3.VertexAlgebra.GenusFive
