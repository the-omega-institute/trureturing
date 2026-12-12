/- GID: D5/S3/Combinatorics/Graph/GuptaSharpTwoPower/Blocks
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/GuptaSharpTwoPower/Blocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Circulant and sum-and-difference blocks of sparse graph Fourier matrices. -/

module

public import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Arithmetic
public import D5.S3.Combinatorics.Graph.GuptaSharpTwoPower.Fourier
import Mathlib.Tactic.Ring

/-! Zero diagonal entries cancel the reflection contributions within each parity class. -/

@[expose] public section

open scoped BigOperators ZMod
open Finset

namespace D5.S3.Combinatorics.Graph.GuptaSharpTwoPower

/-- The even vertex with half-index `u`. The odd vertex is obtained by adding one. -/
def evenVertex (r : ℕ) : ZMod (2 ^ r) →+ ZMod (2 ^ (r + 1)) :=
  ZMod.lift (2 ^ r) ⟨(AddMonoidHom.mulLeft 2).comp (Int.castAddHom _), by
    change 2 * ((↑(2 ^ r : ℕ) : ℤ) : ZMod (2 ^ (r + 1))) = 0
    have hz : ((2 ^ r * 2 : ℕ) : ZMod (2 ^ (r + 1))) = 0 := by
      simpa only [← pow_succ] using ZMod.natCast_self (2 ^ (r + 1))
    simpa only [Int.cast_natCast, Nat.cast_mul, Nat.cast_two, mul_comm] using hz⟩

/-- The even embedding doubles every integer representative. -/
theorem evenVertex_intCast (r : ℕ) (a : ℤ) :
    evenVertex r (a : ZMod (2 ^ r)) = 2 * (a : ZMod (2 ^ (r + 1))) := by
  unfold evenVertex
  rw [ZMod.lift_coe]
  rfl

/-- Full-frequency multiplication acts through reduction on the even vertices. -/
theorem frequency_mul_evenVertex (r : ℕ) (p : ZMod (2 ^ (r + 1)))
    (u : ZMod (2 ^ r)) : p * evenVertex r u = evenVertex r (halfReduction r p * u) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective p
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective u
  rw [evenVertex_intCast, map_intCast, ← Int.cast_mul, evenVertex_intCast, Int.cast_mul]
  ring

/-- The half-order frequency reduces to zero. -/
theorem halfReduction_halfCast (r : ℕ) :
    halfReduction r ((2 ^ r : ℕ) : ZMod (2 ^ (r + 1))) = 0 := by
  rw [map_natCast, ZMod.natCast_self]

private theorem inverse_from_support {N : ℕ} [NeZero N]
    (A : Matrix (ZMod N) (ZMod N) ℚ) (τ : ZMod N → ZMod N)
    (hsupp : ∀ i j, fourierMatrix A i j ≠ 0 → i = τ j) (x y : ZMod N) :
    (A x y : ℂ) = (N : ℂ)⁻¹ * ∑ p : ZMod N,
      fourierMatrix A (τ p) p * ZMod.stdAddChar (τ p * x - p * y) := by
  classical
  rw [fourierMatrix_inverse A x y]
  apply congrArg ((N : ℂ)⁻¹ * ·)
  apply sum_congr rfl
  intro j _
  exact sum_eq_single (τ j) (fun i _ hi ↦ by
    have hz : fourierMatrix A i j = 0 := by by_contra! h; exact hi (hsupp i j h)
    rw [hz, zero_mul]) (fun h ↦ (h (mem_univ _)).elim)

/-- Fourier coefficients in any full diagonal-frequency fiber sum to zero
when the original matrix has zero diagonal. -/
theorem sum_diagonal_fiber_eq_zero {N : ℕ} [NeZero N]
    (A : Matrix (ZMod N) (ZMod N) ℚ) (hdiag : ∀ x, A x x = 0)
    (τ : ZMod N → ZMod N) (hsupp : ∀ i j, fourierMatrix A i j ≠ 0 → i = τ j)
    (d : ZMod N) :
    ∑ p ∈ Finset.univ with τ p - p = d, fourierMatrix A (τ p) p = 0 := by
  classical
  let Δ (p : ZMod N) := τ p - p
  let c (p : ZMod N) := fourierMatrix A (τ p) p
  let C (d : ZMod N) := ∑ p ∈ Finset.univ with Δ p = d, c p
  have hsum (x : ZMod N) : ∑ p : ZMod N, c p * ZMod.stdAddChar (Δ p * x) = 0 := by
    have h := inverse_from_support A τ hsupp x x
    rw [hdiag, Rat.cast_zero] at h
    simp only [← sub_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)))
  have hgroup (x : ZMod N) :
      ∑ d : ZMod N, ZMod.stdAddChar (d * x) * C d =
        ∑ p : ZMod N, c p * ZMod.stdAddChar (Δ p * x) := by
    simp only [C, mul_sum]
    calc
      _ = ∑ d : ZMod N, ∑ p ∈ univ with Δ p = d,
          c p * ZMod.stdAddChar (Δ p * x) := by
        refine sum_congr rfl (fun z _ ↦ sum_congr rfl fun p hp ↦ ?_)
        rw [(Finset.mem_filter.mp hp).2, mul_comm]
      _ = _ := Finset.sum_fiberwise univ Δ _
  have hz : ZMod.dft C = 0 := by
    funext x
    rw [ZMod.dft_apply]
    simpa only [mul_neg, neg_neg, smul_eq_mul, Pi.zero_apply] using
      (hgroup (-x)).trans (hsum (-x))
  have hC : C = 0 := ZMod.dft.injective (hz.trans (map_zero _).symm)
  exact congrFun hC d

section Blocks

variable {r : ℕ}

local notation "M" => (2 ^ r : ℕ)
local notation "N" => (2 ^ (r + 1) : ℕ)
local notation "ρ" => halfReduction r
local notation "E" => evenVertex r

/-- In the presence of zero diagonal and sparse Fourier columns, each parity
block is circulant, and the even-to-odd block is a sum of a difference kernel
and a sum kernel. -/
theorem fourier_parity_blocks
    (A : Matrix (ZMod N) (ZMod N) ℚ) (hA : A.IsSymm) (hdiag : ∀ x, A x x = 0)
    (h00 : fourierMatrix A 0 0 ≠ 0) (hs : SparseColumns (fourierMatrix A)) :
    (∀ e : ZMod N, ∃ U : ZMod M → ℂ,
      ∀ u v, (A (E u + e) (E v + e) : ℂ) = U (u - v)) ∧
      ∃ X Y : ZMod M → ℂ, ∀ u v, (A (E u) (E v + 1) : ℂ) = X (u - v) + Y (u + v) := by
  classical
  obtain ⟨τ, hinv, hzero, hequiv, _, hsupp⟩ := exists_frequency_involution A hA hs h00
  let c (p : ZMod N) := fourierMatrix A (τ p) p
  let Δ (p : ZMod N) := τ p - p
  let good : Finset (ZMod N) := univ.filter (fun p ↦ ρ (τ p) = ρ p)
  let bad : Finset (ZMod N) := univ.filter (fun p ↦ ρ (τ p) ≠ ρ p)
  let term (x y p : ZMod N) := c p * ZMod.stdAddChar (τ p * x - p * y)
  have hsplit (x y : ZMod N) : (A x y : ℂ) =
      (N : ℂ)⁻¹ * ((∑ p ∈ good, term x y p) + ∑ p ∈ bad, term x y p) := by
    rw [inverse_from_support A τ (fun i j hn ↦ ((hsupp i j).1 hn).1) x y]
    apply congrArg ((N : ℂ)⁻¹ * ·)
    exact (sum_filter_add_sum_filter_not (s := univ)
      (p := fun p ↦ ρ (τ p) = ρ p) (f := term x y)).symm
  have hbad (p : ZMod N) : p ∈ bad ↔ ρ (Δ p) ≠ 0 := by
    simp [bad, Δ, map_sub, sub_eq_zero]
  have hphase (u v : ZMod M) (e f p : ZMod N) :
      τ p * (E u + e) - p * (E v + f) =
        E (ρ (τ p) * u - ρ p * v) + (τ p * e - p * f) := by
    rw [mul_add, mul_add, frequency_mul_evenVertex, frequency_mul_evenVertex, map_sub]
    ring
  have hsame (u v : ZMod M) (e : ZMod N) : ∑ p ∈ bad, term (E u + e) (E v + e) p = 0 := by
    rw [← Finset.sum_fiberwise bad Δ]
    apply sum_eq_zero
    intro d _
    by_cases hd : ρ d = 0
    · apply sum_eq_zero
      intro p hp
      obtain ⟨hb, he⟩ := mem_filter.mp hp
      exact ((hbad p).1 hb (he ▸ hd)).elim
    have hfilter : bad.filter (fun p ↦ Δ p = d) = univ.filter (fun p ↦ Δ p = d) := by
      ext p
      simp only [mem_filter, mem_univ, true_and, hbad]
      exact ⟨And.right, fun he ↦ ⟨he ▸ hd, he⟩⟩
    rw [hfilter]
    by_cases hex : ∃ p, Δ p = d
    · obtain ⟨p, hp⟩ := hex
      have hpb : ρ (τ p) ≠ ρ p := by
        intro he
        apply hd
        rw [← hp, show Δ p = τ p - p from rfl, map_sub, he, sub_self]
      obtain ⟨_, _, hfiber⟩ := (reduction_and_diagonal_fiber hinv hzero hequiv Set.univ
        (fun _ _ _ ↦ Set.mem_univ _) (Set.mem_univ p)).resolve_left hpb
      have hconst (q : ZMod N) (hq : Δ q = d) :
          τ q * (E u + e) - q * (E v + e) = τ p * (E u + e) - p * (E v + e) := by
        have hΔ : Δ q = Δ p := hq.trans hp.symm
        have hq' := hfiber q |>.mp hΔ
        have hρ : ρ q = ρ p := by
          rcases hq' with rfl | rfl
          · rfl
          · rw [map_add, halfReduction_halfCast, add_zero]
        have hτ : ρ (τ q) = ρ (τ p) := by
          have h := congrArg ρ hΔ
          simp only [Δ, map_sub, hρ] at h
          exact sub_left_injective h
        simp only [hphase, ← sub_mul, ← show ∀ s, Δ s = τ s - s from fun _ ↦ rfl, hΔ, hτ, hρ]
      calc
        ∑ q ∈ univ with Δ q = d, term (E u + e) (E v + e) q =
            ∑ q ∈ univ with Δ q = d, c q * ZMod.stdAddChar
              (τ p * (E u + e) - p * (E v + e)) := by
          refine sum_congr rfl fun q hq ↦ ?_
          dsimp only [term]
          rw [hconst q (mem_filter.mp hq).2]
        _ = 0 := by
          rw [← sum_mul, sum_diagonal_fiber_eq_zero A hdiag τ
            (fun i j hn ↦ ((hsupp i j).1 hn).1) d, zero_mul]
    · apply sum_eq_zero
      intro p hp
      exact (hex ⟨p, (mem_filter.mp hp).2⟩).elim
  constructor
  · intro e
    refine ⟨fun t ↦ (N : ℂ)⁻¹ * ∑ p ∈ good,
        c p * ZMod.stdAddChar (E (ρ p * t) + Δ p * e), fun u v ↦ ?_⟩
    rw [hsplit, hsame, add_zero]
    apply congrArg ((N : ℂ)⁻¹ * ·)
    apply sum_congr rfl
    intro p hp
    dsimp only [term]
    rw [hphase, (mem_filter.mp hp).2, ← sub_mul, ← mul_sub]
  · refine ⟨fun t ↦ (N : ℂ)⁻¹ * ∑ p ∈ good,
        c p * ZMod.stdAddChar (E (ρ p * t) - p),
      fun t ↦ (N : ℂ)⁻¹ * ∑ p ∈ bad,
        c p * ZMod.stdAddChar (E (-(ρ p * t)) - p), fun u v ↦ ?_⟩
    rw [hsplit, mul_add]
    congr 1
    · apply congrArg ((N : ℂ)⁻¹ * ·)
      apply sum_congr rfl
      intro p hp
      have he := hphase u v 0 1 p
      simp only [add_zero, mul_zero, mul_one, zero_sub, ← sub_eq_add_neg] at he
      dsimp only [term]
      rw [he, (mem_filter.mp hp).2, ← mul_sub]
    · apply congrArg ((N : ℂ)⁻¹ * ·)
      apply sum_congr rfl
      intro p hp
      obtain ⟨hneg, _, _⟩ := (reduction_and_diagonal_fiber hinv hzero hequiv Set.univ
        (fun _ _ _ ↦ Set.mem_univ _) (Set.mem_univ p)).resolve_left (mem_filter.mp hp).2
      have he := hphase u v 0 1 p
      simp only [add_zero, mul_zero, mul_one, zero_sub, ← sub_eq_add_neg] at he
      dsimp only [term]
      rw [he, hneg, neg_mul,
        show -(ρ p * u) - ρ p * v = -(ρ p * (u + v)) by ring]

end Blocks
end D5.S3.Combinatorics.Graph.GuptaSharpTwoPower
