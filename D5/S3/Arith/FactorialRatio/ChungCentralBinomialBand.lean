/- GID: D5/S3/Arith/FactorialRatio/ChungCentralBinomialBand
   generality: G
   mirror-B: D5/B/S3/Arith/FactorialRatio/ChungCentralBinomialBand
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Largest prime powers and membership in Chung's central coprime binomial band. -/

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Choose.Basic

/-! The largest prime power and central coprime band in Chung, arXiv:2612.11603v1, pp. 2–3. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.FactorialRatio.ChungCentralBinomialBand

/-- The largest prime power at most n, with its prime and positive exponent. -/
def MaxPrimePower (n P p e : ℕ) : Prop :=
  p.Prime ∧ 0 < e ∧ P = p ^ e ∧ P ≤ n ∧
    ∀ q f : ℕ, q.Prime → 0 < f → q ^ f ≤ n → q ^ f ≤ P

/-- The finite set of binomial coefficients in Chung's central coprime band. -/
def B1 (n P : ℕ) : Finset ℕ :=
  ((Finset.range (n + 1)).filter fun k =>
    n - P < k ∧ k < P ∧ n.Coprime k).image (Nat.choose n)

theorem mem_B1_iff {n P a : ℕ} (hP : P ≤ n) :
    a ∈ B1 n P ↔
      ∃ k : ℕ, n - P < k ∧ k < P ∧ n.Coprime k ∧ n.choose k = a := by
  unfold B1
  constructor
  · intro ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨k, (Finset.mem_filter.mp hk).2.1, (Finset.mem_filter.mp hk).2.2.1,
      (Finset.mem_filter.mp hk).2.2.2, rfl⟩
  · rintro ⟨k, hlo, hhi, hc, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hlo, hhi, hc⟩, rfl⟩

theorem max_exists (n : ℕ) (hn : 2 ≤ n) :
    ∃ P p e, MaxPrimePower n P p e := by
  classical
  let s := (Finset.range (n + 1)).filter IsPrimePow
  have h2 : 2 ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact (isPrimePow_nat_iff 2).mpr ⟨2, 1, Nat.prime_two, by decide, rfl⟩
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image s id ⟨2, h2⟩
  obtain ⟨hPn, hPP⟩ := Finset.mem_filter.mp hP
  obtain ⟨p, e, hp, he, heq⟩ := (isPrimePow_nat_iff P).mp hPP
  refine ⟨P,p,e,hp,he,heq.symm, by have := Finset.mem_range.mp hPn; omega, ?_⟩
  intro q f hq hf hqf
  exact hmax (q ^ f) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), (isPrimePow_nat_iff _).mpr ⟨q,f,hq,hf,rfl⟩⟩)

end D5.S3.Arith.FactorialRatio.ChungCentralBinomialBand
