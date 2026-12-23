/- GID: D5/S3/Algebra/KernelMultiplicationRank
   generality: G
   mirror-B: D5/B/S3/Algebra/KernelMultiplicationRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The KM property at every localization of a torsion-free domain module is equivalent to fraction-field rank at most one. -/

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Ideal.Operations

namespace D5.S3.Algebra.KernelMultiplicationRank

open scoped nonZeroDivisors

set_option autoImplicit false

universe u v

/-- Kernel multiplication as in Leoreanu-Fotea and Hasić, Definition 2.1. -/
def IsKM (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ f : M →ₗ[R] M, ∃ I : Ideal R, LinearMap.ker f = I • (⊤ : Submodule R M)

theorem isKM_of_zero_or_injective {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    (h : ∀ f : M →ₗ[R] M, f = 0 ∨ Function.Injective f) : IsKM R M := by
  intro f
  rcases h f with rfl | hf
  · exact ⟨⊤, by simp⟩
  · exact ⟨⊥, by simp [LinearMap.ker_eq_bot_of_injective hf]⟩

private theorem injective_of_km_of_ne_zero {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    (h : IsKM R M) (f : M →ₗ[R] M) (hf : f ≠ 0) : Function.Injective f := by
  have ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext fun v => by simp [hn v])
  obtain ⟨I, hI⟩ := h f
  have hi : I = ⊥ := by
    apply le_antisymm _ bot_le
    intro a ha
    have hm : a • v ∈ LinearMap.ker f := by
      rw [hI]
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    have hz : a • f v = 0 := by simpa using hm
    simpa using (smul_eq_zero_iff_left hv).mp hz
  exact LinearMap.ker_eq_bot.mp (by simp [hI, hi])

private theorem km_of_rank_le_one {R M : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]
    (h : Module.rank R M ≤ 1) : IsKM R M := by
  apply isKM_of_zero_or_injective
  intro f
  by_cases hf : f = 0
  · exact Or.inl hf
  right
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro y hy
  by_contra hny
  have ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! hn
    exact hf (LinearMap.ext fun v => by simp [hn v])
  have hli : LinearIndependent R ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hzero := congrArg f hab
    have ha : a = 0 := (smul_eq_zero_iff_left hx).mp (by simpa [LinearMap.mem_ker.mp hy] using hzero)
    subst a
    exact ⟨rfl, (smul_eq_zero_iff_left hny).mp (by simpa using hab)⟩
  have htwo : 2 ≤ Module.rank R M := by
    simpa using hli.cardinal_lift_le_rank
  exact (by norm_num : ¬ (2 : Cardinal) ≤ 1) (htwo.trans h)

/-- The field criterion from Corollary 5.6, including arbitrary dimension. -/
private theorem rank_le_one_of_field_km {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (h : IsKM K V) : Module.rank K V ≤ 1 := by
  classical
  let b := Module.Free.chooseBasis K V
  by_contra hn
  have hlarge : 1 < Cardinal.mk (Module.Free.ChooseBasisIndex K V) := by
    rwa [b.mk_eq_rank'', ← not_le]
  let := Cardinal.one_lt_iff_nontrivial.mp hlarge
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Module.Free.ChooseBasisIndex K V)
  let f : V →ₗ[K] V := (b.coord i).smulRight (b i)
  have hfi : f (b i) = b i := by simp [f]
  have hfj : f (b j) = 0 := by simp [f, hij]
  have hf : f ≠ 0 := by
    intro he
    exact b.ne_zero i (by simpa [he] using hfi.symm)
  have hinj := injective_of_km_of_ne_zero h f hf
  exact b.ne_zero j (hinj (by simpa using hfj))

/-- All localizations avoiding zero are KM exactly when the fraction-field
extension has dimension at most one. Cardinal rank includes infinite rank. -/
theorem all_localizations_km_iff_fraction_rank {R : Type u} {M : Type v} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] :
    (∀ S : Submonoid R, (0 : R) ∉ S → IsKM (Localization S) (LocalizedModule S M)) ↔
      Module.rank (FractionRing R) (LocalizedModule R⁰ M) ≤ 1 := by
  have hrank (S : Submonoid R) (hsub : S ≤ R⁰) :
      Module.rank (Localization S) (LocalizedModule S M) ≤ 1 ↔ Module.rank R M ≤ 1 := by
    rw [IsLocalization.rank_eq (Localization S) S hsub]
    calc
      Module.rank R (LocalizedModule S M) ≤ 1 ↔
          Cardinal.lift.{v} (Module.rank R (LocalizedModule S M)) ≤ 1 :=
        Cardinal.lift_le_one_iff.symm
      _ ↔ Cardinal.lift.{max u v} (Module.rank R M) ≤ 1 := by
        rw [IsLocalizedModule.lift_rank_eq S (LocalizedModule.mkLinearMap S M) hsub]
      _ ↔ Module.rank R M ≤ 1 := Cardinal.lift_le_one_iff
  constructor
  · intro h
    exact rank_le_one_of_field_km (h R⁰ zero_notMem_nonZeroDivisors)
  · intro h S hS
    have hsub : S ≤ R⁰ := le_nonZeroDivisors_of_noZeroDivisors hS
    let := IsLocalization.isDomain_localization hsub
    exact km_of_rank_le_one ((hrank S hsub).2 ((hrank R⁰ le_rfl).1 h))

end D5.S3.Algebra.KernelMultiplicationRank
