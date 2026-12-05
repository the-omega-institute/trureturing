/- GID: D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SubspaceCodes/AffineWalshReadout
   mirror-E: none(waiver:symbolic-exact-affine-character-readout)
   anchors: []
   utility: none
   digest: Exact weighted Fourier readout over the affine relation code. -/

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Subgroup.Ker

open scoped BigOperators

namespace AffineWalshReadout
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

/-- Lift every label with an extra constant coordinate, which absorbs global sign. -/
def augmented (b : I → V) : (I → K) →ₗ[K] K × V where
  toFun c := ∑ i, c i • ((1 : K), b i)
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t c := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem mem_augmented_ker (b : I → V) (c : I → K) :
    c ∈ (augmented b).ker ↔ (∑ i, c i) = 0 ∧ (∑ i, c i • b i) = 0 := by
  classical
  rw [LinearMap.mem_ker]
  change (∑ i, c i • ((1 : K), b i)) = (0, 0) ↔ _
  rw [Prod.ext_iff]
  simp [Prod.fst_sum, Prod.snd_sum]

/-- Every character on coefficient vectors vanishing on the affine relations
comes from a character on the augmented ambient space. -/
theorem readout_iff (b : I → V) (u : Module.Dual K (I → K)) :
    (∃ g : Module.Dual K (K × V), (augmented b).dualMap g = u) ↔
    ∀ c, (∑ i, c i) = 0 → (∑ i, c i • b i) = 0 → u c = 0 := by
  change u ∈ (augmented b).dualMap.range ↔ _
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  constructor
  · intro h c hc hd
    exact h c ((mem_augmented_ker b c).mpr ⟨hc,hd⟩)
  · intro h c hc
    obtain ⟨hc, hd⟩ := (mem_augmented_ker b c).mp hc
    exact h c hc hd

end AffineWalshReadout

open scoped BigOperators

namespace AffineWalshReadout
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Every element is an output label and the unique difference to its chosen lift. -/
noncomputable def fibreSplit (f : A →+ B) (hs : Function.Surjective f) :
    A ≃ B × f.ker where
  toFun x := (f x, ⟨x - Classical.choose (hs (f x)), by
    change f (x - Classical.choose (hs (f x))) = 0
    rw [map_sub, Classical.choose_spec (hs (f x)), sub_self]⟩)
  invFun y := Classical.choose (hs y.1) + y.2.val
  left_inv x := by simp [add_sub_cancel]
  right_inv y := by
    obtain ⟨y,k⟩ := y
    have hh : f (Classical.choose (hs y) + k.val) = y := by
      rw [map_add, Classical.choose_spec (hs y), show f k.val = 0 from k.property, add_zero]
    apply Prod.ext hh
    apply Subtype.ext
    change Classical.choose (hs y) + k.val - Classical.choose (hs (f (Classical.choose (hs y) + k.val))) = k.val
    rw [hh]
    abel

/-- Weighted finite lift cancellation. -/
theorem fibre_weight_sum [Fintype A] [Fintype B] {C : Type*} [AddCommMonoid C]
    (f : A →+ B) (hs : Function.Surjective f) [Fintype f.ker] (q : B → C) :
    (∑ x, q (f x)) = Fintype.card f.ker • ∑ y, q y := by
  classical
  calc
    (∑ x, q (f x)) = ∑ y : B × f.ker, q y.1 := by
      exact Fintype.sum_equiv (fibreSplit f hs) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ]
      generalize (Finset.univ : Finset B) = s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp only [Finset.sum_insert hx, nsmul_add, ih]

end AffineWalshReadout
namespace AffineWalshReadout
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]

def toAffineCode (b : I → V) :
    Module.Dual K (K × V) →+ (augmented (K := K) b).ker.dualAnnihilator :=
  ((augmented (K := K) b).dualMap.codRestrict _ fun g =>
    LinearMap.range_dualMap_eq_dualAnnihilator_ker (augmented (K := K) b) ▸
      LinearMap.mem_range_self (augmented (K := K) b).dualMap g).toAddMonoidHom

theorem toAffineCode_surj (b : I → V) : Function.Surjective (toAffineCode (K := K) b) := by
  intro u
  have hu : (u : Module.Dual K (I → K)) ∈ (augmented (K := K) b).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    exact u.property
  obtain ⟨g, hg⟩ := hu
  exact ⟨g, Subtype.ext hg⟩

/-- Any bin statistic has exact uniform fibre multiplicity over the affine code. -/
theorem affineCode_weight_sum (b : I → V) {C : Type*} [AddCommMonoid C]
    [Fintype (Module.Dual K (K × V))] [Fintype (augmented (K := K) b).ker.dualAnnihilator]
    [Fintype (toAffineCode (K := K) b).ker] (q : (augmented (K := K) b).ker.dualAnnihilator → C) :
    (∑ g, q (toAffineCode (K := K) b g)) =
      Fintype.card (toAffineCode (K := K) b).ker • ∑ u, q u :=
  fibre_weight_sum (toAffineCode (K := K) b) (toAffineCode_surj (K := K) b) q

end AffineWalshReadout

namespace AffineWalshReadout
variable {K V I S : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I]
    [DecidableEq I] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]

theorem augmented_single (b : I → V) (i : I) :
    augmented (K := K) b (Pi.single i 1) = (1, b i) := by
  change (∑ j, (Pi.single i (1 : K) : I → K) j • ((1 : K), b j)) = (1, b i)
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem coord_coprod (b : I → V) (φ : Module.Dual K K) (ψ : Module.Dual K V) (i : I) :
    (toAffineCode b (φ.coprod ψ)).val (Pi.single i 1) = φ 1 + ψ (b i) := by
  change (φ.coprod ψ) (augmented (K := K) b (Pi.single i 1)) = _
  simp [augmented_single, LinearMap.coprod_apply]

def weightedCodeBin (b : I → V) (p : I → S) (χ : K → S)
    (u : (augmented (K := K) b).ker.dualAnnihilator) : S :=
  |∑ i, p i * χ (u.val (Pi.single i 1))|

theorem code_coprod_abs (b : I → V) (p : I → S) (χ : K → S)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (habs : ∀ x, |χ x| = 1)
    (φ : Module.Dual K K) (ψ : Module.Dual K V) :
    weightedCodeBin b p χ (toAffineCode b (φ.coprod ψ)) =
      |∑ i, p i * χ (ψ (b i))| := by
  unfold weightedCodeBin
  simp_rw [coord_coprod, hχ, mul_left_comm (p _)]
  rw [← Finset.mul_sum, abs_mul, habs, one_mul]

theorem weightedWalsh_code (b : I → V) (p : I → S) (χ : K → S)
    (hχ : ∀ x y, χ (x + y) = χ x * χ y) (habs : ∀ x, |χ x| = 1)
    [Fintype (Module.Dual K K)] [Fintype (Module.Dual K V)]
    [Fintype (Module.Dual K (K × V))] [Fintype (augmented (K := K) b).ker.dualAnnihilator]
    [Fintype (toAffineCode (K := K) b).ker] :
    Fintype.card (Module.Dual K K) • (∑ ψ : Module.Dual K V, |∑ i, p i * χ (ψ (b i))|) =
      Fintype.card (toAffineCode (K := K) b).ker • ∑ u, weightedCodeBin b p χ u := by
  classical
  rw [← affineCode_weight_sum b (weightedCodeBin b p χ)]
  let e := (Module.dualProdDualEquivDual K K V).toEquiv
  calc
    _ = ∑ z : Module.Dual K K × Module.Dual K V, |∑ i, p i * χ (z.2 (b i))| := by
      simp [Fintype.sum_prod_type]
    _ = _ := by
      apply Fintype.sum_equiv e
      intro z
      rcases z with ⟨φ, ψ⟩
      exact (code_coprod_abs b p χ hχ habs φ ψ).symm

end AffineWalshReadout
