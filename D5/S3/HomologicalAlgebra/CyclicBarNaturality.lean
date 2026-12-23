/- GID: D5/S3/HomologicalAlgebra/CyclicBarNaturality
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/CyclicBarNaturality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality, mathlib/module/Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree]
   utility: none
   digest: Cyclic bar evaluation on actual third cohomology and its repeated-period pullback multiplier. -/

module

public import D5.S3.HomologicalAlgebra.CentralInflationObstruction
public import D5.S3.FiniteGroups.Cyclic.CyclicCarryThreeCocycle

/-!
Omega original.
# Cyclic bar evaluation and repeated-period naturality

For a fixed additive coefficient group with trivial action, the length-n bar
sum at g descends to third group cohomology when g^n = 1. Pullback along a
homomorphism sending x to g multiplies this readout by k at length k*n,
provided x^(k*n) = 1. The proof retains degenerate bar terms and uses the
unnormalized telescoping identity of CentralInflationObstruction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace D5.S3.HomologicalAlgebra.CyclicBarNaturality

open D5.S3.HomologicalAlgebra.CentralInflationObstruction
open D5.S3.FiniteGroups.Cyclic.CyclicCarryThreeCocycle
  (w w_normalized w_cocycle sum_w)

variable {J D M : Type} [Group J] [Group D] [AddCommGroup M]

/-- Each block of length n has the same cyclic bar evaluation. This also
handles n = 0 and k = 0 without a separate positivity assumption. -/
theorem cyclicEvaluation_repeat (f : D → D → D → M)
    (g : D) (n : ℕ) (hg : g ^ n = 1) (k : ℕ) :
    cyclicEvaluation f g (k * n) = k • cyclicEvaluation f g n := by
  unfold cyclicEvaluation
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : g ^ (k * n) = 1 := by
      rw [Nat.mul_comm k n, pow_mul, hg, one_pow]
    rw [Nat.succ_mul, Finset.sum_range_add, ih, add_nsmul, one_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add, hkn, one_mul]

/-- A generator-preserving homomorphism pulls a period-n readout back to
k copies of that readout over length k*n. No condition on x^(k*n) is
needed at the cochain level. -/
theorem cyclicEvaluation_pullback_repeat (q : J →* D)
    (f : D → D → D → M) (x : J) (g : D) (hq : q x = g)
    (n : ℕ) (hg : g ^ n = 1) (k : ℕ) :
    cyclicEvaluation (fun a b c => f (q a) (q b) (q c)) x (k * n) =
      k • cyclicEvaluation f g n := by
  calc
    _ = cyclicEvaluation f g (k * n) := by
      simp only [cyclicEvaluation, map_pow, hq]
    _ = k • cyclicEvaluation f g n := cyclicEvaluation_repeat f g n hg k

/-- The readout depends only on the cochain modulo arbitrary two-coboundaries.
This reuses the existing unnormalized bar telescoping identity. -/
theorem cyclicEvaluation_eq_of_coboundary_difference
    (f f' : D → D → D → M) (B : D → D → M)
    (hB : ∀ a b c, f a b c - f' a b c = coboundary B a b c)
    (g : D) (n : ℕ) (hg : g ^ n = 1) :
    cyclicEvaluation f g n = cyclicEvaluation f' g n := by
  apply sub_eq_zero.mp
  calc
    _ = ∑ j ∈ Finset.range n, coboundary B g (g ^ j) g := by
      rw [cyclicEvaluation, cyclicEvaluation, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun j _ => hB g (g ^ j) g)
    _ = alternating B (g ^ n) g + B 1 g - B g 1 :=
      bar_sum_coboundary B g n
    _ = 0 := by rw [hg]; unfold alternating; abel

/-- Transport the existing carry cocycle along ZMod n -> M, then compute
both its readout and a generator-preserving pullback. For a prime p use
n = p and hn = hp.one_lt. The result actually holds for every n > 1.
The witness is explicitly the image of the existing w 1, not a new
formula for the carry or an assumption of cyclic cohomology classification. -/
theorem carry_realizes_torsion_and_pullback {n : ℕ}
    (hn : 1 < n) (v : M) (hv : n • v = 0)
    (q : J →* Multiplicative (ZMod n)) (x : J)
    (hq : q x = Multiplicative.ofAdd (1 : ZMod n)) (k : ℕ) :
    ∃ f : Multiplicative (ZMod n) → Multiplicative (ZMod n) →
        Multiplicative (ZMod n) → M,
      IsNormalized f ∧
      (∀ a b c d, f b c d - f (a * b) c d + f a (b * c) d -
        f a b (c * d) + f a b c = 0) ∧
      cyclicEvaluation f (Multiplicative.ofAdd (1 : ZMod n)) n = v ∧
      cyclicEvaluation (fun a b c => f (q a) (q b) (q c)) x (k * n) = k • v := by
  letI : NeZero n := ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one hn)⟩
  let φ : ZMod n →+ M := ZMod.lift n ⟨zmultiplesHom M v, by
    change (n : ℤ) • v = 0
    simpa only [natCast_zsmul] using hv⟩
  have hφ : φ 1 = v := by
    dsimp only [φ]
    rw [← Int.cast_one, ZMod.lift_coe]
    change (1 : ℤ) • v = v
    exact one_smul ℤ v
  let f := fun a b c : Multiplicative (ZMod n) =>
    φ (w 1 a.toAdd b.toAdd c.toAdd)
  have hf : IsNormalized f := by
    intro a b
    obtain ⟨h₁, h₂, h₃⟩ := w_normalized (1 : ZMod n) a.toAdd b.toAdd
    change φ (w 1 0 a.toAdd b.toAdd) = 0 ∧
      φ (w 1 a.toAdd 0 b.toAdd) = 0 ∧ φ (w 1 a.toAdd b.toAdd 0) = 0
    exact ⟨by rw [h₁, map_zero], by rw [h₂, map_zero], by rw [h₃, map_zero]⟩
  have hc : ∀ a b c d, f b c d - f (a * b) c d + f a (b * c) d -
      f a b (c * d) + f a b c = 0 := by
    intro a b c d
    have h := congrArg φ (w_cocycle (1 : ZMod n) a.toAdd b.toAdd c.toAdd d.toAdd)
    simpa only [f, toAdd_mul, map_add, map_sub, map_zero] using h
  have hs : (∑ j ∈ Finset.range n, w (1 : ZMod n) 1 (j : ZMod n) 1) = 1 := by
    calc
      _ = ∑ b : ZMod n, w 1 1 b 1 := by
        refine Finset.sum_bij (fun j _ => (j : ZMod n)) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_univ _
        · intro i hi j hj hij
          have h := congrArg ZMod.val hij
          rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at h
          exact h
        · intro b _
          exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
        · intro j _
          rfl
      _ = 1 := sum_w hn 1
  have he : cyclicEvaluation f (Multiplicative.ofAdd (1 : ZMod n)) n = v := by
    calc
      _ = ∑ j ∈ Finset.range n, φ (w 1 1 (j : ZMod n) 1) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [f, toAdd_pow, toAdd_ofAdd, Nat.smul_one_eq_cast]
      _ = φ 1 := by rw [← map_sum, hs]
      _ = v := hφ
  refine ⟨f, hf, hc, he, ?_⟩
  have hg : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  rw [cyclicEvaluation_pullback_repeat q f x _ hq n hg k, he]


open CategoryTheory groupCohomology

/-- The integer-linear cyclic bar sum on all degree-three cochains. -/
def cochainReadout (g : D) (n : ℕ) : ((Fin 3 → D) → M) →ₗ[ℤ] M where
  toFun F := ∑ j ∈ Finset.range n, F ![g, g ^ j, g]
  map_add' F F' := by simp [Finset.sum_add_distrib]
  map_smul' r F := by simp [Finset.smul_sum]

/-- Restriction of the cochain sum to Mathlib's degree-three cocycles. -/
def cocycleReadout (g : D) (n : ℕ) :
    cocycles (Rep.trivial ℤ D M) 3 ⟶ ModuleCat.of ℤ M :=
  iCocycles (Rep.trivial ℤ D M) 3 ≫ ModuleCat.ofHom (cochainReadout g n)

/-- Closed-period bar evaluation kills the actual incoming boundary morphism. -/
theorem cocycleReadout_boundaries (g : D) (n : ℕ) (hg : g ^ n = 1) :
    ((inhomogeneousCochains (Rep.trivial ℤ D M)).sc 3).toCycles ≫
      cocycleReadout (M := M) g n = 0 := by
  let A := Rep.trivial ℤ D M
  let K := inhomogeneousCochains A
  let S := K.sc 3
  ext β
  have hi := ConcreteCategory.congr_hom S.toCycles_i β
  change iCocycles A 3 (S.toCycles β) = S.f β at hi
  let β' := (K.xPrevIso (i := 2) (j := 3) rfl).hom β
  have hprev : (ComplexShape.up ℕ).prev 3 = 2 :=
    (ComplexShape.up ℕ).prev_eq' (show (2 : ℕ) + 1 = 3 from rfl)
  have hd : (K.xPrevIso (i := 2) (j := 3) rfl).hom ≫ K.d 2 3 = S.f := by
    exact K.eqToHom_comp_d (by rw [hprev]; rfl) rfl
  have hdβ := ConcreteCategory.congr_hom hd β
  change inhomogeneousCochains.d A 2 β' = S.f β at hdβ
  have hc := ConcreteCategory.congr_hom (groupCohomology.comp_d₂₃_eq A) β'
  change d₂₃ A ((cochainsIso₂ A).hom β') =
    (cochainsIso₃ A).hom (inhomogeneousCochains.d A 2 β') at hc
  let B := fun a b => (cochainsIso₂ A).hom β' (a, b)
  have hB (a b c : D) :
      coboundary B a b c = inhomogeneousCochains.d A 2 β' ![a, b, c] := by
    exact congrFun hc (a, b, c)
  change (∑ j ∈ Finset.range n,
    iCocycles A 3 (S.toCycles β) ![g, g ^ j, g]) = 0
  rw [hi, ← hdβ]
  have he := cyclicEvaluation_eq_of_coboundary_difference
    (fun a b c => inhomogeneousCochains.d A 2 β' ![a, b, c])
    (fun _ _ _ => 0) B (fun a b c => by simpa using (hB a b c).symm) g n hg
  simpa only [cyclicEvaluation, Finset.sum_const_zero] using he

/-- The concrete cyclic bar readout descends to actual third group
cohomology whenever g^n = 1. No normalization or classification is used. -/
def cyclicH3Readout (g : D) (n : ℕ) (hg : g ^ n = 1) :
    groupCohomology (Rep.trivial ℤ D M) 3 ⟶ ModuleCat.of ℤ M :=
  ((inhomogeneousCochains (Rep.trivial ℤ D M)).sc 3).descHomology
    (cocycleReadout g n) (cocycleReadout_boundaries g n hg)

/-- The descended readout retains the stated concrete cochain formula. -/
theorem cyclicH3Readout_π (g : D) (n : ℕ) (hg : g ^ n = 1)
    (z : cocycles (Rep.trivial ℤ D M) 3) :
    cyclicH3Readout g n hg (π (Rep.trivial ℤ D M) 3 z) =
      cyclicEvaluation
        (fun a b c => iCocycles (Rep.trivial ℤ D M) 3 z ![a, b, c]) g n := by
  exact ConcreteCategory.congr_hom
    (((inhomogeneousCochains (Rep.trivial ℤ D M)).sc 3).π_descHomology
      (cocycleReadout g n) (cocycleReadout_boundaries g n hg)) z

/-- Naturality for the actual H^3 map, with its precise repeated-period
factor. The additional source-period hypothesis makes its bar chain closed.
The coefficient map is the identity on the same additive group M. -/
theorem cyclicH3Readout_map (q : J →* D)
    (x : J) (g : D) (hq : q x = g) (n k : ℕ)
    (hg : g ^ n = 1) (hx : x ^ (k * n) = 1)
    (c : groupCohomology (Rep.trivial ℤ D M) 3) :
    cyclicH3Readout x (k * n) hx
        (groupCohomology.map q (𝟙 (Rep.trivial ℤ J M)) 3 c) =
      k • cyclicH3Readout g n hg c := by
  refine groupCohomology_induction_on c ?_
  intro z
  let A := Rep.trivial ℤ D M
  let C := Rep.trivial ℤ J M
  let w := cocyclesMap q (𝟙 C) 3 z
  have hp := ConcreteCategory.congr_hom (groupCohomology.π_map q (𝟙 C) 3) z
  change groupCohomology.map q (𝟙 C) 3 (π A 3 z) = π C 3 w at hp
  rw [hp, cyclicH3Readout_π, cyclicH3Readout_π]
  have hm := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap q (𝟙 C)) 3) z
  change iCocycles C 3 w = (cochainsMap q (𝟙 C)).f 3 (iCocycles A 3 z) at hm
  have hf (a b c : J) :
      iCocycles C 3 w ![a, b, c] = iCocycles A 3 z ![q a, q b, q c] := by
    rw [hm]
    change iCocycles A 3 z (q ∘ ![a, b, c]) = _
    have heq : q ∘ ![a, b, c] = ![q a, q b, q c] := by
      ext i
      fin_cases i <;> rfl
    rw [heq]
  calc
    _ = cyclicEvaluation (fun a b c => iCocycles A 3 z ![q a, q b, q c])
        x (k * n) := by
      unfold cyclicEvaluation
      exact Finset.sum_congr rfl (fun j _ => hf x (x ^ j) x)
    _ = k • cyclicEvaluation (fun a b c => iCocycles A 3 z ![a, b, c]) g n :=
      cyclicEvaluation_pullback_repeat q
        (fun a b c => iCocycles A 3 z ![a, b, c]) x g hq n hg k

private theorem cochain_cocycle (f : D → D → D → M)
    (hf : ∀ a b c d, f b c d - f (a * b) c d + f a (b * c) d -
      f a b (c * d) + f a b c = 0) :
    inhomogeneousCochains.d (Rep.trivial ℤ D M) 3
      (fun p => f (p 0) (p 1) (p 2)) = 0 := by
  ext p
  change f (p 1) (p 2) (p 3) + ∑ r : Fin 4, (-1 : ℤ) ^ (r.val + 1) •
    f (Fin.contractNth r (· * ·) p 0) (Fin.contractNth r (· * ·) p 1)
      (Fin.contractNth r (· * ·) p 2) = 0
  rw [Fin.sum_univ_four]
  simpa [Fin.contractNth, sub_eq_add_neg, add_assoc] using hf (p 0) (p 1) (p 2) (p 3)

/-- Every n-torsion coefficient is the bar readout of an actual third
cohomology class of C_n, with the same repeated-period pullback formula.
This is a realization theorem; injectivity is a separate obligation. -/
theorem cyclicH3Readout_realizes_torsion {n : ℕ}
    (hn : 1 < n) (v : M) (hv : n • v = 0)
    (q : J →* Multiplicative (ZMod n)) (x : J)
    (hq : q x = Multiplicative.ofAdd (1 : ZMod n)) (k : ℕ)
    (hx : x ^ (k * n) = 1) :
    ∃ z : cocycles (Rep.trivial ℤ (Multiplicative (ZMod n)) M) 3,
      IsNormalized (fun a b c =>
        iCocycles (Rep.trivial ℤ (Multiplicative (ZMod n)) M) 3 z ![a, b, c]) ∧
      cyclicH3Readout (Multiplicative.ofAdd (1 : ZMod n)) n
        (by apply Multiplicative.toAdd.injective; simp [toAdd_pow])
        (π (Rep.trivial ℤ (Multiplicative (ZMod n)) M) 3 z) = v ∧
      cyclicH3Readout x (k * n) hx
        (groupCohomology.map q (𝟙 (Rep.trivial ℤ J M)) 3
          (π (Rep.trivial ℤ (Multiplicative (ZMod n)) M) 3 z)) = k • v := by
  have hg : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
  obtain ⟨f, hf, hc, he, _⟩ := carry_realizes_torsion_and_pullback hn v hv q x hq k
  let A := Rep.trivial ℤ (Multiplicative (ZMod n)) M
  let z : cocycles A 3 := cocyclesMk (fun p => f (p 0) (p 1) (p 2))
    (cochain_cocycle f hc)
  have hz (a b c : Multiplicative (ZMod n)) :
      iCocycles A 3 z ![a, b, c] = f a b c := by
    rw [iCocycles_mk]
    rfl
  have hev : cyclicH3Readout (Multiplicative.ofAdd (1 : ZMod n)) n hg (π A 3 z) = v := by
    rw [cyclicH3Readout_π]
    change cyclicEvaluation (fun a b c => iCocycles A 3 z ![a, b, c]) _ _ = v
    simpa only [hz] using he
  refine ⟨z, ?_, hev, ?_⟩
  · intro a b
    change iCocycles A 3 z ![1, a, b] = 0 ∧
      iCocycles A 3 z ![a, 1, b] = 0 ∧ iCocycles A 3 z ![a, b, 1] = 0
    simpa only [hz] using hf a b
  · rw [cyclicH3Readout_map q x _ hq n k hg hx, hev]

#print axioms cyclicEvaluation_repeat
#print axioms cyclicEvaluation_pullback_repeat
#print axioms cyclicEvaluation_eq_of_coboundary_difference
#print axioms carry_realizes_torsion_and_pullback
#print axioms cocycleReadout_boundaries
#print axioms cyclicH3Readout
#print axioms cyclicH3Readout_π
#print axioms cyclicH3Readout_realizes_torsion
#print axioms cyclicH3Readout_map

end D5.S3.HomologicalAlgebra.CyclicBarNaturality
