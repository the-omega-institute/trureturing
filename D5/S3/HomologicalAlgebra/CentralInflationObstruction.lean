/- GID: D5/S3/HomologicalAlgebra/CentralInflationObstruction
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/CentralInflationObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality]
   utility: none
   digest: A bar cochain obstruction for central elementary two-kernels. -/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-!
Omega original.
# A central inflation obstruction

For trivial additive coefficients, the alternating part of a two-cochain
whose differential is inflated from a normalized three-cochain is additive
in each central kernel argument. If the kernel has exponent dividing two,
and its distinguished element is a fourth power, this alternating part
descends to a binary character of the quotient. A bar telescoping identity
therefore forces equal cyclic evaluations on lifts with the same fourth
power and the same binary character values.

No commutativity of either group, divisibility of the coefficient group,
spectral sequence, or assumed filtration is used. The cochain obstruction
does not need a cocycle hypothesis.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace D5.S3.HomologicalAlgebra.CentralInflationObstruction

variable {J D M : Type} [Group J] [Group D] [AddCommGroup M]

/-- The trivial-coefficient inhomogeneous differential in degree two. -/
def coboundary (B : J → J → M) (a b c : J) : M :=
  B b c - B (a * b) c + B a (b * c) - B a b

/-- The alternating evaluation with a distinguished first argument. -/
def alternating (B : J → J → M) (k g : J) : M := B g k - B k g

/-- Vanishing whenever any argument is the identity. -/
def IsNormalized (f : D → D → D → M) : Prop :=
  ∀ a b, f 1 a b = 0 ∧ f a 1 b = 0 ∧ f a b 1 = 0

/-- The length-`n` cyclic bar evaluation, retaining degenerate terms. -/
def cyclicEvaluation (f : D → D → D → M) (d : D) (n : ℕ) : M :=
  ∑ j ∈ Finset.range n, f d (d ^ j) d

/-- Equality under all coefficient-valued binary characters of the quotient. -/
def SameBinaryValue (a b : D) : Prop :=
  ∀ χ : D →* Multiplicative M, (∀ d, χ d ^ 2 = 1) → χ a = χ b

/-- The cyclic coboundary sum telescopes for every length and every two-cochain. -/
theorem bar_sum_coboundary (B : J → J → M) (x : J) (n : ℕ) :
    (∑ j ∈ Finset.range n, coboundary B x (x ^ j) x) =
      alternating B (x ^ n) x + B 1 x - B x 1 := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    have hl : x * x ^ n = x ^ (n + 1) := (pow_succ' x n).symm
    have hr : x ^ n * x = x ^ (n + 1) := (pow_succ x n).symm
    rw [Finset.sum_range_succ, ih]
    simp only [coboundary, hl, hr, alternating]
    abel

private theorem alternating_mul (B : J → J → M) (k g h : J)
    (hkg : k * g = g * k) (hkh : k * h = h * k)
    (h₁ : coboundary B g h k = 0) (h₂ : coboundary B g k h = 0)
    (h₃ : coboundary B k g h = 0) :
    alternating B k (g * h) = alternating B k g + alternating B k h := by
  simp only [coboundary, hkg, hkh] at h₁ h₂ h₃
  dsimp only [alternating]
  linear_combination (norm := abel) -h₁ + h₂ - h₃

section Trivialization

variable (q : J →* D) (f : D → D → D → M) (B : J → J → M)
  (hn : IsNormalized f)
  (hB : ∀ a b c, coboundary B a b c = f (q a) (q b) (q c))

include hn hB

private theorem kernel_vanish (k : J) (hk : q k = 1) (a b : J) :
    coboundary B k a b = 0 ∧ coboundary B a k b = 0 ∧ coboundary B a b k = 0 := by
  rw [hB, hB, hB, hk]
  exact ⟨(hn (q a) (q b)).1, (hn (q a) (q b)).2.1, (hn (q a) (q b)).2.2⟩

private theorem boundary_balance (x : J) : B 1 x = B x 1 := by
  have h := hB x 1 x
  rw [map_one, (hn (q x) (q x)).2.1] at h
  simp only [coboundary, mul_one, one_mul] at h
  linear_combination (norm := abel) h

variable (hc : ∀ k, q k = 1 → ∀ g, k * g = g * k)

include hc

private theorem alternating_kernel_right (k : J) (hk : q k = 1) (g h : J) :
    alternating B k (g * h) = alternating B k g + alternating B k h :=
  alternating_mul B k g h (hc k hk g) (hc k hk h)
    (kernel_vanish q f B hn hB k hk g h).2.2
    (kernel_vanish q f B hn hB k hk g h).2.1
    (kernel_vanish q f B hn hB k hk g h).1

private theorem alternating_kernel_left (k l : J) (hk : q k = 1) (hl : q l = 1)
    (g : J) : alternating B (k * l) g = alternating B k g + alternating B l g := by
  have h := alternating_mul B g k l (hc k hk g).symm (hc l hl g).symm
    (kernel_vanish q f B hn hB k hk l g).1
    (kernel_vanish q f B hn hB k hk g l).1
    (kernel_vanish q f B hn hB k hk g l).2.1
  dsimp only [alternating] at h ⊢
  linear_combination (norm := abel) -h

variable (ht : ∀ k, q k = 1 → k * k = 1)

include ht

private theorem alternating_two (k : J) (hk : q k = 1) (g : J) :
    alternating B k g + alternating B k g = 0 := by
  have h := alternating_kernel_left q f B hn hB hc k k hk hk g
  rw [ht k hk] at h
  have hb := boundary_balance q f B hn hB g
  dsimp only [alternating] at h ⊢
  linear_combination (norm := abel) -h - hb

/-- The alternating part at a kernel fourth power descends to a binary character.
Both additivity identities and the vanishing on the kernel are derived from `dB`. -/
theorem central_character (hq : Function.Surjective q) (x : J) (hx : q (x ^ 4) = 1) :
    ∃ χ : D →* Multiplicative M, (∀ d, χ d ^ 2 = 1) ∧
      ∀ g, χ (q g) = Multiplicative.ofAdd (alternating B (x ^ 4) g) := by
  let F : J →* Multiplicative M := {
    toFun := fun g => Multiplicative.ofAdd (alternating B (x ^ 4) g)
    map_one' := by
      change Multiplicative.ofAdd (B 1 (x ^ 4) - B (x ^ 4) 1) = 1
      rw [boundary_balance q f B hn hB, sub_self]
      rfl
    map_mul' := by
      intro g h
      change Multiplicative.ofAdd (alternating B (x ^ 4) (g * h)) =
        Multiplicative.ofAdd (alternating B (x ^ 4) g + alternating B (x ^ 4) h)
      rw [alternating_kernel_right q f B hn hB hc _ hx] }
  have hker : q.ker ≤ F.ker := by
    intro l hl
    have hl' : q l = 1 := hl
    have hp : alternating B l (x ^ 4) = 0 := by
      have h4 : x ^ 4 = (x * x) * (x * x) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [h4, alternating_kernel_right q f B hn hB hc l hl',
        alternating_kernel_right q f B hn hB hc l hl' x x,
        alternating_two q f B hn hB hc ht l hl' x, zero_add]
    have hz : alternating B (x ^ 4) l = 0 := by
      dsimp only [alternating] at hp ⊢
      linear_combination (norm := abel) -hp
    change Multiplicative.ofAdd (alternating B (x ^ 4) l) = 1
    rw [hz]
    rfl
  let χ := q.liftOfSurjective hq ⟨F, hker⟩
  have hχ (g : J) : χ (q g) = Multiplicative.ofAdd (alternating B (x ^ 4) g) :=
    q.liftOfRightInverse_comp_apply (Function.surjInv hq)
      (Function.rightInverse_surjInv hq) ⟨F, hker⟩ g
  refine ⟨χ, ?_, hχ⟩
  intro d
  obtain ⟨g, rfl⟩ := hq d
  rw [hχ, pow_two]
  change Multiplicative.ofAdd
    (alternating B (x ^ 4) g + alternating B (x ^ 4) g) = Multiplicative.ofAdd 0
  rw [alternating_two q f B hn hB hc ht _ hx]

omit hc ht in
private theorem cyclic_evaluation_alternating (x : J) (n : ℕ) :
    cyclicEvaluation f (q x) n = alternating B (x ^ n) x := by
  have he : cyclicEvaluation f (q x) n =
      ∑ j ∈ Finset.range n, coboundary B x (x ^ j) x := by
    apply Finset.sum_congr rfl
    intro j _
    simpa only [map_pow] using (hB x (x ^ j) x).symm
  rw [he, bar_sum_coboundary, boundary_balance q f B hn hB, add_sub_cancel_right]

/-- Central inflation forces equality of the two order-four cyclic evaluations.
The quotient and its cover may both be nonabelian; `f` need not be a cocycle. -/
theorem cyclic_evaluation_eq (hq : Function.Surjective q) (x y : J)
    (hx : q (x ^ 4) = 1) (hxy : x ^ 4 = y ^ 4)
    (hs : SameBinaryValue (M := M) (q x) (q y)) :
    cyclicEvaluation f (q x) 4 = cyclicEvaluation f (q y) 4 := by
  obtain ⟨χ, hχtwo, hχ⟩ := central_character q f B hn hB hc ht hq x hx
  have h := hs χ hχtwo
  rw [hχ x, hχ y] at h
  have he := congrArg Multiplicative.toAdd h
  rw [cyclic_evaluation_alternating q f B hn hB,
    cyclic_evaluation_alternating q f B hn hB, ← hxy]
  exact he

end Trivialization

open CategoryTheory groupCohomology

/-- Unequal cyclic evaluations detect a nonzero inflated class in Mathlib's
actual third cohomology, for any normalized cocycle and binary-equivalent lifts. -/
theorem inflated_class_ne_zero (q : J →* D) (hq : Function.Surjective q)
    (hc : ∀ k, q k = 1 → ∀ g, k * g = g * k)
    (ht : ∀ k, q k = 1 → k * k = 1)
    (z : cocycles (Rep.trivial ℤ D M) 3)
    (hn : IsNormalized (fun a b c => iCocycles (Rep.trivial ℤ D M) 3 z ![a, b, c]))
    (x y : J) (hx : q (x ^ 4) = 1) (hxy : x ^ 4 = y ^ 4)
    (hs : SameBinaryValue (M := M) (q x) (q y))
    (hne : cyclicEvaluation (fun a b c => iCocycles (Rep.trivial ℤ D M) 3 z ![a, b, c])
        (q x) 4 ≠
      cyclicEvaluation (fun a b c => iCocycles (Rep.trivial ℤ D M) 3 z ![a, b, c])
        (q y) 4) :
    groupCohomology.map q (𝟙 (Rep.trivial ℤ J M)) 3
      (π (Rep.trivial ℤ D M) 3 z) ≠ 0 := by
  intro hz
  let A := Rep.trivial ℤ D M
  let C := Rep.trivial ℤ J M
  let raw := iCocycles A 3 z
  let f := fun a b c => raw ![a, b, c]
  let w := cocyclesMap q (𝟙 C) 3 z
  have hp := ConcreteCategory.congr_hom (groupCohomology.π_map q (𝟙 C) 3) z
  change groupCohomology.map q (𝟙 C) 3 (π A 3 z) = π C 3 w at hp
  have hw : π C 3 w = 0 := hp.symm.trans hz
  let K := inhomogeneousCochains C
  let S := K.sc 3
  have hπ := ConcreteCategory.congr_hom S.homology_π_ι w
  change S.homologyι (S.homologyπ w) = S.pOpcycles (S.iCycles w) at hπ
  change S.homologyπ w = 0 at hw
  rw [hw, map_zero] at hπ
  obtain ⟨β, hβ⟩ := (S.moduleCat_pOpcycles_eq_zero_iff (S.iCycles w)).mp hπ.symm
  let β' := (K.xPrevIso (i := 2) (j := 3) rfl).hom β
  have hprev : (ComplexShape.up ℕ).prev 3 = 2 :=
    (ComplexShape.up ℕ).prev_eq' (show (2 : ℕ) + 1 = 3 from rfl)
  have hd : (K.xPrevIso (i := 2) (j := 3) rfl).hom ≫ K.d 2 3 = S.f := by
    exact K.eqToHom_comp_d (by rw [hprev]; rfl) rfl
  have hdβ := ConcreteCategory.congr_hom hd β
  change inhomogeneousCochains.d C 2 β' = S.f β at hdβ
  have hβ' : S.f β = S.iCycles w := hβ
  have hboundary : inhomogeneousCochains.d C 2 β' = iCocycles C 3 w :=
    hdβ.trans hβ'
  have hm := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap q (𝟙 C)) 3) z
  change iCocycles C 3 w = (cochainsMap q (𝟙 C)).f 3 raw at hm
  have hcomp := ConcreteCategory.congr_hom (groupCohomology.comp_d₂₃_eq C) β'
  change d₂₃ C ((cochainsIso₂ C).hom β') =
    (cochainsIso₃ C).hom (inhomogeneousCochains.d C 2 β') at hcomp
  rw [hboundary, hm] at hcomp
  let B := fun a b => (cochainsIso₂ C).hom β' (a, b)
  have hB (a b c : J) : coboundary B a b c = f (q a) (q b) (q c) := by
    have he := congrFun hcomp (a, b, c)
    change coboundary B a b c = raw (q ∘ ![a, b, c]) at he
    have heq : q ∘ ![a, b, c] = ![q a, q b, q c] := by
      ext i
      fin_cases i <;> rfl
    rw [heq] at he
    exact he
  exact hne (cyclic_evaluation_eq q f B hn hB hc ht hq x y hx hxy hs)

#print axioms bar_sum_coboundary
#print axioms central_character
#print axioms cyclic_evaluation_eq
#print axioms inflated_class_ne_zero

end D5.S3.HomologicalAlgebra.CentralInflationObstruction
