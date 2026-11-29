/- GID: D5/S3/Quantum/AURICOmega/CoordinateInterchangeKernel
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/CoordinateInterchangeKernel
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Reduce the attainable overlap and order discrepancy of bi-invariant group kernels to fixed coordinate-interchange probes. -/

import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE
import OmegaBuild.Commands

compile_only_with_mathlib

/-!
# Fixed coordinate-interchange kernels

For normalized nonnegative symmetric bi-invariant Gram kernels, the order discrepancy
between gh and hg is preserved by a passage to two conjugate families, each internally
commutative. Cyclicity of the central reading provides the finite Gram identity.
Averaging the two directions and extending by zero
across the interchange coset preserves finite Gram positivity and gives zero contrast
simultaneously for every first-coordinate probe.

The integer carrier works for any source group. At each modulus n, the fixed probes
give exactly the pairs attainable with g raised to n equal to the identity, and exactly
the pairs attainable with orderOf g = n. Strict separation is a separate condition.
-/

namespace D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel

open scoped BigOperators

universe u v

/-- Nonnegative quadratic forms on every finite indexed list, allowing repetitions. -/
def FinitePSD {X : Type*} (K : X → X → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * K (x i) (x j) * c j

/-- Every real entry is the image of a rational number. -/
def RationalEntries {X : Type*} (K : X → X → ℝ) : Prop :=
  ∀ a b, ∃ r : ℚ, K a b = (r : ℝ)

/-- A normalized nonnegative symmetric bi-invariant real kernel with finite Gram positivity. -/
structure IsKernel {G : Type*} [Group G] (K : G → G → ℝ) : Prop where
  normalized : ∀ x, K x x = 1
  nonneg : ∀ x y, 0 ≤ K x y
  symmetric : ∀ x y, K y x = K x y
  left : ∀ z x y, K (z * x) (z * y) = K x y
  right : ∀ z x y, K (x * z) (y * z) = K x y
  psd : FinitePSD K

def kernelOf {G : Type*} [Group G] (f : G → ℝ) (x y : G) : ℝ := f (x⁻¹ * y)

def overlap {G : Type*} [Group G] (K : G → G → ℝ) (g : G) : ℝ := K 1 g
def contrast {G : Type*} [Group G] (K : G → G → ℝ) (g h : G) : ℝ := K 1 h - K g h
def discrepancy {G : Type*} [Group G] (K : G → G → ℝ) (g h : G) : ℝ :=
  1 - K (g * h) (h * g)

section Reading

variable {G : Type*} [Group G] {K : G → G → ℝ}

private theorem reconstruct (hk : IsKernel K) (x y : G) : kernelOf (K 1) x y = K x y := by
  simpa [kernelOf] using hk.left x⁻¹ x y

private theorem reading_inv (hk : IsKernel K) (x : G) : K 1 x⁻¹ = K 1 x := by
  simpa [kernelOf] using (reconstruct hk x 1).trans (hk.symmetric 1 x)

private theorem reading_conj (hk : IsKernel K) (a x : G) : K 1 (a⁻¹ * x * a) = K 1 x := by
  simpa [mul_assoc] using (hk.left a⁻¹ (1 * a) (x * a)).trans (hk.right a 1 x)

private theorem reading_cycle (hk : IsKernel K) (a b : G) : K 1 (a * b) = K 1 (b * a) := by
  simpa [mul_assoc] using (reading_conj hk a (a * b)).symm

private theorem kernelOf_isKernel {f : G → ℝ} (hOne : f 1 = 1) (hNonneg : ∀ a, 0 ≤ f a)
    (hInv : ∀ a, f a⁻¹ = f a) (hConj : ∀ a x, f (a⁻¹ * x * a) = f x)
    (hPSD : FinitePSD (kernelOf f)) : IsKernel (kernelOf f) where
  normalized := by simp [kernelOf, hOne]
  nonneg := fun x y ↦ hNonneg _
  symmetric := by
    intro x y
    simpa [kernelOf] using hInv (x⁻¹ * y)
  left := by simp [kernelOf, mul_assoc]
  right := by
    intro z x y
    simpa [kernelOf, mul_assoc] using hConj z (x⁻¹ * y)
  psd := hPSD

end Reading

section Lattice

variable {A G : Type*} [CommGroup A] [Group G]

def profile (K : G → G → ℝ) (u v : A →* G) (p : A × A) : ℝ :=
  K 1 (u p.1 * v p.2)

private theorem profile_gram {K : G → G → ℝ} (hk : IsKernel K)
    (u v : A →* G) (p r : A × A) :
    kernelOf (profile K u v) p r = K (u p.1 * v p.2) (u r.1 * v r.2) := by
  rw [← reconstruct hk (u p.1 * v p.2) (u r.1 * v r.2)]
  simp only [kernelOf, profile, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv,
    map_mul, map_inv, mul_inv_rev]
  calc
    K 1 ((u p.1)⁻¹ * u r.1 * ((v p.2)⁻¹ * v r.2)) =
        K 1 ((u p.1)⁻¹ * u r.1 * (v r.2 * (v p.2)⁻¹)) := by
      have hComm := congrArg v (mul_comm p.2⁻¹ r.2)
      simp only [map_mul, map_inv] at hComm
      rw [hComm]
    _ = K 1 ((v p.2)⁻¹ * (u p.1)⁻¹ * (u r.1 * v r.2)) := by
      calc
        _ = K 1 (((u p.1)⁻¹ * u r.1 * v r.2) * (v p.2)⁻¹) := by simp [mul_assoc]
        _ = K 1 ((v p.2)⁻¹ * ((u p.1)⁻¹ * u r.1 * v r.2)) := reading_cycle hk _ _
        _ = _ := by simp [mul_assoc]

noncomputable def average (P : A × A → ℝ) (p : A × A) : ℝ := (P p + P p.swap) / 2

omit [CommGroup A] in
private theorem average_swap (P : A × A → ℝ) (p : A × A) : average P p.swap = average P p := by
  simp [average, add_comm]

private theorem average_psd {P : A × A → ℝ} (hp : FinitePSD (kernelOf P)) :
    FinitePSD (kernelOf (average P)) := by
  intro n x c
  have hFirst := hp n x c
  have hSecond := hp n (fun i ↦ (x i).swap) c
  calc
    _ = ((∑ i, ∑ j, c i * kernelOf P (x i) (x j) * c j) +
        (∑ i, ∑ j, c i * kernelOf P (x i).swap (x j).swap * c j)) / 2 := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change c i * ((P ((x i)⁻¹ * x j) + P ((x i).swap⁻¹ * (x j).swap)) / 2) * c j = _
      unfold kernelOf
      ring
    _ ≥ 0 := div_nonneg (add_nonneg hFirst hSecond) (by norm_num)

end Lattice

section Semidirect

variable {A B : Type*} [CommGroup A] [Group B] {φ : B →* MulAut A}

noncomputable def zeroExtend (H : A → ℝ) (x : A ⋊[φ] B) : ℝ := by
  classical
  exact if x.right = 1 then H x.left else 0

private theorem zeroExtend_of_eq {H : A → ℝ} {x : A ⋊[φ] B} (hx : x.right = 1) :
    zeroExtend H x = H x.left := by simp [zeroExtend, hx]

private theorem zeroExtend_of_ne {H : A → ℝ} {x : A ⋊[φ] B} (hx : x.right ≠ 1) :
    zeroExtend H x = 0 := by simp [zeroExtend, hx]

private theorem zeroExtend_conj {H : A → ℝ} (hAction : ∀ b a, H (φ b a) = H a)
    (z x : A ⋊[φ] B) : zeroExtend H (z⁻¹ * x * z) = zeroExtend H x := by
  have hRight : (z⁻¹ * x * z).right = 1 ↔ x.right = 1 := by
    simpa only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, inv_inv] using
      (conj_eq_one_iff (a := z.right⁻¹) (b := x.right))
  by_cases hx : x.right = 1
  · rw [zeroExtend_of_eq (hRight.mpr hx), zeroExtend_of_eq hx]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.mul_right, SemidirectProduct.inv_right, hx, mul_one]
    rw [← map_mul, ← map_mul, mul_comm z.left⁻¹ x.left, mul_assoc, inv_mul_cancel, mul_one,
      hAction]
  · rw [zeroExtend_of_ne (mt hRight.mp hx), zeroExtend_of_ne hx]

private theorem zeroExtend_gram [DecidableEq B] {H : A → ℝ} (hAction : ∀ b a, H (φ b a) = H a)
    (x y : A ⋊[φ] B) :
    kernelOf (zeroExtend H) x y = if x.right = y.right then kernelOf H x.left y.left else 0 := by
  classical
  have hRight : (x⁻¹ * y).right = 1 ↔ x.right = y.right := by simp [inv_mul_eq_one]
  unfold kernelOf
  by_cases hxy : x.right = y.right
  · rw [ite_eq_left hxy, zeroExtend_of_eq (hRight.mpr hxy)]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.inv_left,
      SemidirectProduct.inv_right, ← map_mul, hAction]
  · rw [ite_eq_right hxy, zeroExtend_of_ne (mt hRight.mp hxy)]

private theorem zeroExtend_psd [Fintype B] {H : A → ℝ} (hAction : ∀ b a, H (φ b a) = H a)
    (hPSD : FinitePSD (kernelOf H)) : FinitePSD (kernelOf (zeroExtend (φ := φ) H)) := by
  classical
  intro n x c
  let masked (b : B) (i : Fin n) := if (x i).right = b then c i else 0
  have hTerm (i j : Fin n) : c i * kernelOf (zeroExtend H) (x i) (x j) * c j =
      ∑ b : B, masked b i * kernelOf H (x i).left (x j).left * masked b j := by
    rw [zeroExtend_gram hAction]
    have hMask (b : B) : masked b i * kernelOf H (x i).left (x j).left * masked b j =
        if (x i).right = b then c i * kernelOf H (x i).left (x j).left * masked b j else 0 := by
      by_cases hi : (x i).right = b <;> simp [masked, hi]
    simp only [hMask, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hij : (x i).right = (x j).right
    · simp [masked, hij]
    · simp [masked, hij, Ne.symm hij]
  calc
    _ = ∑ i, ∑ b : B, ∑ j, masked b i * kernelOf H (x i).left (x j).left * masked b j := by
      simp only [hTerm]
      exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_comm)
    _ = ∑ b : B, ∑ i, ∑ j, masked b i * kernelOf H (x i).left (x j).left * masked b j :=
      Finset.sum_comm
    _ ≥ 0 := Finset.sum_nonneg (fun b _ ↦ hPSD n (fun i ↦ (x i).left) (masked b))

private theorem zeroExtend_isKernel [Fintype B] {H : A → ℝ} (hOne : H 1 = 1)
    (hNonneg : ∀ x, 0 ≤ H x) (hInv : ∀ x, H x⁻¹ = H x)
    (hAction : ∀ b a, H (φ b a) = H a) (hPSD : FinitePSD (kernelOf H)) :
    IsKernel (kernelOf (zeroExtend (φ := φ) H)) := by
  apply kernelOf_isKernel
  · rw [zeroExtend_of_eq (SemidirectProduct.one_right), SemidirectProduct.one_left, hOne]
  · intro x
    by_cases hx : x.right = 1
    · rw [zeroExtend_of_eq hx]
      exact hNonneg _
    · rw [zeroExtend_of_ne hx]
  · intro x
    have hRight : x⁻¹.right = 1 ↔ x.right = 1 := by simp
    by_cases hx : x.right = 1
    · rw [zeroExtend_of_eq (hRight.mpr hx), zeroExtend_of_eq hx,
        SemidirectProduct.inv_left, hAction, hInv]
    · rw [zeroExtend_of_ne (mt hRight.mp hx), zeroExtend_of_ne hx]
  · exact zeroExtend_conj hAction
  · exact zeroExtend_psd hAction hPSD

end Semidirect

section Swap

variable (A : Type*) [CommGroup A]

abbrev C₂ := Multiplicative (ZMod 2)

private instance : Fintype C₂ := Fintype.ofEquiv (Fin 2) (Equiv.refl _)

def odd : C₂ := Multiplicative.ofAdd (1 : ZMod 2)

private theorem odd_ne_one : odd ≠ 1 := by decide

private theorem odd_mul_odd : odd * odd = 1 := by decide

private theorem odd_inv : odd⁻¹ = odd := by decide

private theorem parity_cases (b : C₂) : b = 1 ∨ b = odd := by
  have h (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> decide
  exact h b.toAdd

/-- The nonidentity parity acts by transposing the two coordinates. -/
def swapAction : C₂ →* MulAut (A × A) where
  toFun b := if b = 1 then 1 else MulEquiv.prodComm
  map_one' := by simp
  map_mul' a b := by
    rcases parity_cases a with rfl | rfl <;> rcases parity_cases b with rfl | rfl
    · simp
    · simp
    · simp
    · rw [odd_mul_odd]
      simp only [ite_true, odd_ne_one, ite_false]
      ext p <;> rfl

@[simp] private theorem swapAction_odd (p : A × A) : swapAction A odd p = p.swap := by
  change (if odd = 1 then (1 : MulAut (A × A)) else MulEquiv.prodComm) p = p.swap
  rw [ite_eq_right odd_ne_one]
  rfl

abbrev SwapGroup := (A × A) ⋊[swapAction A] C₂

variable {A}

def first (e : A) : SwapGroup A := SemidirectProduct.inl (e, 1)
def flip : SwapGroup A := SemidirectProduct.inr odd

variable {G : Type*} [Group G]

def conjugate (h : G) (u : A →* G) : A →* G := (MulAut.conj h⁻¹).toMonoidHom.comp u

@[simp] private theorem conjugate_apply (h : G) (u : A →* G) (a : A) :
    conjugate h u a = h⁻¹ * u a * h := by
  simp [conjugate]

/-- Pull back to the two conjugate directions, average their orders, and extend by zero. -/
noncomputable def transfer (K : G → G → ℝ) (u : A →* G) (h : G) :
    SwapGroup A → SwapGroup A → ℝ :=
  kernelOf (zeroExtend (average (profile K u (conjugate h u))))

private theorem transfer_isKernel {K : G → G → ℝ} (hk : IsKernel K) (u : A →* G) (h : G) :
    IsKernel (transfer K u h) := by
  have hInv (p : A × A) : profile K u (conjugate h u) p⁻¹ =
      profile K u (conjugate h u) p := by
    calc
      _ = K (u p.1 * conjugate h u p.2) 1 := by
        simpa [kernelOf] using profile_gram hk u (conjugate h u) p 1
      _ = _ := hk.symmetric 1 _
  apply zeroExtend_isKernel
  · simp [average, profile, hk.normalized]
  · exact fun _ ↦ div_nonneg (add_nonneg (hk.nonneg _ _) (hk.nonneg _ _)) (by norm_num)
  · intro p
    simp only [average, Prod.swap_inv, hInv]
  · intro b a
    rcases parity_cases b with rfl | rfl
    · simp
    · rw [swapAction_odd, average_swap]
  · apply average_psd
    intro n x c
    simpa only [profile_gram hk] using hk.psd n (fun i ↦ u (x i).1 * conjugate h u (x i).2) c

private theorem transfer_rational {K : G → G → ℝ} (hk : RationalEntries K) (u : A →* G) (h : G) :
    RationalEntries (transfer K u h) := by
  intro x y
  unfold transfer kernelOf
  by_cases hxy : (x⁻¹ * y).right = 1
  · rw [zeroExtend_of_eq hxy]
    obtain ⟨r, hr⟩ := hk 1 (u (x⁻¹ * y).left.1 * conjugate h u (x⁻¹ * y).left.2)
    obtain ⟨s, hs⟩ := hk 1 (u (x⁻¹ * y).left.2 * conjugate h u (x⁻¹ * y).left.1)
    refine ⟨(r + s) / 2, ?_⟩
    simp only [average, profile, Prod.fst_swap, Prod.snd_swap, hr, hs]
    push_cast
    rfl
  · exact ⟨0, by rw [zeroExtend_of_ne hxy, Rat.cast_zero]⟩

private theorem transfer_readings {K : G → G → ℝ} (hk : IsKernel K)
    (u : A →* G) (e : A) (h : G) :
    overlap (transfer K u h) (first e) = overlap K (u e) ∧
      contrast (transfer K u h) (first e) flip = 0 ∧
      discrepancy (transfer K u h) (first e) flip = discrepancy K (u e) h := by
  let H := average (profile K u (conjugate h u))
  have he : (first e : SwapGroup A).right = 1 := rfl
  have hf : (flip : SwapGroup A).right = odd := rfl
  have hConj : (flip : SwapGroup A)⁻¹ * first e * flip = SemidirectProduct.inl (1, e) := by
    have hSwap := (SemidirectProduct.inl_aut (φ := swapAction A) odd (e, 1)).symm
    rw [swapAction_odd, odd_inv] at hSwap
    simpa only [first, flip, ← map_inv, odd_inv, Prod.swap_prod_mk] using hSwap
  have hDiff : ((first e * flip)⁻¹ * (flip * first e) : SwapGroup A) =
      SemidirectProduct.inl (e, e⁻¹) := by
    rw [show ((first e * flip)⁻¹ * (flip * first e) : SwapGroup A) =
        ((flip : SwapGroup A)⁻¹ * (first e) * flip)⁻¹ * (first e) by group,
      hConj, ← map_inv, first, ← map_mul]
    simp [Prod.mul_def]
  have hEven (p : A × A) : zeroExtend H (SemidirectProduct.inl p : SwapGroup A) = H p :=
    zeroExtend_of_eq rfl
  have hMixed : K 1 ((u e)⁻¹ * conjugate h u e) = K (u e * h) (h * u e) := by
    have hLeft := hk.left h (u e) (conjugate h u e)
    calc
      _ = K (u e) (conjugate h u e) := reconstruct hk _ _
      _ = K (u e * h) (h * u e) := by
        rw [← hk.symmetric (u e * h) (h * u e)]
        simpa [mul_assoc] using hLeft.symm
  have hFirst : H (e, 1) = K 1 (u e) := by
    simp [H, average, profile, reading_conj hk]
  have hCross : H (e, e⁻¹) = K 1 ((u e)⁻¹ * conjugate h u e) := by
    have hInv := reading_inv hk ((u e)⁻¹ * conjugate h u e)
    simp only [mul_inv_rev, inv_inv] at hInv
    have hCycle := reading_cycle hk (u e) (conjugate h u e)⁻¹
    simp only [H, average, profile, Prod.swap_prod_mk, map_inv, hCycle, hInv]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simpa [overlap, transfer, kernelOf, first] using (hEven (e, 1)).trans hFirst
  · simp only [contrast, transfer, kernelOf, inv_one, one_mul]
    rw [zeroExtend_of_ne (hf ▸ odd_ne_one),
      zeroExtend_of_ne (x := (first e)⁻¹ * flip) (by simpa [he, hf] using odd_ne_one),
      sub_self]
  · change 1 - zeroExtend H ((first e * flip)⁻¹ * (flip * first e)) = _
    rw [hDiff, hEven, hCross, hMixed]
    rfl

end Swap

/-- A single kernel on the interchange group realizes the overlap and order discrepancy
of every probe in the image of the commutative group, at zero contrast with the flip.
The construction preserves rational entries. -/
theorem simultaneous_reduction {A : Type u} [CommGroup A] {G : Type v} [Group G]
    {K : G → G → ℝ} (hk : IsKernel K) (f : A →* G) (h : G) :
    ∃ L : SwapGroup A → SwapGroup A → ℝ, IsKernel L ∧
      (RationalEntries K → RationalEntries L) ∧
      (∀ e : A, overlap L (first e) = overlap K (f e) ∧ contrast L (first e) flip = 0) ∧
      (fun e : A ↦ discrepancy L (first e) flip) = (fun e : A ↦ discrepancy K (f e) h) := by
  refine ⟨transfer K f h, transfer_isKernel hk f h, fun hr ↦ transfer_rational hr f h, ?_, ?_⟩
  · intro e
    obtain ⟨ht, hd, _⟩ := transfer_readings hk f e h
    exact ⟨ht, hd⟩
  · funext e
    exact (transfer_readings hk f e h).2.2

abbrev Cyclic (n : ℕ) := Multiplicative (ZMod n)
abbrev Wn (n : ℕ) := SwapGroup (Cyclic n)
abbrev W := Wn 0

noncomputable def powerMod {G : Type*} [Group G] (g : G) (n : ℕ) (hn : g ^ n = 1) :
    Cyclic n →* G :=
  (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    change g ^ (n : ℤ) = 1
    simpa using hn⟩).toMultiplicativeLeft

private theorem powerMod_intCast {G : Type*} [Group G] (g : G) (n : ℕ) (hn : g ^ n = 1)
    (i : ℤ) : powerMod g n hn (Multiplicative.ofAdd (i : ZMod n)) = g ^ i := by
  change Additive.toMul (ZMod.lift n _ (i : ZMod n)) = g ^ i
  rw [ZMod.lift_coe]
  rfl

private theorem powerMod_one {G : Type*} [Group G] (g : G) (n : ℕ) (hn : g ^ n = 1) :
    powerMod g n hn (Multiplicative.ofAdd (1 : ZMod n)) = g := by
  simpa only [Int.cast_one, zpow_one] using powerMod_intCast g n hn 1

/-- All overlap and order-discrepancy pairs transfer to the fixed interchange group.
For positive n the source order divides n. At n = 0 the order condition is automatic
and ZMod 0 is the integer group. The target contrast vanishes and rational entries persist. -/
theorem fixed_cyclic_reduction {G : Type*} [Group G] {K : G → G → ℝ} (hk : IsKernel K)
    (g h : G) (n : ℕ) (hn : g ^ n = 1) :
    ∃ L : Wn n → Wn n → ℝ, IsKernel L ∧ (RationalEntries K → RationalEntries L) ∧
      overlap L (first (Multiplicative.ofAdd (1 : ZMod n))) = overlap K g ∧
      contrast L (first (Multiplicative.ofAdd (1 : ZMod n))) flip = 0 ∧
      discrepancy L (first (Multiplicative.ofAdd (1 : ZMod n))) flip = discrepancy K g h := by
  obtain ⟨L, hL, hRat, hProbes, hDiscrepancy⟩ := simultaneous_reduction hk (powerMod g n hn) h
  let e := Multiplicative.ofAdd (1 : ZMod n)
  obtain ⟨ht, hd⟩ := hProbes e
  refine ⟨L, hL, hRat, ?_, hd, ?_⟩
  · simpa only [e, powerMod_one] using ht
  · simpa only [e, powerMod_one] using congrFun hDiscrepancy e

private theorem fixed_group_reduction {G : Type*} [Group G] {K : G → G → ℝ} (hk : IsKernel K)
    (g h : G) :
    let e := Multiplicative.ofAdd (1 : ZMod 0)
    ∃ L : W → W → ℝ, IsKernel L ∧ (RationalEntries K → RationalEntries L) ∧
      overlap L (first e) = overlap K g ∧ contrast L (first e) flip = 0 ∧
      discrepancy L (first e) flip = discrepancy K g h :=
  fixed_cyclic_reduction hk g h 0 (pow_zero g)

def Attainable (t J : ℝ) : Prop :=
  ∃ (G : Type u) (_ : Group G) (K : G → G → ℝ) (g h : G),
    IsKernel K ∧ overlap K g = t ∧ discrepancy K g h = J

private theorem isKernel_ulift {G : Type v} [Group G] {K : G → G → ℝ} (hk : IsKernel K) :
    IsKernel (fun x y : ULift.{u} G ↦ K x.down y.down) where
  normalized := fun x ↦ hk.normalized x.down
  nonneg := fun x y ↦ hk.nonneg x.down y.down
  symmetric := fun x y ↦ hk.symmetric x.down y.down
  left := fun z x y ↦ hk.left z.down x.down y.down
  right := fun z x y ↦ hk.right z.down x.down y.down
  psd := fun n x c ↦ hk.psd n (fun i ↦ (x i).down) c

/-- In every universe the entire real overlap and discrepancy projection is the
zero-contrast slice of the fixed integer coordinate-interchange group. -/
theorem attainable_iff_fixed (t J : ℝ) :
    Attainable.{u} t J ↔ ∃ L : W → W → ℝ, IsKernel L ∧
      overlap L (first (Multiplicative.ofAdd (1 : ZMod 0))) = t ∧
      contrast L (first (Multiplicative.ofAdd (1 : ZMod 0))) flip = 0 ∧
      discrepancy L (first (Multiplicative.ofAdd (1 : ZMod 0))) flip = J := by
  constructor
  · rintro ⟨G, inst, K, g, h, hk, ht, hJ⟩
    obtain ⟨L, hL, _, hLt, hLd, hLJ⟩ := fixed_group_reduction hk g h
    exact ⟨L, hL, hLt.trans ht, hLd, hLJ.trans hJ⟩
  · rintro ⟨L, hL, hLt, _, hLJ⟩
    exact ⟨ULift.{u} W, inferInstance, fun x y ↦ L x.down y.down,
      ULift.up (first (Multiplicative.ofAdd (1 : ZMod 0))), ULift.up flip,
      isKernel_ulift hL, hLt, hLJ⟩

/-- At positive moduli the fixed interchange carrier is finite. -/
instance (n : ℕ) [NeZero n] : Finite (Wn n) :=
  Finite.of_injective (fun x : Wn n ↦ (x.left, x.right))
    (fun _ _ h ↦ SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem first_unit_order (n : ℕ) :
    orderOf (first (Multiplicative.ofAdd (1 : ZMod n))) = n := by
  let e := Multiplicative.ofAdd (1 : ZMod n)
  let coordinate := MonoidHom.inl (Cyclic n) (Cyclic n)
  have hinj : Function.Injective coordinate := fun _ _ h ↦ congrArg Prod.fst h
  change orderOf (SemidirectProduct.inl (φ := swapAction (Cyclic n)) (coordinate e)) = n
  rw [orderOf_injective _ SemidirectProduct.inl_injective, orderOf_injective _ hinj]
  exact ZMod.addOrderOf_one n

private theorem lifted_first_unit_order (n : ℕ) :
    orderOf (ULift.up (first (Multiplicative.ofAdd (1 : ZMod n))) : ULift.{u} (Wn n)) = n := by
  let e : Wn n ≃* ULift.{u} (Wn n) := MulEquiv.ulift.symm
  change orderOf (e (first (Multiplicative.ofAdd (1 : ZMod n)))) = n
  rw [e.orderOf_eq, first_unit_order]

/-- In every source universe, the power-constrained and exact-order projections
both coincide with the zero-contrast slice on the fixed modular carrier. The reverse
witness uses its first-coordinate unit step, whose Mathlib order is n even at n = 0. -/
theorem attainable_cyclic_tfae (n : ℕ) (t J : ℝ) :
    List.TFAE [
      ∃ (G : Type u) (_ : Group G) (K : G → G → ℝ) (g h : G),
        IsKernel K ∧ g ^ n = 1 ∧ overlap K g = t ∧ discrepancy K g h = J,
      ∃ (G : Type u) (_ : Group G) (K : G → G → ℝ) (g h : G),
        IsKernel K ∧ orderOf g = n ∧ overlap K g = t ∧ discrepancy K g h = J,
      ∃ L : Wn n → Wn n → ℝ, IsKernel L ∧
        overlap L (first (Multiplicative.ofAdd (1 : ZMod n))) = t ∧
        contrast L (first (Multiplicative.ofAdd (1 : ZMod n))) flip = 0 ∧
        discrepancy L (first (Multiplicative.ofAdd (1 : ZMod n))) flip = J] := by
  tfae_have 1 → 3 := by
    rintro ⟨G, inst, K, g, h, hk, hn, ht, hJ⟩
    obtain ⟨L, hL, _, hLt, hLd, hLJ⟩ := fixed_cyclic_reduction hk g h n hn
    exact ⟨L, hL, hLt.trans ht, hLd, hLJ.trans hJ⟩
  tfae_have 3 → 2 := by
    rintro ⟨L, hL, ht, _, hJ⟩
    exact ⟨ULift.{u} (Wn n), inferInstance, fun x y ↦ L x.down y.down,
      ULift.up (first (Multiplicative.ofAdd (1 : ZMod n))), ULift.up flip,
      isKernel_ulift hL, lifted_first_unit_order n, ht, hJ⟩
  tfae_have 2 → 1 := by
    rintro ⟨G, inst, K, g, h, hk, hn, ht, hJ⟩
    exact ⟨G, inst, K, g, h, hk, hn ▸ pow_orderOf_eq_one g, ht, hJ⟩
  tfae_finish

end D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
