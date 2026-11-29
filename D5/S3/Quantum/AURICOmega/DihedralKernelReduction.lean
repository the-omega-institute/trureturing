/- GID: D5/S3/Quantum/AURICOmega/DihedralKernelReduction
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/DihedralKernelReduction
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Realize overlap and order discrepancy at fixed dihedral probes via a cyclic Gram pullback. -/

import D5.S3.Quantum.AURICOmega.CoordinateInterchangeKernel
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Linarith

/-!
# Fixed dihedral kernels

A zigzag in the cyclic lattice has a translation-invariant Gram pullback after
interchange and inversion identify the two odd-step displacements. A period of
the input probe gives twice that period for the pulled-back profile.
-/

namespace D5.S3.Quantum.AURICOmega.DihedralKernelReduction

open CoordinateInterchangeKernel
open scoped BigOperators

private def coord (n : ℕ) (i j : ℤ) : Cyclic n × Cyclic n :=
  (Multiplicative.ofAdd (i : ZMod n), Multiplicative.ofAdd (j : ZMod n))

private def path (n : ℕ) (k : ℤ) : Cyclic n × Cyclic n :=
  coord n ((k + 1) / 2) (-(k / 2))

private theorem path_even (n : ℕ) (k : ℤ) : path n (2*k) = coord n k (-k) := by
  unfold path
  congr 1 <;> omega

private theorem path_odd (n : ℕ) (k : ℤ) : path n (2*k+1) = coord n (k+1) (-k) := by
  unfold path
  congr 1 <;> omega

private theorem coord_diff (n : ℕ) (a b c d : ℤ) :
    (coord n a b)⁻¹ * coord n c d = coord n (c-a) (d-b) := by
  ext
  · change -(a : ZMod n) + c = ((c-a : ℤ) : ZMod n)
    push_cast
    ring
  · change -(b : ZMod n) + d = ((d-b : ℤ) : ZMod n)
    push_cast
    ring

private theorem coord_minus_swap (n : ℕ) (a b : ℤ) :
    (coord n a b).swap⁻¹ = coord n (-b) (-a) := by
  ext
  · change -(b : ZMod n) = ((-b : ℤ) : ZMod n)
    push_cast
    rfl
  · change -(a : ZMod n) = ((-a : ℤ) : ZMod n)
    push_cast
    rfl

private theorem path_diff (n : ℕ) (a b : ℤ) :
    (path n a)⁻¹ * path n b = path n (b-a) ∨
      (path n a)⁻¹ * path n b = (path n (b-a)).swap⁻¹ := by
  have ha : a = 2*(a/2) + a%2 := by omega
  have hb : b = 2*(b/2) + b%2 := by omega
  have pa : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have pb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases pa with h | h <;> rcases pb with h' | h'
  · left
    rw [show a = 2*(a/2) by omega, show b = 2*(b/2) by omega,
      show 2*(b/2)-2*(a/2) = 2*(b/2-a/2) by ring,
      path_even, path_even, path_even, coord_diff]
    congr 1
    all_goals ring
  · left
    rw [show a = 2*(a/2) by omega, show b = 2*(b/2)+1 by omega,
      show 2*(b/2)+1-2*(a/2) = 2*(b/2-a/2)+1 by ring,
      path_even, path_odd, path_odd, coord_diff]
    congr 1
    all_goals ring
  · right
    rw [show a = 2*(a/2)+1 by omega, show b = 2*(b/2) by omega,
      show 2*(b/2)-(2*(a/2)+1) = 2*(b/2-a/2-1)+1 by ring,
      path_odd, path_even, path_odd, coord_diff, coord_minus_swap]
    congr 1
    all_goals ring
  · left
    rw [show a = 2*(a/2)+1 by omega, show b = 2*(b/2)+1 by omega,
      show 2*(b/2)+1-(2*(a/2)+1) = 2*(b/2-a/2) by ring,
      path_odd, path_odd, path_even, coord_diff]
    congr 1
    all_goals ring

private theorem path_residue (n : ℕ) (a b : ℤ)
    (h : (a : ZMod (2*n)) = (b : ZMod (2*n))) : path n a = path n b := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (2*n)).mp h
  have hshift : b = a + 2*((n:ℤ)*k) := by push_cast at hk; linarith
  have h₁ : (b+1)/2 = (a+1)/2 + (n:ℤ)*k := by omega
  have h₂ : -(b/2) = -(a/2) - (n:ℤ)*k := by omega
  simp only [path, h₁, h₂, coord, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, sub_zero]

private noncomputable def representative {n : ℕ} (a : Cyclic n) : ℤ :=
  Classical.choose (ZMod.intCast_surjective a.toAdd)

private theorem representative_cast {n : ℕ} (a : Cyclic n) :
    ((representative a : ℤ) : ZMod n) = a.toAdd :=
  Classical.choose_spec (ZMod.intCast_surjective a.toAdd)

private noncomputable def compress {n : ℕ} (H : Cyclic n × Cyclic n → ℝ)
    (a : Cyclic (2*n)) : ℝ := H (path n (representative a))

private theorem compress_cast {n : ℕ} (H : Cyclic n × Cyclic n → ℝ) (i : ℤ) :
    compress H (Multiplicative.ofAdd (i : ZMod (2*n))) = H (path n i) := by
  apply congrArg H
  apply path_residue
  exact representative_cast _

private theorem compress_gram {n : ℕ} {H : Cyclic n × Cyclic n → ℝ}
    (hs : ∀ p, H p.swap = H p) (hi : ∀ p, H p⁻¹ = H p)
    (a b : Cyclic (2*n)) :
    kernelOf (compress H) a b =
      kernelOf H (path n (representative a)) (path n (representative b)) := by
  have h : (Multiplicative.ofAdd (((representative b - representative a : ℤ)) :
      ZMod (2*n)) : Cyclic (2*n)) = a⁻¹*b := by
    have hh : ((representative b - representative a : ℤ) : ZMod (2*n)) =
        -a.toAdd + b.toAdd := by
      rw [Int.cast_sub, representative_cast, representative_cast, sub_eq_add_neg, add_comm]
    exact congrArg Multiplicative.ofAdd hh
  rw [kernelOf, ← h, compress_cast, kernelOf]
  rcases path_diff n (representative a) (representative b) with hp | hp
  · rw [hp]
  · rw [hp, hi, hs]

private theorem compress_psd {n : ℕ} {H : Cyclic n × Cyclic n → ℝ}
    (hs : ∀ p, H p.swap = H p) (hi : ∀ p, H p⁻¹ = H p)
    (hp : FinitePSD (kernelOf H)) : FinitePSD (kernelOf (compress H)) := by
  intro m x c
  simpa only [compress_gram hs hi] using hp m (fun i => path n (representative (x i))) c

private theorem compress_inv {n : ℕ} {H : Cyclic n × Cyclic n → ℝ}
    (hs : ∀ p, H p.swap = H p) (hi : ∀ p, H p⁻¹ = H p)
    (a : Cyclic (2*n)) : compress H a⁻¹ = compress H a := by
  calc
    _ = kernelOf H (path n (representative a)) (path n (representative 1)) := by
      simpa [kernelOf] using compress_gram hs hi a 1
    _ = kernelOf H (path n (representative 1)) (path n (representative a)) := by
      simpa [kernelOf, mul_inv_rev] using (hi ((path n (representative 1))⁻¹ *
        path n (representative a)))
    _ = _ := by simpa [kernelOf] using (compress_gram hs hi 1 a).symm

private theorem flip_conj (n : ℕ) (p : Cyclic n × Cyclic n) :
    (CoordinateInterchangeKernel.flip : Wn n)⁻¹ * SemidirectProduct.inl p * CoordinateInterchangeKernel.flip = SemidirectProduct.inl p.swap := by
  have h := (SemidirectProduct.inl_aut (φ := swapAction (Cyclic n)) odd p).symm
  have hOdd : odd ≠ (1 : C₂) := by decide
  have hAction : swapAction (Cyclic n) odd p = p.swap := by
    change (if odd = 1 then (1 : MulAut (Cyclic n × Cyclic n)) else MulEquiv.prodComm) p = p.swap
    rw [ite_eq_right hOdd]
    rfl
  have hInv : odd⁻¹ = odd := by decide
  simpa only [CoordinateInterchangeKernel.flip, ← map_inv, hInv, hAction] using h

private def lattice {n : ℕ} (L : Wn n → Wn n → ℝ) (p : Cyclic n × Cyclic n) : ℝ :=
  L 1 (SemidirectProduct.inl p)

private theorem lattice_gram {n : ℕ} {L : Wn n → Wn n → ℝ} (hL : IsKernel L)
    (a b : Cyclic n × Cyclic n) :
    kernelOf (lattice L) a b = L (SemidirectProduct.inl a) (SemidirectProduct.inl b) := by
  simpa [kernelOf, lattice, map_mul, map_inv] using
    hL.left (SemidirectProduct.inl a)⁻¹ (SemidirectProduct.inl a) (SemidirectProduct.inl b)

private theorem lattice_swap {n : ℕ} {L : Wn n → Wn n → ℝ} (hL : IsKernel L)
    (p : Cyclic n × Cyclic n) : lattice L p.swap = lattice L p := by
  unfold lattice
  rw [← flip_conj n p]
  simpa [mul_assoc] using
    (hL.left (CoordinateInterchangeKernel.flip : Wn n)⁻¹ (1 * CoordinateInterchangeKernel.flip) (SemidirectProduct.inl p * CoordinateInterchangeKernel.flip)).trans
      (hL.right CoordinateInterchangeKernel.flip 1 (SemidirectProduct.inl p))

private theorem lattice_inv {n : ℕ} {L : Wn n → Wn n → ℝ} (hL : IsKernel L)
    (p : Cyclic n × Cyclic n) : lattice L p⁻¹ = lattice L p := by
  simpa [lattice, map_inv] using
    (hL.left (SemidirectProduct.inl p)⁻¹ (SemidirectProduct.inl p) 1).trans
      (hL.symmetric 1 (SemidirectProduct.inl p))

private theorem lattice_psd {n : ℕ} {L : Wn n → Wn n → ℝ} (hL : IsKernel L) :
    FinitePSD (kernelOf (lattice L)) := by
  intro m x c
  simpa only [lattice_gram hL] using hL.psd m (fun i => SemidirectProduct.inl (x i)) c

private theorem lattice_readings {n : ℕ} {L : Wn n → Wn n → ℝ} (hL : IsKernel L) :
    let e := Multiplicative.ofAdd (1 : ZMod n)
    lattice L (path n 1) = overlap L (first e) ∧
    1 - lattice L (path n 2) = discrepancy L (first e) CoordinateInterchangeKernel.flip := by
  dsimp only
  let e : Cyclic n := Multiplicative.ofAdd 1
  let x : Wn n := first e
  let y : Wn n := CoordinateInterchangeKernel.flip
  have hDiff : (x * y)⁻¹ * (y * x) = SemidirectProduct.inl (path n 2) := by
    rw [show (x * y)⁻¹ * (y * x) = (y⁻¹ * x * y)⁻¹ * x by group]
    change (y⁻¹ * SemidirectProduct.inl (e, 1) * y)⁻¹ * SemidirectProduct.inl (e, 1) = _
    rw [flip_conj, ← map_inv, ← map_mul]
    norm_num [e, path, coord, Prod.mul_def]
  constructor
  · norm_num [lattice, path, coord, overlap, first]
  · have h := hL.left (x * y)⁻¹ (x * y) (y * x)
    rw [inv_mul_cancel, hDiff] at h
    change 1 - L 1 (SemidirectProduct.inl (path n 2)) = 1 - L (x * y) (y * x)
    rw [h]

structure IsProfile {m : ℕ} (F : Cyclic m → ℝ) : Prop where
  normalized : F 1 = 1
  nonneg : ∀ a, 0 ≤ F a
  even : ∀ a, F a⁻¹ = F a
  psd : FinitePSD (kernelOf F)

private theorem compress_lattice_isProfile {n : ℕ} {L : Wn n → Wn n → ℝ} (hL : IsKernel L) :
    IsProfile (compress (lattice L)) := by
  constructor
  · rw [show (1 : Cyclic (2*n)) = Multiplicative.ofAdd ((0 : ℤ) : ZMod (2*n)) by
      simp, compress_cast]
    have hh : path n 0 = 1 := by norm_num [path, coord]
    rw [hh, lattice, map_one, hL.normalized]
  · exact fun _ => hL.nonneg _ _
  · exact compress_inv (lattice_swap hL) (lattice_inv hL)
  · exact compress_psd (lattice_swap hL) (lattice_inv hL) (lattice_psd hL)

/-- The cyclic reading profile has modulus twice the input period. At `n = 0`
the profile is on the integers. -/
theorem finite_profile_reduction {G : Type*} [Group G] {K : G → G → ℝ}
    (hk : IsKernel K) (g h : G) (n : ℕ) (hn : g ^ n = 1) :
    ∃ F : Cyclic (2*n) → ℝ, IsProfile F ∧
      (RationalEntries K → ∀ a, ∃ q : ℚ, F a = (q : ℝ)) ∧
      F (Multiplicative.ofAdd (1 : ZMod (2*n))) = overlap K g ∧
      1 - F (Multiplicative.ofAdd (2 : ZMod (2*n))) = discrepancy K g h := by
  obtain ⟨L, hL, hr, ht, _, hj⟩ := fixed_cyclic_reduction hk g h n hn
  obtain ⟨h₁, h₂⟩ := lattice_readings hL
  refine ⟨compress (lattice L), compress_lattice_isProfile hL, ?_, ?_, ?_⟩
  · intro hq a
    exact hr hq 1 (SemidirectProduct.inl (path n (representative a)))
  · have hh := compress_cast (lattice L) 1
    rw [Int.cast_one] at hh
    exact hh.trans (h₁.trans ht)
  · have hh := compress_cast (lattice L) 2
    rw [Int.cast_ofNat] at hh
    rw [hh]
    exact h₂.trans hj

open DihedralGroup (r sr)

private def dihedralReading {m : ℕ} (F : Cyclic m → ℝ) : DihedralGroup m → ℝ
  | r a => F (Multiplicative.ofAdd a)
  | sr _ => 0

private theorem dihedralReading_conj {m : ℕ} {F : Cyclic m → ℝ} (hF : IsProfile F)
    (z x : DihedralGroup m) : dihedralReading F (z⁻¹ * x * z) = dihedralReading F x := by
  cases z with
  | r z =>
    cases x with
    | r x => simp [dihedralReading, add_comm]
    | sr x => simp [dihedralReading]
  | sr z =>
    cases x with
    | r x =>
      simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr,
        dihedralReading, show z - (z + x) = -x by abel]
      exact hF.even (Multiplicative.ofAdd x)
    | sr x => simp [dihedralReading]

private def exponent {m : ℕ} : DihedralGroup m → Cyclic m
  | r a | sr a => Multiplicative.ofAdd a

private def rotationWeight {m : ℕ} (w : ℝ) : DihedralGroup m → ℝ
  | r _ => w
  | sr _ => 0

private def reflectionWeight {m : ℕ} (w : ℝ) : DihedralGroup m → ℝ
  | r _ => 0
  | sr _ => w

private theorem dihedral_gram {m : ℕ} (F : Cyclic m → ℝ) (x y : DihedralGroup m)
    (a b : ℝ) :
    a * kernelOf (dihedralReading F) x y * b =
      rotationWeight a x * kernelOf F (exponent x) (exponent y) * rotationWeight b y +
      reflectionWeight a x * kernelOf F (exponent x) (exponent y) * reflectionWeight b y := by
  cases x <;> cases y <;>
    simp [kernelOf, dihedralReading, exponent, rotationWeight, reflectionWeight, sub_eq_add_neg, add_comm, mul_comm]

private theorem dihedral_isKernel {m : ℕ} {F : Cyclic m → ℝ} (hF : IsProfile F) :
    IsKernel (kernelOf (dihedralReading F)) where
  normalized := by
    intro x
    simpa only [kernelOf, inv_mul_cancel] using
      (show dihedralReading F (1 : DihedralGroup m) = 1 from hF.normalized)
  nonneg := by
    intro x y
    unfold kernelOf
    cases x⁻¹ * y with
    | r a => exact hF.nonneg _
    | sr a => exact le_rfl
  symmetric := by
    intro x y
    have hInv (a : DihedralGroup m) : dihedralReading F a⁻¹ = dihedralReading F a := by
      cases a with
      | r a => exact hF.even (Multiplicative.ofAdd a)
      | sr a => rfl
    simpa [kernelOf] using hInv (x⁻¹ * y)
  left := by simp [kernelOf, mul_assoc]
  right := by
    intro z x y
    simpa [kernelOf, mul_assoc] using dihedralReading_conj hF z (x⁻¹ * y)
  psd := by
    intro n x c
    simp only [dihedral_gram, Finset.sum_add_distrib]
    exact add_nonneg (hF.psd n (exponent ∘ x) (fun i => rotationWeight (c i) (x i)))
      (hF.psd n (exponent ∘ x) (fun i => reflectionWeight (c i) (x i)))

private theorem dihedral_readings {m : ℕ} (F : Cyclic m → ℝ) :
    overlap (kernelOf (dihedralReading F)) (r 1) = F (Multiplicative.ofAdd 1) ∧
    contrast (kernelOf (dihedralReading F)) (r 1) (sr 0) = 0 ∧
    discrepancy (kernelOf (dihedralReading F)) (r 1) (sr 0) =
      1 - F (Multiplicative.ofAdd (2 : ZMod m)) := by
  simp [overlap, contrast, discrepancy, kernelOf, dihedralReading, sub_neg_eq_add]
  congr 1
  change (1 : ZMod m) + 1 = 2
  ring

private theorem dihedral_rational {m : ℕ} {F : Cyclic m → ℝ}
    (hF : ∀ a, ∃ q : ℚ, F a = (q : ℝ)) :
    RationalEntries (kernelOf (dihedralReading F)) := by
  intro x y
  unfold kernelOf
  cases x⁻¹ * y with
  | r a => exact hF _
  | sr a => exact ⟨0, Rat.cast_zero.symm⟩

/-- An input period `n` gives a dihedral realization with rotation order `2 * n`.
For the infinite realization take `n = 0`. -/
theorem finite_reduction {G : Type*} [Group G] {K : G → G → ℝ}
    (hk : IsKernel K) (g h : G) (n : ℕ) (hn : g ^ n = 1) :
    ∃ L : DihedralGroup (2*n) → DihedralGroup (2*n) → ℝ,
      IsKernel L ∧ (RationalEntries K → RationalEntries L) ∧
      overlap L (r 1) = overlap K g ∧ contrast L (r 1) (sr 0) = 0 ∧
      discrepancy L (r 1) (sr 0) = discrepancy K g h := by
  obtain ⟨F, hF, hr, ht, hj⟩ := finite_profile_reduction hk g h n hn
  obtain ⟨h₁, h₂, h₃⟩ := dihedral_readings F
  exact ⟨kernelOf (dihedralReading F), dihedral_isKernel hF, fun hq => dihedral_rational (hr hq),
    h₁.trans ht, h₂, h₃.trans hj⟩

/-- The unrestricted attainable pairs are exactly the zero-contrast readings at the unit
translation and the reflection about zero of the infinite dihedral group. -/
theorem attainable_iff_dihedral (t J : ℝ) :
    Attainable t J ↔ ∃ L : DihedralGroup 0 → DihedralGroup 0 → ℝ, IsKernel L ∧
      overlap L (r 1) = t ∧ contrast L (r 1) (sr 0) = 0 ∧
      discrepancy L (r 1) (sr 0) = J := by
  constructor
  · rintro ⟨G, inst, K, g, h, hk, ht, hj⟩
    obtain ⟨L, hL, _, ht', hd', hj'⟩ := finite_reduction hk g h 0 (pow_zero g)
    exact ⟨L, hL, ht'.trans ht, hd', hj'.trans hj⟩
  · rintro ⟨L, hL, ht, _, hj⟩
    exact ⟨DihedralGroup 0, inferInstance, L, r 1, sr 0, hL, ht, hj⟩

/-- The same pairs are the first two moments of normalized, nonnegative, even
positive-definite profiles on the integers. -/
theorem attainable_iff_profile (t J : ℝ) :
    Attainable t J ↔ ∃ F : Cyclic 0 → ℝ, IsProfile F ∧
      F (Multiplicative.ofAdd (1 : ZMod 0)) = t ∧
      1 - F (Multiplicative.ofAdd (2 : ZMod 0)) = J := by
  constructor
  · rintro ⟨G, inst, K, g, h, hk, ht, hj⟩
    obtain ⟨F, hF, _, h₁, h₂⟩ := finite_profile_reduction hk g h 0 (pow_zero g)
    exact ⟨F, hF, h₁.trans ht, h₂.trans hj⟩
  · rintro ⟨F, hF, ht, hj⟩
    obtain ⟨h₁, _, h₂⟩ := dihedral_readings F
    exact ⟨DihedralGroup 0, inferInstance, kernelOf (dihedralReading F), r 1, sr 0,
      dihedral_isKernel hF, h₁.trans ht, h₂.trans hj⟩

end D5.S3.Quantum.AURICOmega.DihedralKernelReduction
