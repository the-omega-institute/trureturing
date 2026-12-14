/- GID: D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentInertOnset
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp first forcing degree for every inert prime at least seven. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PrimeLocalCircle
import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations
import D5.S3.Quantum.AURICOmega.NativeClock.InertMomentForcing
import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentQuadrature
import Mathlib.LinearAlgebra.Lagrange

/-!
The sharp first forcing degree for every inert prime at least seven.

[Manuscript and proof](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901).
-/

namespace D5.S3.Quantum.AURICOmega.NativeClock

noncomputable section
open InertMomentForcing

namespace NativeCircleInertResidueNodes

variable (p : ℕ) [Fact p.Prime]
private abbrev K := ZMod p

private theorem unit_denominator (hinert : p % 4 = 3) (t : K p) : 1+t^2 ≠ 0 := by
  intro h
  have hnot : ¬IsSquare (-1 : K p) := by
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card p]
    simp [hinert]
  exact hnot ⟨t, by linear_combination -h⟩

/-- Affine residues and the parameter at infinity are represented by
nonzero homogeneous pairs. -/
def parameter (i : Option (Fin ((p+1)/2))) : K p × K p :=
  match i with
  | none => (1,0)
  | some t => ((t.val : K p),1)

/-- The first coordinate of the rational circle at a homogeneous residue. -/
def residueOf (i : Option (Fin ((p+1)/2))) : K p :=
  let (a,b) := parameter p i
  (b^2-a^2)/(b^2+a^2)

private theorem parameter_nonzero (hinert : p % 4 = 3) (i : Option (Fin ((p+1)/2))) :
    let (a,b) := parameter p i
    b^2+a^2 ≠ 0 := by
  cases i with
  | none => simp [parameter]
  | some t => simpa [parameter] using unit_denominator p hinert t.val

/-- An explicit family of (p+3)/2 distinct first-coordinate residues:
affine parameters 0,...,(p-1)/2 and the parameter at infinity. -/
private theorem injective_residue (h7 : 7 ≤ p) (hinert : p % 4 = 3) :
    Function.Injective (residueOf p) := by
  have h2 : (2 : K p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < (2:ℕ)) hd
    omega
  have not_infinity (a : K p) : (1-a^2)/(1+a^2) ≠ -1 := by
    intro h
    have h' := (div_eq_iff (unit_denominator p hinert a)).mp h
    apply h2
    linear_combination h'
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      exfalso
      simp only [residueOf,parameter,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,
        zero_sub,zero_add,div_one] at h
      exact not_infinity b.val h.symm
  | some a =>
    cases j with
    | none =>
      exfalso
      simp only [residueOf,parameter,zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,
        zero_sub,zero_add,div_one] at h
      exact not_infinity a.val h
    | some b =>
      simp only [residueOf,parameter,one_pow] at h
      let x : K p := a.val
      let y : K p := b.val
      change (1-x^2)/(1+x^2) = (1-y^2)/(1+y^2) at h
      have he := (div_eq_div_iff (unit_denominator p hinert x)
        (unit_denominator p hinert y)).mp h
      have hs : (2 : K p)*(y^2-x^2)=0 := by linear_combination he
      have hsq : x^2 = y^2 := by
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left h2)).symm
      have hf : (x-y)*(x+y)=0 := by linear_combination hsq
      have ha : a.val < p := by have := a.isLt; omega
      have hb : b.val < p := by have := b.isLt; omega
      congr 1
      apply Fin.ext
      rcases mul_eq_zero.mp hf with hv | hv
      · have hxy := congrArg ZMod.val (sub_eq_zero.mp hv)
        simpa only [x,y,ZMod.val_natCast, Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using hxy
      · have hzero : ((a.val+b.val : ℕ) : K p) = 0 := by simpa [x,y] using hv
        have hd := (ZMod.natCast_eq_zero_iff (a.val+b.val) p).mp hzero
        have hsmall : a.val+b.val < p := by
          have := a.isLt
          have := b.isLt
          omega
        by_contra hne
        exact (not_le_of_gt hsmall) (Nat.le_of_dvd (by omega) hd)


end NativeCircleInertResidueNodes

open Finset Polynomial
open PrimeLocalCircle PrimeLocalCircle

namespace NativeCircleLocalWeights

variable {p : ℕ} [Fact p.Prime]
private abbrev Local := localRationals p (Fact.out : p.Prime)

/-- A prime-local rational with nonzero residue has a prime-local inverse. -/
private theorem inverse_mem_of_nonzero_residue (x : Local (p := p)) (hx : reduce x ≠ 0) :
    ((x : ℚ)⁻¹) ∈ Local (p := p) := by
  let q : ℚ := x
  have hratio : (x : ℚ) = (q.num : ℚ)/q.den := (Rat.num_div_den q).symm
  have hn : (q.num : ZMod p) ≠ 0 := by
    intro hz
    exact hx (by rw [reduce_of_ratio _ q.num q.den x.property hratio, hz, zero_div])
  have hnum : ¬p ∣ q.num.natAbs := by
    intro hd
    apply hn
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natCast_dvd.mpr hd)
  let a : ℤ := if 0 ≤ q.num then (q.den : ℤ) else -(q.den : ℤ)
  have hqInverse : (x : ℚ)⁻¹ = (a : ℚ) / q.num.natAbs := by
    rw [hratio, inv_div]
    by_cases h : 0 ≤ q.num
    · have hnabs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg h
      have hnabsQ : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using
          congrArg (Int.cast : ℤ → ℚ) hnabs
      rw [hnabsQ]
      simp [a,h]
    · have hnabs : (q.num.natAbs : ℤ) = -q.num := by
        exact Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)
      have hnabsQ : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using
          congrArg (Int.cast : ℤ → ℚ) hnabs
      rw [hnabsQ]
      simp [a,h]
  have hd := Rat.den_dvd a (q.num.natAbs : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← hqInverse] at hd
  intro h
  exact hnum (Int.ofNat_dvd.mp ((Int.ofNat_dvd.mpr h).trans hd))

/-- Distinct residues keep every coefficient of the rational Lagrange basis
polynomial integral at p. -/
private theorem lagrange_coeff_mem {ι : Type*} [DecidableEq ι] [Fintype ι]
    (x : ι → Local (p := p)) (hx : Function.Injective (fun i => reduce (x i))) (i : ι) (k : ℕ) :
    (Lagrange.basis univ (fun j => (x j : ℚ)) i).coeff k ∈ Local (p := p) := by
  let φ := Polynomial.mapRingHom (Local (p := p)).subtype
  have hb : Lagrange.basis univ (fun j => (x j : ℚ)) i ∈ φ.range := by
    unfold Lagrange.basis
    apply Subring.prod_mem
    intro j hj
    have hjne := (mem_erase.mp hj).1
    have hz : reduce (x i-x j) ≠ 0 := by
      rw [map_sub,sub_ne_zero]
      exact fun he => hjne (hx he).symm
    let u : Local (p := p) :=
      ⟨((↑(x i-x j) : ℚ)⁻¹), inverse_mem_of_nonzero_residue _ hz⟩
    refine ⟨C u * (X-C (x j)),?_⟩
    unfold Lagrange.basisDivisor
    change (C u * (X-C (x j))).map (Local (p := p)).subtype = _
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X]
    have hu : (Local (p := p)).subtype u = ((x i : ℚ) - (x j : ℚ))⁻¹ := by
      change ((Local (p := p)).subtype (x i-x j))⁻¹ = _
      rw [map_sub]
      rfl
    rw [hu]
    rfl
  obtain ⟨P,hP⟩ := hb
  change P.map (Local (p := p)).subtype = _ at hP
  rw [← hP, coeff_map]
  exact (P.coeff k).property

/-- Interpolatory weights computed from local target moments and nodes
with pairwise distinct residues are integral at p. -/
private theorem lagrange_weight_mem {n : ℕ} (x : Fin n → Local (p := p))
    (hx : Function.Injective (fun i => reduce (x i))) (mom : Fin n → Local (p := p)) (i : Fin n) :
    (∑ k : Fin n, (Lagrange.basis univ (fun j => (x j : ℚ)) i).coeff k * (mom k : ℚ)) ∈
      Local (p := p) := by
  exact sum_mem fun k _ => mul_mem (lagrange_coeff_mem x hx i k.val) (mom k).property


end NativeCircleLocalWeights

open Filter Finset Set
open scoped Topology
open D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation
open NativeMomentPopulations PrimeLocalCircle PrimeLocalCircle
open NativeCircleInertResidueNodes NativeCircleApertureApproximation
open NativeCircleGaussTarget NativeCircleWeightContinuity NativeCircleInterpolation
open NativeCircleWeightPopulation NativeCircleLocalWeights

namespace NativeCircleInertLower

/-- Just below the forced degree there is a positive native population
whose size is not divisible by the inert prime. -/
private theorem lower_degree_population (p : ℕ) (hp : p.Prime)
    (h7 : 7 ≤ p) (hinert : p%4=3) :
    ∃ N ∈ addressCounts ((p+1)/2), 0 < N ∧ ¬p∣N := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let d := (p+1)/2
  let n := d+1
  let R := localRationals p hp
  let mom (j : Fin n) := nativeTargetMoment j.val
  let momR (j : Fin n) : ℝ := mom j
  obtain ⟨x,hx,hpos⟩ := positive_target_weights n
  have good (i : Fin n) : ∀ᶠ y : Fin n → ℝ in 𝓝 x,
      interior (y i) ∧ 0 < weight momR y i := by
    have hi : ContinuousAt (fun y : Fin n → ℝ => y i) x := (continuous_apply i).continuousAt
    have hs := hi.eventually (interior_open.mem_nhds (hpos i).1)
    have hw := (continuousAt_weight momR x hx i).eventually (Ioi_mem_nhds (hpos i).2)
    exact hs.and hw
  have goodAll : ∀ᶠ y : Fin n → ℝ in 𝓝 x,
      ∀ i, interior (y i) ∧ 0 < weight momR y i :=
    Filter.eventually_all.2 good
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp goodAll
  let e : Fin n ≃ Option (Fin d) :=
    Fintype.equivOfCardEq (by simp [n])
  have happrox (i : Fin n) : ∃ y : R, Native y ∧ |((y : ℚ) : ℝ)-x i| < ε ∧
      reduce y = residueOf p (e i) := by
    let a := (parameter p (e i)).1
    let b := (parameter p (e i)).2
    have hu : b^2+a^2 ≠ 0 := by
      have he := parameter_nonzero p hinert (e i)
      cases e i <;> simpa [a,b,parameter] using he
    obtain ⟨u,hu0,hu1,hu2⟩ := approximate_speed_in_residue p a b hu
      (interior_subset_unit (hpos i).1).1 (interior_subset_unit (hpos i).1).2 hε
    refine ⟨u,hu0,hu1,?_⟩
    rw [hu2]
    unfold residueOf a b
    cases parameter p (e i)
    rfl
  choose y hyNative hyDist hyReduced using happrox
  let q (i : Fin n) : ℚ := y i
  let qR (i : Fin n) : ℝ := q i
  let w := weight mom q
  have hyInj : Function.Injective (fun i => reduce (y i)) := by
    intro i j h
    exact e.injective (injective_residue p h7 hinert ((hyReduced i).symm.trans (h.trans (hyReduced j))))
  have hq : Function.Injective q := fun i j h => hyInj (congrArg reduce (Subtype.ext h))
  have hqR : dist qR x < ε := (dist_pi_lt_iff hε).mpr (fun i => by
    rw [Real.dist_eq]
    exact hyDist i)
  have hgood (i : Fin n) := hnear hqR i
  have hinterior (i : Fin n) : InteriorNative (q i) := by
    refine ⟨hyNative i,?_⟩
    have h := (hgood i).1
    change (8*(q i : ℝ)-4)^2 < 7 at h
    exact_mod_cast h
  have hwpos (i : Fin n) : 0 < w i := by
    have h := (hgood i).2
    change 0 < weight (fun j => (mom j : ℝ)) (fun j => (q j : ℝ)) i at h
    rw [← weight_cast mom q i] at h
    exact_mod_cast h
  have hlocal (i : Fin n) : w i ∈ R := by
    let t (j : Fin n) : R := ⟨mom j,
      nativeTargetMoment_prime_local p hp h7 j.val (by
        have := j.isLt
        dsimp [n,d] at this
        omega)⟩
    exact lagrange_weight_mem y hyInj t i
  have hexact (k : ℕ) (hk : k ≤ d) : (∑ i, w i*q i^k) = nativeTargetMoment k :=
    exact_moments mom q hq ⟨k,Nat.lt_succ_iff.mpr hk⟩
  exact population_of_positive_local_weights p hp q w hinterior hwpos hlocal hexact


end NativeCircleInertLower

open NativeMomentPopulations NativeCircleInertLower

namespace NativeMomentInertOnset

/-- The forcing threshold is sharp at every inert prime at least seven. -/
theorem sharp_inert_onset (p d : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (hinert : p % 4 = 3) :
    (∀ N ∈ addressCounts d, 0 < N → p ∣ N) ↔ (p+3)/2 ≤ d := by
  constructor
  · intro h
    by_contra hd
    have hle : d ≤ (p+1)/2 := by omega
    obtain ⟨N, hN, hpos, havoid⟩ := lower_degree_population p hp h7 hinert
    exact havoid (h N (addressCounts_anti hle hN) hpos)
  · intro hd N hN _
    exact inert_dvd_of_address_count p d N hp hinert h7 hd hN


end NativeMomentInertOnset

end

end D5.S3.Quantum.AURICOmega.NativeClock
