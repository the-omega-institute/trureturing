/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9EvenSupportReconstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Huang/Q9EvenSupportReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lake/module/D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang]
   utility: none
   digest: Odd signed rows characterize the unique coherent completion of an even Huang half. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang

/-!
Recover a coherent Huang eigenfunction from its even parity restriction by
checking the signed rows at odd vertices. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
namespace Q9EvenSupportReconstruction

open scoped BigOperators
open BalancedCriticalSpectrum (Q flip)
open D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9IsotropicHuang
  (weightedAction weightedLinear weightedLinear_apply weightedLinear_square
    parity flip_off_parity flipSign)

/-- The standard signed Huang operator, over the integers. -/
abbrev A (f : Q 9 → ℤ) : Q 9 → ℤ := weightedAction (fun _ => 1) f

/-- Values lie in `{-1, 0, 1}`. -/
def Ternary (f : Q 9 → ℤ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 0 ∨ f x = 1

/-- The input vanishes on odd vertices; even vertices have parity `false`. -/
def EvenSupported (e : Q 9 → ℤ) : Prop :=
  ∀ x, parity x = true → e x = 0

/-- Agreement on the even vertices, without imposing anything at odd vertices. -/
def EvenRestriction (e g : Q 9 → ℤ) : Prop :=
  ∀ x, parity x = false → g x = e x

/-- Coherence on supported edges, with each edge tested from its odd endpoint. -/
def OddCoherent (g : Q 9 → ℤ) : Prop :=
  ∀ x, parity x = true → g x ≠ 0 →
    ∀ i : Fin 9, g (flip x i) ≠ 0 →
      g x * flipSign i x * g (flip x i) = 1

/-- A coherent ternary eigenfunction with the prescribed even restriction. -/
def IsExtension (e g : Q 9 → ℤ) : Prop :=
  Ternary g ∧ EvenRestriction e g ∧ A g = (3 : ℤ) • g ∧ OddCoherent g

/-- Coordinate directions with a nonzero neighbor. -/
def incidentSupport (f : Q 9 → ℤ) (x : Q 9) : Finset (Fin 9) :=
  Finset.univ.filter fun i => f (flip x i) ≠ 0

/-- One signed contribution to the row of `A`. -/
def contribution (f : Q 9 → ℤ) (x : Q 9) (i : Fin 9) : ℤ :=
  flipSign i x * f (flip x i)

/-- At every odd site, cancellation is allowed. Otherwise there are exactly
three nonzero terms, all equal to the same sign. The first alternative places
no restriction on the number of terms in a cancelling row. -/
def OddRowCondition (e : Q 9 → ℤ) : Prop :=
  ∀ x, parity x = true →
    A e x = 0 ∨
      ∃ s : ℤ, (s = -1 ∨ s = 1) ∧ (incidentSupport e x).card = 3 ∧
        ∀ i ∈ incidentSupport e x, contribution e x i = s

private theorem flipSign_one_or_neg_one {n : ℕ} (i : Fin n) (x : Q n) :
    flipSign i x = 1 ∨ flipSign i x = -1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ i =>
      change (if x 0 then 1 else -1) * flipSign i (Sensitivity.π x) = 1 ∨
        (if x 0 then 1 else -1) * flipSign i (Sensitivity.π x) = -1
      rcases ih i (Sensitivity.π x) with hs | hs <;>
        cases x 0 <;> simp [hs]

-- Thus `incidentSupport` really counts nonzero signed contributions, not just
-- nonzero unsigned neighbors. No matrix-entry or real-cast API is needed.
private theorem contribution_ne_zero_iff (f : Q 9 → ℤ) (x : Q 9) (i : Fin 9) :
    contribution f x i ≠ 0 ↔ f (flip x i) ≠ 0 := by
  rcases flipSign_one_or_neg_one i x with hs | hs <;>
    simp [contribution, hs]

private theorem parity_flip (x : Q 9) (i : Fin 9) :
    parity (flip x i) = !parity x := by
  cases hx : parity x with
  | false =>
    have hn := flip_off_parity (b := false) (x := x) i (by simp [hx])
    cases hy : parity (flip x i) <;> simp_all
  | true =>
    have hn := flip_off_parity (b := true) (x := x) i (by simp [hx])
    cases hy : parity (flip x i) <;> simp_all

private theorem action_square (f : Q 9 → ℤ) : A (A f) = (9 : ℤ) • f := by
  have hsum : (∑ _i : Fin 9, (1 : ℤ) ^ 2) = 9 := by norm_num
  have hsq := weightedLinear_square (fun _ : Fin 9 => (1 : ℤ))
  rw [hsum] at hsq
  simpa only [Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
    weightedLinear_apply] using LinearMap.congr_fun hsq f

private theorem action_even_zero {e : Q 9 → ℤ} (hs : EvenSupported e)
    (x : Q 9) (hx : parity x = false) : A e x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hflip : parity (flip x i) = true := by simp [parity_flip, hx]
  simp [hs _ hflip]

private theorem action_eq_sum_supported (f : Q 9 → ℤ) (x : Q 9) :
    A f x = ∑ i ∈ incidentSupport f x, contribution f x i := by
  change (∑ i : Fin 9, (1 : ℤ) * (flipSign i x : ℤ) * f (flip x i)) = _
  simp only [one_mul]
  change (∑ i : Fin 9, contribution f x i) = _
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hz : contribution f x i = 0 := by
    by_contra hn
    have hneighbor := (contribution_ne_zero_iff f x i).1 hn
    exact hi (by simp [incidentSupport, hneighbor])
  exact hz

private theorem action_eq_card_mul (f : Q 9 → ℤ) (x : Q 9) (s : ℤ)
    (hc : ∀ i ∈ incidentSupport f x, contribution f x i = s) :
    A f x = ((incidentSupport f x).card : ℤ) * s := by
  rw [action_eq_sum_supported]
  calc
    _ = ∑ _i ∈ incidentSupport f x, s := Finset.sum_congr rfl hc
    _ = _ := by simp

private theorem row_divisible {e : Q 9 → ℤ} (hs : EvenSupported e)
    (hr : OddRowCondition e) : ∀ x, (3 : ℤ) ∣ A e x := by
  intro x
  cases hx : parity x with
  | false => rw [action_even_zero hs x hx]; exact dvd_zero 3
  | true =>
    rcases hr x hx with hz | ⟨s, _hsign, hcard, hc⟩
    · rw [hz]; exact dvd_zero 3
    · have hrow : A e x = 3 * s := by
        simpa [hcard] using action_eq_card_mul e x s hc
      exact ⟨s, hrow⟩

/-- Pointwise reconstruction. The divisibility lemma above precedes this
definition; the theorem below uses integer division only with that certificate.
For arbitrary inputs this total function need not be an eigenfunction. -/
def reconstruct (e : Q 9 → ℤ) : Q 9 → ℤ :=
  fun x => e x + A e x / 3

private theorem reconstruct_identity {e : Q 9 → ℤ}
    (hd : ∀ x, (3 : ℤ) ∣ A e x) (x : Q 9) :
    3 * reconstruct e x = 3 * e x + A e x := by
  have hquot : (3 : ℤ) * (A e x / 3) = A e x := Int.mul_ediv_cancel' (hd x)
  dsimp [reconstruct]
  rw [mul_add, hquot]

-- Apply A to 3g = 3e + Ae, use A²e = 9e, then cancel 3 in ℤ.
-- In particular, no false general identity A(f / 3) = Af / 3 is used.
private theorem eigen_of_identity (e g : Q 9 → ℤ)
    (hid : ∀ x, 3 * g x = 3 * e x + A e x) : A g = (3 : ℤ) • g := by
  have hfun : (3 : ℤ) • g = (3 : ℤ) • e + A e := by
    funext x
    simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hid x
  have hA : (3 : ℤ) • A g = (3 : ℤ) • A e + (9 : ℤ) • e := by
    calc
      _ = weightedLinear (fun _ : Fin 9 => (1 : ℤ)) ((3 : ℤ) • g) := by
        rw [map_smul, weightedLinear_apply]
      _ = weightedLinear (fun _ : Fin 9 => (1 : ℤ)) ((3 : ℤ) • e + A e) :=
        congrArg (weightedLinear (fun _ : Fin 9 => (1 : ℤ))) hfun
      _ = _ := by
        rw [map_add, map_smul, weightedLinear_apply, weightedLinear_apply]
        change (3 : ℤ) • A e + A (A e) = (3 : ℤ) • A e + (9 : ℤ) • e
        rw [action_square]
  funext x
  have h1 := hid x
  have h2 := congrFun hA x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h2 ⊢
  omega

private theorem reconstruct_restricts {e : Q 9 → ℤ} (hs : EvenSupported e) :
    EvenRestriction e (reconstruct e) := by
  intro x hx
  simp [reconstruct, action_even_zero hs x hx]

private theorem reconstruct_odd_value {e : Q 9 → ℤ} (hs : EvenSupported e)
    (hd : ∀ x, (3 : ℤ) ∣ A e x) (x : Q 9) (hx : parity x = true)
    (s : ℤ) (hrow : A e x = 3 * s) : reconstruct e x = s := by
  have h := reconstruct_identity hd x
  rw [hs x hx, hrow] at h
  omega

private theorem reconstruct_extension {e : Q 9 → ℤ} (ht : Ternary e)
    (hs : EvenSupported e) (hr : OddRowCondition e) :
    IsExtension e (reconstruct e) := by
  have hd := row_divisible hs hr
  have hid := reconstruct_identity hd
  have hrestrict := reconstruct_restricts hs
  refine ⟨?_, hrestrict, eigen_of_identity e (reconstruct e) hid, ?_⟩
  · intro x
    cases hx : parity x with
    | false => rw [hrestrict x hx]; exact ht x
    | true =>
      rcases hr x hx with hz | ⟨s, hsign, hcard, hc⟩
      · have hg : reconstruct e x = 0 :=
          reconstruct_odd_value hs hd x hx 0 (by simpa using hz)
        exact Or.inr (Or.inl hg)
      · have hrow : A e x = 3 * s := by
          simpa [hcard] using action_eq_card_mul e x s hc
        have hg := reconstruct_odd_value hs hd x hx s hrow
        rcases hsign with hn | hp
        · exact Or.inl (hg.trans hn)
        · exact Or.inr (Or.inr (hg.trans hp))
  · intro x hx hnonzero i hi
    have hflip : parity (flip x i) = false := by simp [parity_flip, hx]
    have hne : e (flip x i) ≠ 0 := by
      rw [hrestrict _ hflip] at hi
      exact hi
    rcases hr x hx with hz | ⟨s, hsign, hcard, hc⟩
    · have hg : reconstruct e x = 0 :=
        reconstruct_odd_value hs hd x hx 0 (by simpa using hz)
      exact (hnonzero hg).elim
    · have hrow : A e x = 3 * s := by
        simpa [hcard] using action_eq_card_mul e x s hc
      have hg := reconstruct_odd_value hs hd x hx s hrow
      have hc' : contribution e x i = s := hc i (by simp [incidentSupport, hne])
      calc
        reconstruct e x * flipSign i x * reconstruct e (flip x i) =
            s * contribution e x i := by
          rw [hg, hrestrict _ hflip]
          simp only [contribution, mul_assoc]
        _ = s * s := by rw [hc']
        _ = 1 := by rcases hsign with hsign | hsign <;> norm_num [hsign]

private theorem action_agrees_at_odd {e g : Q 9 → ℤ} (he : EvenRestriction e g)
    (x : Q 9) (hx : parity x = true) : A g x = A e x := by
  apply Finset.sum_congr rfl
  intro i _
  have hflip : parity (flip x i) = false := by simp [parity_flip, hx]
  rw [he _ hflip]

private theorem coherent_contribution {g : Q 9 → ℤ} (ht : Ternary g)
    (hc : OddCoherent g) (x : Q 9) (hx : parity x = true) (hg : g x ≠ 0)
    (i : Fin 9) (hi : g (flip x i) ≠ 0) : contribution g x i = g x := by
  have hm : g x * contribution g x i = 1 := by
    simpa only [contribution, mul_assoc] using hc x hx hg i hi
  rcases ht x with hn | hz | hp
  · rw [hn] at hm ⊢
    omega
  · exact (hg hz).elim
  · rw [hp] at hm ⊢
    omega

/-- Degree three follows from coherence and the eigen-equation; it is not
included in `OddCoherent` as an extra hypothesis. -/
private theorem odd_supported_degree_three {g : Q 9 → ℤ} (ht : Ternary g)
    (heigen : A g = (3 : ℤ) • g) (hc : OddCoherent g)
    (x : Q 9) (hx : parity x = true) (hg : g x ≠ 0) :
    (incidentSupport g x).card = 3 := by
  have hconst : ∀ i ∈ incidentSupport g x, contribution g x i = g x := by
    intro i hi
    have hi' : g (flip x i) ≠ 0 := (Finset.mem_filter.mp hi).2
    exact coherent_contribution ht hc x hx hg i hi'
  have hrow := action_eq_card_mul g x (g x) hconst
  have he := congrFun heigen x
  change A g x = 3 * g x at he
  rcases ht x with hn | hz | hp
  · rw [hn] at hrow he
    omega
  · exact (hg hz).elim
  · rw [hp] at hrow he
    omega

private theorem row_condition_of_extension {e g : Q 9 → ℤ}
    (hext : IsExtension e g) : OddRowCondition e := by
  obtain ⟨ht, hrestrict, heigen, hc⟩ := hext
  intro x hx
  have hagree := action_agrees_at_odd hrestrict x hx
  have he := congrFun heigen x
  change A g x = 3 * g x at he
  by_cases hg : g x = 0
  · left
    rw [hg, mul_zero] at he
    exact hagree.symm.trans he
  · right
    have hsign : g x = -1 ∨ g x = 1 := by
      rcases ht x with hn | hz | hp
      · exact Or.inl hn
      · exact (hg hz).elim
      · exact Or.inr hp
    have hsupp : incidentSupport e x = incidentSupport g x := by
      apply Finset.ext
      intro i
      have hflip : parity (flip x i) = false := by simp [parity_flip, hx]
      simp only [incidentSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        hrestrict _ hflip]
    refine ⟨g x, hsign, ?_, ?_⟩
    · rw [hsupp]
      exact odd_supported_degree_three ht heigen hc x hx hg
    · intro i hi
      have hi' : e (flip x i) ≠ 0 := (Finset.mem_filter.mp hi).2
      have hflip : parity (flip x i) = false := by simp [parity_flip, hx]
      have hgi : g (flip x i) ≠ 0 := by rwa [hrestrict _ hflip]
      have hterm := coherent_contribution ht hc x hx hg i hgi
      simpa only [contribution, hrestrict _ hflip] using hterm

-- Even restriction and the eigen-equation already imply uniqueness; neither
-- ternarity nor coherence is needed for this part.
private theorem eigenfunction_unique {e f g : Q 9 → ℤ}
    (hf : EvenRestriction e f) (hg : EvenRestriction e g)
    (hfe : A f = (3 : ℤ) • f) (hge : A g = (3 : ℤ) • g) : f = g := by
  funext x
  cases hx : parity x with
  | false => exact (hf x hx).trans (hg x hx).symm
  | true =>
    have hfa := action_agrees_at_odd hf x hx
    have hga := action_agrees_at_odd hg x hx
    have hfr := congrFun hfe x
    have hgr := congrFun hge x
    change A f x = 3 * f x at hfr
    change A g x = 3 * g x at hgr
    omega

/-- A ternary function supported on the even vertices has a unique coherent
ternary `3`-eigenfunction extension iff its odd rows cancel or consist of exactly
three equal nonzero signed contributions.

The second conjunct makes the extension explicit: `g = e + Ae / 3`, with exact
division, `3g = 3e + Ae`, and uniqueness among all `IsExtension`s. -/
theorem even_support_reconstruction (e : Q 9 → ℤ) (ht : Ternary e)
    (hs : EvenSupported e) :
    (OddRowCondition e ↔ ∃! g : Q 9 → ℤ, IsExtension e g) ∧
      (OddRowCondition e →
        (∀ x, (3 : ℤ) ∣ A e x) ∧ IsExtension e (reconstruct e) ∧
          (∀ x, 3 * reconstruct e x = 3 * e x + A e x) ∧
            ∀ g, IsExtension e g → g = reconstruct e) := by
  have hcanonical (hr : OddRowCondition e) :
      (∀ x, (3 : ℤ) ∣ A e x) ∧ IsExtension e (reconstruct e) ∧
        (∀ x, 3 * reconstruct e x = 3 * e x + A e x) ∧
          ∀ g, IsExtension e g → g = reconstruct e := by
    have hd := row_divisible hs hr
    have hext := reconstruct_extension ht hs hr
    refine ⟨hd, hext, reconstruct_identity hd, ?_⟩
    intro g hg
    exact eigenfunction_unique hg.2.1 hext.2.1 hg.2.2.1 hext.2.2.1
  refine ⟨⟨?_, ?_⟩, hcanonical⟩
  · intro hr
    obtain ⟨_hd, hext, _hid, huniq⟩ := hcanonical hr
    exact ⟨reconstruct e, hext, huniq⟩
  · rintro ⟨g, hg, _huniq⟩
    exact row_condition_of_extension hg

end Q9EvenSupportReconstruction
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Huang
