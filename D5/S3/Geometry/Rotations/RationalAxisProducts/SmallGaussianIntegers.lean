/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/SmallGaussianIntegers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Residues modulo a prime 1 mod 4 as quotients of conjugate small Gaussian integers. -/

/-
admission_basis: escape-witness
exists_small_gaussian_quotient: content.  escape_witness: a residue that is not attained forces a
  vector of prime norm between `p` and `7p/6` in a planar lattice of determinant `p`, and there
  are too few such primes for the residues outside a proper subgroup.
Consumers: AxisGeneration; the lemmas on sums of two squares also in AxisSubgroup, AxisRotations and
  MissedRotations.
Direct frozen dependencies: none.
-/

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Small Gaussian integers and the split torus modulo a prime

Let `p ≡ 1 (mod 4)` be prime and let `i` be a square root of `-1` in `𝔽_p`.  The quotients
`(A + B i) / (A - B i)`, where `A² + B²` has only prime factors below `p`, form a subgroup of
`𝔽_pˣ`.  A residue outside the subgroup forces the planar lattice of all `(A, B)` representing it to
contain a vector whose norm is a prime between `p` and `7p/6`.  There are too few such primes for
the at least `(p - 1)/2` residues outside a proper subgroup, so the subgroup is everything.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers

/-! ### Short vectors in planar lattices -/

/-- The norm `a² + b²`. -/
private def nrm (v : ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2 ^ 2

/-- The determinant of two vectors. -/
private def det2 (v w : ℤ × ℤ) : ℤ := v.1 * w.2 - v.2 * w.1

private lemma nrm_nonneg (v : ℤ × ℤ) : 0 ≤ nrm v := by unfold nrm; positivity

private lemma nrm_eq_zero {v : ℤ × ℤ} : nrm v = 0 ↔ v = 0 := by
  constructor
  · intro h; unfold nrm at h
    have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact Prod.ext h1 h2
  · rintro rfl; simp [nrm]

private lemma exists_min_nrm (S : Set (ℤ × ℤ)) (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, nrm v ≤ nrm w := by
  obtain ⟨v, hv, hmin⟩ := (measure fun v : ℤ × ℤ => (nrm v).natAbs).wf.has_min S hS
  refine ⟨v, hv, fun w hw => ?_⟩
  have h : ¬ (nrm w).natAbs < (nrm v).natAbs := hmin w hw
  have h' : ((nrm v).natAbs : ℤ) ≤ (nrm w).natAbs := by exact_mod_cast not_lt.mp h
  rwa [Int.natAbs_of_nonneg (nrm_nonneg v), Int.natAbs_of_nonneg (nrm_nonneg w)] at h'

private lemma round_pos (A D : ℤ) (hD : 0 < D) : ∃ m : ℤ, (2 * (A - m * D)) ^ 2 ≤ D ^ 2 := by
  have h1 := Int.emod_nonneg (2 * A + D) (by omega : 2 * D ≠ 0)
  have h2 := Int.emod_lt_of_pos (2 * A + D) (by omega : 0 < 2 * D)
  have h3 := Int.mul_ediv_add_emod (2 * A + D) (2 * D)
  refine ⟨(2 * A + D) / (2 * D), ?_⟩
  set q := (2 * A + D) / (2 * D)
  set r := (2 * A + D) % (2 * D)
  have h4 : 2 * (A - q * D) = r - D := by linarith
  rw [h4]; nlinarith

private lemma round_exists (A D : ℤ) (hD : D ≠ 0) : ∃ m : ℤ, (2 * (A - m * D)) ^ 2 ≤ D ^ 2 := by
  rcases lt_or_gt_of_ne hD with h | h
  · obtain ⟨m, hm⟩ := round_pos A (-D) (by linarith)
    exact ⟨-m, by nlinarith⟩
  · exact round_pos A D h

private lemma trip_bound {a b c D N : ℤ} (ha : a ^ 2 ≤ D ^ 2) (hb : b ^ 2 ≤ D ^ 2)
    (hc : c ^ 2 ≤ N ^ 2) (hN : 0 ≤ N) : a * b * c ≤ D ^ 2 * N := by
  have ha' := sq_le_sq.mp ha
  have hb' := sq_le_sq.mp hb
  have hc' : |c| ≤ N := by have := sq_le_sq.mp hc; rwa [abs_of_nonneg hN] at this
  calc a * b * c ≤ |a * b * c| := le_abs_self _
    _ = |a| * |b| * |c| := by rw [abs_mul, abs_mul]
    _ ≤ |D| * |D| * N := by gcongr
    _ = D ^ 2 * N := by rw [abs_mul_abs_self, sq]

/-- Hermite's bound in dimension two: a planar lattice containing two vectors of determinant `±p`,
all of whose determinants are divisible by `p`, has a nonzero vector `w` of least norm with
`3 N(w)² ≤ 4 p²`. -/
private lemma hermite (L : AddSubgroup (ℤ × ℤ)) (p : ℤ) (hp : 0 < p) (e f : ℤ × ℤ) (he : e ∈ L)
    (hf : f ∈ L) (hdet : det2 e f = p ∨ det2 e f = -p)
    (hdiv : ∀ v ∈ L, ∀ w ∈ L, p ∣ det2 v w) :
    ∃ w ∈ L, w ≠ 0 ∧ (∀ v ∈ L, v ≠ 0 → nrm w ≤ nrm v) ∧ 3 * nrm w ^ 2 ≤ 4 * p ^ 2 := by
  have hef : det2 e f ≠ 0 := by rcases hdet with h | h <;> rw [h] <;> omega
  have hf0 : f ≠ 0 := by rintro rfl; simp [det2] at hef
  obtain ⟨w, ⟨hwL, hw0⟩, hwmin⟩ := exists_min_nrm {v | v ∈ L ∧ v ≠ 0} ⟨f, hf, hf0⟩
  have hex : ∃ u, u ∈ L ∧ det2 w u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon e he
    have h2 := hcon f hf
    unfold det2 at h1 h2 hef
    have k1 : w.1 * (e.1 * f.2 - e.2 * f.1) = 0 := by linear_combination e.1 * h2 - f.1 * h1
    have k2 : w.2 * (e.1 * f.2 - e.2 * f.1) = 0 := by linear_combination e.2 * h2 - f.2 * h1
    exact hw0 (Prod.ext ((mul_eq_zero.mp k1).resolve_right hef)
      ((mul_eq_zero.mp k2).resolve_right hef))
  obtain ⟨u, ⟨huL, hDu⟩, humin⟩ := exists_min_nrm {u | u ∈ L ∧ det2 w u ≠ 0} hex
  obtain ⟨D, hD⟩ : ∃ D, D = det2 w u := ⟨_, rfl⟩
  rw [← hD] at hDu
  have hu0 : u ≠ 0 := by rintro rfl; exact hDu (by simpa [det2] using hD)
  have hwu : nrm w ≤ nrm u := hwmin u ⟨huL, hu0⟩
  obtain ⟨ip, hip⟩ : ∃ ip, ip = w.1 * u.1 + w.2 * u.2 := ⟨_, rfl⟩
  have hnw := nrm_nonneg w
  have hnu := nrm_nonneg u
  have hip2 : (2 * ip) ^ 2 ≤ nrm w ^ 2 := by
    have d1 : det2 w (u + w) = D := by
      rw [hD]; simp only [det2, Prod.fst_add, Prod.snd_add]; ring
    have d2 : det2 w (u - w) = D := by
      rw [hD]; simp only [det2, Prod.fst_sub, Prod.snd_sub]; ring
    have hp1 : nrm u ≤ nrm (u + w) := humin (u + w) ⟨L.add_mem huL hwL, by rw [d1]; exact hDu⟩
    have hm1 : nrm u ≤ nrm (u - w) := humin (u - w) ⟨L.sub_mem huL hwL, by rw [d2]; exact hDu⟩
    have e1 : nrm (u + w) = nrm u + 2 * ip + nrm w := by
      rw [hip]; simp only [nrm, Prod.fst_add, Prod.snd_add]; ring
    have e2 : nrm (u - w) = nrm u - 2 * ip + nrm w := by
      rw [hip]; simp only [nrm, Prod.fst_sub, Prod.snd_sub]; ring
    have a1 : -(nrm w) ≤ 2 * ip := by linarith
    have a2 : 2 * ip ≤ nrm w := by linarith
    nlinarith
  -- every lattice vector is an integral combination of `w` and `u`
  have hspan : ∀ v ∈ L, ∃ m n : ℤ, v = m • w + n • u := by
    intro v hv
    obtain ⟨m, hm⟩ := round_exists (det2 v u) D hDu
    obtain ⟨n, hn⟩ := round_exists (det2 w v) D hDu
    obtain ⟨A', hA'⟩ : ∃ A', A' = det2 v u - m * D := ⟨_, rfl⟩
    obtain ⟨B', hB'⟩ : ∃ B', B' = det2 w v - n * D := ⟨_, rfl⟩
    obtain ⟨v', hv'e⟩ : ∃ v', v' = v - m • w - n • u := ⟨_, rfl⟩
    rw [← hA'] at hm
    rw [← hB'] at hn
    have hv' : v' ∈ L := hv'e ▸ L.sub_mem (L.sub_mem hv (L.zsmul_mem hwL m)) (L.zsmul_mem huL n)
    have hc1 : D * v'.1 = A' * w.1 + B' * u.1 := by
      rw [hv'e, hA', hB', hD]; simp only [det2, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; ring
    have hc2 : D * v'.2 = A' * w.2 + B' * u.2 := by
      rw [hv'e, hA', hB', hD]; simp only [det2, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; ring
    have hnorm : D ^ 2 * nrm v' = A' ^ 2 * nrm w + 2 * A' * B' * ip + B' ^ 2 * nrm u := by
      have : D ^ 2 * nrm v' = (D * v'.1) ^ 2 + (D * v'.2) ^ 2 := by unfold nrm; ring
      rw [this, hc1, hc2, hip]; simp only [nrm]; ring
    have hdetv' : det2 w v' = B' := by
      rw [hv'e, hB', hD]
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hD2 : 0 < D ^ 2 := by positivity
    by_cases hB : B' = 0
    · by_cases hA : A' = 0
      · refine ⟨m, n, ?_⟩
        have e1 : v'.1 = 0 := by
          have : D * v'.1 = 0 := by rw [hc1, hA, hB]; ring
          exact (mul_eq_zero.mp this).resolve_left hDu
        have e2 : v'.2 = 0 := by
          have : D * v'.2 = 0 := by rw [hc2, hA, hB]; ring
          exact (mul_eq_zero.mp this).resolve_left hDu
        have h0 : v - m • w - n • u = 0 := by rw [← hv'e]; exact Prod.ext e1 e2
        rw [← sub_eq_zero, ← h0]; abel
      · exfalso
        have hv'0 : v' ≠ 0 := by
          intro h0
          have e1 : A' * w.1 = 0 := by
            have := hc1; rw [h0, hB, Prod.fst_zero, mul_zero, zero_mul, add_zero] at this
            exact this.symm
          have e2 : A' * w.2 = 0 := by
            have := hc2; rw [h0, hB, Prod.snd_zero, mul_zero, zero_mul, add_zero] at this
            exact this.symm
          exact hw0 (Prod.ext ((mul_eq_zero.mp e1).resolve_left hA)
            ((mul_eq_zero.mp e2).resolve_left hA))
        have hwv := hwmin v' ⟨hv', hv'0⟩
        have hb4 : 4 * (D ^ 2 * nrm v') ≤ D ^ 2 * nrm w := by
          rw [hnorm, hB]; nlinarith [mul_le_mul_of_nonneg_right hm hnw]
        have : nrm v' ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left hwv hD2.le]
        exact hv'0 (nrm_eq_zero.mp (le_antisymm this (nrm_nonneg v')))
    · exfalso
      have huv := humin v' ⟨hv', by rw [hdetv']; exact hB⟩
      have t1 : (2 * A') ^ 2 * nrm w ≤ D ^ 2 * nrm u := by
        calc (2 * A') ^ 2 * nrm w ≤ D ^ 2 * nrm w := mul_le_mul_of_nonneg_right hm hnw
          _ ≤ D ^ 2 * nrm u := mul_le_mul_of_nonneg_left hwu hD2.le
      have t2 : (2 * B') ^ 2 * nrm u ≤ D ^ 2 * nrm u := mul_le_mul_of_nonneg_right hn hnu
      have t3 : (2 * A') * (2 * B') * (2 * ip) ≤ D ^ 2 * nrm u :=
        (trip_bound hm hn hip2 hnw).trans (mul_le_mul_of_nonneg_left hwu hD2.le)
      have hb4 : 4 * (D ^ 2 * nrm v') ≤ 3 * (D ^ 2 * nrm u) := by
        rw [hnorm]; nlinarith
      have : nrm u ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left huv hD2.le]
      exact hu0 (nrm_eq_zero.mp (le_antisymm this hnu))
  -- `D` divides `p` and `p` divides `D`
  obtain ⟨m1, n1, h1⟩ := hspan e he
  obtain ⟨m2, n2, h2⟩ := hspan f hf
  have hDe : det2 e f = (m1 * n2 - n1 * m2) * D := by
    rw [h1, h2, hD]; simp only [det2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have hDp : D ∣ p := by
    rcases hdet with h | h
    · exact ⟨m1 * n2 - n1 * m2, by rw [← h, hDe]; ring⟩
    · exact ⟨-(m1 * n2 - n1 * m2), by rw [← neg_neg p, ← h, hDe]; ring⟩
  have hpD : p ∣ D := hD ▸ hdiv w hwL u huL
  have hD2 : D ^ 2 = p ^ 2 := by
    have := Int.natAbs_eq_of_dvd_dvd hDp hpD
    rcases Int.natAbs_eq_natAbs_iff.mp this with h | h <;> rw [h]; ring
  have hlag : nrm w * nrm u = ip ^ 2 + D ^ 2 := by rw [hip, hD]; simp only [nrm, det2]; ring
  refine ⟨w, hwL, hw0, fun v hv hv0 => hwmin v ⟨hv, hv0⟩, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hwu hnw]

/-! ### Representations of a prime as a sum of two squares -/

private lemma reps_aux {q a b c d : ℤ} (hq : q ≠ 0) (h1 : a ^ 2 + b ^ 2 = q) (h2 : c ^ 2 + d ^ 2 =
    q)
    (hd : q ∣ a * c + b * d) :
    (c, d) = (a, b) ∨ (c, d) = (-a, -b) ∨ (c, d) = (-b, a) ∨ (c, d) = (b, -a) := by
  obtain ⟨m, hm⟩ := hd
  have hL : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = q ^ 2 := by
    linear_combination (c ^ 2 + d ^ 2) * h1 + q * h2
  rw [hm] at hL
  have hq2 : 0 < q ^ 2 := by positivity
  have hm2 : m ^ 2 ≤ 1 := by
    have : q ^ 2 * m ^ 2 ≤ q ^ 2 * 1 := by nlinarith [sq_nonneg (a * d - b * c)]
    exact le_of_mul_le_mul_left this hq2
  have E1 : q * c = a * (a * c + b * d) - b * (a * d - b * c) := by linear_combination (-c) * h1
  have E2 : q * d = b * (a * c + b * d) + a * (a * d - b * c) := by linear_combination (-d) * h1
  have hmr : m = -1 ∨ m = 0 ∨ m = 1 := by
    have : -1 ≤ m := by nlinarith
    have : m ≤ 1 := by nlinarith
    omega
  rcases hmr with rfl | rfl | rfl
  · have hr : a * d - b * c = 0 := by
      have : (a * d - b * c) ^ 2 = 0 := by nlinarith [sq_nonneg (a * d - b * c)]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    right; left
    rw [hm, hr] at E1 E2
    rw [Prod.mk.injEq]
    exact ⟨mul_left_cancel₀ hq (by rw [E1]; ring), mul_left_cancel₀ hq (by rw [E2]; ring)⟩
  · have hr : (a * d - b * c) ^ 2 = q ^ 2 := by simpa using hL
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr with hr | hr <;> rw [hm, hr] at E1 E2
    · right; right; left
      rw [Prod.mk.injEq]
      exact ⟨mul_left_cancel₀ hq (by rw [E1]; ring), mul_left_cancel₀ hq (by rw [E2]; ring)⟩
    · right; right; right
      rw [Prod.mk.injEq]
      exact ⟨mul_left_cancel₀ hq (by rw [E1]; ring), mul_left_cancel₀ hq (by rw [E2]; ring)⟩
  · have hr : a * d - b * c = 0 := by
      have : (a * d - b * c) ^ 2 = 0 := by nlinarith [sq_nonneg (a * d - b * c)]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    left
    rw [hm, hr] at E1 E2
    rw [Prod.mk.injEq]
    exact ⟨mul_left_cancel₀ hq (by rw [E1]; ring), mul_left_cancel₀ hq (by rw [E2]; ring)⟩

/-- The eight representations of a prime as a sum of two squares. -/
private def eight (a b : ℤ) : Finset (ℤ × ℤ) :=
  [(a, b), (-a, -b), (-b, a), (b, -a), (a, -b), (-a, b), (b, a), (-b, -a)].toFinset

private lemma mem_eight {q a b c d : ℤ} (hq : Prime q) (h1 : a ^ 2 + b ^ 2 = q)
    (h2 : c ^ 2 + d ^ 2 = q) : (c, d) ∈ eight a b := by
  have key : q ∣ (a * c + b * d) * (a * c + b * (-d)) :=
    ⟨c ^ 2 - b ^ 2, by linear_combination c ^ 2 * h1 - b ^ 2 * h2⟩
  rcases hq.dvd_or_dvd key with h | h
  · rcases reps_aux hq.ne_zero h1 h2 h with h | h | h | h <;> rw [h] <;> simp [eight]
  · have h2' : c ^ 2 + (-d) ^ 2 = q := by rw [neg_sq]; exact h2
    rcases reps_aux hq.ne_zero h1 h2' h with h | h | h | h <;>
    · obtain ⟨hc, hd⟩ := Prod.mk.inj h
      have hdd : d = -(-d) := (neg_neg d).symm
      rw [hdd, hc, hd]; simp [eight]

/-- Lattice points of norm exactly `n`. -/
private def reps (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter (fun v => nrm v = n)

private lemma nrm_of_mem_reps {v : ℤ × ℤ} {n : ℕ} (h : v ∈ reps n) : nrm v = n := by
  unfold reps at h; exact (Finset.mem_filter.mp h).2

private lemma card_reps_le {n : ℕ} (hn : n.Prime) : (reps n).card ≤ 8 := by
  rcases (reps n).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · rw [h]; simp
  · calc (reps n).card ≤ (eight v.1 v.2).card := by
          apply Finset.card_le_card
          intro w hw
          exact mem_eight (Nat.prime_iff_prime_int.mp hn) (nrm_of_mem_reps hv) (nrm_of_mem_reps hw)
      _ ≤ 8 := List.toFinset_card_le _

private lemma mem_reps {v : ℤ × ℤ} {n : ℕ} (h : nrm v = n) : v ∈ reps n := by
  simp only [reps, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have a1 := Int.le_self_sq v.1; have a2 := Int.le_self_sq (-v.1)
  have b1 := Int.le_self_sq v.2; have b2 := Int.le_self_sq (-v.2)
  rw [neg_sq] at a2 b2
  have c1 := sq_nonneg v.1; have c2 := sq_nonneg v.2
  unfold nrm at h
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · unfold nrm; exact h

private lemma dvd_of_dvd_sq_add_sq {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : ℓ % 4 = 3) {x y : ℤ}
    (h : (ℓ : ℤ) ∣ x ^ 2 + y ^ 2) : (ℓ : ℤ) ∣ x ∧ (ℓ : ℤ) ∣ y := by
  have := Fact.mk hℓ
  have hx : (x : ZMod ℓ) ^ 2 + (y : ZMod ℓ) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr h; push_cast at this; exact this
  by_cases hy : (y : ZMod ℓ) = 0
  · have hx2 : (x : ZMod ℓ) ^ 2 = 0 := by rw [hy] at hx; simpa using hx
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (pow_eq_zero_iff two_ne_zero |>.mp hx2),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hy⟩
  · exfalso
    have hsq : IsSquare (-1 : ZMod ℓ) := ⟨x / y, by
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hy hy)]; linear_combination -hx⟩
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h3

/-- The numbers `2` and `ℓ ≡ 1 (mod 4)` with `ℓ ≤ X`. -/
private def admissible (X : ℕ) : Set ℕ := {ℓ | ℓ = 2 ∨ (ℓ % 4 = 1 ∧ ℓ ≤ X)}

private lemma admissible_mono {X Y : ℕ} (h : X ≤ Y) : admissible X ⊆ admissible Y := by
  rintro ℓ (h2 | ⟨h1, hX⟩)
  · exact Or.inl h2
  · exact Or.inr ⟨h1, hX.trans h⟩

private lemma mem_admissible_of_prime {ℓ X : ℕ} (hℓ : ℓ.Prime) (h3 : ℓ % 4 ≠ 3) (hX : ℓ ≤ X) :
    ℓ ∈ admissible X := by
  rcases hℓ.eq_two_or_odd with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by omega, hX⟩

variable {p : ℕ} [hpf : Fact p.Prime]

private lemma two_ne_zero_zmod (hp1 : p % 4 = 1) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  have := hpf.out.two_le
  omega

private lemma lam_ne_zero {lam : ZMod p} (hlam : lam ^ 2 = -1) : lam ≠ 0 := by
  rintro rfl
  have : (1 : ZMod p) = 0 := by linear_combination hlam
  exact one_ne_zero this

/-- `t = (A + Bλ)/(A - Bλ)`, with `A² + B²` supported on `2` and the primes `≡ 1 (mod 4)` below `p`.
-/
private def TorusWit (lam t : ZMod p) (A B : ℤ) : Prop :=
  ((A : ZMod p) - B * lam ≠ 0) ∧ ((A : ZMod p) + B * lam = t * (A - B * lam)) ∧
    ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ A ^ 2 + B ^ 2 → ℓ ∈ admissible (p - 1)

private def torusGroup {lam : ZMod p} (hlam : lam ^ 2 = -1) : Subgroup (ZMod p)ˣ where
  carrier := {u | ∃ A B : ℤ, TorusWit lam (u : ZMod p) A B}
  one_mem' := by
    refine ⟨1, 0, by simp, by simp, fun ℓ hℓ h => ?_⟩
    have : (ℓ : ℤ) ∣ 1 := by simpa using h
    have := Int.eq_one_of_dvd_one (by positivity) this
    exact absurd (by exact_mod_cast this) hℓ.ne_one
  mul_mem' := by
    rintro u v ⟨A1, B1, h1, h2, h3⟩ ⟨A2, B2, k1, k2, k3⟩
    have e1 : (((A1 * A2 - B1 * B2 : ℤ) : ZMod p) - ((A1 * B2 + A2 * B1 : ℤ) : ZMod p) * lam) =
        ((A1 : ZMod p) - B1 * lam) * (A2 - B2 * lam) := by
      push_cast; linear_combination (-((B1 : ZMod p) * B2)) * hlam
    have e2 : (((A1 * A2 - B1 * B2 : ℤ) : ZMod p) + ((A1 * B2 + A2 * B1 : ℤ) : ZMod p) * lam) =
        ((A1 : ZMod p) + B1 * lam) * (A2 + B2 * lam) := by
      push_cast; linear_combination (-((B1 : ZMod p) * B2)) * hlam
    refine ⟨A1 * A2 - B1 * B2, A1 * B2 + A2 * B1, ?_, ?_, ?_⟩
    · rw [e1]; exact mul_ne_zero h1 k1
    · rw [e2, e1, h2, k2, Units.val_mul]; ring
    · intro ℓ hℓ hd
      have : (A1 * A2 - B1 * B2) ^ 2 + (A1 * B2 + A2 * B1) ^ 2 =
          (A1 ^ 2 + B1 ^ 2) * (A2 ^ 2 + B2 ^ 2) := by ring
      rw [this] at hd
      rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hd with h | h
      exacts [h3 ℓ hℓ h, k3 ℓ hℓ h]
  inv_mem' := by
    rintro u ⟨A, B, h1, h2, h3⟩
    refine ⟨A, -B, ?_, ?_, ?_⟩
    · push_cast
      rw [show (A : ZMod p) - -(B : ZMod p) * lam = A + B * lam by ring, h2]
      exact mul_ne_zero u.ne_zero h1
    · push_cast
      rw [show (A : ZMod p) - -(B : ZMod p) * lam = A + B * lam by ring, h2, ← mul_assoc,
        inv_mul_cancel₀ u.ne_zero, one_mul]
      ring
    · intro ℓ hℓ hd; exact h3 ℓ hℓ (by simpa using hd)

/-- The lattice `L_t = {(a, b) : a + bλ = t (a - bλ)}`. -/
private def latt (lam t : ZMod p) : AddSubgroup (ℤ × ℤ) where
  carrier := {v | (v.1 : ZMod p) + v.2 * lam = t * (v.1 - v.2 * lam)}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Int.cast_add] at *
    linear_combination hv + hw
  neg_mem' := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Int.cast_neg] at *
    linear_combination -hv

private lemma mem_latt {lam t : ZMod p} {v : ℤ × ℤ} :
    v ∈ latt lam t ↔ (v.1 : ZMod p) + v.2 * lam = t * (v.1 - v.2 * lam) := Iff.rfl

private lemma bad_vec (hp1 : p % 4 = 1) {lam : ZMod p} (hlam : lam ^ 2 = -1) (t : ZMod p)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hbad : ¬ ∃ A B : ℤ, TorusWit lam t A B) :
    ∃ w : ℤ × ℤ, w ∈ latt lam t ∧ ((w.1 : ZMod p) - w.2 * lam ≠ 0) ∧
      ∃ n : ℕ, nrm w = n ∧ n.Prime ∧ p < n ∧ 6 * n ≤ 7 * p ∧ n % 4 = 1 := by
  have hp := hpf.out
  have hp5 : 5 ≤ p := by have := hp.two_le; have := hp.ne_one; omega
  have hp2 := two_ne_zero_zmod hp1
  have hl0 := lam_ne_zero hlam
  have h1t : (1 : ZMod p) - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
  set μ : ZMod p := -(1 + t) * lam / (1 - t) with hμ
  have he : ((μ.val : ℤ), (1 : ℤ)) ∈ latt lam t := by
    rw [mem_latt]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one, one_mul]
    rw [hμ]; field_simp; ring
  have hf : ((p : ℤ), (0 : ℤ)) ∈ latt lam t := by
    rw [mem_latt]; simp
  have hdet : det2 ((μ.val : ℤ), 1) ((p : ℤ), 0) = (p : ℤ) ∨
      det2 ((μ.val : ℤ), 1) ((p : ℤ), 0) = -(p : ℤ) := by
    right; simp [det2]
  have hdiv : ∀ v ∈ latt lam t, ∀ w ∈ latt lam t, (p : ℤ) ∣ det2 v w := by
    intro v hv w hw
    rw [mem_latt] at hv hw
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : (1 - t) * ((det2 v w : ℤ) : ZMod p) = 0 := by
      simp only [det2]; push_cast
      linear_combination (w.2 : ZMod p) * hv - (v.2 : ZMod p) * hw
    exact (mul_eq_zero.mp this).resolve_left h1t
  obtain ⟨w, hwL, hw0, hwmin, hwb⟩ :=
    hermite (latt lam t) p (by exact_mod_cast hp.pos) _ _ he hf hdet hdiv
  have hwL' := (mem_latt).mp hwL
  have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  have hnw := nrm_nonneg w
  have hwpos : 0 < nrm w := lt_of_le_of_ne hnw (fun h => hw0 (nrm_eq_zero.mp h.symm))
  -- (i) `p` does not divide both coordinates
  have hnd : ¬ ((p : ℤ) ∣ w.1 ∧ (p : ℤ) ∣ w.2) := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hN : nrm w = (p : ℤ) ^ 2 * (a ^ 2 + b ^ 2) := by simp only [nrm, ha, hb]; ring
    have hs : 1 ≤ a ^ 2 + b ^ 2 := by
      by_contra hcon
      have : a ^ 2 + b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      rw [hN, this, mul_zero] at hwpos; exact lt_irrefl _ hwpos
    have h1 : (p : ℤ) ^ 2 ≤ nrm w := by rw [hN]; nlinarith
    nlinarith
  -- (ii) the conjugate value is nonzero
  have hr : (w.1 : ZMod p) - w.2 * lam ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hwL'
    apply hnd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · have : 2 * (w.1 : ZMod p) = 0 := by linear_combination hwL' + h0
      exact (mul_eq_zero.mp this).resolve_left hp2
    · have : (2 * lam) * (w.2 : ZMod p) = 0 := by linear_combination hwL' - h0
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hp2 hl0)
  -- (iii) `p` does not divide the norm
  have hnp : ¬ (p : ℤ) ∣ nrm w := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ((nrm w : ℤ) : ZMod p) = t * ((w.1 : ZMod p) - w.2 * lam) ^ 2 := by
      simp only [nrm]; push_cast
      linear_combination ((w.1 : ZMod p) - w.2 * lam) * hwL' + (w.2 : ZMod p) ^ 2 * hlam
    rw [this]; exact mul_ne_zero ht0 (pow_ne_zero 2 hr)
  -- (iv) `w` is primitive
  have hprim : ∀ ℓ : ℕ, ℓ.Prime → ¬ ((ℓ : ℤ) ∣ w.1 ∧ (ℓ : ℤ) ∣ w.2) := by
    rintro ℓ hℓ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    by_cases hℓp : ℓ = p
    · subst hℓp; exact hnd ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have hℓ0 : (ℓ : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h; exact hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm
    have hw'L : ((a, b) : ℤ × ℤ) ∈ latt lam t := by
      rw [mem_latt]
      rw [ha, hb] at hwL'; push_cast at hwL'
      have : (ℓ : ZMod p) * ((a : ZMod p) + b * lam - t * (a - b * lam)) = 0 := by
        linear_combination hwL'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hℓ0)
    have hw'0 : ((a, b) : ℤ × ℤ) ≠ 0 := by
      intro h0; apply hw0
      simp only [Prod.mk_eq_zero] at h0
      exact Prod.ext (by rw [ha, h0.1, mul_zero]; rfl) (by rw [hb, h0.2, mul_zero]; rfl)
    have hmin := hwmin _ hw'L hw'0
    have hN : nrm w = (ℓ : ℤ) ^ 2 * nrm (a, b) := by simp only [nrm, ha, hb]; ring
    have hpos : 0 < nrm ((a, b) : ℤ × ℤ) :=
      lt_of_le_of_ne (nrm_nonneg _) (fun h => hw'0 (nrm_eq_zero.mp h.symm))
    have h2 : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.two_le
    have h4 : (4 : ℤ) ≤ (ℓ : ℤ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 hpos.le
    linarith
  -- (v) no prime `≡ 3 (mod 4)` divides the norm
  have h3 : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ nrm w → ℓ % 4 ≠ 3 := by
    intro ℓ hℓ hd h3
    exact hprim ℓ hℓ (dvd_of_dvd_sq_add_sq hℓ h3 hd)
  -- (vi) some prime factor of the norm is larger than `p`
  have hbig : ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : ℤ) ∣ nrm w ∧ p < ℓ := by
    by_contra hcon
    push Not at hcon
    apply hbad
    refine ⟨w.1, w.2, hr, hwL', fun ℓ hℓ hd => ?_⟩
    have hle := hcon ℓ hℓ hd
    have hne : ℓ ≠ p := by rintro rfl; exact hnp hd
    exact mem_admissible_of_prime hℓ (h3 ℓ hℓ hd) (by omega)
  obtain ⟨ℓ, hℓ, hℓd, hℓp⟩ := hbig
  have h67 : 6 * nrm w ≤ 7 * p := by nlinarith
  obtain ⟨m, hm⟩ := hℓd
  have hm1 : m = 1 := by
    have hmpos : 0 < m := by
      rcases lt_trichotomy m 0 with h | h | h
      · nlinarith [show (0 : ℤ) < ℓ by exact_mod_cast hℓ.pos]
      · rw [h, mul_zero] at hm; omega
      · exact h
    have hℓZ : (p : ℤ) < ℓ := by exact_mod_cast hℓp
    by_contra hne
    have : 2 ≤ m := by omega
    nlinarith
  rw [hm1, mul_one] at hm
  refine ⟨w, hwL, hr, ℓ, hm, hℓ, hℓp, ?_, ?_⟩
  · have : (6 : ℤ) * ℓ ≤ 7 * p := by rw [← hm]; exact h67
    exact_mod_cast this
  · have h3' := h3 ℓ hℓ (by rw [hm])
    rcases hℓ.eq_two_or_odd with h | h
    · omega
    · omega

/-- For `p ≡ 1 (mod 4)` and `λ² = -1` in `𝔽_p`, every `t ∈ 𝔽_pˣ` is `(A + Bλ)/(A - Bλ)` for a
Gaussian integer `A + B i` whose norm is supported on `2` and the primes `≡ 1 (mod 4)` below `p`. -/
private theorem torus_full (hp1 : p % 4 = 1) {lam : ZMod p} (hlam : lam ^ 2 = -1) (t : ZMod p)
    (ht : t ≠ 0) : ∃ A B : ℤ, TorusWit lam t A B := by
  classical
  have hp := hpf.out
  have hp5 : 5 ≤ p := by have := hp.two_le; have := hp.ne_one; omega
  set Φ := torusGroup hlam with hΦ
  suffices hall : ∀ u : (ZMod p)ˣ, u ∈ Φ from hall (Units.mk0 t ht)
  by_contra hne
  push Not at hne
  obtain ⟨u0, hu0⟩ := hne
  let T : Finset (ZMod p)ˣ := Finset.univ.filter (fun u => u ∉ Φ)
  let F : Finset (ZMod p)ˣ := Finset.univ.filter (fun u => u ∈ Φ)
  have hFT : F.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun x => u0 * x)
    · intro x hx
      simp only [F, T, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
      intro hmem
      apply hu0
      have := Φ.mul_mem hmem (Φ.inv_mem hx)
      simpa using this
    · intro x _ y _ hxy
      simpa using hxy
  have hsum : F.card + T.card = p - 1 := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card_units p]
  have hb : ∀ u ∈ T, ∃ w : ℤ × ℤ, w ∈ latt lam (u : ZMod p) ∧ ((w.1 : ZMod p) - w.2 * lam ≠ 0) ∧
      ∃ n : ℕ, nrm w = n ∧ n.Prime ∧ p < n ∧ 6 * n ≤ 7 * p ∧ n % 4 = 1 := by
    intro u hu
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine bad_vec hp1 hlam (u : ZMod p) u.ne_zero ?_ hu
    intro h1
    apply hu
    have : u = 1 := Units.ext h1
    rw [this]; exact Φ.one_mem
  choose! wv hwL hwr hwn using hb
  let Q : Finset ℕ := (Finset.Ioc p (7 * p / 6)).filter (fun n => n.Prime ∧ n % 4 = 1)
  let W : Finset (ℤ × ℤ) := Q.biUnion (fun n => reps n)
  let S : Finset ((ZMod p)ˣ × Bool) := T ×ˢ Finset.univ
  let g : (ZMod p)ˣ × Bool → ℤ × ℤ := fun x => cond x.2 (wv x.1) (-wv x.1)
  have hg_latt : ∀ x ∈ S, g x ∈ latt lam (x.1 : ZMod p) := by
    intro x hx
    have hx1 : x.1 ∈ T := (Finset.mem_product.mp hx).1
    simp only [g]; cases x.2
    · exact (latt lam _).neg_mem (hwL _ hx1)
    · exact hwL _ hx1
  have hg_r : ∀ x ∈ S, ((g x).1 : ZMod p) - (g x).2 * lam ≠ 0 := by
    intro x hx
    have hx1 : x.1 ∈ T := (Finset.mem_product.mp hx).1
    simp only [g]; cases x.2
    · simp only [Bool.cond_false, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
      intro h; apply hwr _ hx1; linear_combination -h
    · exact hwr _ hx1
  have hSW : S.card ≤ W.card := by
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      have hx1 : x.1 ∈ T := (Finset.mem_product.mp hx).1
      obtain ⟨n, hn, hnp, hpn, h6, h4⟩ := hwn _ hx1
      simp only [W, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, exists_prop]
      refine ⟨n, ?_, mem_reps ?_⟩
      · simp only [Q, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨hpn, by omega⟩, hnp, h4⟩
      · simp only [g]; cases x.2
        · rw [← hn]; simp [nrm]
        · exact hn
    · intro x hx y hy hxy
      have hx' := Finset.mem_coe.mp hx
      have hy' := Finset.mem_coe.mp hy
      have h1 := (mem_latt).mp (hg_latt x hx')
      have h2 := (mem_latt).mp (hg_latt y hy')
      rw [hxy] at h1
      have hrr := hg_r y hy'
      have heq : ((x.1 : ZMod p) - y.1) * (((g y).1 : ZMod p) - (g y).2 * lam) = 0 := by
        linear_combination h2 - h1
      have hu : x.1 = y.1 := Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hrr))
      have hw0 : wv y.1 ≠ 0 := by
        intro h0
        obtain ⟨n, hn, hnp, -⟩ := hwn _ (Finset.mem_product.mp hy').1
        rw [h0] at hn; simp [nrm] at hn
        exact hnp.ne_zero (by exact_mod_cast hn.symm)
      refine Prod.ext hu ?_
      simp only [g, hu] at hxy
      cases hx2 : x.2 <;> cases hy2 : y.2 <;> simp only [hx2, hy2, Bool.cond_true,
        Bool.cond_false] at hxy
      · rfl
      · exfalso; apply hw0
        have e1 := congrArg Prod.fst hxy
        have e2 := congrArg Prod.snd hxy
        simp only [Prod.fst_neg, Prod.snd_neg] at e1 e2
        exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)
      · exfalso; apply hw0
        have e1 := congrArg Prod.fst hxy
        have e2 := congrArg Prod.snd hxy
        simp only [Prod.fst_neg, Prod.snd_neg] at e1 e2
        exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega)
      · rfl
  have hWQ : W.card ≤ 8 * Q.card := by
    calc W.card ≤ ∑ n ∈ Q, (reps n).card := Finset.card_biUnion_le
      _ ≤ ∑ _n ∈ Q, 8 := Finset.sum_le_sum (fun n hn => card_reps_le
          (Finset.mem_filter.mp hn).2.1)
      _ = 8 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ : Q.card ≤ (7 * p / 6 - p) / 4 := by
    calc Q.card ≤ (Finset.Icc 1 ((7 * p / 6 - p) / 4)).card := by
          apply Finset.card_le_card_of_injOn (fun n => (n - p) / 4)
          · intro n hn
            simp only [Q, Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hn
            simp only [Finset.coe_Icc, Set.mem_Icc]
            omega
          · intro n hn n' hn' h
            simp only [Q, Finset.coe_filter, Finset.mem_Ioc, Set.mem_ofPred_eq] at hn hn'
            simp only at h
            omega
      _ = (7 * p / 6 - p) / 4 := by simp
  have hScard : S.card = 2 * T.card := by
    simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_bool]; ring
  omega

private lemma eq_one_of_ne_zero_two : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide

/-- **Small Gaussian integers generate the split torus modulo `p`.**  Let `p` be a prime and `i` a
square root of `-1` in `𝔽_p`, so `p = 2` or `p ≡ 1 (mod 4)`.  Every nonzero `t ∈ 𝔽_p` is the
quotient `(A + B i) / (A - B i)` for integers `A`, `B` such that every prime factor of `A² + B²` is
smaller than `p` and is not congruent to `3` modulo `4`. -/
theorem exists_small_gaussian_quotient {i : ZMod p} (hi : i ^ 2 = -1)
    {t : ZMod p} (ht : t ≠ 0) :
    ∃ A B : ℤ, (A : ZMod p) - B * i ≠ 0 ∧ ((A : ZMod p) + B * i) / (A - B * i) = t ∧
      ∀ l : ℕ, l.Prime → (l : ℤ) ∣ A ^ 2 + B ^ 2 → l < p ∧ l % 4 ≠ 3 := by
  rcases hpf.out.eq_two_or_odd with rfl | hodd
  · refine ⟨1, 0, by simp, by simp [eq_one_of_ne_zero_two t ht], fun l hl hd => ?_⟩
    have h1 : (l : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using hd
    exact absurd (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1)) hl.one_lt.ne'
  have hp3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hi
  obtain ⟨A, B, h1, h2, h3⟩ := torus_full (by omega) hi t ht
  have hp2 := hpf.out.two_le
  refine ⟨A, B, h1, (div_eq_iff h1).mpr h2, fun l hl hd => ?_⟩
  rcases h3 l hl hd with h | ⟨h, h'⟩ <;> omega

end D5.S3.Geometry.Rotations.RationalAxisProducts.SmallGaussianIntegers
