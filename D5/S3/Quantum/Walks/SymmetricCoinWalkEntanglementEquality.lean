/- GID: D5/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality
   generality: I
   mirror-B: D5/B/S3/Quantum/Walks/SymmetricCoinWalkEntanglementEquality
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Mirror-pair balance characterizes equality in the circular coin bound. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Walks.SymmetricCoinMaximalWalkEntanglement

/-! Exact equality in the finite-cycle Hadamard walk's full-mode entanglement bound. -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality

open SymmetricCoinMaximalWalkEntanglement
open D5.S3.Quantum.Recovery.FiniteLocalLatitudeGeometry (UnitSpinor)

-- Reuse the original proofs with their frozen declaration identities.
open private positiveOverlap overlap_real overlap_bounded positive_max phase_invariance
  pair_slice two_factor_max pair_balancing walk_pair_probabilities walk_linearity
  walk_reflection walk_succ from D5.S3.Quantum.Walks.SymmetricCoinMaximalWalkEntanglement

private lemma positive_overlap_le {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (z : ι → Fin 2 → ℝ) (hz : ∀ k, z k 0 ^ 2 + z k 1 ^ 2 = 1) :
    positiveOverlap a z ^ 2 ≤ gMax (fun k => (a k : ℂ)) := by
  have hu : unitFactors (fun k t => (z k t : ℂ)) := by
    intro k
    unfold UnitSpinor
    rw [Fin.sum_univ_two, Complex.normSq_ofReal, Complex.normSq_ofReal]
    simpa only [pow_two] using hz k
  have h := le_csSup (overlap_bounded (fun k => (a k : ℂ)))
    ⟨fun k t => (z k t : ℂ), hu, rfl⟩
  rw [overlap_real, Complex.normSq_ofReal] at h
  simpa only [gMax, pow_two] using h

/-- A balanced pair allows an optimal boundary factor to be replaced by two
positive vacuum coordinates, with every other factor in the vacuum. -/
private lemma positive_vacuum_max {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hpartner : ∀ k, ∃ l, k ≠ l ∧ b k = b l) :
    ∃ z : ι → Fin 2 → ℝ, (∀ k, 0 < z k 0) ∧ (∀ k, 0 ≤ z k 1) ∧
      (∀ k, z k 0 ^ 2 + z k 1 ^ 2 = 1) ∧
      gMax (fun k => (b k : ℂ)) = positiveOverlap b z ^ 2 := by
  classical
  obtain ⟨z, hz, hzn, hmax⟩ := positive_max b hb
  by_cases hp : ∀ k, 0 < z k 0
  · exact ⟨z, hp, fun k => hz k 1, hzn, hmax⟩
  obtain ⟨i, hi⟩ := not_forall.mp hp
  have hi0 : z i 0 = 0 := le_antisymm (le_of_not_gt hi) (hz i 0)
  obtain ⟨j, hij, hbji⟩ := hpartner i
  set s := (Finset.univ.erase i).erase j
  have hzj : z j 0 ^ 2 ≤ 1 := by linarith only [hzn j, sq_nonneg (z j 1)]
  have hzi : z i 1 ^ 2 = 1 := by simpa [hi0] using hzn i
  have hle : ∀ k, z k 0 ≤ 1 := by
    intro k
    nlinarith [hzn k, sq_nonneg (z k 1)]
  have he : ∏ k ∈ s, z k 0 ≤ 1 := Finset.prod_le_one₀ (fun k _ => hz k 0) (fun k _ => hle k)
  have hen : 0 ≤ ∏ k ∈ s, z k 0 := Finset.prod_nonneg fun k _ => hz k 0
  have hbound : gMax (fun k => (b k : ℂ)) ≤ b i ^ 2 := by
    rw [hmax, pair_slice b z i j hij]
    change (_ * z i 0 * z j 0 + (∏ k ∈ s, z k 0) * b j * z i 0 * z j 1 +
      (∏ k ∈ s, z k 0) * b i * z i 1 * z j 0) ^ 2 ≤ _
    rw [hi0]
    simp only [mul_zero, zero_mul, zero_add, mul_pow, hzi, mul_one]
    have he2 : (∏ k ∈ s, z k 0) ^ 2 ≤ 1 := by nlinarith
    calc
      _ ≤ b i ^ 2 * z j 0 ^ 2 := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right he2
          (mul_nonneg (sq_nonneg (b i)) (sq_nonneg (z j 0)))
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hzj (sq_nonneg (b i))
  let t := Real.sqrt (1 / 2)
  have ht : 0 < t := Real.sqrt_pos.2 (by norm_num)
  have ht2 : t ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  let w (k : ι) : Fin 2 → ℝ := if k = i ∨ k = j then ![t, t] else ![1, 0]
  have hwi : w i = ![t, t] := by simp [w]
  have hwj : w j = ![t, t] := by simp [w]
  have hws (k : ι) (hk : k ∈ s) : w k = ![1, 0] := by
    simp only [s, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp [w, hk.1, hk.2]
  have hwn (k : ι) : w k 0 ^ 2 + w k 1 ^ 2 = 1 := by
    by_cases hk : k = i ∨ k = j
    · norm_num [w, hk, ht2]
    · simp [w, hk]
  have hval : positiveOverlap b w = b i := by
    rw [pair_slice b w i j hij]
    change (∑ k ∈ s, b k * w k 1 * ∏ l ∈ s.erase k, w l 0) * w i 0 * w j 0 +
        (∏ k ∈ s, w k 0) * b j * w i 0 * w j 1 +
        (∏ k ∈ s, w k 0) * b i * w i 1 * w j 0 = _
    have hd : (∑ k ∈ s, b k * w k 1 * ∏ l ∈ s.erase k, w l 0) = 0 :=
      Finset.sum_eq_zero fun k hk => by simp [hws k hk]
    have he' : (∏ k ∈ s, w k 0) = 1 :=
      Finset.prod_eq_one fun k hk => by simp [hws k hk]
    simp only [hd, he', hwi, hwj, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_add, one_mul, ← hbji]
    linear_combination 2 * b i * ht2
  refine ⟨w, ?_, ?_, hwn, le_antisymm (hbound.trans_eq (by rw [hval])) (positive_overlap_le b w hwn)⟩
  · intro k
    by_cases hk : k = i ∨ k = j <;> simp [w, hk, ht]
  · intro k
    by_cases hk : k = i ∨ k = j <;> simp [w, hk, ht.le]

private lemma strict_positive_pair {ι : Type*} [Fintype ι]
    (a b : ι → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (hpartner : ∀ k, ∃ l, k ≠ l ∧ b k = b l) (i j : ι) (hij : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → a k = b k)
    (hsum : b i ^ 2 + b j ^ 2 = a i ^ 2 + a j ^ 2)
    (hprod : a i ^ 2 * a j ^ 2 < b i ^ 2 * b j ^ 2) :
    gMax (fun k => (b k : ℂ)) < gMax (fun k => (a k : ℂ)) := by
  classical
  obtain ⟨z, hz, hz', hzn, hmax⟩ := positive_vacuum_max b hb hpartner
  let s := (Finset.univ.erase i).erase j
  let d := ∑ k ∈ s, b k * z k 1 * ∏ l ∈ s.erase k, z l 0
  let e := ∏ k ∈ s, z k 0
  have hd : 0 ≤ d := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (hb k) (hz' k)) (Finset.prod_nonneg fun l _ => (hz l).le)
  have he : 0 < e := Finset.prod_pos fun k _ => hz k
  obtain ⟨x, y, _, _, hxn, hyn, hval, _⟩ :=
    two_factor_max d e (a i) (a j) hd he.le (ha i) (ha j)
  obtain ⟨u, v, _, _, _, _, href, hopt⟩ :=
    two_factor_max d e (b i) (b j) hd he.le (hb i) (hb j)
  have hbnd := hopt (z i) (z j) (hzn i) (hzn j)
  have hslice : positiveOverlap b z =
      d * z i 0 * z j 0 + e * b j * z i 0 * z j 1 + e * b i * z i 1 * z j 0 :=
    pair_slice b z i j hij
  rw [← hslice, href, ← hmax] at hbnd
  have hdisc : 0 ≤ (d ^ 2 + e ^ 2 * (b i ^ 2 + b j ^ 2)) ^ 2 -
      4 * e ^ 4 * (b i ^ 2 * b j ^ 2) := by
    calc
      _ = (d ^ 2 + e ^ 2 * (b i ^ 2 - b j ^ 2)) ^ 2 +
          4 * d ^ 2 * e ^ 2 * b j ^ 2 := by ring
      _ ≥ 0 := by positivity
  have hlt := Real.sqrt_lt_sqrt hdisc (show
      (d ^ 2 + e ^ 2 * (b i ^ 2 + b j ^ 2)) ^ 2 - 4 * e ^ 4 * (b i ^ 2 * b j ^ 2) <
      (d ^ 2 + e ^ 2 * (a i ^ 2 + a j ^ 2)) ^ 2 - 4 * e ^ 4 * (a i ^ 2 * a j ^ 2) from by
    rw [hsum]
    nlinarith only [mul_pos (pow_pos he 4) (sub_pos.mpr hprod)])
  let w := Function.update (Function.update z j y) i x
  have hwi : w i = x := by simp [w]
  have hwj : w j = y := by simp [w, hij.symm]
  have hmem (k : ι) : k ∈ s ↔ k ≠ j ∧ k ≠ i := by simp [s]
  have hwr (k : ι) (hk : k ∈ s) : w k = z k := by
    obtain ⟨hkj, hki⟩ := (hmem k).mp hk
    simp [w, hki, hkj]
  have hwn (k : ι) : w k 0 ^ 2 + w k 1 ^ 2 = 1 := by
    by_cases hki : k = i
    · subst k; rwa [hwi]
    by_cases hkj : k = j
    · subst k; rwa [hwj]
    rw [hwr k ((hmem k).mpr ⟨hkj, hki⟩)]
    exact hzn k
  have hed : (∑ k ∈ s, a k * w k 1 * ∏ l ∈ s.erase k, w l 0) = d := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkj, hki⟩ := (hmem k).mp hk
    rw [hrest k hki hkj, hwr k hk]
    congr 1
    exact Finset.prod_congr rfl fun l hl => congrFun (hwr l (Finset.mem_of_mem_erase hl)) 0
  have hee : (∏ k ∈ s, w k 0) = e :=
    Finset.prod_congr rfl fun k hk => congrFun (hwr k hk) 0
  have hwp := pair_slice a w i j hij
  change positiveOverlap a w =
    (∑ k ∈ s, a k * w k 1 * ∏ l ∈ s.erase k, w l 0) * w i 0 * w j 0 +
      (∏ k ∈ s, w k 0) * a j * w i 0 * w j 1 +
      (∏ k ∈ s, w k 0) * a i * w i 1 * w j 0 at hwp
  rw [hed, hee, hwi, hwj] at hwp
  apply lt_of_lt_of_le _ (positive_overlap_le a w hwn)
  rw [hwp, hval]
  rw [hsum] at hbnd hlt
  linarith only [hbnd, hlt]

private lemma strict_pair {ι : Type*} [Fintype ι]
    (lam μ : ι → ℂ)
    (hpartner : ∀ k, ∃ l, k ≠ l ∧ Complex.normSq (μ k) = Complex.normSq (μ l))
    (i j : ι) (hij : i ≠ j)
    (hrest : ∀ k, k ≠ i → k ≠ j → Complex.normSq (μ k) = Complex.normSq (lam k))
    (hsum : Complex.normSq (μ i) + Complex.normSq (μ j) =
      Complex.normSq (lam i) + Complex.normSq (lam j))
    (hprod : Complex.normSq (lam i) * Complex.normSq (lam j) <
      Complex.normSq (μ i) * Complex.normSq (μ j)) : gMax μ < gMax lam := by
  have hnorm (v : ι → ℂ) :
      gMax v = gMax (fun k => (‖v k‖ : ℂ)) :=
    phase_invariance v _ fun k => by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_ofReal, pow_two]
  rw [hnorm μ, hnorm lam]
  refine strict_positive_pair _ _ (fun k => norm_nonneg _) (fun k => norm_nonneg _) ?_ i j hij ?_ ?_ ?_
  · intro k
    obtain ⟨l, hkl, he⟩ := hpartner k
    exact ⟨l, hkl, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [Complex.normSq_eq_norm_sq] using he)⟩
  · intro k hki hkj
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [Complex.normSq_eq_norm_sq] using (hrest k hki hkj).symm)
  · simpa only [Complex.normSq_eq_norm_sq] using hsum
  · simpa only [Complex.normSq_eq_norm_sq] using hprod

private def pairIndex {p : ℕ} (k : Fin 2 × ZMod p) : ZMod p :=
  if k.1 = 0 then k.2 else -k.2

private lemma pair_members {p : ℕ} (k : Fin 2 × ZMod p) :
    k = (0, pairIndex k) ∨ k = (1, -pairIndex k) := by
  rcases k with ⟨b, x⟩
  fin_cases b <;> simp [pairIndex]

private lemma pair_distinct {p : ℕ} (x : ZMod p) :
    ((0, x) : Fin 2 × ZMod p) ≠ (1, -x) :=
  fun h => Fin.zero_ne_one (congrArg Prod.fst h)

private lemma profile_equality (p : ℕ) [NeZero p] (lam μ : Fin 2 × ZMod p → ℂ)
    (h : ∀ x : ZMod p,
      Complex.normSq (μ (0, x)) = Complex.normSq (μ (1, -x)) ∧
      Complex.normSq (μ (0, x)) + Complex.normSq (μ (1, -x)) =
        Complex.normSq (lam (0, x)) + Complex.normSq (lam (1, -x))) :
    gMax lam = gMax μ ↔
      ∀ x : ZMod p, Complex.normSq (lam (0, x)) = Complex.normSq (lam (1, -x)) := by
  classical
  let f (s : Finset (ZMod p)) (k : Fin 2 × ZMod p) :=
    if pairIndex k ∈ s then μ k else lam k
  have hstep (s : Finset (ZMod p)) (x : ZMod p) (hx : x ∉ s) :
      gMax (f (insert x s)) ≤ gMax (f s) := by
    apply pair_balancing (f s) (f (insert x s)) (0, x) (1, -x) (pair_distinct x)
    · intro k hki hkj
      have hn : pairIndex k ≠ x := fun he => (pair_members k).elim
        (fun hk => hki (he ▸ hk)) (fun hk => hkj (he ▸ hk))
      simp [f, hn]
    · simpa [f, pairIndex, hx] using (h x).2
    · simp only [f, pairIndex]
      have hs := congrArg (fun t : ℝ => t ^ 2) (h x).2
      have hd := sq_nonneg (Complex.normSq (lam (0, x)) - Complex.normSq (lam (1, -x)))
      have he : (Complex.normSq (μ (0, x)) - Complex.normSq (μ (1, -x))) ^ 2 = 0 := by
        rw [(h x).1]; ring
      simp [hx]
      nlinarith only [hs, hd, he]
  have hind (s : Finset (ZMod p)) : gMax (f s) ≤ gMax lam := by
    induction s using Finset.induction_on with
    | empty => simp [f]
    | insert x s hx ih => exact (hstep s x hx).trans ih
  constructor
  · intro he x
    by_contra hn
    let s := Finset.univ.erase x
    have hstrict : gMax μ < gMax (f s) := by
      refine strict_pair (f s) μ ?_ (0, x) (1, -x) (pair_distinct x) ?_ ?_ ?_
      · intro k
        rcases pair_members k with hk | hk
        · refine ⟨(1, -pairIndex k), ?_, ?_⟩
          · intro hkj
            exact Fin.zero_ne_one ((congrArg Prod.fst hk).symm.trans (congrArg Prod.fst hkj))
          · conv_lhs => rw [hk]
            exact (h _).1
        · refine ⟨(0, pairIndex k), ?_, ?_⟩
          · intro hki
            exact Fin.zero_ne_one ((congrArg Prod.fst hki).symm.trans (congrArg Prod.fst hk))
          · conv_lhs => rw [hk]
            exact (h _).1.symm
      · intro k hki hkj
        have hne : pairIndex k ≠ x := fun he' => (pair_members k).elim
          (fun hk => hki (he' ▸ hk)) (fun hk => hkj (he' ▸ hk))
        simp [f, s, hne]
      · simpa [f, s, pairIndex] using (h x).2
      · simp [f, s, pairIndex]
        have hs := congrArg (fun t : ℝ => t ^ 2) (h x).2
        have hd := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
        have he' : (Complex.normSq (μ (0, x)) - Complex.normSq (μ (1, -x))) ^ 2 = 0 := by
          rw [(h x).1]; ring
        nlinarith only [hs, hd, he']
    exact (hstrict.trans_le (hind s)).ne he.symm
  · intro hb
    apply phase_invariance
    intro k
    obtain hk | hk := pair_members k <;> rw [hk]
    · linarith only [hb (pairIndex k), (h (pairIndex k)).1, (h (pairIndex k)).2]
    · linarith only [hb (pairIndex k), (h (pairIndex k)).1, (h (pairIndex k)).2]

/-- The two real basis-coin amplitudes at mode zero and position x. -/
def amplitudeRow (p n : ℕ) (x : ZMod p) : ℝ × ℝ :=
  ((walkState p n ![1, 0] (0, x)).re, (walkState p n ![0, 1] (0, x)).re)

/-- Coefficients of the Z and X Bloch coordinates in the mirror probability difference. -/
def responseRow (p n : ℕ) (x : ZMod p) : ℝ × ℝ :=
  let (a, b) := amplitudeRow p n x
  (a ^ 2 - b ^ 2, 2 * a * b)

/-- The two Bloch coordinates measured by the real response rows. -/
def coinZX (c : Fin 2 → ℂ) : ℝ × ℝ :=
  (Complex.normSq (c 0) - Complex.normSq (c 1), 2 * (conj (c 0) * c 1).re)

private lemma response_difference (p n : ℕ) (c : Fin 2 → ℂ) (x : ZMod p) :
    Complex.normSq (walkState p n c (0, x)) - Complex.normSq (walkState p n c (1, -x)) =
      (responseRow p n x).1 * (coinZX c).1 + (responseRow p n x).2 * (coinZX c).2 := by
  obtain ⟨hr, hs⟩ := walk_reflection p n
  let a := (amplitudeRow p n x).1
  let b := (amplitudeRow p n x).2
  have ha : walkState p n ![1, 0] (0, x) = (a : ℂ) := Complex.ext rfl (hr (0, x)).1
  have hb : walkState p n ![0, 1] (0, x) = (b : ℂ) := Complex.ext rfl (hr (0, x)).2
  have he : Complex.normSq ((-1 : ℂ) ^ n) = 1 := by rw [map_pow]; norm_num
  rw [walk_linearity p n c (0, x), walk_linearity p n c (1, -x), (hs x).1, (hs x).2, ha, hb]
  rw [show c 0 * (-(-1 : ℂ) ^ n * (b : ℂ)) + c 1 * ((-1 : ℂ) ^ n * (a : ℂ)) =
    (-1 : ℂ) ^ n * (c 1 * (a : ℂ) - c 0 * (b : ℂ)) by ring]
  rw [Complex.normSq_mul, he, one_mul]
  change _ = (a ^ 2 - b ^ 2) * _ + (2 * a * b) * _
  simp only [coinZX, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- At every time on every nonempty cycle, equality holds exactly for
mirror-balanced laws, equivalently for the kernel of the real response rows. -/
theorem equality_iff (p : ℕ) [NeZero p] (n : ℕ) (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      ∀ x : ZMod p, Complex.normSq (walkState p n c (0, x)) =
        Complex.normSq (walkState p n c (1, -x))) ∧
    ((∀ x : ZMod p, Complex.normSq (walkState p n c (0, x)) =
        Complex.normSq (walkState p n c (1, -x))) ↔
      ∀ x : ZMod p, (responseRow p n x).1 * (coinZX c).1 +
        (responseRow p n x).2 * (coinZX c).2 = 0) := by
  constructor
  · unfold geometricEntanglement
    rw [sub_right_inj]
    exact profile_equality p _ _ (walk_pair_probabilities p n c hc)
  · simp only [← response_difference, sub_eq_zero]

private lemma walk_mass (p : ℕ) [NeZero p] (n : ℕ) (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    ∑ k, Complex.normSq (walkState p n c k) = 1 := by
  classical
  induction n with
  | zero =>
      rw [Fintype.sum_prod_type]
      simpa [walkState, UnitSpinor, apply_ite] using hc
  | succ n ih =>
      let ψ := walkState p n c
      let plus (x : ZMod p) := Complex.normSq ((ψ (0, x) + ψ (1, x)) / (Real.sqrt 2 : ℂ))
      let minus (x : ZMod p) := Complex.normSq ((ψ (0, x) - ψ (1, x)) / (Real.sqrt 2 : ℂ))
      have hp : (∑ x, plus (x + 1)) = ∑ x, plus x :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) plus
      have hm : (∑ x, minus (x - 1)) = ∑ x, minus x := by
        rw [show (fun x => minus (x - 1)) = fun x => minus (x + (-1 : ZMod p)) by
          funext x; rw [sub_eq_add_neg]]
        exact Equiv.sum_comp (Equiv.addRight (-1 : ZMod p)) minus
      have hs : Complex.normSq (Real.sqrt 2 : ℂ) = 2 := by
        rw [Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
      rw [walk_succ, Fintype.sum_prod_type, Fin.sum_univ_two]
      change (∑ x, plus (x + 1)) + (∑ x, minus (x - 1)) = 1
      rw [hp, hm, ← Finset.sum_add_distrib]
      rw [← ih, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      dsimp only [plus, minus]
      rw [Complex.normSq_div, Complex.normSq_div, hs]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, ψ]
      ring

private lemma nonzero_response (p : ℕ) [NeZero p] (n : ℕ) :
    ∃ x : ZMod p, responseRow p n x ≠ (0, 0) := by
  classical
  let c : Fin 2 → ℂ := ![1, 0]
  have hc : UnitSpinor c := by norm_num [UnitSpinor, c, Fin.sum_univ_two]
  have hm := walk_mass p n c hc
  by_contra! hz
  have han (x : ZMod p) : amplitudeRow p n x = (0, 0) := by
    have h1 := congrArg Prod.fst (hz x)
    have h2 := congrArg Prod.snd (hz x)
    change (amplitudeRow p n x).1 ^ 2 - (amplitudeRow p n x).2 ^ 2 = 0 at h1
    change 2 * (amplitudeRow p n x).1 * (amplitudeRow p n x).2 = 0 at h2
    have hz' : (amplitudeRow p n x).1 = 0 ∨ (amplitudeRow p n x).2 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr h
    rcases hz' with h | h
    · exact Prod.ext h (by nlinarith only [h1, h])
    · exact Prod.ext (by nlinarith only [h1, h]) h
  obtain ⟨hre, href⟩ := walk_reflection p n
  have ha (x : ZMod p) : walkState p n c (0, x) = 0 :=
    Complex.ext (congrArg Prod.fst (han x)) (hre (0, x)).1
  have hb (x : ZMod p) : walkState p n ![0, 1] (0, x) = 0 :=
    Complex.ext (congrArg Prod.snd (han x)) (hre (0, x)).2
  have hzero (k : Fin 2 × ZMod p) : walkState p n c k = 0 := by
    obtain hk | hk := pair_members k <;> rw [hk]
    · exact ha _
    · change walkState p n ![1, 0] (1, -pairIndex k) = 0
      rw [(href _).1, hb, mul_zero]
  simp [hzero] at hm

private def circular (c : Fin 2 → ℂ) : Prop :=
  c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0

private lemma circular_iff (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    circular c ↔ coinZX c = (0, 0) := by
  change (∑ i : Fin 2, Complex.normSq (c i)) = 1 at hc
  rw [Fin.sum_univ_two] at hc
  constructor
  · rintro (h | h) <;> unfold coinZX <;> rw [h] <;> ext <;>
      simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  · intro h
    have hz : Complex.normSq (c 0) = Complex.normSq (c 1) :=
      sub_eq_zero.mp (congrArg Prod.fst h)
    have hx : (conj (c 0) * c 1).re = 0 := by
      have ht := congrArg Prod.snd h
      change 2 * (conj (c 0) * c 1).re = 0 at ht
      linarith
    have hnon : c 0 ≠ 0 := by
      intro he
      simp [he] at hz hc
      linarith
    let d := c 1 / c 0
    have hd : d * c 0 = c 1 := div_mul_cancel₀ _ hnon
    have hre : d.re = 0 := by
      rw [← hd, show conj (c 0) * (d * c 0) = d * (c 0 * conj (c 0)) by ring,
        Complex.mul_conj, Complex.re_mul_ofReal] at hx
      exact (mul_eq_zero.mp hx).resolve_right (Complex.normSq_pos.mpr hnon).ne'
    have hn : Complex.normSq d = 1 := by
      dsimp [d]
      rw [Complex.normSq_div, ← hz, div_self (Complex.normSq_pos.mpr hnon).ne']
    rw [Complex.normSq_apply, hre] at hn
    have hdpm : d.im = 1 ∨ d.im = -1 := by
      have hf : (d.im - 1) * (d.im + 1) = 0 := by nlinarith only [hn]
      rcases mul_eq_zero.mp hf with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hdpm with him | him
    · exact Or.inl (hd.symm.trans (congrArg (· * c 0) (Complex.ext (by simpa using hre)
        (by simpa using him))))
    · exact Or.inr (hd.symm.trans (congrArg (· * c 0) (Complex.ext (by simpa using hre)
        (by simpa using him))))

private lemma unit_circle (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    ∀ (p : ℕ) [NeZero p] (n : ℕ),
      geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      ∀ x : ZMod p, (responseRow p n x).1 * (coinZX c).1 +
        (responseRow p n x).2 * (coinZX c).2 = 0 :=
  fun p _ n => (equality_iff p n c hc).1.trans (equality_iff p n c hc).2

/-- Two response rows span the measured plane exactly when their amplitude
rows have both nonzero determinant and nonzero dot product. -/
theorem response_rank_two_iff (p n : ℕ) :
    (∃ x y : ZMod p, (responseRow p n x).1 * (responseRow p n y).2 -
        (responseRow p n x).2 * (responseRow p n y).1 ≠ 0) ↔
    ∃ x y : ZMod p,
      (amplitudeRow p n x).1 * (amplitudeRow p n y).2 -
        (amplitudeRow p n x).2 * (amplitudeRow p n y).1 ≠ 0 ∧
      (amplitudeRow p n x).1 * (amplitudeRow p n y).1 +
        (amplitudeRow p n x).2 * (amplitudeRow p n y).2 ≠ 0 := by
  have hd (x y : ZMod p) :
      (responseRow p n x).1 * (responseRow p n y).2 -
        (responseRow p n x).2 * (responseRow p n y).1 =
      2 * ((amplitudeRow p n x).1 * (amplitudeRow p n y).2 -
        (amplitudeRow p n x).2 * (amplitudeRow p n y).1) *
      ((amplitudeRow p n x).1 * (amplitudeRow p n y).1 +
        (amplitudeRow p n x).2 * (amplitudeRow p n y).2) := by
    simp only [responseRow]
    ring
  norm_num [hd, mul_ne_zero_iff]

/-- In the rank-one case the entire response system reduces to one nonzero
homogeneous equation in Z and X. -/
theorem equality_rank_one (p : ℕ) [NeZero p] (n : ℕ)
    (hr : ∀ x y : ZMod p, (responseRow p n x).1 * (responseRow p n y).2 -
      (responseRow p n x).2 * (responseRow p n y).1 = 0) :
    ∃ x : ZMod p, responseRow p n x ≠ (0, 0) ∧
      ∀ (c : Fin 2 → ℂ), UnitSpinor c →
        (geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
          (responseRow p n x).1 * (coinZX c).1 + (responseRow p n x).2 * (coinZX c).2 = 0) := by
  obtain ⟨x, hx⟩ := nonzero_response p n
  refine ⟨x, hx, fun c hc => (unit_circle c hc p n).trans ⟨fun h => h x, ?_⟩⟩
  intro he y
  by_cases h : (responseRow p n x).1 = 0
  · have h' : (responseRow p n x).2 ≠ 0 := fun hz => hx (Prod.ext h hz)
    apply (mul_eq_zero.mp ?_).resolve_left h'
    linear_combination (responseRow p n y).2 * he - (coinZX c).1 * hr x y
  · apply (mul_eq_zero.mp ?_).resolve_left h
    linear_combination (responseRow p n y).1 * he + (coinZX c).2 * hr x y

/-- Independent response rows force precisely the two circular coin rays. -/
theorem equality_iff_circular_of_rank_two (p : ℕ) [NeZero p] (n : ℕ)
    (c : Fin 2 → ℂ) (hc : UnitSpinor c)
    (hr : ∃ x y : ZMod p, (responseRow p n x).1 * (responseRow p n y).2 -
      (responseRow p n x).2 * (responseRow p n y).1 ≠ 0) :
    geometricEntanglement (walkState p n c) = geometricEntanglement (walkState p n cStar) ↔
      c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0 := by
  change _ ↔ circular c
  rw [unit_circle c hc, circular_iff c hc]
  obtain ⟨x, y, hdet⟩ := hr
  constructor
  · intro h
    have hz : (coinZX c).1 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hdet
      linear_combination (responseRow p n y).2 * h x - (responseRow p n x).2 * h y
    have hx : (coinZX c).2 = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hdet
      linear_combination (responseRow p n x).1 * h y - (responseRow p n y).1 * h x
    exact Prod.ext hz hx
  · intro h x
    simp [h]

private lemma zero_response (p : ℕ) (x : ZMod p) :
    responseRow p 0 x = if x = 0 then (1, 0) else (0, 0) := by
  by_cases hx : x = 0 <;> norm_num [responseRow, amplitudeRow, walkState, hx]

private lemma one_response (p : ℕ) (x : ZMod p) :
    responseRow p 1 x = if x + 1 = 0 then (0, 1) else (0, 0) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_cases hx : x + 1 = 0
  · simp [responseRow, amplitudeRow, hadamardStep, walkState, hx]
    nlinarith only [hs]
  · simp [responseRow, amplitudeRow, hadamardStep, walkState, hx]

/-- The zero-step maximizing locus is Z = 0, and the one-step locus is X = 0. -/
theorem equality_zero_one (p : ℕ) [NeZero p] (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    (geometricEntanglement (walkState p 0 c) = geometricEntanglement (walkState p 0 cStar) ↔
      (coinZX c).1 = 0) ∧
    (geometricEntanglement (walkState p 1 c) = geometricEntanglement (walkState p 1 cStar) ↔
      (coinZX c).2 = 0) := by
  simp only [unit_circle c hc, zero_response, one_response]
  constructor
  · constructor
    · intro h; simpa using h 0
    · intro h x; split_ifs <;> simp [h]
  · constructor
    · intro h; simpa using h (-1)
    · intro h x; split_ifs <;> simp [h]

/-- The common maximizers over all times are precisely the two circular rays. -/
theorem all_times_iff_circular (p : ℕ) [NeZero p]
    (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    (∀ n, geometricEntanglement (walkState p n c) =
      geometricEntanglement (walkState p n cStar)) ↔
      c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0 := by
  change _ ↔ circular c
  rw [circular_iff c hc]
  constructor
  · intro h
    exact Prod.ext ((equality_zero_one p c hc).1.mp (h 0))
      ((equality_zero_one p c hc).2.mp (h 1))
  · intro h n
    exact (unit_circle c hc p n).mpr (fun x => by simp [h])

private lemma three_amplitudes (p : ℕ) (hp : 5 ≤ p) (c : Fin 2 → ℂ) :
    let d : ℂ := Real.sqrt 2
    walkState p 3 c (0, -3) = (c 0 + c 1) / d ^ 3 ∧
    walkState p 3 c (0, -1) = (2 * c 0) / d ^ 3 ∧
    walkState p 3 c (0, 1) = (-c 0 + c 1) / d ^ 3 := by
  have hpos (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hkp) (Nat.le_of_dvd hk h)
  have h2 : (2 : ZMod p) ≠ 0 := hpos 2 (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := hpos 4 (by decide) (by omega)
  have hm2 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr h2
  have hm4 : (-4 : ZMod p) ≠ 0 := neg_ne_zero.mpr h4
  have h3 : walkState p 3 c = hadamardStep p (walkState p 2 c) := walk_succ p 2 c
  have h2step : walkState p 2 c = hadamardStep p (walkState p 1 c) := walk_succ p 1 c
  have h1step : walkState p 1 c = hadamardStep p (walkState p 0 c) := walk_succ p 0 c
  dsimp only
  simp only [h3, h2step, h1step]
  simp only [hadamardStep, Fin.zero_ne_one.symm, ite_true, ite_false]
  simp only [walkState, Function.iterate_zero_apply]
  simp only [show (-3 : ZMod p) + 1 = -2 by ring,
    show (-2 : ZMod p) + 1 = -1 by ring,
    show (-2 : ZMod p) - 1 = -3 by ring,
    show (-1 : ZMod p) - 1 = -2 by ring,
    show (-3 : ZMod p) - 1 = -4 by ring,
    show (1 : ZMod p) + 1 = 2 by ring,
    show (2 : ZMod p) + 1 = 3 by ring,
    show (2 : ZMod p) - 1 = 1 by ring,
    show (3 : ZMod p) + 1 = 4 by ring,
    show (3 : ZMod p) - 1 = 2 by ring,
    neg_add_cancel, zero_add, zero_sub, sub_self, hm2, hm4, h2, h4, ite_true,
    ite_false]
  constructor
  · ring
  constructor <;> ring

/-- On cycles of size at least five the step-three rows at positions
−3, −1 and 1 are a common nonzero multiple of (1,1), (2,0) and (−1,1). -/
theorem three_step_rows (p : ℕ) (hp : 5 ≤ p) :
    let t := 1 / Real.sqrt 2 ^ 3
    amplitudeRow p 3 (-3) = (t, t) ∧ amplitudeRow p 3 (-1) = (2 * t, 0) ∧
      amplitudeRow p 3 1 = (-t, t) := by
  obtain ⟨ha, hb, hc⟩ := three_amplitudes p hp ![1, 0]
  obtain ⟨hd, he, hf⟩ := three_amplitudes p hp ![0, 1]
  dsimp only
  simp only [amplitudeRow, ha, hb, hc, hd, he, hf, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero, zero_add, mul_one, mul_zero, zero_div, neg_zero,
    ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.one_re, Complex.zero_re,
    Complex.neg_re, show (2 : ℂ).re = 2 by norm_num]
  norm_num <;> (try constructor) <;> (first | trivial | ring)

/-- Step three on cycles of size at least five has just the two circular maximizers. -/
theorem equality_three_iff_circular (p : ℕ) [NeZero p] (hp : 5 ≤ p)
    (c : Fin 2 → ℂ) (hc : UnitSpinor c) :
    geometricEntanglement (walkState p 3 c) = geometricEntanglement (walkState p 3 cStar) ↔
      c 1 = Complex.I * c 0 ∨ c 1 = -Complex.I * c 0 := by
  apply equality_iff_circular_of_rank_two p 3 c hc
  apply (response_rank_two_iff p 3).mpr
  obtain ⟨ha, hb, _⟩ := three_step_rows p hp
  have ht : 0 < 1 / Real.sqrt 2 ^ 3 := by positivity
  refine ⟨-3, -1, ?_, ?_⟩ <;> rw [ha, hb] <;> dsimp only
  · rw [mul_zero, zero_sub, neg_ne_zero]
    positivity
  · rw [mul_zero, add_zero]
    positivity

end D5.S3.Quantum.Walks.SymmetricCoinWalkEntanglementEquality
