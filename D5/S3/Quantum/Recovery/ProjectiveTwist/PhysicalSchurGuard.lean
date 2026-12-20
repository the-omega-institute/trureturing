/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard
   mirror-E: none(waiver:literal-two-anchor-physical-gram)
   anchors: []
   utility: none
   digest: Polynomial two-anchor Schur residual reconstructs actual normalized qubit spinors, including orthogonal anchors and rank-one fallback. -/
import D5.S3.Quantum.Recovery.ProjectiveTwist.QubitPivot
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalSchurGuard
noncomputable section

abbrev Spinor := ℂ × ℂ
abbrev ip := QubitPivot.overlap
abbrev mass := QubitPivot.normMass
def wedge (u v : Spinor) : ℂ := u.1*v.2-u.2*v.1

theorem ip_self (u : Spinor) : ip u u = (mass u : ℂ) := by
  apply Complex.ext
  all_goals simp [ip, mass, QubitPivot.overlap, QubitPivot.normMass, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.star_def]
  ring

theorem star_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  simpa [ip, mass, QubitPivot.overlap, QubitPivot.normMass] using ip_self (z,0)

theorem lagrange (p u v : Spinor) :
    ip p p * ip u v = star (ip p u) * ip p v + star (wedge p u) * wedge p v := by
  simp only [ip,QubitPivot.overlap,wedge,star_add,star_mul,star_star,star_sub]
  ring

variable {ι : Type*}
def Physical (G : ι → ι → ℂ) : Prop :=
  ∃ v : ι → Spinor, (∀ i, mass (v i) = 1) ∧ ∀ i j, ip (v i) (v j) = G i j

def RawPhysical (G : ι → ι → ℂ) : Prop :=
  ∃ v : ι → Spinor, ∀ i j, ip (v i) (v j) = G i j

def rawMinor (G : ι → ι → ℂ) (p q : ι) (a c : ℝ) : ℝ :=
  a*c - Complex.normSq (G p q)

def rawRem (G : ι → ι → ℂ) (p q : ι) (a : ℝ) (i : ι) : ℂ :=
  (a:ℂ) * G q i - star (G p q) * G p i

def RawGuard (G : ι → ι → ℂ) (p q : ι) (a c : ℝ) : Prop :=
  ∀ i j, (a:ℂ) * (rawMinor G p q a c : ℂ) * G i j =
    (rawMinor G p q a c : ℂ) * (star (G p i) * G p j) +
      star (rawRem G p q a i) * rawRem G p q a j

/-- For actual complex two-component columns the cleared residual is
forced, even when its anchor determinant is zero. -/
theorem raw_guard_necessary (G : ι → ι → ℂ) (p q : ι) (a c : ℝ)
    (ha : G p p = (a:ℂ)) (hc : G q q = (c:ℂ)) (h : RawPhysical G) :
    RawGuard G p q a c := by
  obtain ⟨v,hG⟩ := h
  let x := v p
  let y := v q
  have hx : ip x x = (a:ℂ) := (hG p p).trans ha
  have hy : ip y y = (c:ℂ) := (hG q q).trans hc
  have B (u : Spinor) : (a:ℂ) * ip y u - star (ip x y) * ip x u =
      star (wedge x y) * wedge x u := by
    have H := lagrange x y u
    rw [hx] at H
    rw [H]
    ring
  have K : (rawMinor G p q a c : ℂ) = star (wedge x y) * wedge x y := by
    rw [rawMinor, ← hG p q]
    change ((a*c - Complex.normSq (ip x y) : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub,Complex.ofReal_mul,← star_mul_self]
    simpa only [hy] using B y
  intro i j
  have H (i : ι) : rawRem G p q a i = star (wedge x y) * wedge x (v i) := by
    unfold rawRem
    rw [← hG q i, ← hG p q, ← hG p i]
    exact B (v i)
  rw [K, H i, H j, ← hG i j, ← hG p i, ← hG p j]
  have T := lagrange x (v i) (v j)
  rw [hx] at T
  have K' : (a:ℂ) * (star (wedge x y) * wedge x y) * ip (v i) (v j) =
      (star (wedge x y) * wedge x y) * ((a:ℂ) * ip (v i) (v j)) := by ring
  rw [K',T]
  simp only [star_mul,star_star]
  ring

/-- The raw target test uses no normalized entries and no square roots.
The two positive roots occur only in the realizing witness. -/
theorem raw_guard_sufficient (G : ι → ι → ℂ) (p q : ι) (a c : ℝ)
    (ha : 0 < a) (hminor : 0 < rawMinor G p q a c) (h : RawGuard G p q a c) :
    RawPhysical G := by
  let d := rawMinor G p q a c
  let s : ℂ := (Real.sqrt a : ℂ)
  let t : ℂ := (Real.sqrt (a*d) : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ha).ne'
  have hpos : 0 < a*d := mul_pos ha hminor
  have hn : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpos).ne'
  have hs' : star s = s := by simp [s,Complex.star_def]
  have hn' : star t = t := by simp [t,Complex.star_def]
  have hs2 : s*s = (a:ℂ) := by
    change (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = _
    rw [← Complex.ofReal_mul,← sq, Real.sq_sqrt ha.le]
  have ht2 : t*t = (a:ℂ) * (d:ℂ) := by
    change (Real.sqrt (a*d) : ℂ) * (Real.sqrt (a*d) : ℂ) = _
    rw [← Complex.ofReal_mul,← sq, Real.sq_sqrt hpos.le]
    exact Complex.ofReal_mul _ _
  refine ⟨fun i => (G p i / s, rawRem G p q a i / t),?_⟩
  intro i j
  apply (mul_left_cancel₀ (mul_ne_zero hn hn))
  calc
    t*t * ip (G p i / s, rawRem G p q a i / t)
          (G p j / s, rawRem G p q a j / t) =
        (d:ℂ) * (star (G p i) * G p j) +
          star (rawRem G p q a i) * rawRem G p q a j := by
      simp only [QubitPivot.overlap,star_div₀,hs',hn']
      have E : t*t = (s*s) * (d:ℂ) := by rw [ht2,hs2]
      -- First cancel the denominators, then use the squared roots.
      field_simp [hs,hn]
      rw [pow_two t,E, ← pow_two s]
      ring
    _ = _ := by rw [ht2]; exact (h i j).symm

theorem raw_physical_iff_guard (G : ι → ι → ℂ) (p q : ι) (a c : ℝ)
    (hA : G p p = (a:ℂ)) (hC : G q q = (c:ℂ))
    (ha : 0 < a) (hminor : 0 < rawMinor G p q a c) :
    RawPhysical G ↔ RawGuard G p q a c :=
  ⟨raw_guard_necessary G p q a c hA hC,raw_guard_sufficient G p q a c ha hminor⟩

/-- With a positive anchor and minor, the complementary block determines
whether a Hermitian raw table admits a two-spinor realization. -/
theorem raw_physical_iff_complement (G : ι → ι → ℂ) (p q : ι) (a c : ℝ)
    (hA : G p p = (a:ℂ)) (hC : G q q = (c:ℂ))
    (hpos : 0 < a) (hminor : 0 < rawMinor G p q a c)
    (hh : ∀ i j, star (G i j) = G j i) :
    RawPhysical G ↔
      ∀ i j, i ≠ p → i ≠ q → j ≠ p → j ≠ q →
        (a:ℂ) * (rawMinor G p q a c : ℂ) * G i j =
          (rawMinor G p q a c : ℂ) * (star (G p i) * G p j) +
            star (rawRem G p q a i) * rawRem G p q a j := by
  rw [raw_physical_iff_guard G p q a c hA hC hpos hminor]
  let d : ℂ := (rawMinor G p q a c : ℂ)
  let R (i j : ι) : Prop :=
    (a:ℂ) * d * G i j = d * (star (G p i) * G p j) +
      star (rawRem G p q a i) * rawRem G p q a j
  have hd : star d = d := by simp [d,Complex.star_def]
  have ha : star (a:ℂ) = (a:ℂ) := by simp [Complex.star_def]
  have h0 : rawRem G p q a p = 0 := by
    rw [rawRem,hA,hh]
    ring
  have h1 : rawRem G p q a q = d := by
    rw [rawRem,hC,star_mul_self]
    simp [d,rawMinor]
  have hp (j : ι) : R p j := by
    change (a:ℂ) * d * G p j = d * (star (G p p) * G p j) +
      star (rawRem G p q a p) * rawRem G p q a j
    rw [h0,hA,ha,star_zero,zero_mul,add_zero]
    ring
  have hq (j : ι) : R q j := by
    change (a:ℂ) * d * G q j = d * (star (G p q) * G p j) +
      star (rawRem G p q a q) * rawRem G p q a j
    rw [h1,hd,rawRem]
    ring
  have hswap (i j : ι) (T : R i j) : R j i := by
    have E := congrArg (fun z : ℂ => star z) T
    simp only [R] at E ⊢
    simp only [star_add,star_mul,star_star,ha,hd,hh] at E
    rw [hh p j]
    convert E using 1 <;> ring
  constructor
  · exact fun h i j _ _ _ _ => h i j
  · intro h i j
    change R i j
    by_cases hi : i = p
    · subst i; exact hp j
    by_cases hi' : i = q
    · subst i; exact hq j
    by_cases hj : j = p
    · subst j; exact hswap _ _ (hp i)
    by_cases hj' : j = q
    · subst j; exact hswap _ _ (hq i)
    exact h i j hi hi' hj hj'

def RawRankOneAt (G : ι → ι → ℂ) (p : ι) (a : ℝ) : Prop :=
  ∀ i j, (a:ℂ) * G i j = star (G p i) * G p j

theorem raw_realize_rankOne (G : ι → ι → ℂ) (p : ι) (a : ℝ) (ha : 0 < a)
    (h : RawRankOneAt G p a) : RawPhysical G := by
  let s : ℂ := (Real.sqrt a : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ha).ne'
  have hs' : star s = s := by simp [s,Complex.star_def]
  have hs2 : s*s = (a:ℂ) := by
    change (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = _
    rw [← Complex.ofReal_mul,← sq, Real.sq_sqrt ha.le]
  refine ⟨fun i => (G p i / s,0),?_⟩
  intro i j
  apply (mul_left_cancel₀ (mul_ne_zero hs hs))
  rw [hs2, h i j, ← hs2]
  simp only [QubitPivot.overlap, star_div₀, hs', star_zero, zero_mul, add_zero]
  field_simp

theorem raw_gap_eq (G : ι → ι → ℂ) (p q : ι) (a c : ℝ)
    (hA : G p p = (a:ℂ)) (hC : G q q = (c:ℂ)) (v : ι → Spinor)
    (hv : ∀ i j, ip (v i) (v j) = G i j) :
    rawMinor G p q a c = Complex.normSq (wedge (v p) (v q)) := by
  have E := lagrange (v p) (v q) (v q)
  rw [hv, hv, hA, hC, hv, star_mul_self, star_mul_self] at E
  have H := congrArg Complex.re E
  simp at H
  rw [rawMinor]
  linarith only [H]

/-- Exhaustive raw coherent-table criterion, with one positive reference
diagonal. If all two-anchor minors vanish, switch to the literal one-row
factorization instead of dividing by zero. -/
theorem raw_physical_iff_pivot_or_rankOne (G : ι → ι → ℂ) (p : ι) (diag : ι → ℝ)
    (hd : ∀ i, G i i = (diag i:ℂ)) (ha : 0 < diag p) :
    RawPhysical G ↔ RawRankOneAt G p (diag p) ∨
      ∃ q, 0 < rawMinor G p q (diag p) (diag q) ∧ RawGuard G p q (diag p) (diag q) := by
  constructor
  · intro h
    by_cases hp : ∃ q, 0 < rawMinor G p q (diag p) (diag q)
    · obtain ⟨q,hq⟩ := hp
      exact Or.inr ⟨q,hq,raw_guard_necessary G p q _ _ (hd p) (hd q) h⟩
    · left
      obtain ⟨v,hv⟩ := h
      have hz (q : ι) : wedge (v p) (v q) = 0 := by
        apply Complex.normSq_eq_zero.1
        have hle : rawMinor G p q (diag p) (diag q) ≤ 0 :=
          le_of_not_gt (fun hq => hp ⟨q,hq⟩)
        rw [raw_gap_eq G p q _ _ (hd p) (hd q) v hv] at hle
        exact le_antisymm hle (Complex.normSq_nonneg _)
      intro i j
      have E := lagrange (v p) (v i) (v j)
      rw [hv,hv,hv,hv,hd,hz i,hz j] at E
      simpa using E
  · rintro (h | ⟨q,hq,h⟩)
    · exact raw_realize_rankOne G p _ ha h
    · exact raw_guard_sufficient G p q _ _ ha hq h

/-- Positive raw diagonal gives the canonical normalized table consumed
by the physical one-triangle phase readout. -/
def normalizeRaw (G : ι → ι → ℂ) (diag : ι → ℝ) (i j : ι) : ℂ :=
  G i j / ((Real.sqrt (diag i) : ℂ) * (Real.sqrt (diag j) : ℂ))

theorem normalize_raw_physical (G : ι → ι → ℂ) (diag : ι → ℝ)
    (hd : ∀ i, G i i = (diag i:ℂ)) (hpos : ∀ i, 0 < diag i)
    (h : RawPhysical G) : Physical (normalizeRaw G diag) := by
  obtain ⟨v,hv⟩ := h
  let s (i : ι) : ℂ := (Real.sqrt (diag i) : ℂ)
  have hs (i : ι) : s i ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (hpos i)).ne'
  have hs' (i : ι) : star (s i) = s i := by simp [s,Complex.star_def]
  have hs2 (i : ι) : s i*s i = (diag i:ℂ) := by
    change (Real.sqrt (diag i) : ℂ) * (Real.sqrt (diag i) : ℂ) = _
    rw [← Complex.ofReal_mul,← sq, Real.sq_sqrt (hpos i).le]
  let w (i : ι) : Spinor := ((v i).1 / s i,(v i).2 / s i)
  have hw (i j : ι) : ip (w i) (w j) = normalizeRaw G diag i j := by
    change ip (w i) (w j) = G i j / (s i*s j)
    rw [← hv]
    simp only [QubitPivot.overlap,w,star_div₀,hs']
    field_simp
  refine ⟨w,?_,hw⟩
  intro i
  have H := hw i i
  change ip (w i) (w i) = G i i / (s i*s i) at H
  rw [hd, hs2, div_self (Complex.ofReal_ne_zero.mpr (hpos i).ne'),ip_self] at H
  exact_mod_cast H


def cycle (G : ι → ι → ℂ) (J : Fin 3 → ι) : ℂ :=
  G (J 0) (J 1) * G (J 1) (J 2) * G (J 2) (J 0)

def principalReadout (G : ι → ι → ℂ) (J : Fin 3 → ι) : ℝ :=
  (Matrix.of fun i j : Fin 3 => 2 * Complex.normSq (G (J i) (J j)) - 1).det

/-- For positive raw Gram data, the selected maximal minor can be read
from the normalized pair probabilities before any oriented readout. -/
theorem normalized_cycles_eq_of_raw_readouts
    (G H : ι → ι → ℂ) (a b : ι → ℝ)
    (hG : RawPhysical G) (hH : RawPhysical H)
    (hGa : ∀ i, G i i = (a i : ℂ)) (hHb : ∀ i, H i i = (b i : ℂ))
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hpair : ∀ i j, Complex.normSq (normalizeRaw G a i j) =
      Complex.normSq (normalizeRaw H b i j))
    (A : Fin 3 → ι)
    (hmax : ∀ J, principalReadout (normalizeRaw G a) J ≤
      principalReadout (normalizeRaw G a) A)
    (hpivot : (cycle (normalizeRaw G a) A).im = (cycle (normalizeRaw H b) A).im)
    (J : Fin 3 → ι) : cycle (normalizeRaw G a) J = cycle (normalizeRaw H b) J := by
  obtain ⟨u, hu, hGu⟩ := normalize_raw_physical G a hGa ha hG
  obtain ⟨v, hv, hHv⟩ := normalize_raw_physical H b hHb hb hH
  change ∀ i, QubitPivot.normMass (u i) = 1 at hu
  change ∀ i j, QubitPivot.overlap (u i) (u j) = normalizeRaw G a i j at hGu
  have cycle_eq {R : ι → ι → ℂ} {w : ι → Spinor} (hR : ∀ i j, ip (w i) (w j) = R i j)
      (K : Fin 3 → ι) :
      QubitPivot.cyclic (w (K 0)) (w (K 1)) (w (K 2)) = cycle R K := by
    simp only [QubitPivot.cyclic, cycle, hR]
  have minor_eq (K : Fin 3 → ι) :
      (QubitPivot.mixed (QubitPivot.rayPanel (u ∘ K))
        (QubitPivot.rayPanel (u ∘ K))).det = principalReadout (normalizeRaw G a) K := by
    unfold principalReadout
    congr 1
    ext i j
    change QubitPivot.dot3 (QubitPivot.bloch (u (K i))) (QubitPivot.bloch (u (K j))) =
      2 * Complex.normSq (normalizeRaw G a (K i) (K j)) - 1
    rw [QubitPivot.bloch_pair, hu (K i), hu (K j), one_mul, hGu]
  rw [← cycle_eq hGu J, ← cycle_eq hHv J]
  apply QubitPivot.full_triangle_readout u v hu hv _ A _ _ J
  · intro i j
    change Complex.normSq (QubitPivot.overlap (u i) (u j)) = Complex.normSq (ip (v i) (v j))
    rw [hGu, hHv, hpair]
  · intro K
    rw [minor_eq K, minor_eq A]
    exact hmax K
  · change (QubitPivot.cyclic (u (A 0)) (u (A 1)) (u (A 2))).im =
      (QubitPivot.cyclic (v (A 0)) (v (A 1)) (v (A 2))).im
    rw [cycle_eq hGu A, cycle_eq hHv A]
    exact hpivot

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalSchurGuard
