/- GID: D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ProjectiveTwist/PhysicalSchurGuard
   mirror-E: none(waiver:literal-two-anchor-physical-gram)
   anchors: []
   utility: none
   digest: Polynomial two-anchor Schur residual reconstructs actual normalized qubit spinors, including orthogonal anchors and rank-one fallback. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalSchurGuard
noncomputable section

abbrev Spinor := ℂ × ℂ
def ip (u v : Spinor) : ℂ := star u.1 * v.1 + star u.2 * v.2
def mass (u : Spinor) : ℝ := Complex.normSq u.1 + Complex.normSq u.2
def wedge (u v : Spinor) : ℂ := u.1*v.2-u.2*v.1

theorem star_ip (u v : Spinor) : star (ip u v) = ip v u := by
  simp [ip, mul_comm]

theorem ip_self (u : Spinor) : ip u u = (mass u : ℂ) := by
  apply Complex.ext
  all_goals simp [ip, mass, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.star_def]
  ring

theorem star_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  simpa [ip, mass] using ip_self (z,0)

theorem lagrange (p u v : Spinor) :
    ip p p * ip u v = star (ip p u) * ip p v + star (wedge p u) * wedge p v := by
  simp only [ip,wedge,star_add,star_mul,star_star,star_sub]
  ring

variable {ι : Type*}
def Physical (G : ι → ι → ℂ) : Prop :=
  ∃ v : ι → Spinor, (∀ i, mass (v i) = 1) ∧ ∀ i j, ip (v i) (v j) = G i j

def gap (G : ι → ι → ℂ) (p q : ι) : ℝ := 1 - Complex.normSq (G p q)
def rem (G : ι → ι → ℂ) (p q i : ι) : ℂ := G q i - star (G p q) * G p i

def Guard (G : ι → ι → ℂ) (p q : ι) : Prop :=
  ∀ i j, (gap G p q : ℂ) * G i j =
    (gap G p q : ℂ) * (star (G p i) * G p j) + star (rem G p q i) * rem G p q j

theorem anchor_gap (x y : Spinor) (hx : mass x = 1) (hy : mass y = 1) :
    1 - Complex.normSq (ip x y) = Complex.normSq (wedge x y) := by
  have E := lagrange x y y
  rw [ip_self x,ip_self y,hx,hy,star_mul_self,star_mul_self] at E
  norm_num at E
  have H := congrArg Complex.re E
  simp at H
  linarith only [H]

/-- Necessity does not require a nonzero pivot: it is a literal
Plücker/Lagrange identity on actual two-component columns. -/
theorem physical_guard (G : ι → ι → ℂ) (p q : ι) (h : Physical G) :
    Guard G p q := by
  obtain ⟨v,hunit,hG⟩ := h
  let x := v p
  let y := v q
  have hx : ip x x = 1 := by rw [ip_self]; change ((mass (v p):ℝ):ℂ) = 1; rw [hunit]; norm_num
  have hy : ip y y = 1 := by rw [ip_self]; change ((mass (v q):ℝ):ℂ) = 1; rw [hunit]; norm_num
  have B (u : Spinor) : ip y u - star (ip x y) * ip x u =
      star (wedge x y) * wedge x u := by
    have H := lagrange x y u
    rw [hx, one_mul] at H
    rw [H]
    ring
  have K : (gap G p q : ℂ) = star (wedge x y) * wedge x y := by
    rw [gap, ← hG p q]
    change ((1 - Complex.normSq (ip x y) : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub,Complex.ofReal_one, ← star_mul_self]
    simpa only [hy] using B y
  intro i j
  rw [K, ← hG i j, ← hG p i, ← hG p j]
  have H (i : ι) : rem G p q i = star (wedge x y) * wedge x (v i) := by
    unfold rem
    rw [← hG q i, ← hG p q, ← hG p i]
    exact B (v i)
  rw [H i,H j]
  have T := lagrange x (v i) (v j)
  rw [hx, one_mul] at T
  rw [T]
  simp only [star_mul,star_star]
  ring

/-- Sufficiency gives actual normalized spinors. No PSD premise is
needed, and the only division is by the real positive square root. -/
theorem realize_of_guard (G : ι → ι → ℂ) (p q : ι)
    (hd : ∀ i, G i i = 1) (hg : 0 < gap G p q) (hc : Guard G p q) :
    Physical G := by
  let s : ℝ := Real.sqrt (gap G p q)
  let S : ℂ := s
  have hS : S ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hg).ne'
  have hsq : S*S = (gap G p q : ℂ) := by
    change (s:ℂ)*(s:ℂ) = _
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hg.le]
  have hstar : star S = S := by
    simp [S,Complex.star_def]
  let v : ι → Spinor := fun i => (G p i, rem G p q i / S)
  have hv : ∀ i j, ip (v i) (v j) = G i j := by
    intro i j
    apply (mul_left_cancel₀ (mul_ne_zero hS hS))
    rw [hsq]
    calc
      (gap G p q : ℂ) * ip (v i) (v j) =
          (gap G p q : ℂ) * (star (G p i) * G p j) + star (rem G p q i) * rem G p q j := by
        rw [← hsq]
        simp only [v,ip,star_div₀,hstar]
        field_simp
      _ = _ := (hc i j).symm
  refine ⟨v,?_,hv⟩
  intro i
  have H := hv i i
  rw [ip_self, hd] at H
  exact_mod_cast H

/-- Exact rank-two certificate, conditional only on the supplied positive
two-anchor minor and unit diagonal. In particular p and q may be orthogonal. -/
theorem physical_iff_guard (G : ι → ι → ℂ) (p q : ι)
    (hd : ∀ i, G i i = 1) (hg : 0 < gap G p q) :
    Physical G ↔ Guard G p q :=
  ⟨physical_guard G p q, realize_of_guard G p q hd hg⟩

/-- In Hermitian data the anchor rows need not be checked. In the four
record case the residual test is only a Hermitian two-by-two block. -/
theorem guard_iff_complement (G : ι → ι → ℂ) (p q : ι)
    (hd : ∀ i, G i i = 1) (hh : ∀ i j, star (G i j) = G j i) :
    Guard G p q ↔
      ∀ i j, i ≠ p → i ≠ q → j ≠ p → j ≠ q →
        (gap G p q : ℂ) * G i j =
          (gap G p q : ℂ) * (star (G p i) * G p j) +
            star (rem G p q i) * rem G p q j := by
  let d : ℂ := (gap G p q : ℂ)
  let R (i j : ι) : Prop :=
    d * G i j = d * (star (G p i) * G p j) + star (rem G p q i) * rem G p q j
  have hc : star d = d := by simp [d,Complex.star_def]
  have h0 : rem G p q p = 0 := by simp [rem,hd,hh]
  have h1 : rem G p q q = d := by
    rw [rem,hd,star_mul_self]
    simp [d,gap]
  have hp (j : ι) : R p j := by
    simp [R,h0,hd]
  have hq (j : ι) : R q j := by
    change d * G q j = d * (star (G p q) * G p j) + star (rem G p q q) * rem G p q j
    rw [h1,hc,rem]
    ring
  have hswap (i j : ι) (T : R i j) : R j i := by
    have E := congrArg (fun z : ℂ => star z) T
    simp only [R] at E ⊢
    simp only [star_add,star_mul,star_star,hc,hh] at E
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

/-- Collapsed table around p. This branch handles perfectly parallel
rays, without trying to divide by a vanishing anchor minor. -/
def RankOneAt (G : ι → ι → ℂ) (p : ι) : Prop :=
  ∀ i j, G i j = star (G p i) * G p j

theorem realize_of_rankOne (G : ι → ι → ℂ) (p : ι)
    (hd : ∀ i, G i i = 1) (hc : RankOneAt G p) : Physical G := by
  let v : ι → Spinor := fun i => (G p i, 0)
  have hv (i j : ι) : ip (v i) (v j) = G i j := by
    simpa [ip,v] using (hc i j).symm
  refine ⟨v,?_,hv⟩
  intro i
  have H := hv i i
  rw [ip_self,hd] at H
  exact_mod_cast H

theorem physical_rankOne_of_noPositivePivot (G : ι → ι → ℂ) (p : ι)
    (h : Physical G) (hsmall : ∀ j, gap G p j ≤ 0) : RankOneAt G p := by
  obtain ⟨v,hn,hg⟩ := h
  have hz (j : ι) : wedge (v p) (v j) = 0 := by
    apply Complex.normSq_eq_zero.1
    have hs := hsmall j
    rw [gap, ← hg p j, anchor_gap _ _ (hn p) (hn j)] at hs
    exact le_antisymm hs (Complex.normSq_nonneg _)
  intro i j
  rw [← hg i j,← hg p i,← hg p j]
  have T := lagrange (v p) (v i) (v j)
  rw [ip_self,hn,hz i,hz j] at T
  simpa using T

/-- Exhaustive raw-table decision for normalized two-dimensional
realization with a fixed first anchor. Negative, non-Hermitian or
higher-rank tables are not presumed to have a vector realization. -/
theorem physical_iff_pivot_or_rankOne (G : ι → ι → ℂ) (p : ι)
    (hd : ∀ i, G i i = 1) :
    Physical G ↔ RankOneAt G p ∨ ∃ q, 0 < gap G p q ∧ Guard G p q := by
  constructor
  · intro h
    by_cases hp : ∃ q, 0 < gap G p q
    · obtain ⟨q,hq⟩ := hp
      exact Or.inr ⟨q,hq,physical_guard G p q h⟩
    · exact Or.inl (physical_rankOne_of_noPositivePivot G p h
        (fun j => le_of_not_gt (fun hpj => hp ⟨j,hpj⟩)))
  · rintro (h | ⟨q,hq,h⟩)
    · exact realize_of_rankOne G p hd h
    · exact realize_of_guard G p q hd hq h

/-- A raw coherent target need not already have normalized diagonal. -/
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
      simp only [ip,star_div₀,hs',hn']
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

/-- For Hermitian raw data, anchor rows vanish algebraically after
clearing denominators, so the check is just the complementary block. -/
theorem raw_guard_iff_complement (G : ι → ι → ℂ) (p q : ι) (a c : ℝ)
    (hA : G p p = (a:ℂ)) (hC : G q q = (c:ℂ))
    (hh : ∀ i j, star (G i j) = G j i) :
    RawGuard G p q a c ↔
      ∀ i j, i ≠ p → i ≠ q → j ≠ p → j ≠ q →
        (a:ℂ) * (rawMinor G p q a c : ℂ) * G i j =
          (rawMinor G p q a c : ℂ) * (star (G p i) * G p j) +
            star (rawRem G p q a i) * rawRem G p q a j := by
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
  simp only [ip, star_div₀, hs', star_zero, zero_mul, add_zero]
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
    simp only [ip,w,star_div₀,hs']
    field_simp
  refine ⟨w,?_,hw⟩
  intro i
  have H := hw i i
  change ip (w i) (w i) = G i i / (s i*s i) at H
  rw [hd, hs2, div_self (Complex.ofReal_ne_zero.mpr (hpos i).ne'),ip_self] at H
  exact_mod_cast H

end
end D5.S3.Quantum.Recovery.ProjectiveTwist.PhysicalSchurGuard
