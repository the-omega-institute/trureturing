/- GID: D5/S3/Quantum/Recovery/Projection/TightCompanionParity
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/Projection/TightCompanionParity
   mirror-E: none(waiver:fixed-original-four-source-chart)
   anchors: []
   utility: none
   digest: Exact cubic-trace cancellation for the literal four-clock twirl of a zero-diagonal Hermitian involution; spectral trace parity forces calibrated half-threshold. -/
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace D5.S3.Quantum.Recovery.Projection.TightCompanionParity
open Complex

def triangle012 (u01 u02 u12 : ℂ) : ℂ := u01 * u12 * star u02
def triangle013 (u01 u03 u13 : ℂ) : ℂ := u01 * u13 * star u03
def triangle023 (u02 u03 u23 : ℂ) : ℂ := u02 * u23 * star u03
def triangle123 (u12 u13 u23 : ℂ) : ℂ := u12 * u23 * star u13

theorem triangle_cancellation
    (u01 u02 u03 u12 u13 u23 : ℂ)
    (h02 : u01 * u12 + u03 * star u23 = 0)
    (h13 : star u01 * u03 + u12 * u23 = 0)
    (h03 : u01 * u13 + u02 * u23 = 0) :
    triangle012 u01 u02 u12 + triangle123 u12 u13 u23 = 0 ∧
      triangle013 u01 u03 u13 + triangle023 u02 u03 u23 = 0 := by
  have hA : triangle012 u01 u02 u12 =
      -star (triangle023 u02 u03 u23) := by
    have h := congrArg (fun z : ℂ => z * star u02) h02
    simp only [add_mul, zero_mul] at h
    unfold triangle012 triangle023
    simp only [star_mul, star_star]
    apply eq_neg_of_add_eq_zero_left
    calc
      u01 * u12 * star u02 + u03 * (star u23 * star u02) =
          (u01 * u12 + u03 * star u23) * star u02 := by ring
      _ = 0 := by rw [h02, zero_mul]
  have hB : triangle123 u12 u13 u23 =
      -star (triangle013 u01 u03 u13) := by
    unfold triangle123 triangle013
    simp only [star_mul, star_star]
    apply eq_neg_of_add_eq_zero_left
    calc
      u12 * u23 * star u13 + u03 * (star u13 * star u01) =
          (star u01 * u03 + u12 * u23) * star u13 := by ring
      _ = 0 := by rw [h13, zero_mul]
  have hC : triangle013 u01 u03 u13 + triangle023 u02 u03 u23 = 0 := by
    unfold triangle013 triangle023
    rw [← add_mul, h03, zero_mul]
  have hD := congrArg (fun z : ℂ => star z) hC
  simp only [star_add, star_zero] at hD
  refine ⟨?_, hC⟩
  rw [hA, hB]
  rw [← neg_add]
  rw [add_comm, hD, neg_zero]

theorem weighted_triangle_cancellation
    (u01 u02 u03 u12 u13 u23 g3 g2 : ℂ)
    (h02 : u01 * u12 + u03 * star u23 = 0)
    (h13 : star u01 * u03 + u12 * u23 = 0)
    (h03 : u01 * u13 + u02 * u23 = 0)
    (hg : star g2 = g2) :
    triangle012 (g3*u01) (g2*u02) (g3*u12) +
      triangle013 (g3*u01) (star g3*u03) (g2*u13) +
      triangle023 (g2*u02) (star g3*u03) (g3*u23) +
      triangle123 (g3*u12) (g2*u13) (g3*u23) = 0 := by
  obtain ⟨h1,h2⟩ := triangle_cancellation u01 u02 u03 u12 u13 u23 h02 h13 h03
  calc
    _ = g3^2 * g2 * ((triangle012 u01 u02 u12 + triangle123 u12 u13 u23) +
      (triangle013 u01 u03 u13 + triangle023 u02 u03 u23)) := by
      simp only [triangle012, triangle013, triangle023, triangle123, star_mul, star_star, hg]
      ring
    _ = 0 := by rw [h1,h2,add_zero,mul_zero]

/-- Four-real-eigenvalue factor identity, assuming the zero trace relation. -/
theorem cubic_trace_factor (a b c d : ℝ) (h : a+b+c+d=0) :
    a^3+b^3+c^3+d^3 = 3*(a+b)*(a+c)*(a+d) := by
  have hd : d = -a-b-c := by linarith
  rw [hd]
  ring

/-- The opposite eigenvalue is present, including zero roots. -/
theorem cubic_trace_opposite (a b c d : ℝ)
    (h1 : a+b+c+d=0) (h3 : a^3+b^3+c^3+d^3=0) :
    a+b=0 ∨ a+c=0 ∨ a+d=0 := by
  have h := cubic_trace_factor a b c d h1
  rw [h3] at h
  have h' : 3*(a+b)*(a+c)*(a+d)=0 := h.symm
  rcases mul_eq_zero.mp h' with h' | h'
  · rcases mul_eq_zero.mp h' with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h'
      · norm_num at h'
      · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr h')

/-- The lower bound on the entire (enumerated) spectrum gives an upper bound too. -/
theorem cubic_trace_symmetric_bound (a b c d : ℝ)
    (h1 : a+b+c+d=0) (h3 : a^3+b^3+c^3+d^3=0)
    (hb : -(1/2:ℝ) ≤ b) (hc : -(1/2:ℝ) ≤ c) (hd : -(1/2:ℝ) ≤ d) :
    a ≤ 1/2 := by
  rcases cubic_trace_opposite a b c d h1 h3 with h|h|h <;> linarith

/-- A normalized Rayleigh average of a parity-paired four-spectrum gives the
sharp half-threshold in the calibrated PSD condition. -/
theorem calibrated_half_threshold (a b c d p q r s t : ℝ)
    (h1 : a+b+c+d=0) (h3 : a^3+b^3+c^3+d^3=0)
    (ha : -(1/2:ℝ) ≤ a) (hb : -(1/2:ℝ) ≤ b)
    (hc : -(1/2:ℝ) ≤ c) (hd : -(1/2:ℝ) ≤ d)
    (hp : 0≤p) (hq : 0≤q) (hr : 0≤r) (hs : 0≤s)
    (hn : p+q+r+s=1)
    (hQ : 0 ≤ 1+2*(p*a+q*b+r*c+s*d)-4*(1-t)) :
    1/2 ≤ t := by
  have a' := cubic_trace_symmetric_bound a b c d h1 h3 hb hc hd
  have b' := cubic_trace_symmetric_bound b a c d (by linarith) (by linarith) ha hc hd
  have c' := cubic_trace_symmetric_bound c a b d (by linarith) (by linarith) ha hb hd
  have d' := cubic_trace_symmetric_bound d a b c (by linarith) (by linarith) ha hb hc
  have hp' := mul_le_mul_of_nonneg_left a' hp
  have hq' := mul_le_mul_of_nonneg_left b' hq
  have hr' := mul_le_mul_of_nonneg_left c' hr
  have hs' := mul_le_mul_of_nonneg_left d' hs
  linarith

open scoped BigOperators

/-- The literal cubic trace of a Hermitian zero-diagonal four-entry matrix,
expanded into the four oriented triangles and their conjugates. -/
theorem trace_cube_triangles (V : Fin 4 → Fin 4 → ℂ)
    (hz : ∀ i, V i i = 0)
    (hh : ∀ i j, V j i = star (V i j)) :
    (∑ i, ∑ j, ∑ k, V i j * V j k * V k i) =
      3 * ((triangle012 (V 0 1) (V 0 2) (V 1 2) +
        triangle013 (V 0 1) (V 0 3) (V 1 3) +
        triangle023 (V 0 2) (V 0 3) (V 2 3) +
        triangle123 (V 1 2) (V 1 3) (V 2 3)) +
        star (triangle012 (V 0 1) (V 0 2) (V 1 2) +
        triangle013 (V 0 1) (V 0 3) (V 1 3) +
        triangle023 (V 0 2) (V 0 3) (V 2 3) +
        triangle123 (V 1 2) (V 1 3) (V 2 3))) := by
  simp only [Fin.sum_univ_four, hz, hh 0 1, hh 0 2, hh 0 3,
    hh 1 2, hh 1 3, hh 2 3, triangle012, triangle013, triangle023, triangle123,
    star_add, star_mul, star_star, zero_mul, mul_zero, add_zero, zero_add]
  ring

/-- The literal clock diagonal entries 1,i,-1,-i. -/
def clock (j : Fin 4) : ℂ :=
  if j=0 then 1 else if j=1 then I else if j=2 then -1 else -I

/-- Entrywise form of a C4 twirl with three nonzero real weights. -/
def twirlEntry (a c d : ℝ) (U : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) : ℂ :=
  (a:ℂ)*U i j + (c:ℂ)*clock i*U i j*star (clock j) +
    (d:ℂ)*clock i^2*U i j*star (clock j)^2

theorem twirl_hermitian (a c d : ℝ) (U : Fin 4 → Fin 4 → ℂ)
    (hh : ∀ i j, U j i = star (U i j)) (i j : Fin 4) :
    twirlEntry a c d U j i = star (twirlEntry a c d U i j) := by
  unfold twirlEntry
  rw [hh i j]
  simp only [star_add, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

theorem twirl_upper_entries (a c d : ℝ) (U : Fin 4 → Fin 4 → ℂ) :
    let V := twirlEntry a c d U
    let g3 : ℂ := (a:ℂ) - (d:ℂ) - (c:ℂ)*I
    let g2 : ℂ := (a:ℂ) - (c:ℂ) + (d:ℂ)
    V 0 1 = g3*U 0 1 ∧ V 0 2 = g2*U 0 2 ∧
    V 0 3 = star g3*U 0 3 ∧ V 1 2 = g3*U 1 2 ∧
    V 1 3 = g2*U 1 3 ∧ V 2 3 = g3*U 2 3 := by
  dsimp only
  norm_num [twirlEntry, clock, Complex.star_def, Complex.conj_I, Complex.I_sq]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  · ring

theorem tight_twirl_trace_cube_zero (a c d : ℝ) (U : Fin 4 → Fin 4 → ℂ)
    (hz : ∀ i, U i i = 0)
    (hh : ∀ i j, U j i = star (U i j))
    (hi : ∀ i j, ∑ k, U i k * U k j = if i=j then 1 else 0) :
    let V := twirlEntry a c d U
    (∑ i, ∑ j, ∑ k, V i j * V j k * V k i) = 0 := by
  dsimp only
  have h02 := hi 0 2
  have h13 := hi 1 3
  have h03 := hi 0 3
  simp only [Fin.sum_univ_four, hz, hh 0 1, hh 2 3, zero_mul, mul_zero,
    add_zero, zero_add] at h02 h13 h03
  norm_num at h02 h13 h03
  have hzV : ∀ i, twirlEntry a c d U i i = 0 := by
    intro i
    simp [twirlEntry, hz]
  have ht := trace_cube_triangles (twirlEntry a c d U) hzV (twirl_hermitian a c d U hh)
  rw [ht]
  obtain ⟨h01,h02',h03',h12,h13',h23⟩ := twirl_upper_entries a c d U
  rw [h01,h02',h03',h12,h13',h23]
  have hg : star ((a:ℂ)-(c:ℂ)+(d:ℂ)) = (a:ℂ)-(c:ℂ)+(d:ℂ) := by
    simp [Complex.star_def]
  rw [weighted_triangle_cancellation (U 0 1) (U 0 2) (U 0 3) (U 1 2)
    (U 1 3) (U 2 3) ((a:ℂ)-(d:ℂ)-(c:ℂ)*I) ((a:ℂ)-(c:ℂ)+(d:ℂ))
    h02 h13 h03 hg]
  simp


/-- Exact sign pairing of all four roots, with multiplicity. -/
theorem cubic_trace_pairs (a b c d : ℝ) (h1 : a+b+c+d=0)
    (h3 : a^3+b^3+c^3+d^3=0) :
    (a+b=0 ∧ c+d=0) ∨ (a+c=0 ∧ b+d=0) ∨ (a+d=0 ∧ b+c=0) := by
  rcases cubic_trace_opposite a b c d h1 h3 with h|h|h
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr (Or.inl ⟨h, by linarith⟩)
  · exact Or.inr (Or.inr ⟨h, by linarith⟩)

/-- The characteristic root product is even (the explicit degree-four
form of the odd Newton-trace obstruction). -/
theorem cubic_trace_even_root_product (a b c d x : ℝ)
    (h1 : a+b+c+d=0) (h3 : a^3+b^3+c^3+d^3=0) :
    (x-a)*(x-b)*(x-c)*(x-d) = (x+a)*(x+b)*(x+c)*(x+d) := by
  rcases cubic_trace_pairs a b c d h1 h3 with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · have hb : b = -a := by linarith
    have hd : d = -c := by linarith
    rw [hb,hd]
    ring
  · have hc : c = -a := by linarith
    have hd : d = -b := by linarith
    rw [hc,hd]
    ring
  · have hd : d = -a := by linarith
    have hc : c = -b := by linarith
    rw [hd,hc]
    ring

/-- Twirl preserves zero diagonal, giving zero linear trace. -/
theorem tight_twirl_trace_zero (a c d : ℝ) (U : Fin 4 → Fin 4 → ℂ)
    (hz : ∀ i, U i i = 0) :
    (∑ i, twirlEntry a c d U i i) = 0 := by
  simp [twirlEntry, hz]

/-- Literal clock-twirl component theorem assembled with faithful spectral
trace and Rayleigh identities. No diagonalization existence theorem is assumed
proved here: the supplied four real eigenvalues and normalized spectral
weights are linked by the displayed identities and inequalities. -/
theorem tight_twirl_spectral_threshold
    (a c d : ℝ) (U : Fin 4 → Fin 4 → ℂ)
    (hz : ∀ i, U i i = 0)
    (hh : ∀ i j, U j i = star (U i j))
    (hi : ∀ i j, ∑ k, U i k * U k j = if i=j then 1 else 0)
    (l0 l1 l2 l3 p0 p1 p2 p3 t : ℝ)
    (htr1 : ((l0+l1+l2+l3 : ℝ):ℂ) = ∑ i, twirlEntry a c d U i i)
    (htr3 : ((l0^3+l1^3+l2^3+l3^3 : ℝ):ℂ) =
      ∑ i, ∑ j, ∑ k, twirlEntry a c d U i j *
        twirlEntry a c d U j k * twirlEntry a c d U k i)
    (hl0 : -(1/2:ℝ) ≤ l0) (hl1 : -(1/2:ℝ) ≤ l1)
    (hl2 : -(1/2:ℝ) ≤ l2) (hl3 : -(1/2:ℝ) ≤ l3)
    (hp0 : 0≤p0) (hp1 : 0≤p1) (hp2 : 0≤p2) (hp3 : 0≤p3)
    (hn : p0+p1+p2+p3=1)
    (hQ : 0 ≤ 1+2*(p0*l0+p1*l1+p2*l2+p3*l3)-4*(1-t)) :
    1/2 ≤ t := by
  rw [tight_twirl_trace_zero a c d U hz] at htr1
  rw [tight_twirl_trace_cube_zero a c d U hz hh hi] at htr3
  have h1 : l0+l1+l2+l3 = 0 := by
    exact_mod_cast htr1
  have h3 : l0^3+l1^3+l2^3+l3^3 = 0 := by
    exact_mod_cast htr3
  exact calibrated_half_threshold l0 l1 l2 l3 p0 p1 p2 p3 t h1 h3
    hl0 hl1 hl2 hl3 hp0 hp1 hp2 hp3 hn hQ

end D5.S3.Quantum.Recovery.Projection.TightCompanionParity
