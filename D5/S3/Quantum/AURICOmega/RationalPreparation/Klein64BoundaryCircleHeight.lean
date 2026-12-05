/- GID: D5/S3/Quantum/AURICOmega/RationalPreparation/Klein64BoundaryCircleHeight
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalPreparation/Klein64BoundaryCircleHeight
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Boundary outputs of primitive circle points have exact coordinate and entry heights. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
import Mathlib.NumberTheory.PythagoreanTriples

/-!
# Heights of rational boundary outputs

A rational boundary output of the two-sheet channel comes from a primitive rational point
of the unit circle. Its least common coordinate denominator and the least common denominator
of all entries of its eight-by-eight output matrix are determined by the circle point and the
dyadic valuation of the retention denominator.
-/

open D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight
open private scaled bezout from
  D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64MatrixEntryHeight

namespace D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BoundaryCircleHeight

/-- Both output coordinates become integral after multiplication by H. -/
def coordinateClears (H : ℕ) (X Z : ℚ) : Prop :=
  (∃ a : ℤ, (H : ℚ) * X = a) ∧ (∃ b : ℤ, (H : ℚ) * Z = b)

private theorem gcd_of_certificate {a b : ℤ} {D : ℕ}
    (prim : ∃ u v w : ℤ, a * u + b * v + (D : ℤ) * w = 1) : (a.gcd b).gcd D = 1 := by
  obtain ⟨u, v, w, c⟩ := prim
  let g := (a.gcd b).gcd D
  have gab : (g : ℤ) ∣ (a.gcd b : ℤ) := by exact_mod_cast Nat.gcd_dvd_left (a.gcd b) D
  have gd : (g : ℤ) ∣ (D : ℤ) := by exact_mod_cast Nat.gcd_dvd_right (a.gcd b) D
  have ga := gab.trans (Int.gcd_dvd_left a b)
  have gb := gab.trans (Int.gcd_dvd_right a b)
  have h := dvd_add (dvd_add (dvd_mul_of_dvd_left ga u) (dvd_mul_of_dvd_left gb v))
    (dvd_mul_of_dvd_left gd w)
  rw [c] at h
  exact Nat.dvd_one.mp (show g ∣ 1 by exact_mod_cast h)

private theorem primitive_coordinates (D : ℕ) (dp : 0 < D) (a b : ℤ)
    (prim : (a.gcd b).gcd D = 1) :
    IsLeast {H : ℕ | 0 < H ∧ coordinateClears H ((a : ℚ) / D) ((b : ℚ) / D)} D ∧
      ∀ H : ℕ, coordinateClears H ((a : ℚ) / D) ((b : ℚ) / D) ↔ D ∣ H := by
  have clear (H : ℕ) : coordinateClears H ((a : ℚ) / D) ((b : ℚ) / D) ↔ D ∣ H := by
    have z : (D : ℤ) ≠ 0 := by exact_mod_cast dp.ne'
    unfold coordinateClears
    change ((∃ a' : ℤ, ((H : ℤ) : ℚ) * ((a : ℚ) / (D : ℤ)) = a') ∧
      (∃ b' : ℤ, ((H : ℤ) : ℚ) * ((b : ℚ) / (D : ℤ)) = b')) ↔ _
    rw [scaled _ _ _ z, scaled _ _ _ z, ← Int.natCast_dvd_natCast]
    constructor
    · rintro ⟨ha, hb⟩
      obtain ⟨x, y, t, ht⟩ := bezout a b D prim
      have sum := dvd_add (dvd_add (ha.mul_right x) (hb.mul_right y))
        (dvd_mul_right (D : ℤ) ((H : ℤ) * t))
      convert sum using 1
      linear_combination -(H : ℤ) * ht
    · intro h
      exact ⟨h.mul_right a, h.mul_right b⟩
  exact ⟨⟨⟨dp, (clear D).mpr (dvd_refl _)⟩,
    fun H h => Nat.le_of_dvd h.1 ((clear H).mp h.2)⟩, clear⟩

private theorem circle_coprime (u v : ℤ) (c : ℕ) (circle : u ^ 2 + v ^ 2 = (c : ℤ) ^ 2)
    (prim : (u.gcd v).gcd c = 1) :
    u.gcd v = 1 ∧ v.natAbs.Coprime c ∧ c % 2 = 1 ∧
      (u % 2 = 0 ∧ v % 2 = 1 ∨ u % 2 = 1 ∧ v % 2 = 0) := by
  have tri : PythagoreanTriple u v (c : ℤ) := by
    simpa [PythagoreanTriple, pow_two] using circle
  have dvd : u.gcd v ∣ c := Int.natCast_dvd_natCast.mp tri.gcd_dvd
  have cop : u.gcd v = 1 := by rwa [Nat.gcd_eq_left dvd] at prim
  have par := tri.even_odd_of_coprime cop
  have vc := tri.coprime_of_coprime cop
  change v.natAbs.gcd c = 1 at vc
  have codd : c % 2 = 1 := by
    by_contra hh
    have ev : (2 : ℤ) ∣ (c : ℤ) := by exact_mod_cast (by omega : 2 ∣ c)
    have z := congrArg (fun i : ℤ => i % 2) circle
    have ce := Int.emod_eq_zero_of_dvd ev
    simp only [pow_two] at z
    rw [Int.add_emod, Int.mul_emod u u, Int.mul_emod v v, Int.mul_emod (c : ℤ) (c : ℤ), ce] at z
    rcases par with h | h <;> simp [h.1, h.2] at z
  exact ⟨cop, vc, codd, par⟩

private theorem dyadic (q g Q : ℕ) (u U : ℤ) (qp : 0 < q)
    (hg : q.gcd u.natAbs = g) (qe : q = g * Q) (ue : u = (g : ℤ) * U) :
    (2 : ℤ) ^ (q.factorization 2 + 1) ∣ u ↔ Q % 2 = 1 ∧ U % 2 = 0 := by
  let h := q.factorization 2
  obtain ⟨s, k, ok, qe0⟩ := Nat.exists_eq_two_pow_mul_odd qp.ne'
  have odd := Nat.odd_iff.mp ok
  have kp0 : 0 < k := by omega
  have sh : h = s := by
    change q.factorization 2 = s
    rw [qe0, Nat.factorization_mul (pow_ne_zero _ (by decide)) kp0.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ k), add_zero]
  have eqn : q = 2 ^ h * k := sh.symm ▸ qe0
  have de : 2 ^ h ∣ q := ⟨k, eqn⟩
  constructor
  · intro large
    have lu : (2 : ℤ) ^ h ∣ u := (pow_dvd_pow (2 : ℤ) (Nat.le_succ h)).trans large
    have dg : 2 ^ h ∣ g := hg ▸ Nat.dvd_gcd de
      (by exact_mod_cast Int.natCast_dvd.mp (by simpa using lu : ((2 ^ h : ℕ) : ℤ) ∣ u))
    obtain ⟨j, je⟩ := dg
    have kp : k = j * Q := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ h) (by
      calc 2 ^ h * k = q := eqn.symm
           _ = 2 ^ h * (j * Q) := by rw [qe, je]; ring)
    have jo : j % 2 = 1 ∧ Q % 2 = 1 := by
      rw [kp, Nat.mul_mod] at odd
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one Q with h' | h' <;> simp_all
    have uz : (2 : ℤ) ∣ (j : ℤ) * U := by
      change (2 : ℤ) ^ (h + 1) ∣ u at large
      rw [ue, je, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, pow_succ] at large
      exact (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ h ≠ 0)).mp large
    have jj : (j : ℤ) % 2 = 1 := by exact_mod_cast jo.1
    have ee := Int.emod_eq_zero_of_dvd uz
    rw [Int.mul_emod, jj, one_mul, Int.emod_emod] at ee
    exact ⟨jo.2, ee⟩
  · rintro ⟨Qo, Ue⟩
    have cop : (2 ^ h).Coprime Q :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr Qo)).pow_left h
    have dg : 2 ^ h ∣ g := cop.dvd_mul_right.mp (qe ▸ de)
    rw [ue, pow_succ]
    exact mul_dvd_mul (by exact_mod_cast dg) (Int.dvd_of_emod_eq_zero Ue)

/-- The parity condition selecting the height `4D` in the entry-height formula. -/
private theorem half_branch (q c g Q : ℕ) (p u v U : ℤ) (cp : c % 2 = 1)
    (par : u % 2 = 0 ∧ v % 2 = 1 ∨ u % 2 = 1 ∧ v % 2 = 0)
    (cop : p.natAbs.Coprime q) (qe : q = g * Q) (ue : u = (g : ℤ) * U) :
    ((Q * c) % 2 = 1 ∧ ((Q : ℤ) * v) % 2 = 1 ∧ (p * U) % 2 = 0) ↔
      Q % 2 = 1 ∧ U % 2 = 0 := by
  have qodd : (Q : ℤ) % 2 = (Q % 2 : ℕ) := by exact_mod_cast (rfl : Q % 2 = Q % 2)
  rw [Nat.mul_mod, cp, mul_one, Nat.mod_mod, Int.mul_emod (Q : ℤ), Int.mul_emod p]
  constructor
  · rintro ⟨Qo, ve, a⟩
    have Q1 : (Q : ℤ) % 2 = 1 := by simp [qodd, Qo]
    rw [Q1, one_mul, Int.emod_emod] at ve
    have uv : u % 2 = 0 := by rcases par with h | h <;> omega
    rcases Int.emod_two_eq_zero_or_one U with Uo | Uo
    · exact ⟨Qo, Uo⟩
    · rw [Uo, mul_one, Int.emod_emod] at a
      have pe : 2 ∣ p.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero a)
      rw [ue, Int.mul_emod, Uo, mul_one, Int.emod_emod] at uv
      have ge : 2 ∣ g := by exact_mod_cast (Int.dvd_of_emod_eq_zero uv : (2 : ℤ) ∣ g)
      exact False.elim
        ((Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) pe (qe ▸ ge.mul_right Q)) cop)
  · rintro ⟨Qo, Ue⟩
    have even_u : u % 2 = 0 := by rw [ue, Int.mul_emod, Ue, mul_zero, Int.zero_emod]
    have vo : v % 2 = 1 := by rcases par with h | h <;> omega
    simp [Qo, qodd, vo, Ue]

/-- The heights for an integer numerator `p` and a positive denominator `q` coprime to it. -/
private theorem integral_heights (p : ℤ) (q c : ℕ) (u v : ℤ) (cop : p.natAbs.Coprime q)
    (qp : 0 < q) (circle : u ^ 2 + v ^ 2 = (c : ℤ) ^ 2)
    (prim : ∃ x y z : ℤ, u * x + v * y + (c : ℤ) * z = 1) :
    let D := q * c / (q.gcd u.natAbs)
    let M := if (2 : ℤ) ^ (q.factorization 2 + 1) ∣ u then 4 * D else 8 * D
    let X := (p : ℚ) / q * (u : ℚ) / c
    let Z := (v : ℚ) / c
    (IsLeast {H : ℕ | 0 < H ∧ coordinateClears H X Z} D ∧
        ∀ H : ℕ, coordinateClears H X Z ↔ D ∣ H) ∧
      (IsLeast {H : ℕ | 0 < H ∧ clears H (output X Z)} M ∧
        ∀ H : ℕ, clears H (output X Z) ↔ M ∣ H) := by
  obtain ⟨_, vc, co, par⟩ := circle_coprime u v c circle (gcd_of_certificate prim)
  have cp : 0 < c := by omega
  let g := q.gcd u.natAbs
  have gz : 0 < g := Nat.gcd_pos_of_pos_left _ qp
  obtain ⟨Q, qe⟩ := Nat.gcd_dvd_left q u.natAbs
  have du : (g : ℤ) ∣ u := Int.natCast_dvd.mpr (Nat.gcd_dvd_right q u.natAbs)
  obtain ⟨U, ue⟩ := du
  change q = g * Q at qe
  have Qp : 0 < Q := Nat.pos_of_mul_pos_left (qe ▸ qp)
  have qu : Q.Coprime U.natAbs := by
    have id : q.gcd u.natAbs = g := rfl
    nth_rw 1 [qe] at id
    rw [ue, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left] at id
    exact Nat.eq_of_mul_eq_mul_left gz (id.trans (Nat.mul_one g).symm)
  have pQ : p.natAbs.Coprime Q := cop.coprime_dvd_right ⟨g, by rw [qe, Nat.mul_comm]⟩
  have red : ((p * U).gcd ((Q : ℤ) * v)).gcd (Q * c) = 1 := by
    change ((p * U).natAbs.gcd ((Q : ℤ) * v).natAbs).gcd (Q * c) = 1
    rw [Nat.gcd_assoc, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.gcd_mul_left, vc.gcd_eq_one, mul_one]
    exact Nat.coprime_mul_iff_left.mpr ⟨pQ, qu.symm⟩
  have posD := Nat.mul_pos Qp cp
  have simpD : q * c / g = Q * c := by rw [qe, mul_assoc, Nat.mul_div_cancel_left _ gz]
  have eqX : (p : ℚ) / q * (u : ℚ) / c = ((p * U : ℤ) : ℚ) / (Q * c : ℕ) := by
    rw [qe, ue]; push_cast; field_simp
  have eqZ : (v : ℚ) / c = (((Q : ℤ) * v : ℤ) : ℚ) / (Q * c : ℕ) := by
    push_cast; field_simp
  have hh : height (Q * c) (p * U) ((Q : ℤ) * v) =
      if (2 : ℤ) ^ (q.factorization 2 + 1) ∣ u then 4 * (Q * c) else 8 * (Q * c) := by
    simp only [height, half_branch q c g Q p u v U co par cop qe ue,
      ← dyadic q g Q u U qp rfl qe ue]
  dsimp only
  change (IsLeast _ (q * c / g) ∧ ∀ H : ℕ, _ ↔ q * c / g ∣ H) ∧
    (IsLeast _ (if (2 : ℤ) ^ (q.factorization 2 + 1) ∣ u then 4 * (q * c / g)
        else 8 * (q * c / g)) ∧
      ∀ H : ℕ, _ ↔ (if (2 : ℤ) ^ (q.factorization 2 + 1) ∣ u then 4 * (q * c / g)
        else 8 * (q * c / g)) ∣ H)
  rw [simpD, eqX, eqZ, ← hh]
  exact ⟨primitive_coordinates _ posD _ _ red,
    exact_height _ posD _ _ (bezout _ _ _ red)⟩

/-- The coordinate height `q * c / gcd(q, |u|)` at retention `m` with reduced denominator
`q = m.den` and circle point `(u/c, v/c)`. -/
def coordinateHeight (m : ℚ) (c : ℕ) (u : ℤ) : ℕ := m.den * c / m.den.gcd u.natAbs

/-- Exact coordinate and matrix-entry heights of the boundary output
(m · u/c, v/c) at a rational retention m and a primitive signed rational circle point
(u/c, v/c), with q the reduced denominator of m. Each height is the least positive
clearing multiplier, and a natural multiplier clears exactly when it is a multiple of
that height. The retention may be zero or negative and neither leg is required to be
nonzero; an integer Bézout certificate expresses primitivity of (u,v,c). -/
theorem exact_heights (m : ℚ) (c : ℕ) (u v : ℤ)
    (circle : u ^ 2 + v ^ 2 = (c : ℤ) ^ 2)
    (prim : ∃ x y z : ℤ, u * x + v * y + (c : ℤ) * z = 1) :
    let D := coordinateHeight m c u
    let M := if (2 : ℤ) ^ (m.den.factorization 2 + 1) ∣ u then 4 * D else 8 * D
    let X := m * (u : ℚ) / c
    let Z := (v : ℚ) / c
    (IsLeast {H : ℕ | 0 < H ∧ coordinateClears H X Z} D ∧
        ∀ H : ℕ, coordinateClears H X Z ↔ D ∣ H) ∧
      (IsLeast {H : ℕ | 0 < H ∧ clears H (output X Z)} M ∧
        ∀ H : ℕ, clears H (output X Z) ↔ M ∣ H) := by
  have h := integral_heights m.num m.den c u v m.reduced m.den_pos circle prim
  rw [Rat.num_div_den] at h
  exact h

end D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BoundaryCircleHeight
