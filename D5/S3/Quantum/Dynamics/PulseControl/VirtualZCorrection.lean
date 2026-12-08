/- GID: D5/S3/Quantum/Dynamics/PulseControl/VirtualZCorrection
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PulseControl/VirtualZCorrection
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp Bloch errors and exact axial correction counts for a reversed pulse word. -/

module

public import D5.S3.Quantum.Dynamics.TwoPulseOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Exact virtual Z correction of two reversed resonant pulses -/

namespace D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection

open Quaternion TwoPulseOrder

noncomputable section

@[expose] public section

/-- The slot in which a single axial rotation is applied to the reversed word. -/
inductive Slot
  | output
  | middle
  | input

/-- A unit lift of a rotation about the Bloch north axis. -/
def IsAxial (Z : ℍ[ℝ]) : Prop :=
  Z.imI = 0 ∧ Z.imJ = 0 ∧ normSq Z = 1

/-- The actual corrected word. The rightmost lift acts first. -/
def word (s : Slot) (A B Z : ℍ[ℝ]) : ℍ[ℝ] :=
  match s with
  | .output => Z * (A * B)
  | .middle => A * Z * B
  | .input => (A * B) * Z

/-- The squared chord of the two outputs in the common Bloch frame. -/
def blochChord (P R x : ℍ[ℝ]) : ℝ :=
  normSq (R * x * star R - P * x * star P)

/-- The squared chord is bounded on the whole unit sphere and attains the bound there. -/
def IsWorst (P R : ℍ[ℝ]) (d : ℝ) : Prop :=
  (∀ x : ℍ[ℝ], IsUnitPure x → blochChord P R x ≤ d) ∧
    ∃ x : ℍ[ℝ], IsUnitPure x ∧ blochChord P R x = d

/-- Exact agreement of the two channels on all unit Bloch inputs. -/
def Exact (P R : ℍ[ℝ]) : Prop :=
  ∀ x : ℍ[ℝ], IsUnitPure x → blochChord P R x = 0

/-- The axial coordinate of the target product of two equatorial pulses. -/
def axialComm (A B : ℍ[ℝ]) : ℝ :=
  B.imI * A.imJ - B.imJ * A.imI

/-- The relative lift in the frame of the selected axial insertion. -/
def slotRelative (s : Slot) (A B : ℍ[ℝ]) : ℍ[ℝ] :=
  match s with
  | .output => (B * A) * star (A * B)
  | .middle => star A * (B * A) * star B
  | .input => star (A * B) * (B * A)

/-- The signed scalar overlap of a relative lift with an axial phase. -/
def overlap (C Z : ℍ[ℝ]) : ℝ :=
  C.re * Z.re + C.imK * Z.imK

/-- The scalar coefficient in the axial projection for each slot. -/
def slotScalar (s : Slot) (A B : ℍ[ℝ]) : ℝ :=
  match s with
  | .middle => A.re * B.re + axisDot A B
  | _ => A.re * B.re - axisDot A B

/-- A normalized relative axial projection, with a canonical choice when it vanishes. -/
def bestPhase (C : ℍ[ℝ]) : ℍ[ℝ] :=
  let r := Real.sqrt (C.re ^ 2 + C.imK ^ 2)
  if r = 0 then 1 else ⟨C.re / r, 0, 0, C.imK / r⟩

/-- The sharp residual after a single axial rotation in this slot. -/
def slotMinimum (s : Slot) (A B : ℍ[ℝ]) : ℝ :=
  16 * axialComm A B ^ 2 * (1 - axialComm A B ^ 2 - slotScalar s A B ^ 2)

/-- The common end phase for a two-insertion exact correction. -/
def endPhase (A B : ℍ[ℝ]) : ℍ[ℝ] :=
  bestPhase ⟨slotScalar .output A B, 0, 0, axialComm A B⟩

private theorem star_unit_left {Q : ℍ[ℝ]} (h : normSq Q = 1) : star Q * Q = 1 := by
  rw [star_mul_self, h, coe_one]

private theorem star_unit_right {Q : ℍ[ℝ]} (h : normSq Q = 1) : Q * star Q = 1 := by
  rw [self_mul_star, h, coe_one]

private theorem pulse_norm {u : ℍ[ℝ]} (hu : normSq u.im = 1) (α : ℝ) :
    normSq (pulse u α) = 1 := by
  rw [pulse, normSq_add, normSq_coe, normSq_smul, hu]
  simp [Real.cos_sq_add_sin_sq]

private theorem chord_comm {P R : ℍ[ℝ]} (hP : normSq P = 1) (hR : normSq R = 1)
    (x : ℍ[ℝ]) :
    blochChord P R x = normSq ((star P * R) * x - x * (star P * R)) := by
  unfold blochChord
  have h : star P * (R * x * star R - P * x * star P) * R =
      (star P * R) * x - x * (star P * R) := by
    rw [mul_sub, sub_mul]
    simp only [mul_assoc, star_unit_left hR, mul_one]
    rw [← mul_assoc (star P) P, star_unit_left hP, one_mul]
  rw [← h]
  simp [map_mul, hP, hR]

private theorem chord_point {P R x : ℍ[ℝ]} (hP : normSq P = 1) (hR : normSq R = 1)
    (hx : IsUnitPure x) :
    blochChord P R x = 4 * (1 - (star P * R).re ^ 2 - axisDot (star P * R) x ^ 2) := by
  rw [chord_comm hP hR]
  generalize he : star P * R = C
  have hC : normSq C = 1 := by simp [← he, map_mul, hP, hR]
  have hx' := hx.2
  simp only [normSq_def', hx.1, zero_pow (by decide : 2 ≠ 0), zero_add] at hx'
  simp only [normSq_def', re_sub, imI_sub, imJ_sub, imK_sub, re_mul, imI_mul,
    imJ_mul, imK_mul, axisDot] at hC ⊢
  linear_combination
    4 * (C.imI ^ 2 + C.imJ ^ 2 + C.imK ^ 2) * hx' + 4 * hC

private theorem orthogonal_input (C : ℍ[ℝ]) :
    ∃ x : ℍ[ℝ], IsUnitPure x ∧ axisDot C x = 0 := by
  let d := C.imI ^ 2 + C.imJ ^ 2
  by_cases hd : d = 0
  · have hi : C.imI = 0 := by dsimp [d] at hd; nlinarith [sq_nonneg C.imJ]
    exact ⟨⟨0, 1, 0, 0⟩, ⟨rfl, by norm_num [normSq_def']⟩, by simp [axisDot, hi]⟩
  · have hp : 0 < d := lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hd)
    let u : ℍ[ℝ] := ⟨0, -C.imJ, C.imI, 0⟩
    have hu : normSq u = d := by simp [u, d, normSq_def', add_comm]
    refine ⟨(Real.sqrt d)⁻¹ • u, ⟨by simp [u], ?_⟩, by simp [axisDot, u]; ring⟩
    have hs : d = (Real.sqrt d) ^ 2 := (Real.sq_sqrt hp.le).symm
    rw [normSq_smul, hu]
    conv_lhs => arg 2; rw [hs]
    rw [← mul_pow,
      inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne', one_pow]

private theorem worst {P R : ℍ[ℝ]} (hP : normSq P = 1) (hR : normSq R = 1) :
    IsWorst P R (4 * (1 - (star P * R).re ^ 2)) := by
  obtain ⟨x, hx, hd⟩ := orthogonal_input (star P * R)
  refine ⟨fun y hy => ?_, x, hx, ?_⟩
  · rw [chord_point hP hR hy]
    nlinarith [sq_nonneg (axisDot (star P * R) y)]
  · rw [chord_point hP hR hx, hd]
    ring

private theorem worst_unique {P R : ℍ[ℝ]} {a b : ℝ} (ha : IsWorst P R a) (hb : IsWorst P R b) :
    a = b := by
  obtain ⟨x, hx, hxa⟩ := ha.2
  obtain ⟨y, hy, hyb⟩ := hb.2
  exact le_antisymm (hxa ▸ hb.1 x hx) (hyb ▸ ha.1 y hy)

private theorem exact_iff_worst_zero {P R : ℍ[ℝ]} :
    Exact P R ↔ IsWorst P R 0 := by
  refine ⟨fun h => ⟨fun x hx => (h x hx).le, ?_⟩, fun h x hx =>
    le_antisymm (h.1 x hx) normSq_nonneg⟩
  obtain ⟨x, hx, _⟩ := orthogonal_input P
  exact ⟨x, hx, h x hx⟩

private theorem overlap_word (s : Slot) (A B : ℍ[ℝ]) {Z : ℍ[ℝ]} (hZ : IsAxial Z) :
    (star (B * A) * word s A B Z).re = overlap (slotRelative s A B) Z := by
  have commute (U V : ℍ[ℝ]) : (U * V).re = (V * U).re := by
    simp only [re_mul]
    ring
  have coord (C : ℍ[ℝ]) : (star C * Z).re = overlap C Z := by
    simp [overlap, hZ.1, hZ.2.1]
  cases s
  · rw [word, ← mul_assoc, commute _ (A * B), ← mul_assoc]
    simpa only [slotRelative, star_mul, star_star] using coord ((B * A) * star (A * B))
  · rw [word, ← mul_assoc, commute _ B, ← mul_assoc, ← mul_assoc]
    simpa only [slotRelative, star_mul, star_star, mul_assoc] using
      coord (star A * (B * A) * star B)
  · rw [word, ← mul_assoc]
    simpa only [slotRelative, star_mul, star_star] using coord (star (A * B) * (B * A))

private theorem norm_word (s : Slot) {A B Z : ℍ[ℝ]}
    (hA : normSq A = 1) (hB : normSq B = 1) (hZ : IsAxial Z) :
    normSq (word s A B Z) = 1 := by
  cases s <;> simp [word, map_mul, hA, hB, hZ.2.2]

private theorem norm_relative (s : Slot) {A B : ℍ[ℝ]}
    (hA : normSq A = 1) (hB : normSq B = 1) : normSq (slotRelative s A B) = 1 := by
  cases s <;> simp [slotRelative, map_mul, hA, hB]

private theorem phase_axial (C : ℍ[ℝ]) : IsAxial (bestPhase C) := by
  dsimp only [bestPhase]
  split
  · simp [IsAxial]
  · rename_i h
    refine ⟨rfl, rfl, ?_⟩
    simp only [normSq_def', div_pow, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [← add_div, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact div_self (fun he => h (by simp [he]))

private theorem phase_optimal {C Z : ℍ[ℝ]} (hZ : IsAxial Z) :
    overlap C Z ^ 2 ≤ C.re ^ 2 + C.imK ^ 2 ∧
    (overlap C Z ^ 2 = C.re ^ 2 + C.imK ^ 2 ↔
      C.re ^ 2 + C.imK ^ 2 = 0 ∨ Z = bestPhase C ∨ Z = -bestPhase C) := by
  have hunit : Z.re ^ 2 + Z.imK ^ 2 = 1 := by
    simpa [normSq_def', hZ.1, hZ.2.1] using hZ.2.2
  have hind : C.re ^ 2 + C.imK ^ 2 - overlap C Z ^ 2 =
      (C.re * Z.imK - C.imK * Z.re) ^ 2 := by
    unfold overlap
    linear_combination -(C.re ^ 2 + C.imK ^ 2) * hunit
  refine ⟨sub_nonneg.mp (hind.symm ▸ sq_nonneg _), ?_⟩
  let r := Real.sqrt (C.re ^ 2 + C.imK ^ 2)
  have hr : r ^ 2 = C.re ^ 2 + C.imK ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases hz : r = 0
  · have hs : C.re ^ 2 + C.imK ^ 2 = 0 := by rw [← hr, hz, zero_pow (by decide : 2 ≠ 0)]
    have ha : C.re = 0 := by nlinarith [sq_nonneg C.imK]
    have hb : C.imK = 0 := by nlinarith [sq_nonneg C.re]
    simp [overlap, ha, hb]
  · have hs : C.re ^ 2 + C.imK ^ 2 ≠ 0 := hr ▸ pow_ne_zero 2 hz
    have hphase : bestPhase C = ⟨C.re / r, 0, 0, C.imK / r⟩ := ite_eq_right hz
    simp only [hs, false_or]
    constructor
    · intro he
      have hd : C.re * Z.imK - C.imK * Z.re = 0 := by
        rw [he, sub_self] at hind
        exact sq_eq_zero_iff.mp hind.symm
      have h1 : overlap C Z * Z.re = C.re := by
        unfold overlap
        linear_combination C.re * hunit - Z.imK * hd
      have h2 : overlap C Z * Z.imK = C.imK := by
        unfold overlap
        linear_combination C.imK * hunit + Z.re * hd
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans hr.symm) with hp | hp
      · left
        rw [hphase]
        ext
        · exact (eq_div_iff hz).2 (by rw [hp] at h1; simpa [mul_comm] using h1)
        · exact hZ.1
        · exact hZ.2.1
        · exact (eq_div_iff hz).2 (by rw [hp] at h2; simpa [mul_comm] using h2)
      · right
        rw [hphase]
        ext
        · change Z.re = -(C.re / r)
          rw [← neg_div]
          exact (eq_div_iff hz).2 (by rw [hp] at h1; linear_combination -h1)
        · simpa using hZ.1
        · simpa using hZ.2.1
        · change Z.imK = -(C.imK / r)
          rw [← neg_div]
          exact (eq_div_iff hz).2 (by rw [hp] at h2; linear_combination -h2)
    · intro h
      have hd : overlap C (bestPhase C) = r := by
        rw [hphase]
        change C.re * (C.re / r) + C.imK * (C.imK / r) = r
        field_simp
        nlinarith only [hr]
      rcases h with h | h
      · rw [h, hd, hr]
      · rw [h]
        have hn : overlap C (-bestPhase C) = -overlap C (bestPhase C) := by
          simp only [overlap, re_neg, imK_neg]
          ring
        rw [hn, hd, neg_sq, hr]

private theorem relative_split (s : Slot) {A B : ℍ[ℝ]}
    (hA : normSq A = 1) (hB : normSq B = 1) (hAk : A.imK = 0) (hBk : B.imK = 0) :
    let K : ℍ[ℝ] := ⟨0, 0, 0, 2 * axialComm A B⟩
    slotRelative s A B = 1 + match s with
      | .output => K * star (A * B)
      | .middle => star A * K * star B
      | .input => star (A * B) * K := by
  let K : ℍ[ℝ] := ⟨0, 0, 0, 2 * axialComm A B⟩
  have he : B * A = A * B + K := by
    ext <;> simp [K, axialComm, hAk, hBk] <;> ring
  have hAB : normSq (A * B) = 1 := by simp [map_mul, hA, hB]
  cases s
  · simp only [slotRelative]
    rw [he, add_mul, star_unit_right hAB]
  · simp only [slotRelative]
    rw [he, mul_add, add_mul, ← mul_assoc (star A) A, star_unit_left hA,
      one_mul, star_unit_right hB]
  · simp only [slotRelative]
    rw [he, mul_add, star_unit_left hAB]

private theorem relative_coords (s : Slot) {A B : ℍ[ℝ]}
    (hA : normSq A = 1) (hB : normSq B = 1) (hAk : A.imK = 0) (hBk : B.imK = 0) :
    let C := slotRelative s A B
    let z := axialComm A B
    let k : ℝ := match s with | .middle => -1 | _ => 1
    C.re = 1 - 2 * z ^ 2 ∧ C.imK = 2 * z * slotScalar s A B ∧
      C.imI ^ 2 + C.imJ ^ 2 = 4 * z ^ 2 *
        ((B.re * A.imI + k * A.re * B.imI) ^ 2 + (B.re * A.imJ + k * A.re * B.imJ) ^ 2) := by
  have h := relative_split s hA hB hAk hBk
  cases s <;> dsimp only at h ⊢ <;> rw [h] <;>
    simp only [slotScalar, axisDot, axialComm, re_add, re_one, imI_add, imJ_add, imK_add,
      imI_one, imJ_one, imK_one, zero_add, re_mul, imI_mul, imJ_mul, imK_mul,
      re_star, imI_star, imJ_star, imK_star, hAk, hBk] <;>
    refine ⟨by ring, by ring, by ring⟩

private theorem exact_slot_zero {s : Slot} {A B : ℍ[ℝ]}
    (hA : normSq A = 1) (hB : normSq B = 1) (hAk : A.imK = 0) (hBk : B.imK = 0) :
    slotMinimum s A B = 0 ↔ axialComm A B = 0 ∨ (A.re = 0 ∧ B.re = 0) := by
  let C := slotRelative s A B
  let z := axialComm A B
  let k : ℝ := match s with | .middle => -1 | _ => 1
  let a := slotScalar s A B
  let x := B.re * A.imI + k * A.re * B.imI
  let y := B.re * A.imJ + k * A.re * B.imJ
  obtain ⟨hre, hk, hxy⟩ := relative_coords s hA hB hAk hBk
  change C.re = 1 - 2 * z ^ 2 at hre
  change C.imK = 2 * z * a at hk
  change C.imI ^ 2 + C.imJ ^ 2 = 4 * z ^ 2 * (x ^ 2 + y ^ 2) at hxy
  have hnorm := norm_relative s hA hB
  change normSq C = 1 at hnorm
  rw [normSq_def', hre, hk] at hnorm
  have he : slotMinimum s A B = 16 * z ^ 2 * (x ^ 2 + y ^ 2) := by
    change 16 * z ^ 2 * (1 - z ^ 2 - a ^ 2) = _
    linear_combination -4 * hnorm + 4 * hxy
  rw [he]
  change _ ↔ z = 0 ∨ (A.re = 0 ∧ B.re = 0)
  by_cases hz : z = 0
  · simp [hz]
  · have hk0 : k ≠ 0 := by cases s <;> norm_num [k]
    have hz0 : 16 * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hz)
    simp only [mul_eq_zero, hz0, hz, false_or]
    constructor
    · intro h
      have hx : x = 0 := by nlinarith [sq_nonneg y]
      have hy : y = 0 := by nlinarith [sq_nonneg x]
      dsimp [x, y] at hx hy
      have h1 : B.re * z = 0 := by
        unfold z axialComm
        linear_combination B.imI * hy - B.imJ * hx
      have h2 : (k * A.re) * z = 0 := by
        unfold z axialComm
        linear_combination A.imJ * hx - A.imI * hy
      exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hz)).resolve_left hk0,
        (mul_eq_zero.mp h1).resolve_right hz⟩
    · rintro ⟨ha, hb⟩
      simp [x, y, ha, hb]

private theorem two_ends (A B : ℍ[ℝ]) (hAk : A.imK = 0) (hBk : B.imK = 0) :
    endPhase A B * (A * B) * endPhase A B = B * A := by
  let a := slotScalar .output A B
  let z := axialComm A B
  let r := Real.sqrt (a ^ 2 + z ^ 2)
  have hr : r ^ 2 = a ^ 2 + z ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hword :
      B * A = ⟨a, B.re * A.imI + A.re * B.imI, B.re * A.imJ + A.re * B.imJ, z⟩ := by
    ext <;> simp [a, z, slotScalar, axialComm, axisDot, hAk, hBk] <;> ring
  have hrev :
      A * B = ⟨a, B.re * A.imI + A.re * B.imI, B.re * A.imJ + A.re * B.imJ, -z⟩ := by
    ext <;> simp [a, z, slotScalar, axialComm, axisDot, hAk, hBk] <;> ring
  by_cases h : r = 0
  · have hz : z = 0 := by rw [h] at hr; nlinarith only [hr, sq_nonneg a]
    have hW : endPhase A B = 1 := ite_eq_left h
    rw [hW, one_mul, mul_one, hrev, hword, hz, neg_zero]
  · have hW : endPhase A B = ⟨a / r, 0, 0, z / r⟩ := ite_eq_right h
    rw [hW, hrev, hword]
    ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul] <;> field_simp
    · linear_combination -a * hr
    · linear_combination -(B.re * A.imI + A.re * B.imI) * hr
    · linear_combination -(B.re * A.imJ + A.re * B.imJ) * hr
    · linear_combination -z * hr

private theorem slot_worst (s : Slot) {A B Z : ℍ[ℝ]}
    (hA : normSq A = 1) (hB : normSq B = 1) (hZ : IsAxial Z) :
    IsWorst (B * A) (word s A B Z) (4 * (1 - overlap (slotRelative s A B) Z ^ 2)) := by
  have h := worst (P := B * A) (by simp [map_mul, hA, hB]) (norm_word s hA hB hZ)
  rwa [overlap_word s A B hZ] at h

private theorem slot_bounds (s : Slot) {A B : ℍ[ℝ]}
    (hA : normSq A = 1) (hB : normSq B = 1) (hAk : A.imK = 0) (hBk : B.imK = 0) :
    let C := slotRelative s A B
    let m := slotMinimum s A B
    IsWorst (B * A) (word s A B (bestPhase C)) m ∧
    ∀ Z : ℍ[ℝ], IsAxial Z →
      (∀ d : ℝ, IsWorst (B * A) (word s A B Z) d → m ≤ d) ∧
      (IsWorst (B * A) (word s A B Z) m ↔
        C.re ^ 2 + C.imK ^ 2 = 0 ∨ Z = bestPhase C ∨ Z = -bestPhase C) := by
  dsimp only
  let C := slotRelative s A B
  obtain ⟨hre, hk, _⟩ := relative_coords s hA hB hAk hBk
  change C.re = _ at hre
  change C.imK = _ at hk
  have hm : slotMinimum s A B = 4 * (1 - (C.re ^ 2 + C.imK ^ 2)) := by
    rw [hre, hk, slotMinimum]
    ring
  have comparison (Z : ℍ[ℝ]) (hZ : IsAxial Z) :
      IsWorst (B * A) (word s A B Z) (slotMinimum s A B) ↔
        overlap C Z ^ 2 = C.re ^ 2 + C.imK ^ 2 := by
    have h := slot_worst s hA hB hZ
    refine ⟨fun hw => ?_, fun he => ?_⟩
    · have he := worst_unique h hw
      change 4 * (1 - overlap C Z ^ 2) = _ at he
      rw [hm] at he
      linarith
    · rw [hm, ← he]
      exact h
  have hb := phase_axial C
  refine ⟨(comparison _ hb).2 ((phase_optimal hb).2.2 (Or.inr (Or.inl rfl))), ?_⟩
  intro Z hZ
  have hs := phase_optimal (C := C) hZ
  refine ⟨fun d hd => ?_, (comparison Z hZ).trans hs.2⟩
  rw [← worst_unique (slot_worst s hA hB hZ) hd, hm]
  change _ ≤ 4 * (1 - overlap C Z ^ 2)
  linarith only [hs.1]

/-- The attained fixed-word residuals, all minimizing lifts, and the sharp exact insertion count. -/
theorem virtualZ_correction {u v : ℍ[ℝ]} (hu : normSq u.im = 1) (hv : normSq v.im = 1)
    (huK : u.imK = 0) (hvK : v.imK = 0) (α β : ℝ) :
    let A := pulse u α
    let B := pulse v β
    let P := B * A
    let Q := A * B
    let z := axialComm A B
    IsWorst P Q (16 * z ^ 2 * (1 - z ^ 2)) ∧
    (∀ s : Slot, let C := slotRelative s A B
      let m := slotMinimum s A B
      C.re = 1 - 2 * z ^ 2 ∧ C.imK = 2 * z * slotScalar s A B ∧
      IsAxial (bestPhase C) ∧ IsWorst P (word s A B (bestPhase C)) m ∧
      ∀ Z : ℍ[ℝ], IsAxial Z →
        IsWorst P (word s A B Z) (4 * (1 - overlap C Z ^ 2)) ∧
        (∀ d : ℝ, IsWorst P (word s A B Z) d → m ≤ d) ∧
        (IsWorst P (word s A B Z) m ↔
          C.re ^ 2 + C.imK ^ 2 = 0 ∨ Z = bestPhase C ∨ Z = -bestPhase C)) ∧
    slotMinimum .output A B = slotMinimum .input A B ∧
    (z ≠ 0 →
      (slotMinimum .middle A B < slotMinimum .output A B ↔ 0 < A.re * B.re * axisDot A B) ∧
      (slotMinimum .middle A B = slotMinimum .output A B ↔ A.re * B.re * axisDot A B = 0)) ∧
    (Exact P Q ↔ z ^ 2 = 0 ∨ z ^ 2 = 1) ∧
    (∀ s : Slot, (∃ Z : ℍ[ℝ], IsAxial Z ∧ Exact P (word s A B Z)) ↔
      z = 0 ∨ (Real.cos (α / 2) = 0 ∧ Real.cos (β / 2) = 0)) ∧
    IsAxial (endPhase A B) ∧ endPhase A B * Q * endPhase A B = P := by
  dsimp only
  let A := pulse u α
  let B := pulse v β
  let z := axialComm A B
  have hA := pulse_norm hu α
  have hB := pulse_norm hv β
  have hAk : A.imK = 0 := by simp [A, pulse, huK]
  have hBk : B.imK = 0 := by simp [B, pulse, hvK]
  have ha : A.re = Real.cos (α / 2) := by simp [A, pulse]
  have hb : B.re = Real.cos (β / 2) := by simp [B, pulse]
  have hAB : orderParameter u v α β = z ^ 2 := by
    have hu' := hu
    have hv' := hv
    simp [normSq_def', huK] at hu'
    simp [normSq_def', hvK] at hv'
    change u.imI ^ 2 + u.imJ ^ 2 = 1 at hu'
    change v.imI ^ 2 + v.imJ ^ 2 = 1 at hv'
    simp only [z, A, B, axialComm, orderParameter, axisDot, areaFactor, pulse, imI_add,
      imJ_add, imI_smul, imJ_smul, imI_im, imJ_im, imI_coe, imJ_coe, zero_add,
      smul_eq_mul, huK, hvK, mul_zero, add_zero]
    linear_combination -(Real.sin (α / 2) ^ 2 * Real.sin (β / 2) ^ 2) *
      ((v.imI ^ 2 + v.imJ ^ 2) * hu' + hv')
  obtain ⟨_, _, _, _, _, _, _, _, hAtt, hAll⟩ := order_geometry hu hv α β
  rw [hAB] at hAtt hAll
  have hWorst : IsWorst (B * A) (A * B) (16 * z ^ 2 * (1 - z ^ 2)) :=
    ⟨fun x hx => (hAll x hx).2.1, hAtt⟩
  refine ⟨hWorst, ?_, rfl, ?_, ?_, ?_, phase_axial _, two_ends A B hAk hBk⟩
  · intro s
    obtain ⟨hre, hk, _⟩ := relative_coords s hA hB hAk hBk
    obtain ⟨hw, hbound⟩ := slot_bounds s hA hB hAk hBk
    exact ⟨hre, hk, phase_axial _, hw, fun Z hZ => ⟨slot_worst s hA hB hZ, hbound Z hZ⟩⟩
  · intro hz
    have hp : 0 < 64 * z ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hz)
    have hdiff : slotMinimum .output A B - slotMinimum .middle A B =
        (64 * z ^ 2) * (A.re * B.re * axisDot A B) := by
      simp only [slotMinimum, slotScalar, z]
      ring
    constructor
    · rw [← sub_pos, hdiff, mul_pos_iff_of_pos_left hp]
    · rw [eq_comm, ← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hp.ne']
  · rw [exact_iff_worst_zero]
    constructor
    · intro h
      have hzero := worst_unique hWorst h
      change 16 * z ^ 2 * (1 - z ^ 2) = 0 at hzero
      simpa [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))] using hzero
    · intro h
      rcases h with h | h <;> simpa [show z ^ 2 = _ from h] using hWorst
  · intro s
    rw [← ha, ← hb, ← exact_slot_zero (s := s) hA hB hAk hBk]
    have hs := slot_bounds s hA hB hAk hBk
    constructor
    · rintro ⟨Z, hZ, hE⟩
      have hlo := (hs.2 Z hZ).1 0 (exact_iff_worst_zero.mp hE)
      obtain ⟨x, _, hx⟩ := hs.1.2
      exact le_antisymm hlo (hx ▸ normSq_nonneg)
    · intro h
      refine ⟨bestPhase (slotRelative s A B), phase_axial _, exact_iff_worst_zero.mpr ?_⟩
      simpa [h] using hs.1

end

end

end D5.S3.Quantum.Dynamics.PulseControl.VirtualZCorrection
