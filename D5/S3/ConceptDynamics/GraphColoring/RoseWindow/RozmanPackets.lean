/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanPackets
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanIntegerKernel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

namespace Rozman

inductive PacketKind
  | reflection
  | negativeSlope
  | positiveSlope
  deriving DecidableEq

abbrev Seed := Fin 4 → ℤ
abbrev Centers (t : ℕ) := Fin 3 → Fin t → ℤ

/-- Free coordinates in the same order as the three integer offset tables. -/
def packetSeed (kind : PacketKind) (G : ℤ → ℤ) : Seed :=
  match kind with
  | .reflection => ![G 0, G 2, G 4, G 6]
  | .negativeSlope => ![G 4, G 5, G 6, G 7]
  | .positiveSlope => ![G 5, G 3, G 6, G 7]

/-- The signed offsets, in the certificate's slot order. -/
def packetOffsets (kind : PacketKind) (seed : Seed) : Fin 3 → Fin 4 → ℤ :=
  let a := seed 0
  let b := seed 1
  let c := seed 2
  let e := seed 3
  match kind with
  | .reflection =>
    ![![a, e, -b - c, a + b - c - e],
      ![b, c - a, -c - e, a + b - e],
      ![c, e - b, a - c - e, a + b]]
  | .negativeSlope =>
    ![![a + c - e, c, -a - b - e, b],
      ![b + e, -c + e, a + c, -a - b],
      ![a, -b + c - e, -e, a + b + c]]
  | .positiveSlope =>
    ![![a + e, b, c, b + a - c - e],
      ![-b + c + e, a - c, e, b + a],
      ![-b - a + c, a, -c - e, -b + e]]

/-- Only the rim equations for sign reversal are needed to determine the offsets. -/
def RimReversal {t : ℤ} {x y : ℤ → ℤ} (d : IntegerDecomposition t x y) :
    PacketKind → Prop
  | .reflection => ∀ i, d.G i + d.G (1 - i) = 0
  | .negativeSlope => ∀ i, d.G i + hubOffset d.G (-19 * i) = 0
  | .positiveSlope => ∀ i, d.G i + hubOffset d.G (10 + 19 * i) = 0

private theorem period_multiple {f : ℤ → ℤ} {p : ℤ} (h : Function.Periodic f p)
    (k i : ℤ) : f (i + k * p) = f i := by
  simpa only [Int.cast_id] using h.int_mul k i

private theorem separate_affine {p b s : ℤ} {F G U V : ℤ → ℤ}
    (hF : Function.Periodic F p) (hG : Function.Antiperiodic G p)
    (hU : Function.Periodic U p) (hV : Function.Antiperiodic V p)
    (hs : Odd s) (h : ∀ i, F i + G i + (U (b + s * i) + V (b + s * i)) = 0) (i : ℤ) :
    F i + U (b + s * i) = 0 ∧ G i + V (b + s * i) = 0 := by
  obtain ⟨k, hk⟩ := hs
  have vshift : Function.Antiperiodic V (s * p) := by
    have h' := hV.int_odd_mul_antiperiodic k
    simp only [Int.cast_id] at h'
    rw [show k * (2 * p) + p = s * p by rw [hk]; ring] at h'
    exact h'
  have hi := h (i + p)
  rw [show b + s * (i + p) = (b + s * i) + s * p by ring,
    hF i, hG i, period_multiple hU s (b + s * i), vshift (b + s * i)] at hi
  have hi' := h i
  omega

theorem IntegerDecomposition.reflection {t : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) (ht : Odd t) (h : ∀ i, x (1 - i) = -x i) :
    (∀ i, d.F (1 - i) = -d.F i) ∧ RimReversal d .reflection := by
  have he (i : ℤ) : d.F i + d.G i + (d.F (1 + (-1) * i) + d.G (1 + (-1) * i)) = 0 := by
    rw [show 1 + (-1) * i = 1 - i by ring, ← d.rim, ← d.rim, h]
    ring
  have hc (i : ℤ) := separate_affine d.halfTurnF (d.halfTurnG ht)
    d.halfTurnF (d.halfTurnG ht) (by decide : Odd (-1 : ℤ)) he i
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hh := (hc i).1
    rw [show 1 + (-1) * i = 1 - i by ring] at hh
    omega
  · simpa only [show ∀ j : ℤ, 1 + (-1) * j = 1 - j by intro j; ring] using (hc i).2

private theorem periodic_eq_of_mod {p : ℕ} {f : ℤ → ℤ}
    (hf : Function.Periodic f (p : ℤ)) {a b : ℤ} (h : a % p = b % p) :
    f a = f b := by
  have hc := (ZMod.intCast_eq_intCast_iff' a b p).mpr h
  rw [← descend_intCast hf a, ← descend_intCast hf b, hc]

private theorem IntegerDecomposition.exchange {t b s : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) (ht : Odd t) (hs : Odd s)
    (h : ∀ i, y (b + s * i) = -x i) (i : ℤ) :
    d.F (b + s * i - 1) = d.F i ∧ d.G i + hubOffset d.G (b + s * i) = 0 := by
  let U (j : ℤ) := -d.F (j - 1)
  have hU : Function.Periodic U (12 * t) := by
    intro j
    dsimp [U]
    rw [show j + 12 * t - 1 = (j - 1) + 12 * t by ring, d.halfTurnF]
  have hV : Function.Antiperiodic (hubOffset d.G) (12 * t) := by
    intro j
    unfold hubOffset
    rw [show j + 12 * t + 7 = j + 7 + 12 * t by ring,
      show j + 12 * t + 9 = j + 9 + 12 * t by ring, d.halfTurnG ht, d.halfTurnG ht]
    ring
  have he (j : ℤ) : d.F j + d.G j + (U (b + s * j) + hubOffset d.G (b + s * j)) = 0 := by
    rw [← d.rim]
    change x j + (-d.F (b + s * j - 1) + hubOffset d.G (b + s * j)) = 0
    rw [← d.hub, h]
    ring
  obtain ⟨hf, hg⟩ := separate_affine d.halfTurnF (d.halfTurnG ht) hU hV hs he i
  dsimp [U] at hf
  exact ⟨by omega, hg⟩

theorem IntegerDecomposition.negativeSlope {t q : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) (ht : Odd t)
    (hq : q = 6 * t ∨ q = -(6 * t)) (hq24 : q % 24 = 6)
    (h : ∀ i, y (-(1 - q) * i) = -x i) :
    (∀ i, d.F (-1 - i) = d.F i) ∧ RimReversal d .negativeSlope := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, q = e * (6 * t) := by
    rcases hq with hq | hq
    · exact ⟨1, by simpa only [one_mul] using hq⟩
    · exact ⟨-1, by simpa only [neg_mul, one_mul] using hq⟩
  have hs : Odd (-(1 - q)) := by
    apply Int.odd_iff.mpr
    omega
  have ha (i : ℤ) := d.exchange ht hs (b := 0) (fun j => by simpa only [zero_add] using h j) i
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hh := (ha i).1
    rw [show 0 + -(1 - q) * i - 1 = (-1 - i) + (e * i) * (6 * t) by rw [he]; ring,
      period_multiple d.periodicF] at hh
    exact hh
  · have hh := (ha i).2
    rw [zero_add] at hh
    have hf : Function.Periodic (hubOffset d.G) (24 : ℕ) :=
      d.antiperiodicHubOffset.periodic_two_mul
    have hm : (-(1 - q) * i) % 24 = (-19 * i) % 24 := by
      rw [Int.mul_emod (-(1 - q)) i, Int.mul_emod (-19) i,
        show (-(1 - q)) % 24 = (-19 : ℤ) % 24 by omega]
    rwa [periodic_eq_of_mod hf hm] at hh

theorem IntegerDecomposition.positiveSlope {t q b : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) (ht : Odd t)
    (hq : q = 6 * t ∨ q = -(6 * t)) (hq24 : q % 24 = 6)
    (hb24 : b % 24 = 2) (hb : ∃ k : ℤ, b + 1 = 3 * t + k * (6 * t))
    (h : ∀ i, y (b + q + 2 + (1 - q) * i) = -x i) :
    Function.Periodic d.F (3 * t) ∧ RimReversal d .positiveSlope := by
  obtain ⟨e, he⟩ : ∃ e : ℤ, q = e * (6 * t) := by
    rcases hq with hq | hq
    · exact ⟨1, by simpa only [one_mul] using hq⟩
    · exact ⟨-1, by simpa only [neg_mul, one_mul] using hq⟩
  obtain ⟨k, hk⟩ := hb
  have hs : Odd (1 - q) := by
    apply Int.odd_iff.mpr
    omega
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have hh := (d.exchange ht hs h i).1
    rw [show b + q + 2 + (1 - q) * i - 1 =
      i + (b + 1) + (e - e * i) * (6 * t) by rw [he]; ring, hk,
      show i + (3 * t + k * (6 * t)) + (e - e * i) * (6 * t) =
        (i + 3 * t) + (k + e - e * i) * (6 * t) by ring, period_multiple d.periodicF] at hh
    exact hh
  · have hh := (d.exchange ht hs h i).2
    have hf : Function.Periodic (hubOffset d.G) (24 : ℕ) :=
      d.antiperiodicHubOffset.periodic_two_mul
    have hm : (b + q + 2 + (1 - q) * i) % 24 = (10 + 19 * i) % 24 := by
      rw [Int.add_emod (b + q + 2), Int.add_emod 10, Int.mul_emod (1 - q) i,
        Int.mul_emod 19 i, show (1 - q) % 24 = (19 : ℤ) % 24 by omega,
        show (b + q + 2) % 24 = (10 : ℤ) % 24 by omega]
    rwa [periodic_eq_of_mod hf hm] at hh

/-- Offsets read directly from the period-24 rim and hub coordinates. -/
def readOffsets (kind : PacketKind) (G : ℤ → ℤ) (k : Fin 3) : Fin 4 → ℤ :=
  let j : ℤ := k.val
  match kind with
  | .reflection => ![G (2*j), G (2*j + 6), hubOffset G (2*j + 7), hubOffset G (2*j + 1)]
  | .negativeSlope => ![G (2*j), G (2*j + 6), G (-1 - 2*j), G (5 - 2*j)]
  | .positiveSlope => ![G j, G (j + 3), G (j + 6), G (j + 9)]

/-- Signs relating the indexed offsets to the order and signs of the residue certificate. -/
def offsetSign (kind : PacketKind) (l : Fin 4) : ℤ :=
  match kind with
  | .reflection => if l = 3 then -1 else 1
  | .negativeSlope => 1
  | .positiveSlope => 1

/-- The four seed coordinates determine the offsets of every packet type. -/
theorem readOffsets_eq_table {t : ℤ} {x y : ℤ → ℤ} (d : IntegerDecomposition t x y)
    (kind : PacketKind) (h : RimReversal d kind) (k : Fin 3) (l : Fin 4) :
    readOffsets kind d.G k l = offsetSign kind l * packetOffsets kind (packetSeed kind d.G) k l := by
  have per (i j : ℤ) (hij : i % 24 = j % 24) : d.G i = d.G j :=
    periodic_eq_of_mod (p := 24) d.periodicG hij
  have g8 := d.recurrence 0
  have g9 := d.recurrence 1
  have g10 := d.recurrence 2
  have g11 := d.recurrence 3
  have g12 := d.antiperiodicG 0
  have g13 := d.antiperiodicG 1
  have g14 := d.antiperiodicG 2
  have g15 := d.antiperiodicG 3
  have g16 := d.antiperiodicG 4
  have g17 := d.antiperiodicG 5
  have g18 := d.antiperiodicG 6
  have g19 := d.antiperiodicG 7
  have g20 := d.antiperiodicG 8
  have g21 := d.antiperiodicG 9
  have g22 := d.antiperiodicG 10
  have g23 := d.antiperiodicG 11
  norm_num at g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23
  cases kind
  case reflection =>
    change (∀ i, d.G i + d.G (1 - i) = 0) at h
    have e1 := h 0
    have e2 := h 2
    have e3 := h 3
    have e4 := h 4
    norm_num at e1 e2 e3 e4
    rw [per (-1) 23 (by decide)] at e2
    rw [per (-2) 22 (by decide)] at e3
    rw [per (-3) 21 (by decide)] at e4
    fin_cases k <;> fin_cases l <;>
      norm_num [readOffsets, packetOffsets, packetSeed, offsetSign, hubOffset, Fin.isValue]
    all_goals omega
  case negativeSlope =>
    change (∀ i, d.G i + hubOffset d.G (-19 * i) = 0) at h
    have e1 := h 0
    have e2 := h 1
    have e3 := h 3
    have e4 := h 4
    norm_num [hubOffset] at e1 e2 e3 e4
    rw [per (-12) 12 (by decide), per (-10) 14 (by decide)] at e2
    rw [per (-50) 22 (by decide), per (-48) 0 (by decide)] at e3
    rw [per (-69) 3 (by decide), per (-67) 5 (by decide)] at e4
    fin_cases k <;> fin_cases l <;>
      norm_num [readOffsets, packetOffsets, packetSeed, offsetSign, hubOffset, Fin.isValue]
    all_goals try rw [per (-1) 23 (by decide)]
    all_goals try rw [per (-3) 21 (by decide)]
    all_goals try rw [per (-5) 19 (by decide)]
    all_goals omega
  case positiveSlope =>
    change (∀ i, d.G i + hubOffset d.G (10 + 19 * i) = 0) at h
    have e1 := h 0
    have e2 := h 1
    have e3 := h 3
    have e4 := h 5
    norm_num [hubOffset] at e1 e2 e3 e4
    rw [per (36) 12 (by decide), per (38) 14 (by decide)] at e2
    rw [per (74) 2 (by decide), per (76) 4 (by decide)] at e3
    rw [per (112) 16 (by decide), per (114) 18 (by decide)] at e4
    fin_cases k <;> fin_cases l <;>
      norm_num [readOffsets, packetOffsets, packetSeed, offsetSign, hubOffset, Fin.isValue]
    all_goals omega

private theorem odd_square_mod8 {t : ℤ} (ht : Odd t) : t * t % 8 = 1 := by
  have ht' := Int.odd_iff.mp ht
  have he : t % 8 % 2 = t % 2 := by omega
  have hr : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  rw [Int.mul_emod]
  rcases hr with h | h | h | h <;> rw [h] <;> decide

/-- The integer choice of offset in the positive-slope involution has the required residues. -/
theorem positiveSlope_offset {t : ℤ} (ht : Odd t) :
    (3 * t ^ 2 - 1) % 24 = 2 ∧
      ∃ k : ℤ, 3 * t ^ 2 - 1 + 1 = 3 * t + k * (6 * t) := by
  have hs := odd_square_mod8 ht
  obtain ⟨k, hk⟩ := ht
  constructor
  · have h : t * t = 1 + 8 * (t * t / 8) := by omega
    rw [pow_two, h]
    omega
  · refine ⟨k, ?_⟩
    rw [hk]
    ring

private theorem square_factor {t : ℤ} (ht : Odd t) :
    (∃ k : ℤ, t * t - 1 = k * 4) ∧ (∃ k : ℤ, t * t - 1 = k * 8) := by
  have h := odd_square_mod8 ht
  exact ⟨⟨2 * (t * t / 8), by omega⟩, ⟨t * t / 8, by omega⟩⟩

/-- Integer representative in center block `r + m*j` and residue class `r + m*k`. -/
def packetIndex (m t : ℕ) (r j k : ℤ) : ℤ :=
  r + (m : ℤ) * j + ((t : ℤ) * (k - j)) * ((m : ℤ) * (t : ℤ))

private theorem index_center {m t : ℕ} {f : ℤ → ℤ}
    (hf : Function.Periodic f ((m : ℤ) * (t : ℤ))) (r j k : ℤ) :
    f (packetIndex m t r j k) = f (r + (m : ℤ) * j) :=
  period_multiple hf _ _

private theorem index_residue {m L t : ℕ} (hm : m * L = 24)
    (ht : ∃ w : ℤ, (t : ℤ) * t - 1 = w * L) (r j k : ℤ) :
    ∃ w : ℤ, packetIndex m t r j k = r + (m : ℤ) * k + w * 24 := by
  obtain ⟨w, hw⟩ := ht
  have hm' : (m : ℤ) * (L : ℤ) = 24 := by exact_mod_cast hm
  refine ⟨(k - j) * w, ?_⟩
  calc
    packetIndex m t r j k =
        r + (m : ℤ) * k + (k - j) * (m : ℤ) * ((t : ℤ) * t - 1) := by
      unfold packetIndex
      ring
    _ = r + (m : ℤ) * k + ((k - j) * w) * 24 := by rw [hw, ← hm']; ring

private theorem cast_add_multiple {P : ℕ} (x k : ℤ) :
    ((x + k * (P : ℤ) : ℤ) : ZMod P) = (x : ZMod P) := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]

private theorem block_inj {m n P : ℕ} {r r' : Fin m} {j j' : Fin n} (hP : P = m * n)
    (h : ((r.val + m * j.val : ℕ) : ZMod P) =
      ((r'.val + m * j'.val : ℕ) : ZMod P)) : r = r' ∧ j = j' := by
  subst P
  have block_lt (a : Fin m) (b : Fin n) : a.val + m * b.val < m * n := by
    calc
      a.val + m * b.val < m + m * b.val := Nat.add_lt_add_right a.isLt _
      _ = m * (b.val + 1) := by rw [Nat.mul_add, Nat.mul_one, add_comm]
      _ ≤ m * n := Nat.mul_le_mul_left _ b.isLt
  have hb := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (block_lt r j), ZMod.val_natCast_of_lt (block_lt r' j')] at hb
  have he := congrArg (fun z : ℕ => z % m) hb
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt r'.isLt] at he
  have hp : 0 < m := Fin.pos r
  refine ⟨Fin.ext he, Fin.ext ?_⟩
  rw [he] at hb
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel hb)

/-- Each choice of a center and a residue within its block gives one cyclic index. -/
noncomputable def packetIndexEquiv {m L t : ℕ} [NeZero t]
    (hm : m * L = 24) (ht : ∃ w : ℤ, (t : ℤ) * t - 1 = w * L) :
    Fin m × Fin t × Fin L ≃ ZMod (24 * t) := by
  haveI : NeZero (24 * t) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne t)⟩
  have hm₁ : m * t ∣ 24 * t := ⟨L, by rw [← hm]; ring⟩
  have hm₂ : 24 ∣ 24 * t := dvd_mul_right 24 t
  let f (z : Fin m × Fin t × Fin L) : ZMod (24 * t) :=
    (packetIndex m t (z.1.val : ℤ) (z.2.1.val : ℤ) (z.2.2.val : ℤ) : ℤ)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro ⟨r, j, k⟩ ⟨r', j', k'⟩ h
    have hc (r : Fin m) (j : Fin t) (k : Fin L) :
        ZMod.castHom hm₁ (ZMod (m * t)) (f (r, j, k)) =
          ((r.val + m * j.val : ℕ) : ZMod (m * t)) := by
      simp only [f, map_intCast, packetIndex]
      have e : ((m : ℤ) * (t : ℤ)) = (↑(m * t) : ℤ) := by norm_cast
      rw [e, cast_add_multiple]
      push_cast
      rfl
    have hr (r : Fin m) (j : Fin t) (k : Fin L) :
        ZMod.castHom hm₂ (ZMod 24) (f (r, j, k)) =
          ((r.val + m * k.val : ℕ) : ZMod 24) := by
      obtain ⟨w, hw⟩ := index_residue hm ht r.val j.val k.val
      simp only [f, map_intCast, hw]
      have e (i w : ℤ) : ((i + w * 24 : ℤ) : ZMod 24) = (i : ZMod 24) :=
        cast_add_multiple (P := 24) i w
      rw [e]
      push_cast
      rfl
    have c := congrArg (ZMod.castHom hm₁ (ZMod (m * t))) h
    rw [hc, hc] at c
    obtain ⟨rfl, rfl⟩ := block_inj rfl c
    have r_eq := congrArg (ZMod.castHom hm₂ (ZMod 24)) h
    rw [hr, hr] at r_eq
    obtain ⟨_, rfl⟩ := block_inj hm.symm r_eq
    rfl
  · simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card, ← hm]
    ring


private theorem packetIndexEquiv_apply {m L t : ℕ} [NeZero t]
    (hm : m * L = 24) (ht : ∃ w : ℤ, (t : ℤ) * t - 1 = w * L)
    (r : Fin m) (j : Fin t) (k : Fin L) :
    packetIndexEquiv hm ht (r, j, k) = (packetIndex m t r.val j.val k.val : ℤ) := rfl

abbrev PacketPosition (t : ℕ) := Fin 3 × Fin t × Fin 4 × Bool

private def evenType (k : Fin 3) : Fin 6 := ⟨2 * k.val, by omega⟩

private def reflectionSlot (w : Fin 4 × Bool) : Bool × Fin 4 :=
  (2 ≤ w.1.val, ![0, 1, 3, 0] w.1 + if w.2 then 2 else 0)

private def negativeSlot (w : Fin 4 × Bool) : Bool × Fin 4 :=
  (2 ≤ w.1.val, ![0, 1, 0, 3] w.1 + if w.2 then 2 else 0)

private def positiveSlot (w : Fin 4 × Bool) : Fin 8 :=
  w.1.castLE (by decide) + if w.2 then 4 else 0

private def slotBits : Fin 4 ≃ Bool × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)

/-- Reindex the low bit within a row and toggle the last bit according to the new column. -/
private def slotPermutation (lowFlip : Bool → Bool) (highFlip : Bool → Bool → Bool) :
    (Bool × Bool) × Bool ≃ (Bool × Bool) × Bool where
  toFun := fun ((row, low), high) =>
    let column := Bool.xor low (lowFlip row)
    ((row, column), Bool.xor high (highFlip row column))
  invFun := fun ((row, column), high) =>
    ((row, Bool.xor column (lowFlip row)), Bool.xor high (highFlip row column))
  left_inv := by rintro ⟨⟨row, low⟩, high⟩; simp
  right_inv := by rintro ⟨⟨row, low⟩, high⟩; simp

private def pairedSlotEquiv (lowFlip : Bool → Bool) (highFlip : Bool → Bool → Bool) :
    Fin 4 × Bool ≃ Bool × Fin 4 :=
  (Equiv.prodCongr slotBits (Equiv.refl Bool)).trans <|
    (slotPermutation lowFlip highFlip).trans <|
      (Equiv.prodAssoc _ _ _).trans <|
        Equiv.prodCongr (Equiv.refl Bool) ((Equiv.prodComm Bool Bool).trans slotBits.symm)

private theorem reflectionSlot_bijective : Function.Bijective reflectionSlot := by
  let e := pairedSlotEquiv id (· && ·)
  have he : reflectionSlot = e := by
    funext w
    rcases w with ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  exact he ▸ e.bijective

private theorem negativeSlot_bijective : Function.Bijective negativeSlot := by
  let e := pairedSlotEquiv (fun _ => false) (· && ·)
  have he : negativeSlot = e := by
    funext w
    rcases w with ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  exact he ▸ e.bijective

private theorem positiveSlot_bijective : Function.Bijective positiveSlot := by
  let e : Fin 4 × Bool ≃ Fin 8 :=
    (Equiv.prodComm _ _).trans <|
      (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl _)).trans finProdFinEquiv
  have he : positiveSlot = e := by
    funext w
    rcases w with ⟨i, b⟩
    apply Fin.ext
    have hi := i.isLt
    cases b <;> simp [positiveSlot, e, finTwoEquiv, finProdFinEquiv, Fin.val_add] <;> omega
  exact he ▸ e.bijective

private noncomputable def index4 {t : ℕ} [NeZero t] (ht : Odd (t : ℤ)) :=
  packetIndexEquiv (t := t) (m := 6) (L := 4) (by decide) (square_factor ht).1

private noncomputable def index8 {t : ℕ} [NeZero t] (ht : Odd (t : ℤ)) :=
  packetIndexEquiv (t := t) (m := 3) (L := 8) (by decide) (square_factor ht).2

private def parity {t : ℕ} (i : ZMod (24 * t)) : ZMod 2 :=
  ZMod.castHom (show 2 ∣ 24 * t from ⟨12 * t, by omega⟩) (ZMod 2) i

private theorem parity_cast {t : ℕ} (i : ℤ) :
    parity (t := t) (i : ZMod (24 * t)) = (i : ZMod 2) := by
  unfold parity
  rw [map_intCast]

private theorem parity_index4 {t : ℕ} [NeZero t] (ht : Odd (t : ℤ))
    (r : Fin 6) (j : Fin t) (k : Fin 4) :
    parity (index4 ht (r, j, k)) = (r.val : ZMod 2) := by
  change parity ((packetIndex 6 t r.val j.val k.val : ℤ) : ZMod (24 * t)) = _
  rw [parity_cast]
  have h6 : ((6 : ℕ) : ZMod 2) = 0 := by decide
  simp only [packetIndex, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
    h6, zero_mul, mul_zero, add_zero]

private theorem evenType_range (r : Fin 6) (hr : (r.val : ZMod 2) = 0) :
    ∃ k : Fin 3, evenType k = r := by
  fin_cases r <;> first
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | (exfalso; revert hr; decide)

private theorem parity_reflect {t : ℕ} (i : ZMod (24 * t)) :
    parity (-1 - i) = 1 - parity i := by
  unfold parity
  simp only [map_sub, map_neg, map_one]
  rw [show (-1 : ZMod 2) = 1 by decide]

private theorem parity_evenType (k : Fin 3) : ((evenType k).val : ZMod 2) = 0 := by
  simp only [evenType, Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]

private def centerIndex {t : ℕ} (v : Bool × ZMod (24 * t)) : ZMod (24 * t) :=
  v.2 - if v.1 then 1 else 0

/-- The selected vertices are the even center indices for reflection and all rim vertices
for the two layer exchanges. -/
def IsRepresentative {t : ℕ} (kind : PacketKind) (v : Bool × ZMod (24 * t)) : Prop :=
  match kind with
  | .reflection => parity (centerIndex v) = 0
  | .negativeSlope | .positiveSlope => v.1 = false

private noncomputable def reflectionPoint {t : ℕ} [NeZero t] (ht : Odd (t : ℤ))
    (z : PacketPosition t) : Bool × ZMod (24 * t) :=
  let loc := reflectionSlot z.2.2
  (loc.1, index4 ht (evenType z.1, z.2.1, loc.2) + if loc.1 then 1 else 0)

private noncomputable def negativePoint {t : ℕ} [NeZero t] (ht : Odd (t : ℤ))
    (z : PacketPosition t) : Bool × ZMod (24 * t) :=
  let loc := negativeSlot z.2.2
  let i := index4 ht (evenType z.1, z.2.1, loc.2)
  (false, if loc.1 then -1 - i else i)

private noncomputable def positivePoint {t : ℕ} [NeZero t] (ht : Odd (t : ℤ))
    (z : PacketPosition t) : Bool × ZMod (24 * t) :=
  (false, index8 ht (z.1, z.2.1, positiveSlot z.2.2))

/-- The vertex carrying this packet entry. The order of the pair may depend on its slot. -/
noncomputable def packetVertex {t : ℕ} [NeZero t] (ht : Odd (t : ℤ)) :
    PacketKind → PacketPosition t → Bool × ZMod (24 * t)
  | .reflection => reflectionPoint ht
  | .negativeSlope => negativePoint ht
  | .positiveSlope => positivePoint ht

private theorem reflection_center {t : ℕ} [NeZero t] (ht : Odd (t : ℤ))
    (z : PacketPosition t) :
    centerIndex (reflectionPoint ht z) = index4 ht (evenType z.1, z.2.1, (reflectionSlot z.2.2).2) := by
  unfold centerIndex reflectionPoint
  exact add_sub_cancel_right _ _

private theorem representative_vertex {t : ℕ} [NeZero t] (ht : Odd (t : ℤ))
    (kind : PacketKind) (z : PacketPosition t) : IsRepresentative kind (packetVertex ht kind z) := by
  cases kind
  · change parity (centerIndex (reflectionPoint ht z)) = 0
    rw [reflection_center, parity_index4, parity_evenType]
  · rfl
  · rfl

private theorem negativeIndex_injective {t : ℕ} [NeZero t] (ht : Odd (t : ℤ)) :
    Function.Injective (fun z : Bool × Fin 3 × Fin t × Fin 4 =>
      let i := index4 ht (evenType z.2.1, z.2.2)
      if z.1 then -1 - i else i) := by
  rintro ⟨p, k, j, r⟩ ⟨p', k', j', r'⟩ h
  have hp : p = p' := by
    have e := congrArg parity h
    cases p <;> cases p' <;>
      simp [parity_reflect, parity_index4, parity_evenType] at e ⊢
  subst p'
  have hi : index4 ht (evenType k, j, r) = index4 ht (evenType k', j', r') := by
    cases p
    · exact h
    · exact (sub_right_inj).mp h
  have he := (index4 ht).injective hi
  have hk : k = k' := by
    have hh := congrArg (fun a : Fin 6 × Fin t × Fin 4 => a.1.val) he
    apply Fin.ext
    change 2 * k.val = 2 * k'.val at hh
    omega
  exact Prod.ext rfl (Prod.ext hk ((Prod.mk.inj he).2))

private theorem packetVertex_injective {t : ℕ} [NeZero t] (ht : Odd (t : ℤ))
    (kind : PacketKind) : Function.Injective (packetVertex ht kind) := by
  rintro ⟨k, j, l, s⟩ ⟨k', j', l', s'⟩ h
  cases kind
  · have hb := congrArg Prod.fst h
    change (reflectionSlot (l, s)).1 = (reflectionSlot (l', s')).1 at hb
    have hi := congrArg centerIndex h
    change centerIndex (reflectionPoint ht (k, j, l, s)) =
      centerIndex (reflectionPoint ht (k', j', l', s')) at hi
    rw [reflection_center, reflection_center] at hi
    have he := (index4 ht).injective hi
    obtain ⟨hk, hjr⟩ := Prod.mk.inj he
    obtain ⟨rfl, hr⟩ := Prod.mk.inj hjr
    have e := reflectionSlot_bijective.1 (Prod.ext hb hr)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hk' := congrArg Fin.val hk
    change 2 * k.val = 2 * k'.val at hk'
    rw [show k = k' from Fin.ext (by omega)]
  · have he := negativeIndex_injective ht
      (a₁ := ((negativeSlot (l, s)).1, k, j, (negativeSlot (l, s)).2))
      (a₂ := ((negativeSlot (l', s')).1, k', j', (negativeSlot (l', s')).2))
      (congrArg Prod.snd h)
    obtain ⟨hb, hkjr⟩ := Prod.mk.inj he
    obtain ⟨rfl, hjr⟩ := Prod.mk.inj hkjr
    obtain ⟨rfl, hr⟩ := Prod.mk.inj hjr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (negativeSlot_bijective.1 (Prod.ext hb hr))
    rfl
  · have he := (index8 ht).injective (a₁ := (k, j, positiveSlot (l, s)))
      (a₂ := (k', j', positiveSlot (l', s'))) (congrArg Prod.snd h)
    obtain ⟨rfl, hjr⟩ := Prod.mk.inj he
    obtain ⟨rfl, hr⟩ := Prod.mk.inj hjr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (positiveSlot_bijective.1 hr)
    rfl

private theorem even_coordinates {t : ℕ} [NeZero t] (ht : Odd (t : ℤ)) (i : ZMod (24 * t))
    (h : parity i = 0) : ∃ (k : Fin 3) (j : Fin t) (r : Fin 4), index4 ht (evenType k, j, r) = i := by
  obtain ⟨⟨a, j, r⟩, ha⟩ := (index4 ht).surjective i
  rw [← ha, parity_index4] at h
  obtain ⟨k, rfl⟩ := evenType_range a h
  exact ⟨k, j, r, ha⟩

private theorem packetVertex_surjective {t : ℕ} [NeZero t] (ht : Odd (t : ℤ))
    (kind : PacketKind) (v : Bool × ZMod (24 * t)) (hv : IsRepresentative kind v) :
    ∃ z, packetVertex ht kind z = v := by
  rcases v with ⟨b, i⟩
  cases kind
  · change parity (centerIndex (b, i)) = 0 at hv
    obtain ⟨k, j, r, hr⟩ := even_coordinates ht _ hv
    obtain ⟨⟨l, s⟩, hlo⟩ := reflectionSlot_bijective.2 (b, r)
    refine ⟨(k, j, l, s), ?_⟩
    simp only [packetVertex, reflectionPoint, hlo, hr, centerIndex]
    rw [sub_add_cancel]
  · change b = false at hv
    subst b
    by_cases hi : parity i = 0
    · obtain ⟨k, j, r, hr⟩ := even_coordinates ht i hi
      obtain ⟨⟨l, s⟩, hlo⟩ := negativeSlot_bijective.2 (false, r)
      exact ⟨(k, j, l, s), by simp only [packetVertex, negativePoint, hlo, hr, Bool.false_eq_true,
        ↓reduceIte]⟩
    · have hp : parity i = 1 := by
        have h (v : ZMod 2) : v = 0 ∨ v = 1 := by decide +revert
        exact (h _).resolve_left hi
      have h' : parity (-1 - i) = 0 := by rw [parity_reflect, hp, sub_self]
      obtain ⟨k, j, r, hr⟩ := even_coordinates ht _ h'
      obtain ⟨⟨l, s⟩, hlo⟩ := negativeSlot_bijective.2 (true, r)
      refine ⟨(k, j, l, s), ?_⟩
      simp only [packetVertex, negativePoint, hlo, hr, ↓reduceIte, sub_sub_cancel]
  · change b = false at hv
    subst b
    obtain ⟨⟨k, j, r⟩, hr⟩ := (index8 ht).surjective i
    obtain ⟨⟨l, s⟩, hlo⟩ := positiveSlot_bijective.2 r
    exact ⟨(k, j, l, s), by simp only [packetVertex, positivePoint, hlo, hr]⟩

/-- Exactly one entry for every selected representative, with `t` packets of each type. -/
noncomputable def packetVertexEquiv {t : ℕ} [NeZero t] (ht : Odd (t : ℤ)) (kind : PacketKind) :
    PacketPosition t ≃ {v : Bool × ZMod (24 * t) // IsRepresentative kind v} :=
  Equiv.ofBijective (fun z => ⟨packetVertex ht kind z, representative_vertex ht kind z⟩)
    ⟨fun _ _ e => packetVertex_injective ht kind (congrArg Subtype.val e),
     fun v => let ⟨z, h⟩ := packetVertex_surjective ht kind v.val v.prop
              ⟨z, Subtype.ext h⟩⟩

private theorem index_phase {m L t : ℕ} {f : ℤ → ℤ} (hf : Function.Periodic f 24)
    (hm : m * L = 24) (ht : ∃ w : ℤ, (t : ℤ) * t - 1 = w * L) (r j k : ℤ) :
    f (packetIndex m t r j k) = f (r + (m : ℤ) * k) := by
  obtain ⟨w, hw⟩ := index_residue hm ht r j k
  rw [hw, period_multiple hf]

private theorem periodic_hubOffset {G : ℤ → ℤ} (hG : Function.Periodic G 24) :
    Function.Periodic (hubOffset G) 24 := by
  intro i
  unfold hubOffset
  rw [show i + 24 + 7 = i + 7 + 24 by ring, show i + 24 + 9 = i + 9 + 24 by ring, hG, hG]

/-- One integer center for each of the `t` packets in every type. -/
def packetCenters {t : ℕ} {x y : ℤ → ℤ} (d : IntegerDecomposition (t : ℤ) x y)
    (kind : PacketKind) : Centers t := fun k j => d.F <| match kind with
  | .positiveSlope => (k.val : ℤ) + 3 * (j.val : ℤ)
  | _ => 2 * (k.val : ℤ) + 6 * (j.val : ℤ)

def pairEntry (center offset : ℤ) (minus : Bool) : ℤ :=
  if minus then center - offset else center + offset

def layerLabel {t : ℕ} (x y : ZMod (24 * t) → ℤ) (v : Bool × ZMod (24 * t)) : ℤ :=
  if v.1 then y v.2 else x v.2

/-- The extra center relation needed for each offset table. -/
def CenterRelation {t : ℤ} {x y : ℤ → ℤ} (d : IntegerDecomposition t x y) :
    PacketKind → Prop
  | .reflection => True
  | .negativeSlope => ∀ i, d.F (-1 - i) = d.F i
  | .positiveSlope => Function.Periodic d.F (3 * t)

private theorem rim_at4 {t : ℕ} {x y : ZMod (24 * t) → ℤ}
    (d : IntegerDecomposition (t : ℤ) (fun i : ℤ => x (i : ZMod (24 * t)))
      (fun i : ℤ => y (i : ZMod (24 * t))))
    (ht : Odd (t : ℤ)) (r j k : ℤ) :
    x (packetIndex 6 t r j k : ZMod (24 * t)) = d.F (r + 6*j) + d.G (r + 6*k) := by
  rw [d.rim (packetIndex 6 t r j k), index_center (m := 6) d.periodicF,
    index_phase (m := 6) (L := 4) d.periodicG (by decide) (square_factor ht).1]
  rfl

private theorem hub_at4 {t : ℕ} {x y : ZMod (24 * t) → ℤ}
    (d : IntegerDecomposition (t : ℤ) (fun i : ℤ => x (i : ZMod (24 * t)))
      (fun i : ℤ => y (i : ZMod (24 * t))))
    (ht : Odd (t : ℤ)) (r j k : ℤ) :
    y ((packetIndex 6 t r j k : ZMod (24 * t)) + 1) =
      -d.F (r + 6*j) + hubOffset d.G (r + 6*k + 1) := by
  have h := d.hub (packetIndex 6 t r j k + 1)
  rw [Int.cast_add, Int.cast_one, add_sub_cancel_right,
    index_center (m := 6) d.periodicF] at h
  obtain ⟨w, hw⟩ := index_residue (m := 6) (L := 4) (by decide) (square_factor ht).1 r j k
  rw [hw, show r + (↑(6 : ℕ) : ℤ) * k + w * 24 + 1 = (r + 6*k + 1) + w * 24 by push_cast; ring,
    period_multiple (periodic_hubOffset d.periodicG)] at h
  rw [hw]
  exact h

private theorem reflected_rim {t : ℕ} {x y : ZMod (24 * t) → ℤ}
    (d : IntegerDecomposition (t : ℤ) (fun i : ℤ => x (i : ZMod (24 * t)))
      (fun i : ℤ => y (i : ZMod (24 * t))))
    (ht : Odd (t : ℤ)) (hf : CenterRelation d .negativeSlope) (r j k : ℤ) :
    x (-1 - (packetIndex 6 t r j k : ZMod (24 * t))) =
      d.F (r + 6*j) + d.G (-1 - r - 6*k) := by
  have h := d.rim (-1 - packetIndex 6 t r j k)
  rw [Int.cast_sub, Int.cast_neg, Int.cast_one, hf, index_center (m := 6) d.periodicF] at h
  obtain ⟨w, hw⟩ := index_residue (m := 6) (L := 4) (by decide) (square_factor ht).1 r j k
  rw [hw, show -1 - (r + (↑(6 : ℕ) : ℤ) * k + w * 24) = (-1 - r - 6*k) + (-w) * 24 by
    push_cast; ring, period_multiple d.periodicG] at h
  rw [hw]
  exact h

private theorem rim_at8 {t : ℕ} {x y : ZMod (24 * t) → ℤ}
    (d : IntegerDecomposition (t : ℤ) (fun i : ℤ => x (i : ZMod (24 * t)))
      (fun i : ℤ => y (i : ZMod (24 * t))))
    (ht : Odd (t : ℤ)) (hf : CenterRelation d .positiveSlope) (r j k : ℤ) :
    x (packetIndex 3 t r j k : ZMod (24 * t)) = d.F (r + 3*j) + d.G (r + 3*k) := by
  rw [d.rim (packetIndex 3 t r j k), index_center (m := 3) hf,
    index_phase (m := 3) (L := 8) d.periodicG (by decide) (square_factor ht).2]
  rfl

/-- The selected vertex carries the corresponding packet magnitude, counting every entry. -/
theorem packetVertex_magnitude {t : ℕ} [NeZero t] {x y : ZMod (24 * t) → ℤ}
    (d : IntegerDecomposition (t : ℤ) (fun i : ℤ => x (i : ZMod (24 * t)))
      (fun i : ℤ => y (i : ZMod (24 * t))))
    (ht : Odd (t : ℤ)) (kind : PacketKind) (h : RimReversal d kind)
    (hf : CenterRelation d kind) (k : Fin 3) (j : Fin t) (l : Fin 4) (s : Bool) :
    (layerLabel x y (packetVertex ht kind (k, j, l, s))).natAbs =
      (pairEntry (packetCenters d kind k j) (packetOffsets kind (packetSeed kind d.G) k l) s).natAbs := by
  have off := readOffsets_eq_table d kind h k l
  let r : ℤ := k.val
  have ga := d.antiperiodicG (2*r)
  have gb := d.antiperiodicG (2*r + 6)
  have ha := d.antiperiodicHubOffset (2*r + 1)
  have hb := d.antiperiodicHubOffset (2*r + 7)
  have gc := d.antiperiodicG.sub_eq (-1 - 2*r)
  have gd := d.antiperiodicG.sub_eq (5 - 2*r)
  have ge := period_multiple d.periodicG (-1) (5 - 2*r)
  have g0 := d.antiperiodicG r
  have g1 := d.antiperiodicG (r + 3)
  have g2 := d.antiperiodicG (r + 6)
  have g3 := d.antiperiodicG (r + 9)
  dsimp only [r] at ga gb ha hb gc gd ge g0 g1 g2 g3
  ring_nf at ga gb ha hb gc gd ge g0 g1 g2 g3
  cases kind
  · fin_cases l <;> cases s <;>
      norm_num [packetVertex, reflectionPoint, reflectionSlot, layerLabel, index4, packetCenters,
        pairEntry, evenType, Fin.val_add, Fin.val_natCast, Fin.isValue, packetIndexEquiv_apply]
    all_goals first | rw [rim_at4 d ht] | rw [hub_at4 d ht]
    all_goals
      norm_num [readOffsets, offsetSign, Fin.isValue] at off
      have eq (a b : ℤ) (e : a = b ∨ a = -b) : a.natAbs = b.natAbs := by
        rcases e with rfl | rfl
        · rfl
        · exact Int.natAbs_neg _
      apply eq
      norm_num
      try ring_nf at off
      ring_nf
      first | (left; omega) | (right; omega)
  · fin_cases l <;> cases s <;>
      norm_num [packetVertex, negativePoint, negativeSlot, layerLabel, index4, packetCenters,
        pairEntry, evenType, Fin.val_add, Fin.val_natCast, Fin.isValue, packetIndexEquiv_apply]
    all_goals first | rw [rim_at4 d ht] | rw [reflected_rim d ht hf]
    all_goals
      norm_num [readOffsets, offsetSign, Fin.isValue] at off
      norm_num
      congr 1
      try ring_nf at off
      ring_nf
      omega
  · fin_cases l <;> cases s <;>
      norm_num [packetVertex, positivePoint, positiveSlot, layerLabel, index8, packetCenters,
        pairEntry, Fin.val_add, Fin.val_natCast, Fin.isValue, packetIndexEquiv_apply]
    all_goals rw [rim_at8 d ht hf]
    all_goals
      norm_num [readOffsets, offsetSign, Fin.isValue] at off
      norm_num
      congr 1
      try ring_nf at off
      ring_nf
      omega

/-- The three affine involution formulas in normalized coordinates. -/
def packetInvolution {t : ℕ} (q b : ℤ) (kind : PacketKind)
    (v : Bool × ZMod (24 * t)) : Bool × ZMod (24 * t) :=
  let a : ZMod (24 * t) := -((q : ℤ) : ZMod (24 * t)) - 2
  let s : ZMod (24 * t) := 1 - (q : ZMod (24 * t))
  match kind with
  | .reflection => (v.1, (if v.1 then 1 - a else 1) - v.2)
  | .negativeSlope => (!v.1, -s * v.2)
  | .positiveSlope => (!v.1, (b : ZMod (24 * t)) + (if v.1 then 0 else -a) + s * v.2)

theorem packetInvolution_switches {t : ℕ} {q b : ℤ} (hq24 : q % 24 = 6)
    (kind : PacketKind) (v : Bool × ZMod (24 * t)) :
    IsRepresentative kind (packetInvolution q b kind v) ↔ ¬ IsRepresentative kind v := by
  have hz : (q : ZMod 2) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mpr
    exact ⟨q / 2, by omega⟩
  cases kind
  · have hs :
        parity (centerIndex (packetInvolution q b .reflection v)) =
          1 - parity (centerIndex v) := by
      rcases v with ⟨l, i⟩
      cases l
      · change parity ((1 - i) - 0) = 1 - parity (i - 0)
        unfold parity
        simp only [sub_zero, map_sub, map_one]
      · change parity ((1 - (-(q : ZMod (24 * t)) - 2) - i) - 1) =
          1 - parity (i - 1)
        unfold parity
        simp only [map_sub, map_neg, map_one, map_ofNat, map_intCast, hz, neg_zero]
        have h₂ : (2 : ZMod 2) = 0 := by decide
        rw [h₂]
        ring_nf
        rw [h₂, zero_sub]
    change parity (centerIndex (packetInvolution q b .reflection v)) = 0 ↔
      ¬ parity (centerIndex v) = 0
    rw [hs]
    have aux : ∀ z : ZMod 2, 1 - z = 0 ↔ ¬ z = 0 := by decide
    exact aux _
  · rcases v with ⟨l, i⟩
    cases l <;> simp [IsRepresentative, packetInvolution]
  · rcases v with ⟨l, i⟩
    cases l <;> simp [IsRepresentative, packetInvolution]

theorem packetConstraints {t : ℕ} {q b : ℤ} {x y : ZMod (24 * t) → ℤ}
    (d : IntegerDecomposition (t : ℤ) (fun i : ℤ => x (i : ZMod (24 * t)))
      (fun i : ℤ => y (i : ZMod (24 * t))))
    (ht : Odd (t : ℤ)) (hq : q = 6 * (t : ℤ) ∨ q = -(6 * (t : ℤ)))
    (hq24 : q % 24 = 6) (hb24 : b % 24 = 2)
    (hb : ∃ k : ℤ, b + 1 = 3 * (t : ℤ) + k * (6 * (t : ℤ)))
    (kind : PacketKind)
    (h : ∀ v, layerLabel x y (packetInvolution q b kind v) = -layerLabel x y v) :
    RimReversal d kind ∧ CenterRelation d kind := by
  cases kind
  · have hr (i : ℤ) : x ((1 - i : ℤ) : ZMod (24 * t)) = -x (i : ZMod (24 * t)) := by
      simpa [packetInvolution, layerLabel, Int.cast_sub] using h (false, (i : ZMod (24 * t)))
    exact ⟨(d.reflection ht hr).2, trivial⟩
  · have hr (i : ℤ) : y ((-(1 - q) * i : ℤ) : ZMod (24 * t)) = -x (i : ZMod (24 * t)) := by
      simpa [packetInvolution, layerLabel, Int.cast_sub, Int.cast_mul] using
        h (false, (i : ZMod (24 * t)))
    exact (d.negativeSlope ht hq hq24 hr).symm
  · have hr (i : ℤ) :
        y ((b + q + 2 + (1 - q) * i : ℤ) : ZMod (24 * t)) = -x (i : ZMod (24 * t)) := by
      have hi := h (false, (i : ZMod (24 * t)))
      simp [packetInvolution, layerLabel] at hi
      push_cast
      convert hi using 2
      ring
    exact (d.positiveSlope ht hq hq24 hb24 hb hr).symm

/-- Exact equivalence to the positive odd magnitudes in increasing index order. -/
theorem packetMagnitudes {t : ℕ} [NeZero t] {q b : ℤ} {x y : ZMod (24 * t) → ℤ}
    (d : IntegerDecomposition (t : ℤ) (fun i : ℤ => x (i : ZMod (24 * t)))
      (fun i : ℤ => y (i : ZMod (24 * t))))
    (ht : Odd (t : ℤ)) (hq24 : q % 24 = 6) (kind : PacketKind)
    (h : RimReversal d kind) (hf : CenterRelation d kind)
    (hreversal : ∀ v, layerLabel x y (packetInvolution q b kind v) = -layerLabel x y v)
    (hinj : Function.Injective (layerLabel x y))
    (hodd : ∀ v, Odd (layerLabel x y v))
    (hbound : ∀ v, (layerLabel x y v).natAbs < 48 * t)
    (hpos : ∀ j : Fin (24 * t), ∃ v, layerLabel x y v = 2 * (j.val : ℤ) + 1) :
    ∃ e : PacketPosition t ≃ Fin (24 * t), ∀ z : PacketPosition t,
      (pairEntry (packetCenters d kind z.1 z.2.1)
        (packetOffsets kind (packetSeed kind d.G) z.1 z.2.2.1) z.2.2.2).natAbs =
        2 * (e z).val + 1 := by
  let R := {v : Bool × ZMod (24 * t) // IsRepresentative kind v}
  let f (v : R) : Fin (24 * t) := ⟨(layerLabel x y v).natAbs / 2, by have hb := hbound v; omega⟩
  have hf' (v : R) : (layerLabel x y v).natAbs = 2 * (f v).val + 1 := by
    have ho := Int.natAbs_odd.mpr (hodd v)
    obtain ⟨k, hk⟩ := ho
    dsimp [f]
    omega
  have fb : Function.Bijective f := by
    constructor
    · intro v w he
      have hm : (layerLabel x y v).natAbs = (layerLabel x y w).natAbs := by
        rw [hf', hf', he]
      rcases Int.natAbs_eq_natAbs_iff.mp hm with e | e
      · exact Subtype.ext (hinj e)
      · have ex : v.val = packetInvolution q b kind w.val := hinj (e.trans (hreversal w).symm)
        have hn := (packetInvolution_switches (t := t) (q := q) (b := b) hq24 kind w).mp
        exact (hn (ex ▸ v.prop) w.prop).elim
    · intro j
      obtain ⟨v, hv⟩ := hpos j
      have hvm : (layerLabel x y v).natAbs = 2 * j.val + 1 := by
        have hv' : layerLabel x y v = (↑(2 * j.val + 1 : ℕ) : ℤ) := by
          push_cast
          exact hv
        simp only [hv', Int.natAbs_natCast]
      by_cases hr : IsRepresentative kind v
      · exact ⟨⟨v, hr⟩, Fin.ext (show (layerLabel x y v).natAbs / 2 = j.val by omega)⟩
      · have hrv := (packetInvolution_switches (t := t) (q := q) (b := b) hq24 kind v).mpr hr
        refine ⟨⟨packetInvolution q b kind v, hrv⟩, Fin.ext ?_⟩
        change (layerLabel x y (packetInvolution q b kind v)).natAbs / 2 = j.val
        rw [hreversal, Int.natAbs_neg]
        omega
  let e := (packetVertexEquiv ht kind).trans (Equiv.ofBijective f fb)
  refine ⟨e, fun z => ?_⟩
  rcases z with ⟨k, j, l, s⟩
  rw [← packetVertex_magnitude d ht kind h hf]
  exact hf' ((packetVertexEquiv ht kind) (k, j, l, s))

end Rozman
