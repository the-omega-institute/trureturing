/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanIntegerKernel
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Rozman

/-- The literal rim and hub equations with spoke step `-q-2` and hub step `1-q`. -/
def KernelEquations {I : Type*} [AddGroup I] [One I] (q : I) (x y : I → ℤ) : Prop :=
  (∀ i, x (i + 1) + x (i - 1) + y i + y (i + (q + 1 + 1)) = 0) ∧
  (∀ i, y (i + (1 - q)) + y (i - (1 - q)) + x i + x (i - (q + 1 + 1)) = 0)

private def determinant (q : ℤ) (f : ℤ → ℤ) (i : ℤ) : ℤ :=
  f (i + (2 - q)) + f (i + (q - 2)) + f (i + q) + f (i - q) -
    f (i + (q + 2)) - f (i - (q + 2)) - 2 * f i

/-- Eliminating one layer applies the same Laurent shift polynomial to the other layer. -/
private theorem KernelEquations.eliminate {q : ℤ} {x y : ℤ → ℤ}
    (h : KernelEquations q x y) :
    (∀ i, determinant q x i = 0) ∧ (∀ i, determinant q y i = 0) := by
  obtain ⟨hx, hy⟩ := h
  constructor <;> intro i <;> unfold determinant
  · have h₁ := hx (i + (1 - q))
    have h₂ := hx (i - (1 - q))
    have h₃ := hy i
    have h₄ := hy (i + (q + 2))
    ring_nf at h₁ h₂ h₃ h₄ ⊢
    omega
  · have h₁ := hy (i + 1)
    have h₂ := hy (i - 1)
    have h₃ := hx i
    have h₄ := hx (i - (q + 2))
    ring_nf at h₁ h₂ h₃ h₄ ⊢
    omega

private def halfSum (p : ℤ) (f : ℤ → ℤ) (i : ℤ) : ℤ := (f i + f (i + p)) / 2
private def halfDiff (p : ℤ) (f : ℤ → ℤ) (i : ℤ) : ℤ := (f i - f (i + p)) / 2

private theorem twice_halves {p : ℤ} {f : ℤ → ℤ} (h : ∀ i, Odd (f i)) (i : ℤ) :
    2 * halfSum p f i = f i + f (i + p) ∧
    2 * halfDiff p f i = f i - f (i + p) := by
  have h₁ := Int.odd_iff.mp (h i)
  have h₂ := Int.odd_iff.mp (h (i + p))
  unfold halfSum halfDiff
  omega

private theorem split_equations {p q : ℤ} {x y : ℤ → ℤ}
    (h : KernelEquations q x y) (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) :
    KernelEquations q (halfSum p x) (halfSum p y) ∧
      KernelEquations q (halfDiff p x) (halfDiff p y) := by
  obtain ⟨hr, hh⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro i
  · have h₁ := hr i
    have h₂ := hr (i + p)
    have h₃ := (twice_halves (p := p) hx (i + 1)).1
    have h₄ := (twice_halves (p := p) hx (i - 1)).1
    have h₅ := (twice_halves (p := p) hy i).1
    have h₆ := (twice_halves (p := p) hy (i + (q + 1 + 1))).1
    ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    omega
  · have h₁ := hh i
    have h₂ := hh (i + p)
    have h₃ := (twice_halves (p := p) hy (i + (1 - q))).1
    have h₄ := (twice_halves (p := p) hy (i - (1 - q))).1
    have h₅ := (twice_halves (p := p) hx i).1
    have h₆ := (twice_halves (p := p) hx (i - (q + 1 + 1))).1
    ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    omega
  · have h₁ := hr i
    have h₂ := hr (i + p)
    have h₃ := (twice_halves (p := p) hx (i + 1)).2
    have h₄ := (twice_halves (p := p) hx (i - 1)).2
    have h₅ := (twice_halves (p := p) hy i).2
    have h₆ := (twice_halves (p := p) hy (i + (q + 1 + 1))).2
    ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    omega
  · have h₁ := hh i
    have h₂ := hh (i + p)
    have h₃ := (twice_halves (p := p) hy (i + (1 - q))).2
    have h₄ := (twice_halves (p := p) hy (i - (1 - q))).2
    have h₅ := (twice_halves (p := p) hx i).2
    have h₆ := (twice_halves (p := p) hx (i - (q + 1 + 1))).2
    ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
    omega

private theorem half_turn {p : ℤ} {f : ℤ → ℤ} (h : Function.Periodic f (2 * p))
    (ho : ∀ i, Odd (f i)) :
    Function.Periodic (halfSum p f) p ∧ Function.Antiperiodic (halfDiff p f) p := by
  have h' (i : ℤ) : f (i + p + p) = f i := by
    rw [show i + p + p = i + 2 * p by ring, h i]
  constructor <;> intro i
  · unfold halfSum
    rw [h']
    congr 1
    ring
  · have h₁ := (twice_halves (p := p) ho (i + p)).2
    have h₂ := (twice_halves (p := p) ho i).2
    rw [h'] at h₁
    omega

private theorem periodic_of_determinant {q : ℤ} {f : ℤ → ℤ}
    (h : Function.Periodic f (2 * q)) (hd : ∀ i, determinant q f i = 0) :
    Function.Periodic f q := by
  have turn (i : ℤ) : f (i - q) = f (i + q) := by
    simpa only [show ∀ j : ℤ, j - q + 2 * q = j + q by intro j; ring] using (h (i - q)).symm
  intro i
  have h₁ := hd i
  unfold determinant at h₁
  have h₂ := turn i
  have h₃ := turn (i + 2)
  have h₄ := turn (i - 2)
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

private theorem plus_hub {t q : ℤ} {x y : ℤ → ℤ}
    (ht : Odd t) (hq : q = 6 * t ∨ q = -(6 * t))
    (hx : Function.Periodic x (2 * q)) (hy : Function.Periodic y (2 * q))
    (he : KernelEquations q x y) :
    Function.Periodic x (6 * t) ∧ ∀ i, y i = -x (i - 1) := by
  have px := periodic_of_determinant hx he.eliminate.1
  have py := periodic_of_determinant hy he.eliminate.2
  have pdx : Function.Periodic x (6 * t) := by
    rcases hq with hq | hq
    · simpa only [hq] using px
    · simpa only [hq, neg_neg] using px.neg
  have pdy : Function.Periodic y (6 * t) := by
    rcases hq with hq | hq
    · simpa only [hq] using py
    · simpa only [hq, neg_neg] using py.neg
  refine ⟨pdx, ?_⟩
  let v (i : ℤ) := x (i - 1) + y i
  have av : Function.Antiperiodic v 2 := by
    intro i
    have h := he.1 i
    have hy' := py (i + 2)
    dsimp [v]
    ring_nf at h hy' ⊢
    omega
  have pv : Function.Periodic v (6 * t) := by
    intro i
    dsimp [v]
    rw [show i + 6 * t - 1 = (i - 1) + 6 * t by ring, pdx, pdy]
  obtain ⟨k, hk⟩ := ht
  have hodd : (3 * k + 1) * (2 * 2) + 2 = 6 * t := by
    rw [hk]
    ring
  have hv : Function.Antiperiodic v (6 * t) := by
    simpa only [Int.cast_id, hodd] using av.int_odd_mul_antiperiodic (3 * k + 1)
  intro i
  have h₁ := hv i
  have h₂ := pv i
  dsimp [v] at h₁ h₂
  omega

private theorem minus_shift {q : ℤ} {f : ℤ → ℤ}
    (h : Function.Antiperiodic f (2 * q)) (hd : ∀ i, determinant q f i = 0) :
    ∀ i, f (i + 2) - f (i - 2) = f (i + q) := by
  have turn (i : ℤ) : f (i + q) = -f (i - q) := by
    simpa only [show ∀ j : ℤ, j - q + 2 * q = j + q by intro j; ring] using h (i - q)
  intro i
  have h₁ := hd (i - q)
  unfold determinant at h₁
  have h₂ := turn (i - q)
  have h₃ := turn (i - q + 2)
  have h₄ := turn (i - q - 2)
  have h₅ := turn i
  ring_nf at h₁ h₂ h₃ h₄ h₅ ⊢
  omega

private theorem minus_recurrence {q : ℤ} {f : ℤ → ℤ}
    (h : Function.Antiperiodic f (2 * q)) (hs : ∀ i, f (i + 2) - f (i - 2) = f (i + q)) :
    ∀ i, f (i + 8) = f (i + 4) - f i := by
  intro i
  have h₁ := hs (i + 6)
  have h₂ := hs (i + 2)
  have h₃ := hs (i + 4 + q)
  have h₄ := h (i + 4)
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

private theorem antiperiod_of_recurrence {f : ℤ → ℤ}
    (h : ∀ i, f (i + 8) = f (i + 4) - f i) : Function.Antiperiodic f 12 := by
  intro i
  have h₁ := h i
  have h₂ := h (i + 4)
  ring_nf at h₁ h₂ ⊢
  omega

private theorem minus_hub {q : ℤ} {x y : ℤ → ℤ}
    (hx : Function.Antiperiodic x (2 * q)) (hy : Function.Antiperiodic y (2 * q))
    (he : KernelEquations q x y) :
    (∀ i, x (i + 8) = x (i + 4) - x i) ∧
      ∀ i, y i = x (i + q + 1) + x (i + q + 3) := by
  have sx := minus_shift hx he.eliminate.1
  have sy := minus_shift hy he.eliminate.2
  have rx := minus_recurrence hx sx
  refine ⟨rx, fun i => ?_⟩
  have h₁ := he.1 (i - 4)
  have h₂ := sy (i - 2)
  have h₃ := sx (i + 1)
  have h₄ := sx (i + 3)
  have h₅ := rx (i - 3)
  have h₆ := rx (i - 5)
  ring_nf at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  omega

/-- Hub contribution from the antiperiodic rim component. -/
def hubOffset (G : ℤ → ℤ) (i : ℤ) : ℤ := G (i + 7) + G (i + 9)

/-- Integer kernel coordinates on lifts of the cyclic index. -/
structure IntegerDecomposition (t : ℤ) (x y : ℤ → ℤ) where
  F : ℤ → ℤ
  G : ℤ → ℤ
  periodicF : Function.Periodic F (6 * t)
  antiperiodicG : Function.Antiperiodic G 12
  recurrence : ∀ i, G (i + 8) = G (i + 4) - G i
  rim : ∀ i, x i = F i + G i
  hub : ∀ i, y i = -F (i - 1) + hubOffset G i

theorem IntegerDecomposition.periodicG {t : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) : Function.Periodic d.G 24 :=
  d.antiperiodicG.periodic_two_mul

theorem IntegerDecomposition.antiperiodicHubOffset {t : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) : Function.Antiperiodic (hubOffset d.G) 12 := by
  intro i
  unfold hubOffset
  rw [show i + 12 + 7 = i + 7 + 12 by ring, show i + 12 + 9 = i + 9 + 12 by ring,
    d.antiperiodicG, d.antiperiodicG]
  ring

/-- The two components are the integer half-sum and half-difference at the half-turn. -/
def integerDecomposition {t q : ℤ} {x y : ℤ → ℤ} (ht : Odd t)
    (hq : q = 6 * t ∨ q = -(6 * t)) (hq24 : q % 24 = 6)
    (xp : Function.Periodic x (24 * t)) (yp : Function.Periodic y (24 * t))
    (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i)) (he : KernelEquations q x y) :
    IntegerDecomposition t x y := by
  let p := 12 * t
  have xp' : Function.Periodic x (2 * p) := by
    rwa [show 2 * p = 24 * t by dsimp [p]; ring]
  have yp' : Function.Periodic y (2 * p) := by
    rwa [show 2 * p = 24 * t by dsimp [p]; ring]
  have turnX := half_turn xp' hx
  have turnY := half_turn yp' hy
  have turnPlus {f : ℤ → ℤ} (h : Function.Periodic f p) : Function.Periodic f (2 * q) := by
    rcases hq with hq | hq
    · rwa [show 2 * q = p by rw [hq]; dsimp [p]; ring]
    · rw [show 2 * q = -p by rw [hq]; dsimp [p]; ring]
      exact h.neg
  have turnMinus {f : ℤ → ℤ} (h : Function.Antiperiodic f p) :
      Function.Antiperiodic f (2 * q) := by
    rcases hq with hq | hq
    · rwa [show 2 * q = p by rw [hq]; dsimp [p]; ring]
    · rw [show 2 * q = -p by rw [hq]; dsimp [p]; ring]
      exact h.neg
  obtain ⟨ePlus, eMinus⟩ := split_equations (p := p) he hx hy
  obtain ⟨per, hubPlus⟩ := plus_hub ht hq (turnPlus turnX.1) (turnPlus turnY.1) ePlus
  obtain ⟨rec, hubMinus⟩ := minus_hub (turnMinus turnX.2) (turnMinus turnY.2) eMinus
  have anti := antiperiod_of_recurrence rec
  have per24 : Function.Periodic (halfDiff p x) 24 := anti.periodic_two_mul
  have hq' : q = 24 * (q / 24) + 6 := by omega
  have shift (i k : ℤ) :
      halfDiff p x (i + q + k) = halfDiff p x (i + (6 + k)) := by
    rw [show i + q + k = (i + (6 + k)) + (q / 24) * 24 by omega]
    exact per24.int_mul (q / 24) _
  refine ⟨halfSum p x, halfDiff p x, per, anti, rec, ?_, ?_⟩
  · intro i
    obtain ⟨h₁, h₂⟩ := twice_halves (p := p) hx i
    omega
  · intro i
    obtain ⟨h₁, h₂⟩ := twice_halves (p := p) hy i
    have h₃ := hubPlus i
    have h₄ := hubMinus i
    rw [shift i 1, shift i 3] at h₄
    norm_num at h₄
    unfold hubOffset
    omega

/-- A period-`P` integer sequence factors through the cyclic index. -/
noncomputable def descendPeriodic {P : ℕ} {f : ℤ → ℤ} (_ : Function.Periodic f (P : ℤ)) :
    ZMod P → ℤ := fun i => f (ZMod.intCast_surjective i).choose

@[simp] theorem descend_intCast {P : ℕ} {f : ℤ → ℤ} (hf : Function.Periodic f (P : ℤ))
    (i : ℤ) : descendPeriodic hf (i : ZMod P) = f i := by
  unfold descendPeriodic
  let r := (ZMod.intCast_surjective (i : ZMod P)).choose
  have hr : (r : ZMod P) = (i : ZMod P) := (ZMod.intCast_surjective _).choose_spec
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub r i P).mp hr
  have hi : i = r + k * (P : ℤ) := by rw [mul_comm, ← hk]; ring
  change f r = f i
  rw [hi]
  exact (hf.int_mul k r).symm

/-- Pull the cyclic equations back to integer indices and split at the half-turn. -/
def cyclicIntegerDecomposition {t : ℕ} {q : ℤ} {x y : ZMod (24 * t) → ℤ}
    (ht : Odd (t : ℤ)) (hq : q = 6 * (t : ℤ) ∨ q = -(6 * (t : ℤ)))
    (hq24 : q % 24 = 6) (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i))
    (he : KernelEquations (q : ZMod (24 * t)) x y) :
    IntegerDecomposition (t : ℤ) (fun i : ℤ => x (i : ZMod (24 * t)))
      (fun i : ℤ => y (i : ZMod (24 * t))) := by
  let x' (i : ℤ) := x (i : ZMod (24 * t))
  let y' (i : ℤ) := y (i : ZMod (24 * t))
  have hcast (i : ℤ) : ((i + 24 * t : ℤ) : ZMod (24 * t)) = (i : ZMod (24 * t)) := by
    have hzero : (↑(24 * t : ℕ) : ZMod (24 * t)) = 0 := ZMod.natCast_self _
    have hh : (↑(24 * t : ℕ) : ℤ) = 24 * t := by norm_cast
    rw [← hh, Int.cast_add, Int.cast_natCast, hzero, add_zero]
  have xp : Function.Periodic x' (24 * t) := fun i => congrArg x (hcast i)
  have yp : Function.Periodic y' (24 * t) := fun i => congrArg y (hcast i)
  have e : KernelEquations q x' y' := by
    constructor <;> intro i
    · simpa only [x', y', Int.cast_add, Int.cast_sub, Int.cast_one] using he.1 (i : ZMod (24 * t))
    · simpa only [x', y', Int.cast_add, Int.cast_sub, Int.cast_one] using he.2 (i : ZMod (24 * t))
  exact integerDecomposition ht hq hq24 xp yp (fun i => hx i) (fun i => hy i) e

theorem IntegerDecomposition.halfTurnF {t : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) : Function.Periodic d.F (12 * t) := by
  have h := d.periodicF.int_mul 2
  convert h using 1
  ring

theorem IntegerDecomposition.halfTurnG {t : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) (ht : Odd t) : Function.Antiperiodic d.G (12 * t) := by
  obtain ⟨k, hk⟩ := ht
  have h := d.antiperiodicG.int_odd_mul_antiperiodic k
  simp only [Int.cast_id] at h
  rw [show k * (2 * 12) + 12 = 12 * t by rw [hk]; ring] at h
  exact h

/-- The recurrence gives a zero sum on each triple separated by eight indices. -/
theorem IntegerDecomposition.triple_sum {t : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) (i : ℤ) :
    d.G i + d.G (i + 8) + d.G (i + 16) = 0 := by
  have h₁ := d.recurrence i
  have h₂ := d.antiperiodicG (i + 4)
  ring_nf at h₁ h₂ ⊢
  omega

/-- A sign reversal by the half-turn would require three odd rim labels to sum to zero. -/
theorem IntegerDecomposition.no_halfTurn_reversal {t : ℤ} {x y : ℤ → ℤ}
    (d : IntegerDecomposition t x y) (ht : Odd t) (ho : ∀ i, Odd (x i)) :
    ¬ ∀ i, x (i + 12 * t) = -x i := by
  intro h
  have hf (i : ℤ) : d.F i = 0 := by
    have h' := d.rim (i + 12 * t)
    rw [d.halfTurnF, d.halfTurnG ht] at h'
    have hi := h i
    rw [d.rim i] at hi
    omega
  have hs := d.triple_sum 0
  have h₀ := Int.odd_iff.mp (ho 0)
  have h₈ := Int.odd_iff.mp (ho 8)
  have h₁₆ := Int.odd_iff.mp (ho 16)
  simp only [d.rim, hf, zero_add] at h₀ h₈ h₁₆
  norm_num at hs
  omega

/-- The half-turn cannot reverse the rim labels of a cyclic solution. -/
theorem cyclic_no_halfTurn_reversal {t : ℕ} {q : ℤ} {x y : ZMod (24 * t) → ℤ}
    (ht : Odd (t : ℤ)) (hq : q = 6 * (t : ℤ) ∨ q = -(6 * (t : ℤ)))
    (hq24 : q % 24 = 6) (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i))
    (he : KernelEquations (q : ZMod (24 * t)) x y) :
    ¬ ∀ i, x (i + 12 * (t : ZMod (24 * t))) = -x i := by
  let d := cyclicIntegerDecomposition ht hq hq24 hx hy he
  intro h
  refine d.no_halfTurn_reversal ht (fun i => hx (i : ZMod (24 * t))) ?_
  intro i
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using h (i : ZMod (24 * t))

/-- Distinct antipodal rim labels force the kernel parameter to be six modulo twenty-four. -/
theorem kernel_necessary_congruence {m q : ℤ} {x y : ℤ → ℤ}
    (hq : q = 3 * m ∨ q = -(3 * m))
    (xp : Function.Periodic x (12 * m)) (yp : Function.Periodic y (12 * m))
    (hx : ∀ i, Odd (x i)) (hy : ∀ i, Odd (y i))
    (he : KernelEquations q x y) (hne : ∃ i, x i ≠ x (i + 6 * m)) :
    q % 24 = 6 := by
  let p := 6 * m
  let f := halfDiff p x
  let g := halfDiff p y
  have xpp : Function.Periodic x (2 * p) := by convert xp using 1 <;> dsimp [p] <;> ring
  have ypp : Function.Periodic y (2 * p) := by convert yp using 1 <;> dsimp [p] <;> ring
  have anti {z : ℤ → ℤ} (hz : Function.Antiperiodic z p) :
      Function.Antiperiodic z (2 * q) := by
    rcases hq with h | h
    · convert hz using 1 <;> dsimp [p] <;> rw [h] <;> ring
    · convert hz.neg using 1 <;> dsimp [p] <;> rw [h] <;> ring
  have hfq : Function.Antiperiodic f (2 * q) := anti (half_turn xpp hx).2
  have ef : KernelEquations q f g := (split_equations he hx hy (p := p)).2
  have shift := minus_shift hfq ef.eliminate.1
  have hrec := minus_recurrence hfq shift
  have ha := antiperiod_of_recurrence hrec
  have hp24 : Function.Periodic f 24 := ha.periodic_two_mul
  have hpq : Function.Periodic f (q - 6) := by
    intro i
    have h1 := shift (i - 6)
    have h2 := hrec (i - 8)
    ring_nf at h1 h2 ⊢
    omega
  by_contra hwrong
  have hdiv : q % 3 = 0 := by rcases hq with h | h <;> omega
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (q - 6) * 4 = 24*k + 12 ∨
      (q - 6) * 2 = 24*k + 12 ∨ q - 6 = 24*k + 12 := by
    have hcases : q % 24 = 0 ∨ q % 24 = 3 ∨ q % 24 = 9 ∨ q % 24 = 12 ∨
        q % 24 = 15 ∨ q % 24 = 18 ∨ q % 24 = 21 := by omega
    rcases hcases with h | h | h | h | h | h | h
    · exact ⟨2 * (q / 24) - 1, Or.inr (Or.inl (by omega))⟩
    · exact ⟨4 * (q / 24) - 1, Or.inl (by omega)⟩
    · exact ⟨4 * (q / 24), Or.inl (by omega)⟩
    · exact ⟨2 * (q / 24), Or.inr (Or.inl (by omega))⟩
    · exact ⟨4 * (q / 24) + 1, Or.inl (by omega)⟩
    · exact ⟨q / 24, Or.inr (Or.inr (by omega))⟩
    · exact ⟨4 * (q / 24) + 2, Or.inl (by omega)⟩
  obtain ⟨i, hi⟩ := hne
  have hper : f (i + (24*k + 12)) = f i := by
    rcases hk with h | h | h
    · rw [← h, mul_comm]
      exact hpq.int_mul 4 i
    · rw [← h, mul_comm]
      exact hpq.int_mul 2 i
    · rw [← h]
      exact hpq i
  have hfa := ha i
  have hfp := hp24.int_mul k (i + 12)
  simp only [Int.cast_id] at hfp
  rw [show i + (24*k + 12) = (i + 12) + k*24 by ring] at hper
  rw [hfp, hfa] at hper
  have hzero : f i = 0 := by omega
  have hd := (twice_halves (p := p) hx i).2
  change 2 * f i = x i - x (i + p) at hd
  rw [hzero] at hd
  exact hi (by dsimp [p] at hd; omega)

end Rozman
