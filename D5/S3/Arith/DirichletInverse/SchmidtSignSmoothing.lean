/- GID: D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing
   generality: G
   mirror-B: D5/B/S3/Arith/DirichletInverse/SchmidtSignSmoothing
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.NumberTheory.ArithmeticFunction.Moebius, mathlib/module/Mathlib.RingTheory.PowerSeries.PiTopology]
   utility: none
   digest: Both partition transforms of the Dirichlet inverse oscillate cofinally for each Schmidt sign regime. -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Order

open Filter Finset PowerSeries
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology PowerSeries.WithPiTopology

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Cofinal sign oscillation for Schmidt's partition convolutions

Schmidt's Conjecture 1.99 (arXiv:2209.12287v1, Appendix A.1) predicts eventual
sign constancy in two input sign regimes. Prime weights assigned in pairs
produce strict sign changes at arbitrarily late indices for both transforms.
The Euler products and their reciprocal factors are formal power series over
the integers in the coefficientwise topology.
-/

namespace D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing

abbrev AF := ArithmeticFunction ℤ

/-- Completely multiplicative extension of a prime weight assignment. -/
private def fromWeights (w : ℕ → ℤ) : AF :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod (fun p e => w p ^ e), by simp⟩

private theorem fromWeights_apply (w : ℕ → ℤ) {n : ℕ} (hn : n ≠ 0) :
    fromWeights w n = n.factorization.prod (fun p e => w p ^ e) := by
  simp [fromWeights, hn]

@[simp] private theorem fromWeights_one (w : ℕ → ℤ) : fromWeights w 1 = 1 := by
  simp [fromWeights]

private theorem fromWeights_mul (w : ℕ → ℤ) (a b : ℕ) :
    fromWeights w (a * b) = fromWeights w a * fromWeights w b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [fromWeights_apply w (mul_ne_zero ha hb), fromWeights_apply w ha, fromWeights_apply w hb,
    Nat.factorization_mul ha hb, Finsupp.prod_add_index' (fun p => pow_zero (w p))
      (fun p i j => pow_add (w p) i j)]

private theorem fromWeights_prime (w : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    fromWeights w p = w p := by
  rw [fromWeights_apply w hp.ne_zero, hp.factorization]
  simp

private theorem fromWeights_nonzero {w : ℕ → ℤ} (hw : ∀ p, w p ≠ 0) {n : ℕ}
    (hn : n ≠ 0) : fromWeights w n ≠ 0 := by
  rw [fromWeights_apply w hn, Finsupp.prod]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (hw p)

private theorem fromWeights_pos {w : ℕ → ℤ} (hw : ∀ p, 0 < w p) {n : ℕ}
    (hn : n ≠ 0) : 0 < fromWeights w n := by
  rw [fromWeights_apply w hn, Finsupp.prod]
  exact Finset.prod_pos fun p _ => pow_pos (hw p) _

/-- Agreement on prime weights through a cutoff implies agreement of every earlier value. -/
private theorem fromWeights_congr {w v : ℕ → ℤ} {n : ℕ} (h : ∀ p ≤ n, w p = v p) :
    fromWeights w n = fromWeights v n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [fromWeights_apply w hn, fromWeights_apply v hn]
  exact Finsupp.prod_congr fun p hp => by
    rw [h p (Nat.le_of_mem_primeFactors (Nat.support_factorization n ▸ hp))]

/-- The convolution inverse of a normalized completely multiplicative function is μ times f
pointwise. -/
private theorem moebius_pmul_is_inverse (f : AF) (hone : f 1 = 1)
    (hmul : ∀ a b, f (a * b) = f a * f b) :
    ArithmeticFunction.pmul μ f * f = 1 := by
  ext n
  calc
    (ArithmeticFunction.pmul μ f * f) n = (μ * (ζ : AF)) n * f n := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have hne := (Nat.ne_zero_of_mem_divisorsAntidiagonal hab).2
      rw [ArithmeticFunction.pmul_apply, mul_assoc, ← hmul, hprod,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hne]
      simp
    _ = (1 : AF) n := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
      by_cases h : n = 1 <;> simp [h, hone]

private theorem dirichletInverse_eq_moebius_pmul (f : AF) (hone : f 1 = 1)
    (hmul : ∀ a b, f (a * b) = f a * f b) (u : Invertible (f 1)) :
    ArithmeticFunction.dirichletInverse f u = ArithmeticFunction.pmul μ f := by
  calc
    ArithmeticFunction.dirichletInverse f u = 1 * ArithmeticFunction.dirichletInverse f u :=
      (one_mul _).symm
    _ = ArithmeticFunction.pmul μ f := by
      rw [← moebius_pmul_is_inverse f hone hmul, mul_assoc,
        ArithmeticFunction.self_mul_dirichletInverse, mul_one]

/-- Convolution with an ordinary coefficient sequence. The term at j = 0 vanishes. -/
private def transform (K : ℕ → ℤ) (g : AF) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), g j * K (n - j)

private theorem transform_eq_source_sum (K : ℕ → ℤ) (g : AF) (n : ℕ) :
    transform K g n = ∑ j ∈ Finset.Icc 1 n, g j * K (n - j) := by
  symm
  unfold transform
  apply Finset.sum_subset
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
  · intro j hj h
    have hj0 : j = 0 := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hj h
      omega
    simp [hj0]

private abbrev inverseAt (w : ℕ → ℤ) := ArithmeticFunction.pmul μ (fromWeights w)

private def assign (w : ℕ → ℤ) (p q : ℕ) (T : ℤ) (r : ℕ) : ℤ :=
  if r = p ∨ r = q then T else w r

private def scaleAt (p : ℕ) (T : ℤ) (r : ℕ) : ℤ :=
  if r = p then T else 1

private theorem scaleAt_prod (n p : ℕ) (T : ℤ) :
    n.factorization.prod (fun r e => scaleAt p T r ^ e) = T ^ n.factorization p := by
  have h (r e : ℕ) : scaleAt p T r ^ e = if r = p then T ^ e else 1 := by
    by_cases he : r = p <;> simp [scaleAt, he]
  simp only [h, Finsupp.prod_ite_eq']
  split
  · rfl
  · rw [Finsupp.notMem_support_iff.mp ‹_›, pow_zero]

private theorem inverseAt_assign (w : ℕ → ℤ) {p q : ℕ} (hpq : p ≠ q)
    (hwp : w p = 1) (hwq : w q = 1) (T : ℤ) (j : ℕ) :
    inverseAt (assign w p q T) j =
      inverseAt w j * (T ^ j.factorization p * T ^ j.factorization q) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  have hw : ∀ r, assign w p q T r = w r * (scaleAt p T r * scaleAt q T r) := by
    intro r
    by_cases h₁ : r = p
    · subst r
      simp [assign, scaleAt, hpq, hwp]
    by_cases h₂ : r = q
    · subst r
      simp [assign, scaleAt, Ne.symm hpq, hwq]
    simp [assign, scaleAt, h₁, h₂]
  simp only [ArithmeticFunction.pmul_apply, fromWeights_apply _ hj, hw, mul_pow,
    Finsupp.prod_mul, scaleAt_prod, mul_assoc]

private theorem transform_split {K : ℕ → ℤ} (hK : K 0 = 1) (g : AF) (n : ℕ) :
    transform K g n = (∑ j ∈ Finset.range n, g j * K (n - j)) + g n := by
  simp [transform, Finset.sum_range_succ, hK]

private def remainderBound (K : ℕ → ℤ) (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, |inverseAt w j * K (n - j)|

private theorem remainderBound_nonneg (K : ℕ → ℤ) (w : ℕ → ℤ) (n : ℕ) :
    0 ≤ remainderBound K w n :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem sum_lt_prime (K : ℕ → ℤ) (w : ℕ → ℤ) {p q : ℕ} (hpq : p < q)
    (T : ℤ) :
    (∑ j ∈ Finset.range p, inverseAt (assign w p q T) j * K (p - j)) ≤
      remainderBound K w p := by
  apply Finset.sum_le_sum
  intro j hj
  have he : fromWeights (assign w p q T) j = fromWeights w j := by
    apply fromWeights_congr
    intro r hr
    have hj' := Finset.mem_range.mp hj
    have hne : r ≠ p ∧ r ≠ q := by omega
    simp [assign, hne.1, hne.2]
  rw [ArithmeticFunction.pmul_apply, he]
  exact le_abs_self _

private theorem sum_lt_product (K : ℕ → ℤ) (w : ℕ → ℤ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hwp : w p = 1) (hwq : w q = 1)
    {T : ℤ} (hT : 1 ≤ T) :
    -(T * remainderBound K w (p * q)) ≤
      ∑ j ∈ Finset.range (p * q), inverseAt (assign w p q T) j * K (p * q - j) := by
  rw [remainderBound, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rcases em (Squarefree j) with hs | hs
  · have hnot : ¬ (p ∣ j ∧ q ∣ j) := by
      intro h
      exact (not_le_of_gt (Finset.mem_range.mp hj))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero)
          (Nat.Prime.dvd_mul_of_dvd_ne hpq.ne hp hq h.1 h.2))
    let A := inverseAt w j * K (p * q - j)
    have habs : -|A| ≤ A := neg_le.mp (by simpa only [abs_neg] using le_abs_self (-A))
    have hnon : 0 ≤ |A| := abs_nonneg _
    have hcases : T ^ j.factorization p * T ^ j.factorization q = 1 ∨
        T ^ j.factorization p * T ^ j.factorization q = T := by
      by_cases hd : p ∣ j
      · have hd' : ¬ q ∣ j := fun h => hnot ⟨hd, h⟩
        right
        simp [Nat.factorization_eq_one_of_squarefree hs hp hd,
          Nat.factorization_eq_zero_of_not_dvd hd']
      · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero, one_mul]
        by_cases hd' : q ∣ j
        · right
          simp [Nat.factorization_eq_one_of_squarefree hs hq hd']
        · left
          simp [Nat.factorization_eq_zero_of_not_dvd hd']
    rw [inverseAt_assign w hpq.ne hwp hwq]
    change -(T * |A|) ≤ (inverseAt w j *
      (T ^ j.factorization p * T ^ j.factorization q)) * K (p * q - j)
    rcases hcases with he | he
    · rw [he, mul_one]
      change -(T * |A|) ≤ A
      nlinarith
    · rw [he, mul_right_comm (inverseAt w j)]
      change -(T * |A|) ≤ A * T
      nlinarith
  · simp [ArithmeticFunction.pmul_apply, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

private theorem assign_signs {K : ℕ → ℤ} (hK : K 0 = 1) (w : ℕ → ℤ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hwp : w p = 1) (hwq : w q = 1)
    {T : ℤ} (hT : 1 ≤ T) (hTp : remainderBound K w p < T)
    (hTpq : remainderBound K w (p * q) < T) :
    transform K (inverseAt (assign w p q T)) p < 0 ∧
      0 < transform K (inverseAt (assign w p q T)) (p * q) := by
  have wp : fromWeights (assign w p q T) p = T := by
    simp [fromWeights_prime _ hp, assign]
  have wq : fromWeights (assign w p q T) q = T := by
    simp [fromWeights_prime _ hq, assign]
  have hμ : μ (p * q) = 1 := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes hp hq).mpr hpq.ne), ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq]
    norm_num
  constructor
  · rw [transform_split hK, ArithmeticFunction.pmul_apply,
      ArithmeticFunction.moebius_apply_prime hp, wp]
    linarith [sum_lt_prime K w hpq T]
  · rw [transform_split hK, ArithmeticFunction.pmul_apply, hμ, one_mul,
      fromWeights_mul, wp, wq]
    have hprod : 0 < T * (T - remainderBound K w (p * q)) := by
      exact mul_pos (by omega) (sub_pos.mpr hTpq)
    linarith [sum_lt_product K w hp hq hpq hwp hwq hT]

/-- Cofinal opposite signs at the same odd prime and prime product for the two transforms. -/
private def PairSigns (K L : ℕ → ℤ) (g : AF) : Prop :=
  ∀ N : ℕ, ∃ p q : ℕ, N < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
    transform K g p < 0 ∧ 0 < transform K g (p * q) ∧
    0 < (-1 : ℤ) ^ p * transform L g p ∧ (-1 : ℤ) ^ (p * q) * transform L g (p * q) < 0

private structure Stage where
  cutoff : ℕ
  two_le : 2 ≤ cutoff
  weight : ℕ → ℤ
  nonzero : ∀ r, weight r ≠ 0
  positiveAwayFromTwo : ∀ r, r ≠ 2 → 0 < weight r
  defaultAbove : ∀ r, cutoff < r → weight r = 1

private def initial (b : ℤ) (hb : b ≠ 0) : Stage where
  cutoff := 2
  two_le := le_rfl
  weight r := if r = 2 then b else 1
  nonzero r := by by_cases h : r = 2 <;> simp [h, hb]
  positiveAwayFromTwo r hr := by simp [hr]
  defaultAbove r hr := by simp [ne_of_gt hr]

private structure Step (K L : ℕ → ℤ) (a : Stage) where
  next : Stage
  p : ℕ
  q : ℕ
  above : a.cutoff < p
  p_lt_q : p < q
  p_prime : p.Prime
  q_prime : q.Prime
  end_eq : next.cutoff = p * q
  keeps : ∀ r ≤ a.cutoff, next.weight r = a.weight r
  new_weight : 1 < next.weight p
  Kneg : transform K (inverseAt next.weight) p < 0
  Kpos : 0 < transform K (inverseAt next.weight) (p * q)
  Lneg : transform L (inverseAt next.weight) p < 0
  Lpos : 0 < transform L (inverseAt next.weight) (p * q)

private theorem exists_step (K L : ℕ → ℤ) (hK : K 0 = 1) (hL : L 0 = 1) (a : Stage) :
    Nonempty (Step K L a) := by
  obtain ⟨p, hap, hp⟩ := Nat.exists_infinite_primes (a.cutoff + 1)
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hap' : a.cutoff < p := hap
  have hpq' : p < q := hpq
  have hppq : p ≤ p * q := Nat.le_mul_of_pos_right p hq.pos
  have hqpq : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
  let T := remainderBound K a.weight p + remainderBound K a.weight (p * q) +
    remainderBound L a.weight p + remainderBound L a.weight (p * q) + 2
  have hKp := remainderBound_nonneg K a.weight p
  have hKpq := remainderBound_nonneg K a.weight (p * q)
  have hLp := remainderBound_nonneg L a.weight p
  have hLpq := remainderBound_nonneg L a.weight (p * q)
  have hT : 1 < T := by dsimp [T]; omega
  have hwp := a.defaultAbove p hap'
  have hwq := a.defaultAbove q (hap'.trans hpq')
  have hKs := assign_signs hK a.weight hp hq hpq' hwp hwq (T := T) hT.le
    (by dsimp [T]; omega) (by dsimp [T]; omega)
  have hLs := assign_signs hL a.weight hp hq hpq' hwp hwq (T := T) hT.le
    (by dsimp [T]; omega) (by dsimp [T]; omega)
  refine ⟨{
    next := {
      cutoff := p * q
      two_le := a.two_le.trans (hap'.le.trans hppq)
      weight := assign a.weight p q T
      nonzero := ?_
      positiveAwayFromTwo := ?_
      defaultAbove := ?_ }
    p := p
    q := q
    above := hap'
    p_lt_q := hpq'
    p_prime := hp
    q_prime := hq
    end_eq := rfl
    keeps := ?_
    new_weight := by simpa [assign] using hT
    Kneg := hKs.1
    Kpos := hKs.2
    Lneg := hLs.1
    Lpos := hLs.2 }⟩
  · intro r
    unfold assign
    split
    · omega
    · exact a.nonzero r
  · intro r hr
    unfold assign
    split
    · omega
    · exact a.positiveAwayFromTwo r hr
  · intro r hr
    have hrp : r ≠ p := by omega
    have hrq : r ≠ q := by omega
    simp [assign, hrp, hrq, a.defaultAbove r (by omega)]
  · intro r hr
    have hrp : r ≠ p := by omega
    have hrq : r ≠ q := by omega
    simp [assign, hrp, hrq]

private noncomputable def advance {K L : ℕ → ℤ} (hK : K 0 = 1) (hL : L 0 = 1) (a : Stage) :
    Step K L a :=
  Classical.choice (exists_step K L hK hL a)

/-- Arbitrary integer kernels of constant coefficient one admit the prime-pair construction
simultaneously. The initial weight at 2 controls the input sign regime. -/
private theorem exists_for_kernels (K L : ℕ → ℤ) (hK : K 0 = 1) (hL : L 0 = 1)
    (b : ℤ) (hb : b ≠ 0) :
    ∃ f : AF, f 1 = 1 ∧ f 2 = b ∧
      (∀ a c, f (a * c) = f a * f c) ∧
      (∀ n > 0, f n ≠ 0) ∧
      (0 < b → ∀ n > 0, 0 < f n) ∧
      (∃ n > 0, 1 < f n) ∧
      (ArithmeticFunction.pmul μ f * f = 1) ∧
      PairSigns K L (ArithmeticFunction.pmul μ f) := by
  let step := advance hK hL
  let seq : ℕ → Stage := Nat.rec (motive := fun _ => Stage) (initial b hb) (fun _ a => (step a).next)
  have hsstep (i : ℕ) : seq (i + 1) = (step (seq i)).next := rfl
  have hinc (i : ℕ) : (seq i).cutoff < (seq (i + 1)).cutoff := by
    rw [hsstep, (step (seq i)).end_eq]
    exact (step (seq i)).above.trans_le
      (Nat.le_mul_of_pos_right _ (step (seq i)).q_prime.pos)
  have hmono : Monotone (fun i => (seq i).cutoff) := monotone_nat_of_le_succ fun i => (hinc i).le
  have hcofinal (i : ℕ) : i ≤ (seq i).cutoff := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hinc i))
  have hkeep (i j r : ℕ) (hij : i ≤ j) (hr : r ≤ (seq i).cutoff) :
      (seq j).weight r = (seq i).weight r := by
    induction hij with
    | refl => rfl
    | @step j hij ih =>
      rw [hsstep, (step (seq j)).keeps r (hr.trans (hmono hij)), ih]
  let w := fun r => (seq r).weight r
  have hw (i r : ℕ) (hr : r ≤ (seq i).cutoff) : w r = (seq i).weight r := by
    rcases le_total i r with h | h
    · exact hkeep i r r h hr
    · exact (hkeep r i r h (hcofinal r)).symm
  have hw2 : w 2 = b := by
    rw [hw 0 2 (by change 2 ≤ 2; exact le_rfl)]
    simp [seq, initial]
  have hstable (i n : ℕ) (hn : n ≤ (seq i).cutoff) :
      inverseAt w n = inverseAt (seq i).weight n := by
    simp only [ArithmeticFunction.pmul_apply]
    rw [fromWeights_congr (fun r hr => hw i r (hr.trans hn))]
  have htrans (M : ℕ → ℤ) (i n : ℕ) (hn : n ≤ (seq i).cutoff) :
      transform M (inverseAt w) n = transform M (inverseAt (seq i).weight) n := by
    unfold transform
    apply Finset.sum_congr rfl
    intro j hj
    rw [hstable i j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn)]
  refine ⟨fromWeights w, fromWeights_one _, by rw [fromWeights_prime _ Nat.prime_two, hw2],
    fromWeights_mul _, fun n hn => fromWeights_nonzero (fun r => (seq r).nonzero r) hn.ne',
    ?_, ?_, moebius_pmul_is_inverse _ (fromWeights_one _) (fromWeights_mul _), ?_⟩
  · intro h n hn
    apply fromWeights_pos _ hn.ne'
    intro r
    rcases eq_or_ne r 2 with rfl | hr
    · rwa [hw2]
    · exact (seq r).positiveAwayFromTwo r hr
  · let s := step (seq 0)
    have hp : s.p ≤ (seq 1).cutoff := by
      change s.p ≤ s.next.cutoff
      rw [s.end_eq]
      exact Nat.le_mul_of_pos_right _ s.q_prime.pos
    refine ⟨s.p, s.p_prime.pos, ?_⟩
    rw [fromWeights_prime _ s.p_prime, hw 1 s.p hp]
    exact s.new_weight
  · intro N
    let s := step (seq N)
    have hpq : s.p * s.q ≤ (seq (N + 1)).cutoff := by rw [hsstep N, s.end_eq]
    have hp : s.p ≤ (seq (N + 1)).cutoff :=
      (Nat.le_mul_of_pos_right _ s.q_prime.pos).trans hpq
    have hoddp := s.p_prime.odd_of_ne_two (ne_of_gt ((seq N).two_le.trans_lt s.above))
    have hoddq := s.q_prime.odd_of_ne_two (ne_of_gt ((seq N).two_le.trans_lt (s.above.trans s.p_lt_q)))
    refine ⟨s.p, s.q, (hcofinal N).trans_lt s.above, s.p_lt_q, s.p_prime, s.q_prime,
      hoddp, hoddq, ?_, ?_, ?_, ?_⟩
    · simpa only [htrans K (N + 1) s.p hp] using s.Kneg
    · simpa only [htrans K (N + 1) (s.p * s.q) hpq] using s.Kpos
    · rw [htrans L (N + 1) s.p hp, hoddp.neg_one_pow, neg_one_mul]
      exact neg_pos.mpr s.Lneg
    · rw [htrans L (N + 1) (s.p * s.q) hpq, (hoddp.mul hoddq).neg_one_pow, neg_one_mul]
      exact neg_neg_of_pos s.Lpos

private noncomputable def factor (i : ℕ) : PowerSeries ℤ := 1 + X ^ (i + 1)

private noncomputable def inverseFactor (i : ℕ) : PowerSeries ℤ :=
  ∑' k : ℕ, (-(X : PowerSeries ℤ) ^ (i + 1)) ^ k

private theorem factor_constant (i : ℕ) : constantCoeff (factor i) = 1 := by
  simp [factor]

private theorem factor_mul_inverseFactor (i : ℕ) : factor i * inverseFactor i = 1 := by
  have h : constantCoeff (-(X : PowerSeries ℤ) ^ (i + 1)) = 0 := by simp
  simpa [factor, inverseFactor] using
    WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero h

private theorem inverseFactor_constant (i : ℕ) : constantCoeff (inverseFactor i) = 1 := by
  simpa [factor_constant] using congrArg (constantCoeff (R := ℤ)) (factor_mul_inverseFactor i)

private theorem order_tendsto {f : ℕ → PowerSeries ℤ}
    (h : ∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ (f i).order) :
    Tendsto (fun i => (f i).order) atTop (𝓝 ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr (fun n => Filter.eventually_atTop.mpr ⟨n, ?_⟩)
  intro i hi
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_of_le hi) (h i)

private theorem factor_multipliable : Multipliable factor := by
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply order_tendsto
  intro i
  rw [order_X_pow]

private theorem inverseFactor_multipliable : Multipliable inverseFactor := by
  have h (i : ℕ) : inverseFactor i = 1 + (-(X ^ (i + 1)) * inverseFactor i) := by
    have hprod := factor_mul_inverseFactor i
    simp only [factor, add_mul, one_mul] at hprod
    simpa only [neg_mul, ← sub_eq_add_neg] using eq_sub_of_add_eq hprod
  rw [show inverseFactor = _ from funext h]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply order_tendsto
  intro i
  refine le_trans ?_ (le_order_mul _ _)
  rw [order_neg, order_X_pow]
  exact le_self_add

/-- The coefficients of the first infinite Euler product in Definition 1.96.
The index i starts at zero, so the exponent starts at one. -/
noncomputable def p1 (n : ℕ) : ℤ :=
  coeff n (∏' i : ℕ, factor i)

/-- The coefficients of the second infinite Euler product in Definition 1.96.
Each factor is the inverse over the integers of the corresponding first factor. -/
noncomputable def p2 (n : ℕ) : ℤ :=
  coeff n (∏' i : ℕ, inverseFactor i)

private theorem p1_zero : p1 0 = 1 := by
  rw [p1, coeff_zero_eq_constantCoeff_apply,
    factor_multipliable.map_tprod constantCoeff (WithPiTopology.continuous_constantCoeff ℤ)]
  simp [factor_constant]

private theorem p2_zero : p2 0 = 1 := by
  rw [p2, coeff_zero_eq_constantCoeff_apply,
    inverseFactor_multipliable.map_tprod constantCoeff (WithPiTopology.continuous_constantCoeff ℤ)]
  simp [inverseFactor_constant]

/-- Definition 1.97, first transform. -/
noncomputable def s1 (g : AF) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n, g j * p1 (n - j)

/-- Definition 1.97, second transform, including the exterior parity factor. -/
noncomputable def s2 (g : AF) (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * ∑ j ∈ Finset.Icc 1 n, g j * p2 (n - j)

/-- Cofinality of the positive and negative strict signs. -/
def BothSigns (S : ℕ → ℤ) : Prop :=
  ∀ N : ℕ, (∃ n : ℕ, N < n ∧ 0 < S n) ∧ (∃ n : ℕ, N < n ∧ S n < 0)

/-- Property P from Definition 1.98 fails at every cutoff if both signs are cofinal. -/
private theorem BothSigns.sign_not_constant {S : ℕ → ℤ} (h : BothSigns S) (N : ℕ) :
    ¬ ∃ c : ℤ, ∀ n ≥ N, Int.sign (S n) = c := by
  rintro ⟨c, hc⟩
  obtain ⟨⟨p, hp, hpos⟩, ⟨q, hq, hneg⟩⟩ := h N
  have e₁ := hc p hp.le
  have e₂ := hc q hq.le
  rw [Int.sign_eq_one_of_pos hpos] at e₁
  rw [Int.sign_eq_neg_one_of_neg hneg] at e₂
  omega

/-- The set in the supremum in Definition 1.98. -/
def BadCutoffs (S : ℕ → ℤ) : Set ℕ :=
  {N | 1 ≤ N ∧ ¬ ∃ c : ℤ, ∀ n ≥ N, Int.sign (S n) = c}

/-- The set of failed cutoffs used in Definition 1.98 has no natural upper bound. -/
private theorem BothSigns.bad_cutoffs_unbounded {S : ℕ → ℤ} (h : BothSigns S) :
    ¬ BddAbove (BadCutoffs S) := by
  rintro ⟨b, hb⟩
  have hmem : b + 1 ∈ BadCutoffs S :=
    ⟨Nat.succ_pos _, h.sign_not_constant (b + 1)⟩
  exact (Nat.not_succ_le_self b) (hb hmem)

/-- The common hypotheses on both witnesses and the two failed conclusions in Conjecture 1.99. -/
def SourceCounterexample (f g : AF) : Prop :=
  f 1 = 1 ∧ (∀ a b, f (a * b) = f a * f b) ∧
    (∀ n > 0, f n ≠ 0) ∧ (∃ n > 0, f n ≠ f 1) ∧
    g = ArithmeticFunction.pmul μ f ∧
    (∃ u : Invertible (f 1), g = ArithmeticFunction.dirichletInverse f u) ∧
    f * g = 1 ∧ g * f = 1 ∧
    BothSigns (s1 g) ∧ BothSigns (s2 g) ∧
    ¬ BddAbove (BadCutoffs (s1 g)) ∧ ¬ BddAbove (BadCutoffs (s2 g))

private theorem counterexample_with_seed (b : ℤ) (hb : b ≠ 0) :
    ∃ f g : AF, SourceCounterexample f g ∧ f 2 = b ∧
      (0 < b → ∀ n > 0, 0 < f n) := by
  obtain ⟨f, hf1, hf2, hmul, hnz, hpos, hnc, hinv, hpair⟩ :=
    exists_for_kernels p1 p2 p1_zero p2_zero b hb
  let g : AF := ArithmeticFunction.pmul μ f
  let u : Invertible (f 1) :=
    ⟨1, by simp [hf1], by simp [hf1]⟩
  have hnonconstant : ∃ n > 0, f n ≠ f 1 := by
    obtain ⟨n, hn, h⟩ := hnc
    exact ⟨n, hn, by rw [hf1]; exact ne_of_gt h⟩
  have hs1 : BothSigns (s1 g) := by
    intro N
    obtain ⟨p, q, hN, _, _, hq, _, _, hneg, hpos, _, _⟩ := hpair N
    have hNpq := hN.trans_le (Nat.le_mul_of_pos_right p hq.pos)
    exact ⟨⟨p * q, hNpq, by simpa only [s1, ← transform_eq_source_sum] using hpos⟩,
      ⟨p, hN, by simpa only [s1, ← transform_eq_source_sum] using hneg⟩⟩
  have hs2 : BothSigns (s2 g) := by
    intro N
    obtain ⟨p, q, hN, _, _, hq, _, _, _, _, hpos, hneg⟩ := hpair N
    have hNpq := hN.trans_le (Nat.le_mul_of_pos_right p hq.pos)
    exact ⟨⟨p, hN, by simpa only [s2, ← transform_eq_source_sum] using hpos⟩,
      ⟨p * q, hNpq, by simpa only [s2, ← transform_eq_source_sum] using hneg⟩⟩
  exact ⟨f, g, ⟨hf1, hmul, hnz, hnonconstant, rfl,
    ⟨u, (dirichletInverse_eq_moebius_pmul f hf1 hmul u).symm⟩,
    (mul_comm f g).trans hinv, hinv, hs1, hs2,
    hs1.bad_cutoffs_unbounded, hs2.bad_cutoffs_unbounded⟩, hf2, hpos⟩

/-- Conjecture 1.99 (C.1)–(C.4) all fail for normalized integer-valued completely
multiplicative functions. The first witness is positive everywhere on the positive
integers. The second takes opposite signs at 1 and 2. -/
theorem conjecture_1_99_counterexamples :
    (∃ f g : AF, SourceCounterexample f g ∧ ∀ n > 0, 0 < f n) ∧
    (∃ f g : AF, SourceCounterexample f g ∧ f 2 = -1) := by
  obtain ⟨fPositive, gPositive, hPositive, _, hpos⟩ := counterexample_with_seed 1 (by decide)
  obtain ⟨fSigned, gSigned, hSigned, htwo, _⟩ := counterexample_with_seed (-1) (by decide)
  exact ⟨⟨fPositive, gPositive, hPositive, hpos (by decide)⟩, ⟨fSigned, gSigned, hSigned, htwo⟩⟩

end D5.S3.Arith.DirichletInverse.SchmidtSignSmoothing
