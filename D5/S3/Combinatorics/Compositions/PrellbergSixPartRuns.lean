/- GID: D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergSixPartRuns
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.PrellbergRankPackets]
   utility: none
   digest: Maximal fifth-cut runs and the endpoint balance of the six-part packet construction. -/

import D5.S3.Combinatorics.Compositions.PrellbergSixPartCorrection
import D5.S3.Combinatorics.Compositions.PrellbergRankPackets
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Find
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Maximal residual runs and their endpoint balance for six positive parts. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergSixPartRuns

open PrellbergSevenPart (Cut Point Composition)
open PrellbergSixPartCorrection (CorrectionChains correctionChains correctionPartition)
open PrellbergRankPackets
  (Vertices CutPartition active EndpointBalance offsetsEquiv sixPartStatistic)
open PrellbergFourPart (series series_mul_step)
open CylindricPartition.LiUncuDefs (gauss)
open CylindricPartition.LiUncu (gauss_hook gauss_symmetry)
open Polynomial

variable {n : ℕ}

private abbrev CutLattice (a : ℕ) (p : Cut 5) := Monotone p ∧ ∀ i, p i ≤ a

private instance (a : ℕ) (p : Cut 5) : Decidable (CutLattice a p) :=
  decidable_of_iff
    ((∀ i : Fin 4, p i.castSucc ≤ p i.succ) ∧ ∀ i : Fin 5, p i ≤ a)
    (and_congr Fin.monotone_iff_le_succ.symm Iff.rfl)

private theorem split_isRight_iff (c : CorrectionChains n) (p : Point 5 (n - 6)) :
    (c.split.symm p).isRight ↔ p ∉ Set.range c.point := by
  obtain ⟨x, rfl⟩ := c.split.surjective p
  rw [Equiv.symm_apply_apply]
  cases x with
  | inl i => simp [CorrectionChains.split]
  | inr q =>
    exact ⟨fun _ => q.property, fun _ => rfl⟩

private def available (c : CorrectionChains n) (row : Cut 4) (j : ℕ) : Prop :=
  if h : CutLattice (n - 6) (Fin.snoc row j) then
    (c.split.symm ⟨Fin.snoc row j, h⟩).isRight = true
  else False

private instance (c : CorrectionChains n) (row : Cut 4) (j : ℕ) :
    Decidable (available c row j) := by
  unfold available
  infer_instance

private theorem available_iff (c : CorrectionChains n) (row : Cut 4) (j : ℕ) :
    available c row j ↔ ∃ h : CutLattice (n - 6) (Fin.snoc row j),
      (⟨Fin.snoc row j, h⟩ : Point 5 (n - 6)) ∉ Set.range c.point := by
  unfold available
  by_cases hl : CutLattice (n - 6) (Fin.snoc row j)
  · rw [dite_eq_left hl]
    exact (split_isRight_iff c _).trans ⟨fun h => ⟨hl, h⟩, fun ⟨_, h⟩ => h⟩
  · rw [dite_eq_right hl]
    exact ⟨False.elim, fun ⟨h, _⟩ => hl h⟩

private def remainingAt (c : CorrectionChains n) (row : Cut 4) (j : ℕ)
    (h : available c row j) : c.Remaining := by
  by_cases hl : CutLattice (n - 6) (Fin.snoc row j)
  · exact ⟨⟨Fin.snoc row j, hl⟩, (available_iff c row j).mp h |>.choose_spec⟩
  · exact (hl ((available_iff c row j).mp h).choose).elim

private theorem remainingAt_cut (c : CorrectionChains n) (row : Cut 4) (j : ℕ)
    (h : available c row j) : (remainingAt c row j h).val.val = Fin.snoc row j := by
  unfold remainingAt
  split
  · rfl
  · rename_i hl
    exact (hl ((available_iff c row j).mp h).choose).elim

private theorem available_remaining (c : CorrectionChains n) (p : c.Remaining) :
    available c (Fin.init p.val.val) (p.val.val 4) := by
  rw [available_iff]
  have hcut : Fin.snoc (Fin.init p.val.val) (p.val.val 4) = p.val.val :=
    Fin.snoc_init_self _
  refine ⟨hcut.symm ▸ p.val.property, ?_⟩
  rintro ⟨i, hi⟩
  exact p.property ⟨i, hi.trans (Subtype.ext hcut)⟩

private def begins (c : CorrectionChains n) (row : Cut 4) (j : ℕ) : Prop :=
  j = 0 ∨ ¬ available c row (j - 1)

private instance (c : CorrectionChains n) (row : Cut 4) (j : ℕ) :
    Decidable (begins c row j) := by
  unfold begins
  infer_instance

/-- Labels are the first cuts of their maximal runs with fixed first four coordinates. -/
def Run (c : CorrectionChains n) :=
  {p : Point 5 (n - 6) //
    available c (Fin.init p.val) (p.val 4) ∧ begins c (Fin.init p.val) (p.val 4)}

private abbrev LexCut (a : ℕ) :=
  Fin (a + 1) ×ₗ (Fin (a + 1) ×ₗ (Fin (a + 1) ×ₗ (Fin (a + 1) ×ₗ Fin (a + 1))))

private def cutCode (c : CorrectionChains n) (p : Run c) : LexCut (n - 6) :=
  toLex (⟨p.val.val 0, by have := p.val.property.2 0; omega⟩,
    toLex (⟨p.val.val 1, by have := p.val.property.2 1; omega⟩,
      toLex (⟨p.val.val 2, by have := p.val.property.2 2; omega⟩,
        toLex (⟨p.val.val 3, by have := p.val.property.2 3; omega⟩,
          ⟨p.val.val 4, by have := p.val.property.2 4; omega⟩))))

private def decode (a : ℕ) (t : LexCut a) : Cut 5 :=
  let (x₀, rest) := ofLex t
  let (x₁, rest) := ofLex rest
  let (x₂, rest) := ofLex rest
  let (x₃, x₄) := ofLex rest
  ![x₀.val, x₁.val, x₂.val, x₃.val, x₄.val]

private theorem decode_cutCode (c : CorrectionChains n) (p : Run c) :
    decode (n - 6) (cutCode c p) = p.val.val := by
  funext i
  fin_cases i <;> rfl

instance (c : CorrectionChains n) : LinearOrder (Run c) :=
  LinearOrder.lift' (cutCode c) fun p q h =>
    Subtype.ext (Subtype.ext ((decode_cutCode c p).symm.trans
      ((congrArg (decode (n - 6)) h).trans (decode_cutCode c q))))

instance (c : CorrectionChains n) : Fintype (Run c) := by
  let valid (t : LexCut (n - 6)) : Prop :=
    let p := decode (n - 6) t
    CutLattice (n - 6) p ∧ available c (Fin.init p) (p 4) ∧ begins c (Fin.init p) (p 4)
  letI : DecidablePred valid := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  refine Fintype.ofEquiv {t // valid t} ?_
  refine
    { toFun := fun t => ⟨⟨decode _ t.val, t.property.1⟩, t.property.2⟩
      invFun := fun p => ⟨cutCode c p, by
        dsimp only [valid]
        rw [decode_cutCode]
        exact ⟨p.val.property, p.property⟩⟩
      left_inv := ?_
      right_inv := fun p => Subtype.ext (Subtype.ext (decode_cutCode c p)) }
  rintro ⟨⟨x₀, ⟨x₁, ⟨x₂, ⟨x₃, x₄⟩⟩⟩⟩, _⟩
  rfl

private def runEnd (c : CorrectionChains n) (row : Cut 4) (j : ℕ) : ℕ :=
  Nat.find (show ∃ k, j ≤ k ∧ ¬ available c row k from
    ⟨max j (n - 6 + 1), le_max_left _ _, fun h => by
      obtain ⟨hl, _⟩ := (available_iff c row _).mp h
      have hk := hl.2 (Fin.last 4)
      rw [Fin.snoc_last] at hk
      have := le_max_right j (n - 6 + 1)
      omega⟩)

private theorem runEnd_spec (c : CorrectionChains n) (row : Cut 4) (j : ℕ) :
    j ≤ runEnd c row j ∧ ¬ available c row (runEnd c row j) :=
  by
    unfold runEnd
    exact Nat.find_spec (p := fun k => j ≤ k ∧ ¬ available c row k) _

private theorem available_before_end (c : CorrectionChains n) (row : Cut 4)
    {j k : ℕ} (hj : j ≤ k) (hk : k < runEnd c row j) : available c row k := by
  by_contra h
  exact Nat.find_min _ hk ⟨hj, h⟩

private def rank (p : Cut 5) : ℕ := ∑ i, p i

private theorem rank_snoc (row : Cut 4) (j : ℕ) :
    rank (Fin.snoc row j) = (∑ i, row i) + j := by
  rw [rank, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Inclusive start rank of a maximal residual run. -/
def start {c : CorrectionChains n} (p : Run c) : ℕ := rank p.val.val

/-- Exclusive stop rank of a maximal residual run. -/
def stop {c : CorrectionChains n} (p : Run c) : ℕ :=
  (∑ i, Fin.init p.val.val i) + runEnd c (Fin.init p.val.val) (p.val.val 4)

private theorem start_eq {c : CorrectionChains n} (p : Run c) :
    start p = (∑ i, Fin.init p.val.val i) + p.val.val 4 := by
  exact Fin.sum_univ_castSucc p.val.val

private theorem start_le_stop {c : CorrectionChains n} (p : Run c) : start p ≤ stop p := by
  rw [start_eq]
  exact Nat.add_le_add_left (runEnd_spec c _ _).1 _

private def origin (c : CorrectionChains n) (p : c.Remaining) : Run c := by
  let row := Fin.init p.val.val
  let j := p.val.val 4
  let first := Nat.findGreatest (begins c row) j
  have hb : begins c row first := Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)
  have ha : available c row first := by
    rcases (Nat.findGreatest_le (P := begins c row) j).lt_or_eq with hlt | he
    · by_contra h
      have hle := Nat.le_findGreatest (P := begins c row) (m := first + 1)
        (by omega : first + 1 ≤ j) (Or.inr (by simpa using h))
      change first + 1 ≤ first at hle
      omega
    · change first = j at he
      rw [he]
      exact available_remaining c p
  let x := remainingAt c row first ha
  have hx := remainingAt_cut c row first ha
  refine ⟨x.val, ?_⟩
  rw [hx, Fin.init_snoc, show (4 : Fin 5) = Fin.last 4 by rfl, Fin.snoc_last]
  exact ⟨ha, hb⟩

private theorem origin_cut (c : CorrectionChains n) (p : c.Remaining) :
    (origin c p).val.val = Fin.snoc (Fin.init p.val.val)
      (Nat.findGreatest (begins c (Fin.init p.val.val)) (p.val.val 4)) := by
  apply remainingAt_cut

private theorem vertex_available (c : CorrectionChains n) (v : Vertices (start (c := c)) stop) :
    available c (Fin.init v.2.val.val.val) (v.1 - ∑ i, Fin.init v.2.val.val.val i) := by
  let p := v.2.val
  let row := Fin.init p.val.val
  let j := v.1 - ∑ i, row i
  have h := (Finset.mem_filter.mp v.2.property).2
  rw [start_eq] at h
  change (∑ i, row i) + p.val.val 4 ≤ v.1 ∧
    v.1 < (∑ i, row i) + runEnd c row (p.val.val 4) at h
  change available c row j
  exact available_before_end c row (j := p.val.val 4) (by dsimp only [j]; omega)
    (by dsimp only [j]; omega)

private def vertexToCut (c : CorrectionChains n) (v : Vertices (start (c := c)) stop) :
    c.Remaining :=
  remainingAt c _ _ (vertex_available c v)

private theorem vertexToCut_cut (c : CorrectionChains n) (v : Vertices (start (c := c)) stop) :
    (vertexToCut c v).val.val =
      Fin.snoc (Fin.init v.2.val.val.val) (v.1 - ∑ i, Fin.init v.2.val.val.val i) :=
  remainingAt_cut c _ _ (vertex_available c v)

/-- Each remaining cut belongs to exactly one maximal run, at its original rank. -/
def runVertices (c : CorrectionChains n) : c.Remaining ≃ Vertices (start (c := c)) stop where
  toFun p := ⟨rank p.val.val, ⟨origin c p, by
    let row := Fin.init p.val.val
    let j := p.val.val 4
    let first := Nat.findGreatest (begins c row) j
    have hfirst : first ≤ j := Nat.findGreatest_le _
    have hr : rank p.val.val = (∑ i, row i) + j := by
      exact Fin.sum_univ_castSucc p.val.val
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [start_eq]
    simp only [stop, origin_cut, Fin.init_snoc, show (4 : Fin 5) = Fin.last 4 by rfl,
      Fin.snoc_last]
    change (∑ i, row i) + first ≤ rank p.val.val ∧
      rank p.val.val < (∑ i, row i) + runEnd c row first
    rw [hr]
    refine ⟨by omega, Nat.add_lt_add_left (lt_of_not_ge fun he => ?_) _⟩
    have hend := runEnd_spec c row first
    rcases he.lt_or_eq with hlt | heq
    · have hc := Nat.le_findGreatest (P := begins c row)
        (by omega : runEnd c row first + 1 ≤ j) (Or.inr (by simpa using hend.2))
      change runEnd c row first + 1 ≤ first at hc
      omega
    · exact hend.2 (heq ▸ available_remaining c p)⟩⟩
  invFun := vertexToCut c
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    rw [vertexToCut_cut]
    simp only [origin_cut, Fin.init_snoc]
    have hr : rank p.val.val = (∑ i, Fin.init p.val.val i) + p.val.val 4 := by
      exact Fin.sum_univ_castSucc p.val.val
    rw [hr, Nat.add_sub_cancel_left]
    exact Fin.snoc_init_self _
  right_inv v := by
    let row := Fin.init v.2.val.val.val
    let first := v.2.val.val.val 4
    let j := v.1 - ∑ i, row i
    have hv := (Finset.mem_filter.mp v.2.property).2
    rw [start_eq] at hv
    change (∑ i, row i) + first ≤ v.1 ∧ v.1 < (∑ i, row i) + runEnd c row first at hv
    have hfirst : first ≤ j := by dsimp [j]; omega
    have hj : j < runEnd c row first := by dsimp [j]; omega
    have he : Nat.findGreatest (begins c row) j = first := by
      apply Nat.findGreatest_eq_iff.mpr
      refine ⟨hfirst, fun _ => v.2.val.property.2, ?_⟩
      intro k hfk hkj hk
      rcases hk with hk | hk
      · omega
      · exact hk (available_before_end c row (j := first) (by omega) (by omega))
    have hr : rank (vertexToCut c v).val.val = v.1 := by
      rw [vertexToCut_cut, rank_snoc]
      change (∑ i, row i) + j = v.1
      dsimp [j]
      omega
    refine Sigma.ext hr ?_
    apply (Subtype.heq_iff_coe_eq (by
      intro x
      change x ∈ active start stop (rank (vertexToCut c v).val.val) ↔
        x ∈ active start stop v.1
      rw [hr])).mpr
    apply Subtype.ext
    apply Subtype.ext
    change (origin c (vertexToCut c v)).val.val = v.2.val.val.val
    rw [origin_cut, vertexToCut_cut, Fin.init_snoc]
    have hl : Fin.snoc (α := fun _ => ℕ) row j (4 : Fin 5) = j := by
      change Fin.snoc (α := fun _ => ℕ) row j (Fin.last 4) = j
      rw [Fin.snoc_last]
    rw [hl]
    change Fin.snoc row (Nat.findGreatest (begins c row) j) = v.2.val.val.val
    rw [he]
    exact Fin.snoc_init_self _

/-- Split the five-cut lattice into correction vertices and ranked maximal residual runs. -/
def cutPartition (c : CorrectionChains n) : CutPartition n (start (c := c)) stop where
  classify := c.split.symm.trans (Equiv.sumCongr (Equiv.refl _) (runVertices c))
  rank_eq p := by
    obtain ⟨v, rfl⟩ := c.split.surjective p
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases v with
    | inl i => exact c.rank_eq i
    | inr v => rfl

private noncomputable def runPolynomial (c : CorrectionChains n) : ℤ[X] :=
  ∑ i : Run c, X ^ start i * series (stop i - start i) 1

private theorem remaining_census (c : CorrectionChains n) :
    (∑ p : c.Remaining, (X : ℤ[X]) ^ (∑ i, p.val.val i)) = runPolynomial c := by
  let e := (runVertices c).trans (offsetsEquiv start stop)
  let w : (Σ i : Run c, Fin (stop i - start i)) → ℤ[X] := fun z => X ^ (start z.1 + z.2.val)
  calc
    _ = ∑ p : c.Remaining, w (e p) := by
      apply Finset.sum_congr rfl
      intro p _
      change (X : ℤ[X]) ^ rank p.val.val = X ^ (start (origin c p) +
        (rank p.val.val - start (origin c p)))
      have h := (Finset.mem_filter.mp ((runVertices c p).2.property)).2.1
      change start (origin c p) ≤ rank p.val.val at h
      rw [Nat.add_sub_of_le h]
    _ = ∑ z, w z := e.sum_comp w
    _ = runPolynomial c := by
      rw [Fintype.sum_sigma]
      simp only [w, runPolynomial, series, Nat.mul_one, Finset.mul_sum, pow_add]

private theorem runPolynomial_endpoints (c : CorrectionChains n) :
    runPolynomial c * (1 - X) = ∑ i : Run c, (X ^ start i - X ^ stop i) := by
  rw [runPolynomial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hgeom : series (stop i - start i) 1 * (1 - X) =
      1 - (X : ℤ[X]) ^ (stop i - start i) := by
    have h := series_mul_step (stop i - start i) 1
    simp only [pow_one, Nat.mul_one] at h
    linear_combination -h
  rw [mul_assoc, hgeom, mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (start_le_stop i)]

private def residuePrefix {ι : Type*} [Fintype ι] (f : ι → ℕ) (t : ℕ) : ℤ :=
  ((Finset.univ.filter fun i => f i % 6 = t % 6 ∧ f i ≤ t).card : ℤ)

private theorem prefix_step {ι : Type*} [Fintype ι] (f : ι → ℕ) (t : ℕ) :
    residuePrefix f t - (if 6 ≤ t then residuePrefix f (t - 6) else 0) =
      ∑ i, (if t = f i then 1 else 0 : ℤ) := by
  have hs (u : ℕ) : residuePrefix f u = ∑ i, (if f i % 6 = u % 6 ∧ f i ≤ u then 1 else 0 : ℤ) := by
    simp [residuePrefix, Finset.sum_boole]
  rw [hs]
  by_cases ht : 6 ≤ t
  · rw [ite_eq_left ht, hs, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega
  · rw [ite_eq_right ht, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> omega

private theorem endpoint_prefix (c : CorrectionChains n) {H : ℤ[X]}
    (hH : runPolynomial c = H * series 6 1) (t : ℕ) :
    residuePrefix (start (c := c)) t - residuePrefix (stop (c := c)) t = H.coeff t := by
  have hg : series 6 1 * (1 - X) = 1 - (X : ℤ[X]) ^ 6 := by
    have h := series_mul_step 6 1
    simp only [pow_one, Nat.mul_one] at h
    linear_combination -h
  have hp := runPolynomial_endpoints c
  rw [hH, mul_assoc, hg, mul_sub, mul_one] at hp
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have hc := congrArg (fun p : ℤ[X] => p.coeff t) hp
    simp only [coeff_sub, coeff_mul_X_pow', finsetSum_coeff, coeff_X_pow,
      Finset.sum_sub_distrib] at hc
    rw [← prefix_step (start (c := c)) t, ← prefix_step (stop (c := c)) t] at hc
    by_cases ht : 6 ≤ t
    · have hi := ih (t - 6) (by omega)
      simp only [ite_eq_left ht] at hc
      linarith
    · simp only [ite_eq_right ht, sub_zero] at hc
      exact hc.symm

private theorem endpoint_total (c : CorrectionChains n) {H : ℤ[X]}
    (hH : runPolynomial c = H * series 6 1) (r : ℕ) :
    (Finset.univ.filter fun i : Run c => start i % 6 = r).card =
      (Finset.univ.filter fun i : Run c => stop i % 6 = r).card := by
  by_cases hr : r < 6
  · let b := H.natDegree + ∑ i : Run c, (start i + stop i) + 1
    let t := 6 * b + r
    have hbt : b ≤ t := by dsimp only [t]; omega
    have hrt : t % 6 = r := by dsimp only [t]; omega
    have hd : H.natDegree < t := by dsimp only [b] at hbt; omega
    have hb (i : Run c) : start i + stop i ≤ ∑ j : Run c, (start j + stop j) :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (start j + stop j)) (Finset.mem_univ i)
    have hs (i : Run c) : start i ≤ t := by have := hb i; dsimp only [b] at hbt; omega
    have he (i : Run c) : stop i ≤ t := by have := hb i; dsimp only [b] at hbt; omega
    have h := endpoint_prefix c hH t
    simp only [residuePrefix, hrt, hs, he, and_true, coeff_eq_zero_of_natDegree_lt hd] at h
    omega
  · have hm (j : ℕ) : j % 6 ≠ r := by omega
    simp [hm]

/-- The exact remaining input for the six-part statistic is the nonnegative
integral quotient of the Gaussian census after subtracting the divisor-three correction. -/
def ResidualQuotientPositive (n : ℕ) : Prop :=
  ∃ H : ℤ[X], gauss (n - 1) 5 =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) 1 + H * series 6 1 ∧
    ∀ t, 0 ≤ H.coeff t

private noncomputable abbrev step (d : ℕ) : ℤ[X] := X ^ d - 1

private theorem step_ne_zero {d : ℕ} (hd : d ≠ 0) : step d ≠ 0 :=
  (monic_X_pow_sub_one hd : (step d).Monic).ne_zero

private theorem gauss_width_step (a b : ℕ) :
    gauss (a + b + 1) (b + 1) * step (b + 1) = gauss (a + b) b * step (a + b + 1) := by
  have h := gauss_hook (a + b + 1) a (by omega)
  have h₁ := gauss_symmetry (a + b + 1) a (by omega)
  have h₂ := gauss_symmetry (a + b) a (by omega)
  rw [show a + b + 1 - a = b + 1 by omega] at h h₁
  rw [show a + b - a = b by omega] at h₂
  rw [show a + b + 1 - 1 = a + b by omega, h₁, h₂] at h
  unfold step
  linear_combination -h

private theorem gauss_width_product (a b : ℕ) :
    gauss (a + b) b * (∏ j ∈ Finset.range b, step (j + 1)) =
      ∏ j ∈ Finset.range b, step (a + j + 1) := by
  induction b with
  | zero => simp [gauss]
  | succ b ih =>
    simp only [Finset.prod_range_succ, ← Nat.add_assoc]
    rw [← mul_assoc, mul_right_comm, gauss_width_step, mul_right_comm, ih]

private theorem series_add_length (r s d : ℕ) (hd : d ≠ 0) :
    series (r + s) d = series r d + (X : ℤ[X]) ^ (r * d) * series s d := by
  apply mul_right_cancel₀ (step_ne_zero hd)
  rw [add_mul, mul_assoc]
  unfold step
  rw [series_mul_step, series_mul_step, series_mul_step, Nat.add_mul, pow_add]
  ring

private theorem gauss_five_reduced (k : ℕ) :
    let a := 6 * k + 3
    gauss (a + 5) 5 * ((1 + X ^ 2) * series 5 1) =
      series (2 * k + 2) 3 *
        (series (3 * k + 2) 2 * series (a + 2) 1 *
          series (a + 4) 1 * series (3 * k + 4) 2) := by
  dsimp only
  let a := 6 * k + 3
  change gauss (a + 5) 5 * _ = _ * (_ * series (a + 2) 1 * series (a + 4) 1 * _)
  have h := gauss_width_product a 5
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  norm_num only at h
  have split_step (r d : ℕ) : step (r * d) = series r d * step d :=
    (series_mul_step r d).symm
  have numerator₁ : step (a + 1) = series (3 * k + 2) 2 * step 2 := by
    rw [show a + 1 = (3 * k + 2) * 2 by dsimp [a]; omega, split_step]
  have numerator₂ : step (a + 2) = series (a + 2) 1 * step 1 := by
    simpa only [Nat.mul_one] using split_step (a + 2) 1
  have numerator₃ : step (a + 3) = series (2 * k + 2) 3 * step 3 := by
    rw [show a + 3 = (2 * k + 2) * 3 by dsimp [a]; omega, split_step]
  have numerator₄ : step (a + 4) = series (a + 4) 1 * step 1 := by
    simpa only [Nat.mul_one] using split_step (a + 4) 1
  have numerator₅ : step (a + 5) = series (3 * k + 4) 2 * step 2 := by
    rw [show a + 5 = (3 * k + 4) * 2 by dsimp [a]; omega, split_step]
  have denominator₄ : step 4 = (1 + X ^ 2) * step 2 := by unfold step; ring
  have denominator₅ : step 5 = series 5 1 * step 1 := by
    simpa only [Nat.mul_one] using split_step 5 1
  rw [show a + 0 + 1 = a + 1 by omega, show a + 1 + 1 = a + 2 by omega,
    show a + 2 + 1 = a + 3 by omega, show a + 3 + 1 = a + 4 by omega,
    show a + 4 + 1 = a + 5 by omega,
    numerator₁, numerator₂, numerator₃, numerator₄, numerator₅,
    denominator₄, denominator₅] at h
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 (step_ne_zero (by decide : 1 ≠ 0)))
    (mul_ne_zero (pow_ne_zero 2 (step_ne_zero (by decide : 2 ≠ 0)))
      (step_ne_zero (by decide : 3 ≠ 0))))
  linear_combination h

private theorem series_small₃ : series 3 1 = (1 + X + X ^ 2 : ℤ[X]) := by
  simp [series, Fin.sum_univ_succ]
  ring

private theorem series_small₅ : series 5 1 = (1 + X + X ^ 2 + X ^ 3 + X ^ 4 : ℤ[X]) := by
  simp [series, Fin.sum_univ_succ]
  ring

private theorem series_small₆ : series 6 1 =
    (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 : ℤ[X]) := by
  simp [series, Fin.sum_univ_succ]
  ring

private theorem series_three_period (d k r : ℕ) (hd : d = 1 ∨ d = 2) :
    let f := Ideal.Quotient.mk (Ideal.span ({series 3 1} : Set ℤ[X]))
    f (series (3 * k + r) d) = f (series r d) := by
  dsimp only
  let f := Ideal.Quotient.mk (Ideal.span ({series 3 1} : Set ℤ[X]))
  change f _ = f _
  have h₃ : f (series 3 1) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hpow : f ((X : ℤ[X]) ^ 3) = 1 := by
    have h := congrArg f (series_mul_step 3 1)
    simpa only [map_mul, h₃, zero_mul, map_sub, map_one, Nat.mul_one, sub_eq_zero] using h.symm
  have hblock : f (series 3 d) = 0 := by
    rcases hd with rfl | rfl
    · exact h₃
    · have h : series 3 2 = series 3 1 * (1 - X + X ^ 2) := by
        rw [series_small₃]
        simp [series, Fin.sum_univ_succ]
        ring
      rw [h, map_mul, h₃, zero_mul]
  have hzero : f (series (3 * k) d) = 0 := by
    induction k with
    | zero => rw [show series (3 * 0) d = 0 by simp [series], map_zero]
    | succ k ih =>
      rw [Nat.mul_succ, series_add_length _ _ _ (by omega), map_add, map_mul, ih, hblock]
      simp
  rw [series_add_length _ _ _ (by omega), map_add, map_mul, hzero, zero_add,
    show 3 * k * d = 3 * (k * d) by ac_rfl, pow_mul, map_pow, hpow, one_pow, one_mul]

private theorem series_six_monic : (series 6 1).Monic := by
  rw [series_small₆, show (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 : ℤ[X]) =
    X ^ 5 + (1 + X + X ^ 2 + X ^ 3 + X ^ 4) by ring]
  apply monic_X_pow_add
  exact lt_of_le_of_lt (degree_add_le _ _) (max_lt
    (lt_of_le_of_lt (degree_add_le _ _) (max_lt
      (lt_of_le_of_lt (degree_add_le _ _) (max_lt
        (lt_of_le_of_lt (degree_add_le _ _) (max_lt (by simp) (by simp)))
        (by norm_num))) (by norm_num))) (by norm_num))

private theorem series_six_cancel_denominator (P : ℤ[X])
    (h : series 6 1 ∣ P * ((1 + X ^ 2) * series 5 1)) : series 6 1 ∣ P := by
  let f := Int.castRingHom ℚ
  apply (map_dvd_map f Int.cast_injective series_six_monic).mp
  have hc₁ : IsCoprime ((series 6 1).map f) (1 + X ^ 2) := by
    rw [series_small₆]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, map_X]
    refine ⟨C (1 / 2 : ℚ) * (1 - X), C (1 / 2 : ℚ) * (X ^ 4 - X ^ 2 + 1), ?_⟩
    have hC : C (1 / 2 : ℚ) + C (1 / 2 : ℚ) = 1 := by
      rw [← C_add]
      norm_num
    linear_combination hC
  have hc₂ : IsCoprime ((series 6 1).map f) ((series 5 1).map f) := by
    rw [series_small₆, series_small₅]
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, map_X]
    exact ⟨1, -X, by ring⟩
  apply (hc₁.mul_right hc₂).dvd_of_dvd_mul_right
  have hm := (Polynomial.mapRingHom f).map_dvd h
  change (series 6 1).map f ∣ (P * ((1 + X ^ 2) * series 5 1)).map f at hm
  simpa only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow,
    map_X] using hm

private theorem residual_divisibility_aux (k : ℕ) :
    let a := 6 * k + 3
    series 6 1 ∣ gauss (a + 5) 5 - series (2 * k + 2) 3 * series (a + 7) 1 := by
  dsimp only
  let a := 6 * k + 3
  let A := series (2 * k + 2) 3
  let D : ℤ[X] := (1 + X ^ 2) * series 5 1
  let N : ℤ[X] :=
    series (3 * k + 2) 2 * series (a + 2) 1 * series (a + 4) 1 * series (3 * k + 4) 2
  change series 6 1 ∣ gauss (a + 5) 5 - A * series (a + 7) 1
  apply series_six_cancel_denominator
  have hG : gauss (a + 5) 5 * D = A * N := gauss_five_reduced k
  change series 6 1 ∣ (gauss (a + 5) 5 - A * series (a + 7) 1) * D
  rw [sub_mul, hG, mul_assoc, ← mul_sub]

  have hA : (1 + X ^ 3 : ℤ[X]) ∣ A := by
    have hs : A = series (k + 1) 6 * (1 + X ^ 3) := by
      apply mul_right_cancel₀ (step_ne_zero (by decide : 3 ≠ 0))
      change series (2 * k + 2) 3 * step 3 = _ * step 3
      have hstep : (1 + X ^ 3 : ℤ[X]) * step 3 = step 6 := by unfold step; ring
      rw [mul_assoc, hstep]
      unfold step
      rw [series_mul_step, series_mul_step, show (2 * k + 2) * 3 = (k + 1) * 6 by omega]
    exact ⟨series (k + 1) 6, hs.trans (mul_comm _ _)⟩

  have hN : series 3 1 ∣ N - series (a + 7) 1 * D := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    let f := Ideal.Quotient.mk (Ideal.span ({series 3 1} : Set ℤ[X]))
    change f (N - series (a + 7) 1 * D) = 0
    change f (series (3 * k + 2) 2 * series (a + 2) 1 * series (a + 4) 1 *
      series (3 * k + 4) 2 - series (a + 7) 1 * ((1 + X ^ 2) * series 5 1)) = 0
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul,
      show a + 2 = 3 * (2 * k + 1) + 2 by dsimp [a]; omega,
      show a + 4 = 3 * (2 * k + 2) + 1 by dsimp [a]; omega,
      show 3 * k + 4 = 3 * (k + 1) + 1 by omega,
      show a + 7 = 3 * (2 * k + 3) + 1 by dsimp [a]; omega,
      show (5 : ℕ) = 3 * 1 + 2 by decide]
    rw [series_three_period 2 k 2 (Or.inr rfl),
      series_three_period 1 (2 * k + 1) 2 (Or.inl rfl),
      series_three_period 1 (2 * k + 2) 1 (Or.inl rfl),
      series_three_period 2 (k + 1) 1 (Or.inr rfl),
      series_three_period 1 (2 * k + 3) 1 (Or.inl rfl),
      series_three_period 1 1 2 (Or.inl rfl)]
    have hs₂ : series 2 2 = (1 + X ^ 2 : ℤ[X]) := by simp [series, Fin.sum_univ_succ]
    simp [f, hs₂, show series 1 1 = 1 by simp [series],
      show series 1 2 = 1 by simp [series]]

  have hf : series 6 1 = (1 + X ^ 3) * series 3 1 := by
    rw [series_small₆, series_small₃]
    ring
  rw [hf]
  exact mul_dvd_mul hA hN

private theorem total_eq_six_mul_add_nine {n : ℕ} (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) :
    ∃ k, n = 6 * k + 9 := by
  have h₃ : 3 ∣ n := hg ▸ Nat.gcd_dvd_left n 6
  have h₂ : ¬ 2 ∣ n := by
    intro h
    have hd := Nat.dvd_gcd h (by decide : 2 ∣ 6)
    rw [hg] at hd
    omega
  exact ⟨(n - 9) / 6, by omega⟩

/-- The six-part residual census has an integral quotient by the six-term geometric sum. -/
theorem residual_divisibility {n : ℕ} (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) :
    series 6 1 ∣ gauss (n - 1) 5 - series ((n - 6) / 3 + 1) 3 * series (n + 1) 1 := by
  obtain ⟨k, rfl⟩ := total_eq_six_mul_add_nine hn hg
  have h := residual_divisibility_aux k
  dsimp only at h
  rwa [show 6 * k + 9 - 1 = 6 * k + 3 + 5 by omega,
    show (6 * k + 9 - 6) / 3 + 1 = 2 * k + 2 by omega,
    show 6 * k + 9 + 1 = 6 * k + 3 + 7 by omega]

private theorem reflect_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (N : ℕ) :
    (∑ i ∈ s, f i).reflect N = ∑ i ∈ s, (f i).reflect N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reflect_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, reflect_add, ih, Finset.sum_insert hi]

private theorem series_degree_le (r d : ℕ) : (series r d).natDegree ≤ (r - 1) * d := by
  unfold series
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_X_pow]
  exact Nat.mul_le_mul_right _ (by have := i.isLt; omega)

private theorem reflect_series_succ (r d : ℕ) : (series (r + 1) d).reflect (r * d) =
    series (r + 1) d := by
  unfold series
  rw [reflect_sum_finset]
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (r + 1)))
    (fun i : Fin (r + 1) => (X : ℤ[X]) ^ (i.val * d))]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val ≤ r := by have := i.isLt; omega
  rw [reflect_monomial, revAt_le (Nat.mul_le_mul_right _ hi), ← Nat.sub_mul]
  congr 1
  simp [Fin.val_rev]

private theorem series_coeff_nonneg (r d t : ℕ) : 0 ≤ (series r d).coeff t := by
  rw [series, finsetSum_coeff]
  exact Finset.sum_nonneg (fun i _ => by simp [coeff_X_pow]; split <;> decide)

private theorem coeff_mul_nonneg {P Q : ℤ[X]} (hP : ∀ t, 0 ≤ P.coeff t)
    (hQ : ∀ t, 0 ≤ Q.coeff t) (t : ℕ) : 0 ≤ (P * Q).coeff t := by
  rw [coeff_mul]
  exact Finset.sum_nonneg (fun ij _ => mul_nonneg (hP ij.1) (hQ ij.2))

private theorem series_six_degree : (series 6 1).natDegree = 5 := by
  apply le_antisymm (series_degree_le 6 1)
  exact le_natDegree_of_ne_zero (by
    norm_num [series, finsetSum_coeff, Fin.sum_univ_succ, coeff_X_pow, coeff_X, coeff_one])

private theorem coeff_nonneg_of_centered_series_six {P J : ℤ[X]} {T : ℕ} (hT : 5 ≤ T)
    (hPJ : P = J * series 6 1) (hdeg : P.natDegree ≤ T) (hP : P.reflect T = P)
    (hΔ : ∀ t, 2 * t ≤ T - 5 → 0 ≤ (P * (1 - X)).coeff t) :
    ∀ t, 0 ≤ J.coeff t := by
  by_cases h0 : J = 0
  · simp [h0]
  have hS : series 6 1 ≠ 0 := by
    intro hz
    have h := series_six_degree
    rw [hz, natDegree_zero] at h
    omega
  have hJdeg : J.natDegree ≤ T - 5 := by
    rw [hPJ, natDegree_mul h0 hS, series_six_degree] at hdeg
    omega
  have hr : J.reflect (T - 5) = J := by
    have h := hP
    rw [hPJ, ← show T - 5 + 5 = T by omega, reflect_mul _ _ hJdeg series_six_degree.le,
      show (series 6 1).reflect 5 = series 6 1 from reflect_series_succ 5 1] at h
    exact mul_right_cancel₀ hS h
  have hstep : P * (1 - X) = J - J * X ^ 6 := by
    have hs := series_mul_step 6 1
    simp only [pow_one, Nat.mul_one] at hs
    rw [hPJ, mul_assoc]
    linear_combination -J * hs
  have hlower (t : ℕ) (ht : 2 * t ≤ T - 5) : 0 ≤ J.coeff t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      have h := hΔ t ht
      rw [hstep, coeff_sub, coeff_mul_X_pow'] at h
      split at h
      · rename_i hle
        have := ih (t - 6) (by omega) (by omega)
        omega
      · omega
  intro t
  by_cases ht : 2 * t ≤ T - 5
  · exact hlower t ht
  by_cases hu : t ≤ T - 5
  · have h := congrArg (fun f : ℤ[X] => f.coeff t) hr
    rw [coeff_reflect, revAt_le hu] at h
    rw [← h]
    exact hlower _ (by omega)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hJdeg (Nat.lt_of_not_ge hu))]

private def reverseCut {a : ℕ} (p : Point 5 a) :
    Point 5 a :=
  ⟨fun i => a - p.val i.rev, ⟨fun _ _ hij =>
    Nat.sub_le_sub_left (p.property.1 (Fin.rev_le_rev.mpr hij)) _,
    fun _ => Nat.sub_le _ _⟩⟩

private def reverseCutEquiv (a : ℕ) : Equiv.Perm (Point 5 a) where
  toFun := reverseCut
  invFun := reverseCut
  left_inv p := Subtype.ext (funext fun i => by
    change a - (a - p.val i.rev.rev) = p.val i
    rw [Fin.rev_rev]
    have := p.property.2 i
    omega)
  right_inv p := Subtype.ext (funext fun i => by
    change a - (a - p.val i.rev.rev) = p.val i
    rw [Fin.rev_rev]
    have := p.property.2 i
    omega)

private theorem cut_rank_le {a : ℕ} (p : Point 5 a) :
    (∑ i, p.val i) ≤ 5 * a := by
  calc
    _ ≤ ∑ _i : Fin 5, a := Finset.sum_le_sum (fun i _ => p.property.2 i)
    _ = _ := by simp

private theorem cut_rank_reverse {a : ℕ} (p : Point 5 a) :
    (∑ i, (reverseCut p).val i) = 5 * a - ∑ i, p.val i := by
  change (∑ i : Fin 5, (a - p.val i.rev)) = _
  rw [Finset.sum_tsub_distrib _ (fun i _ => p.property.2 i.rev)]
  have h := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 5)) p.val
  change (∑ i : Fin 5, p.val i.rev) = _ at h
  rw [h]
  simp

private theorem gauss_five_degree (a : ℕ) : (gauss (a + 5) 5).natDegree ≤ 5 * a := by
  rw [PrellbergSevenPart.gauss_lattice]
  change (∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)).natDegree ≤ _
  apply natDegree_sum_le_of_forall_le
  intro p _
  rw [natDegree_X_pow]
  exact cut_rank_le p

private theorem gauss_five_reflect (a : ℕ) : (gauss (a + 5) 5).reflect (5 * a) =
    gauss (a + 5) 5 := by
  rw [PrellbergSevenPart.gauss_lattice]
  change (∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)).reflect _ = _
  change (∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)).reflect _ =
    ∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)
  rw [reflect_sum_finset]
  rw [← Equiv.sum_comp (reverseCutEquiv a)
    (fun p : Point 5 a => (X : ℤ[X]) ^ (∑ i, p.val i))]
  apply Finset.sum_congr rfl
  intro p _
  rw [reflect_monomial, revAt_le (cut_rank_le p)]
  congr 1
  exact (cut_rank_reverse p).symm

private theorem reflected_correction (a k : ℕ) (hak : a = 6 * k + 3) :
    series (2 * k + 2) 3 * series (4 * a + 1) 1 =
      series (2 * k + 2) 3 * series (a + 7) 1 +
        (X ^ (a + 7) * (series (k + 1) 6 * series (a - 2) 3)) * series 6 1 := by
  let A := series (2 * k + 2) 3
  let W := series (k + 1) 6 * series (a - 2) 3
  change A * series (4 * a + 1) 1 = A * series (a + 7) 1 + (X ^ (a + 7) * W) * series 6 1
  have hX : (X : ℤ[X]) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using X_ne_C (1 : ℤ))
  have hA : A * (X ^ 3 - 1) = series (k + 1) 6 * (X ^ 6 - 1) := by
    change series (2 * k + 2) 3 * (X ^ 3 - 1) = _
    rw [series_mul_step, series_mul_step, show (2 * k + 2) * 3 = (k + 1) * 6 by omega]
  have hW : W * (X ^ 6 - 1) = A * (X ^ ((a - 2) * 3) - 1) := by
    calc
      _ = (series (k + 1) 6 * (X ^ 6 - 1)) * series (a - 2) 3 := by
        dsimp only [W]
        exact mul_right_comm _ _ _
      _ = _ := by rw [← hA, mul_assoc, mul_comm (X ^ 3 - 1), series_mul_step]
  have hstep (m : ℕ) : series m 1 * (X - 1) = X ^ m - 1 := by
    simpa only [pow_one, Nat.mul_one] using series_mul_step m 1
  have hfactor : (X ^ (a + 7) * W * series 6 1) * (X - 1) =
      X ^ (a + 7) * (A * (X ^ ((a - 2) * 3) - 1)) := by
    rw [mul_assoc (X ^ (a + 7) * W), hstep, mul_assoc (X ^ (a + 7)), hW]
  apply mul_right_cancel₀ hX
  rw [add_mul, hfactor, mul_assoc A, hstep, mul_assoc A, hstep]
  have hp : (X : ℤ[X]) ^ (4 * a + 1) = X ^ (a + 7) * X ^ ((a - 2) * 3) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp]
  ring

private theorem residual_positive_of_first_differences_aux (k : ℕ)
    (hΔ : ∀ t, 2 * t ≤ 5 * (6 * k + 3) - 5 →
      (series (2 * k + 2) 3).coeff t ≤
        (gauss (6 * k + 3 + 5) 5 * (1 - X)).coeff t) :
    ∃ H : ℤ[X], gauss (6 * k + 3 + 5) 5 =
      series (2 * k + 2) 3 * series (6 * k + 3 + 7) 1 + H * series 6 1 ∧
      ∀ t, 0 ≤ H.coeff t := by
  let a := 6 * k + 3
  let G := gauss (a + 5) 5
  let A := series (2 * k + 2) 3
  let B := series (4 * a + 1) 1
  let W : ℤ[X] := X ^ (a + 7) * (series (k + 1) 6 * series (a - 2) 3)
  let P := G - A * B
  have ha : 3 ≤ a := by dsimp [a]; omega
  change ∃ H : ℤ[X], G = A * series (a + 7) 1 + H * series 6 1 ∧ ∀ t, 0 ≤ H.coeff t
  have hd : series 6 1 ∣ G - A * series (a + 7) 1 := residual_divisibility_aux k
  obtain ⟨H, hH⟩ := hd
  rw [mul_comm (series 6 1) H] at hH
  refine ⟨H, by linear_combination hH, ?_⟩
  let J := H - W
  have hP : P = J * series 6 1 := by
    have hw : A * B = A * series (a + 7) 1 + W * series 6 1 := reflected_correction a k rfl
    dsimp only [P, J]
    linear_combination hH - hw
  have hAd : A.natDegree ≤ a := by
    exact (series_degree_le _ _).trans (by dsimp [a]; omega)
  have hBd : B.natDegree ≤ 4 * a := by
    exact (series_degree_le _ _).trans (by omega)
  have hPd : P.natDegree ≤ 5 * a := by
    refine (natDegree_sub_le _ _).trans (max_le (gauss_five_degree a) ?_)
    exact natDegree_mul_le.trans (by omega)
  have hPr : P.reflect (5 * a) = P := by
    dsimp only [P]
    rw [reflect_sub, gauss_five_reflect, show 5 * a = a + 4 * a by omega,
      reflect_mul _ _ hAd hBd]
    have hAr : A.reflect a = A := by
      dsimp only [a, A]
      rw [show 6 * k + 3 = (2 * k + 1) * 3 by omega]
      exact reflect_series_succ (2 * k + 1) 3
    have hBr : B.reflect (4 * a) = B := by
      simpa only [Nat.mul_one] using reflect_series_succ (4 * a) 1
    rw [hAr, hBr]
  have hPΔ (t : ℕ) (ht : 2 * t ≤ 5 * a - 5) : 0 ≤ (P * (1 - X)).coeff t := by
    have hb : B * (1 - X) = 1 - X ^ (4 * a + 1) := by
      have h := series_mul_step (4 * a + 1) 1
      simp only [pow_one, Nat.mul_one] at h
      change series (4 * a + 1) 1 * (1 - X) = _
      linear_combination -h
    have he : P * (1 - X) = G * (1 - X) - (A - A * X ^ (4 * a + 1)) := by
      dsimp only [P]
      rw [sub_mul, mul_assoc A B, hb, mul_sub A, mul_one A]
    rw [he, coeff_sub, coeff_sub, coeff_mul_X_pow',
      ite_eq_right (by omega : ¬4 * a + 1 ≤ t), sub_zero]
    exact sub_nonneg.mpr (hΔ t ht)
  have hJ := coeff_nonneg_of_centered_series_six (T := 5 * a) (by omega) hP hPd hPr hPΔ
  have hW (t : ℕ) : 0 ≤ W.coeff t := by
    apply coeff_mul_nonneg _ (coeff_mul_nonneg (series_coeff_nonneg _ _) (series_coeff_nonneg _ _))
    intro i
    simp only [coeff_X_pow]
    split <;> decide
  intro t
  have h := hJ t
  dsimp only [J] at h
  rw [coeff_sub] at h
  have := hW t
  omega

private abbrev RankFiber (a t : ℕ) := {p : Point 5 a // (∑ i, p.val i) = t}

private theorem gaussian_coeff_card (a t : ℕ) :
    (gauss (a + 5) 5).coeff t = (Fintype.card (RankFiber a t) : ℤ) := by
  classical
  rw [PrellbergSevenPart.gauss_lattice]
  change (∑ p : Point 5 a, (X : ℤ[X]) ^ (∑ i, p.val i)).coeff t = _
  rw [finsetSum_coeff, Fintype.card_subtype]
  have h (s : Finset (Point 5 a)) : (s.card : ℤ) = ∑ _ ∈ s, (1 : ℤ) := by simp
  rw [h, Finset.sum_filter]
  simp only [coeff_X_pow]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : t = ∑ i, p.val i
  · rw [ite_eq_left hp, ite_eq_left hp.symm]
  · rw [ite_eq_right hp, ite_eq_right (Ne.symm hp)]

private def addLastCut {a t : ℕ} (ht : t + 1 ≤ a) (p : RankFiber a t) :
    RankFiber a (t + 1) := by
  let cut := Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1)
  have hlast : p.val.val 4 ≤ t := by
    calc
      _ ≤ ∑ i, p.val.val i := Finset.single_le_sum
        (f := p.val.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (4 : Fin 5))
      _ = t := p.property
  have hcut : Monotone cut ∧ ∀ i, cut i ≤ a := by
    constructor
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i <;> simp [cut, Fin.snoc]
      all_goals first | exact p.val.property.1 (by decide) | exact (p.val.property.1 (by decide)).trans (Nat.le_succ _)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show cut (Fin.last 4) = p.val.val 4 + 1 from Fin.snoc_last _ _]
        omega
      · rw [show cut j.castSucc = Fin.init p.val.val j from Fin.snoc_castSucc _ _ j]
        exact p.val.property.2 j.castSucc
  refine ⟨⟨cut, hcut⟩, ?_⟩
  have hp := p.property
  rw [Fin.sum_univ_castSucc] at hp ⊢
  simp only [cut, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]
  change (∑ i : Fin 4, p.val.val i.castSucc) + p.val.val 4 = t at hp
  omega

private theorem addLastCut_injective {a t : ℕ} (ht : t + 1 ≤ a) :
    Function.Injective (addLastCut ht) := by
  intro p q heq
  have h (i : Fin 5) := congrArg (fun r : RankFiber a (t + 1) => r.val.val i) heq
  apply Subtype.ext
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hl := h (Fin.last 4)
    change Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1) (Fin.last 4) =
      Fin.snoc (Fin.init q.val.val) (q.val.val 4 + 1) (Fin.last 4) at hl
    rw [Fin.snoc_last, Fin.snoc_last] at hl
    exact Nat.add_right_cancel hl
  · have hl := h j.castSucc
    change Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1) j.castSucc =
      Fin.snoc (Fin.init q.val.val) (q.val.val 4 + 1) j.castSucc at hl
    simpa only [Fin.snoc_castSucc, Fin.init] using hl

private def tripleCut {a t : ℕ} (h : t ≤ a) (ht : t % 3 = 0) : RankFiber a t := by
  let s := t / 3
  have hs : s ≤ a := by dsimp [s]; omega
  let cut : Fin 5 → ℕ := ![0, 0, s, s, s]
  have hcut : Monotone cut ∧ ∀ i, cut i ≤ a := by
    constructor
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i <;> simp [cut]
    · intro i
      fin_cases i <;> simp [cut, hs]
  refine ⟨⟨cut, hcut⟩, ?_⟩
  change (∑ i, cut i) = t
  simp [cut, Fin.sum_univ_succ]
  dsimp [s]
  omega

private theorem addLastCut_not_surjective {a t : ℕ} (ht : t + 1 ≤ a) (hm : (t + 1) % 3 = 0) :
    ¬ Function.Surjective (addLastCut ht) := by
  intro hf
  obtain ⟨p, h⟩ := hf (tripleCut ht hm)
  have h₃ := congrArg (fun r : RankFiber a (t + 1) => r.val.val 3) h
  have h₄ := congrArg (fun r : RankFiber a (t + 1) => r.val.val 4) h
  change Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1) ((3 : Fin 4).castSucc) =
    (t + 1) / 3 at h₃
  change Fin.snoc (Fin.init p.val.val) (p.val.val 4 + 1) (Fin.last 4) =
    (t + 1) / 3 at h₄
  simp only [Fin.snoc_castSucc, Fin.init, Fin.snoc_last] at h₃ h₄
  have hl := p.val.property.1 (show (3 : Fin 5) ≤ 4 by decide)
  change p.val.val 3 = (t + 1) / 3 at h₃
  omega

private theorem coeff_stride_three (r t : ℕ) :
    (series r 3).coeff t = if t % 3 = 0 ∧ t / 3 < r then 1 else 0 := by
  classical
  rw [series, finsetSum_coeff]
  simp only [coeff_X_pow]
  split
  · rename_i h
    let j : Fin r := ⟨t / 3, h.2⟩
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (show t = j.val * 3 by dsimp [j]; omega)]
    · intro i _ hi
      rw [ite_eq_right]
      intro he
      apply hi
      apply Fin.ext
      change i.val = t / 3
      omega
    · intro hn
      exact (hn (Finset.mem_univ j)).elim
  · rename_i h
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    intro he
    apply h
    have := i.isLt
    omega

private theorem gauss_low_first_differences (a r t : ℕ) (ht : t ≤ a) :
    (series r 3).coeff t ≤ (gauss (a + 5) 5 * (1 - X)).coeff t := by
  rw [coeff_stride_three, mul_sub, mul_one, coeff_sub]
  cases t with
  | zero =>
    have h : 0 < Fintype.card (RankFiber a 0) :=
      Fintype.card_pos_iff.mpr ⟨tripleCut (Nat.zero_le _) rfl⟩
    rw [gaussian_coeff_card, coeff_mul_X_zero, sub_zero]
    split <;> omega
  | succ t =>
    rw [coeff_mul_X, gaussian_coeff_card, gaussian_coeff_card]
    split
    · rename_i h
      have hc := Fintype.card_lt_of_injective_not_surjective (addLastCut ht)
        (addLastCut_injective ht) (addLastCut_not_surjective ht h.1)
      omega
    · have hc := Fintype.card_le_of_injective (addLastCut ht) (addLastCut_injective ht)
      omega


/-- Integral divisibility, reflection and the low-rank cut injection reduce residual
positivity to monotonicity of the Gaussian coefficients above the rectangle width
through the lower half of the centered quotient. -/
theorem residual_positive_of_gaussian_first_differences {n : ℕ}
    (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3)
    (hΔ : ∀ t, n - 6 < t → 2 * t ≤ 5 * (n - 6) - 5 →
      0 ≤ (gauss (n - 1) 5 * (1 - X)).coeff t) :
    ResidualQuotientPositive n := by
  obtain ⟨k, rfl⟩ := total_eq_six_mul_add_nine hn hg
  have ha : 6 * k + 9 - 6 = 6 * k + 3 := by omega
  have hG : 6 * k + 9 - 1 = 6 * k + 3 + 5 := by omega
  rw [ha, hG] at hΔ
  unfold ResidualQuotientPositive
  rw [ha, hG, show (6 * k + 3) / 3 + 1 = 2 * k + 2 by omega,
    show 6 * k + 9 + 1 = 6 * k + 3 + 7 by omega]
  apply residual_positive_of_first_differences_aux
  intro t ht
  by_cases hlow : t ≤ 6 * k + 3
  · exact gauss_low_first_differences _ _ _ hlow
  · rw [coeff_stride_three, ite_eq_right (by omega)]
    exact hΔ t (by omega) ht

private theorem quotient_matches_runs (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3)
    {H : ℤ[X]} (hH : gauss (n - 1) 5 =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) 1 + H * series 6 1) :
    runPolynomial (correctionChains n hn hg) = H * series 6 1 := by
  have h := (correctionPartition n hn hg).rank_census
  change gauss (n - 1) 5 = _ + ∑ p : (correctionChains n hn hg).Remaining,
    (X : ℤ[X]) ^ (∑ i, p.val.val i) at h
  rw [remaining_census, hH] at h
  exact (add_left_cancel h).symm

/-- At rank `t` the quotient coefficient is the number of starts minus the
number of exclusive ends through `t` in the residue class of `t` modulo six. -/
theorem quotient_coeff_eq_endpoint_prefix (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3)
    {H : ℤ[X]} (hH : gauss (n - 1) 5 =
      series ((n - 6) / 3 + 1) 3 * series (n + 1) 1 + H * series 6 1) (t : ℕ) :
    let c := correctionChains n hn hg
    H.coeff t =
      ((Finset.univ.filter fun i : Run c => start i % 6 = t % 6 ∧ start i ≤ t).card : ℤ) -
      ((Finset.univ.filter fun i : Run c => stop i % 6 = t % 6 ∧ stop i ≤ t).card : ℤ) :=
  (endpoint_prefix _ (quotient_matches_runs hn hg hH) t).symm

/-- The exact quotient supplies the endpoint balance used by packet transport. -/
theorem endpointBalance (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) (h : ResidualQuotientPositive n) :
    EndpointBalance 6 (start (c := correctionChains n hn hg)) stop := by
  obtain ⟨H, hH, hnonneg⟩ := h
  let c := correctionChains n hn hg
  refine ⟨endpoint_total c (quotient_matches_runs hn hg hH), ?_⟩
  intro r t
  by_cases hr : r < 6
  · by_cases hrt : r ≤ t
    · let u := t - ((t - r) % 6)
      have hu : u % 6 = r := by dsimp only [u]; omega
      have hof (j : ℕ) : (j % 6 = u % 6 ∧ j ≤ u) ↔ (j % 6 = r ∧ j ≤ t) := by
        dsimp only [u] at hu ⊢
        omega
      have hc := quotient_coeff_eq_endpoint_prefix hn hg hH u
      dsimp only at hc
      simp only [hof] at hc
      have hh := hnonneg u
      omega
    · have hnmem (j : ℕ) : ¬ (j % 6 = r ∧ j ≤ t) := by omega
      simp [hnmem]
  · have hnmem (j : ℕ) : j % 6 ≠ r := by omega
    simp [hnmem]

/-- Compute the six-part statistic by the rank-preserving packet transport on
the concrete maximal runs. The quotient certificate is used only as a proof. -/
def statistic (hn : 9 ≤ n) (hg : Nat.gcd n 6 = 3) (h : ResidualQuotientPositive n) :
    Composition 5 n → ℕ :=
  sixPartStatistic (by omega) (cutPartition (correctionChains n hn hg))
    start_le_stop (endpointBalance hn hg h)

#print axioms residual_divisibility
#print axioms residual_positive_of_gaussian_first_differences
#print axioms quotient_coeff_eq_endpoint_prefix
#print axioms statistic

end D5.S3.Combinatorics.Compositions.PrellbergSixPartRuns
