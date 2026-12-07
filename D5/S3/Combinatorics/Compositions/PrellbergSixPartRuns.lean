/- GID: D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergSixPartRuns
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.PrellbergRankPackets]
   utility: none
   digest: Maximal fifth-cut runs and the endpoint balance of the six-part packet construction. -/

import D5.S3.Combinatorics.Compositions.PrellbergSixPartCorrection
import D5.S3.Combinatorics.Compositions.PrellbergRankPackets
import Mathlib.Data.Nat.Find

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

#print axioms quotient_coeff_eq_endpoint_prefix
#print axioms statistic

end D5.S3.Combinatorics.Compositions.PrellbergSixPartRuns
