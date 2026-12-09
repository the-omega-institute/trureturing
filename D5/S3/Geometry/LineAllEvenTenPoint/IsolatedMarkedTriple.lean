/- GID: D5/S3/Geometry/LineAllEvenTenPoint/IsolatedMarkedTriple
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Isolated Marked Triple). -/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
The isolated marked triple in the ten-point endpoint of Kalmanovich and
Nivasch, arXiv:2612.11566v1, Problem 5.1 (trureturing issue #42059).
-/

namespace LineAllEven42059

/-- Equality of pairs of endpoints up to reversing their order. -/
def SameUnorderedPair {P : Type*} (p q r s : P) : Prop :=
  (p = r ∧ q = s) ∨ (p = s ∧ q = r)

private theorem sameUnorderedPair_swap_right {P : Type*} {p q r s : P} :
    SameUnorderedPair p q s r ↔ SameUnorderedPair p q r s := by
  unfold SameUnorderedPair
  exact or_comm

/-- Horizontal and height coordinates on a slice of one marked and two singleton fibers. -/
def markedSlice (H : Finset ℝ) (m a b α β : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 = m ∧ p.2 ∈ H) ∨ p = (a, α) ∨ p = (b, β)}

noncomputable def secantSlope (p q : ℝ × ℝ) : ℝ :=
  (q.2 - p.2) / (q.1 - p.1)

private theorem secantSlope_swap (p q : ℝ × ℝ) :
    secantSlope q p = secantSlope p q := by
  unfold secantSlope
  rw [← neg_sub p.2 q.2, ← neg_sub p.1 q.1, neg_div_neg_eq]

/-- Every secant across distinct horizontal coordinates has a different unordered
pair at the same slope, also across distinct horizontal coordinates. -/
def RepeatedSlopes (P : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.1 →
    ∃ r ∈ P, ∃ s ∈ P, r.1 ≠ s.1 ∧
      ¬ SameUnorderedPair p q r s ∧ secantSlope r s = secantSlope p q

private theorem secant_cases {H : Finset ℝ} {m a b α β : ℝ}
    {F : (ℝ × ℝ) → (ℝ × ℝ) → Prop}
    (hswap : ∀ p q, F q p → F p q)
    (hma : ∀ h ∈ H, F (m, h) (a, α))
    (hmb : ∀ h ∈ H, F (m, h) (b, β))
    (hab : F (a, α) (b, β))
    {p q : ℝ × ℝ} (hp : p ∈ markedSlice H m a b α β)
    (hq : q ∈ markedSlice H m a b α β) (hne : p.1 ≠ q.1) : F p q := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [markedSlice, Set.mem_ofPred_eq, Prod.mk.injEq] at hp hq
  rcases hp with ⟨rfl, hpy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hq with ⟨rfl, hqy⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hne rfl).elim
  · exact hma _ hpy
  · exact hmb _ hpy
  · exact hswap _ _ (hma _ hqy)
  · exact (hne rfl).elim
  · exact hab
  · exact hswap _ _ (hmb _ hqy)
  · exact hswap _ _ hab
  · exact (hne rfl).elim

noncomputable def slopes (H : Finset ℝ) (m a α : ℝ) : Finset ℝ :=
  H.image (fun h => secantSlope (m, h) (a, α))

private theorem slopes_subset {H : Finset ℝ} {m a b α β : ℝ}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b)
    (hRepeat : RepeatedSlopes (markedSlice H m a b α β)) :
    slopes H m a α ⊆ slopes H m b β := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨h, hh, rfl⟩
  obtain ⟨r, hr, s, hs, hrs, hDifferent, hSlope⟩ :=
    hRepeat (m, h) (Or.inl ⟨rfl, hh⟩) (a, α) (Or.inr (Or.inl rfl)) hma
  revert hDifferent hSlope
  apply secant_cases (F := fun p q =>
    ¬ SameUnorderedPair (m, h) (a, α) p q →
    secantSlope p q = secantSlope (m, h) (a, α) →
    secantSlope (m, h) (a, α) ∈ slopes H m b β) _ _ _ _ hr hs hrs
  · intro p q hqp hd he
    exact hqp (fun h => hd (sameUnorderedPair_swap_right.mp h))
      ((secantSlope_swap p q).trans he)
  · intro k _ hd he
    have hden : a - m ≠ 0 := sub_ne_zero.mpr hma.symm
    change (α - k) / (a - m) = (α - h) / (a - m) at he
    have he' := (div_left_inj' hden).mp he
    have hkh : k = h := by linarith
    exact (hd (Or.inl ⟨by rw [hkh], rfl⟩)).elim
  · intro k hk _ he
    exact Finset.mem_image.mpr ⟨k, hk, he⟩
  · intro _ he
    have ham : a - m ≠ 0 := sub_ne_zero.mpr hma.symm
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have hbm : b - m ≠ 0 := sub_ne_zero.mpr hmb.symm
    change (β - α) / (b - a) = (α - h) / (a - m) at he
    have h_ab : β - α = ((α - h) / (a - m)) * (b - a) :=
      (div_eq_iff hba).mp he
    have h_ma : α - h = ((α - h) / (a - m)) * (a - m) :=
      (div_eq_iff ham).mp rfl
    refine Finset.mem_image.mpr ⟨h, hh, ?_⟩
    change (β - h) / (b - m) = (α - h) / (a - m)
    apply (div_eq_iff hbm).mpr
    linear_combination h_ab + h_ma

private theorem common_slopes {H : Finset ℝ} {m a b α β : ℝ}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b)
    (hRepeat : RepeatedSlopes (markedSlice H m a b α β)) :
    slopes H m a α = slopes H m b β := by
  have hSwap : markedSlice H m b a β α = markedSlice H m a b α β := by
    ext p
    change (_ ∨ _ ∨ _) ↔ (_ ∨ _ ∨ _)
    rw [or_comm (a := p = (b, β)) (b := p = (a, α))]
  exact Finset.Subset.antisymm (slopes_subset hma hmb hab hRepeat)
    (slopes_subset hmb hma hab.symm (hSwap ▸ hRepeat))

private noncomputable def width (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  S.max' hS - S.min' hS

private theorem slopes_width {H : Finset ℝ} {m a α : ℝ}
    (hH : H.Nonempty) (hma : m ≠ a) :
    width (slopes H m a α) (hH.image _) = width H hH / |a - m| := by
  let f : ℝ → ℝ := fun h => (α - h) / (a - m)
  change width (H.image f) (hH.image f) = _
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hma.symm) with hneg | hpos
  · have hf : Monotone f := by
      intro x y hxy
      exact (div_le_div_right_of_neg hneg).2 (sub_le_sub_left hxy α)
    rw [width, ← hf.map_finset_max' hH, ← hf.map_finset_min' hH,
      width, abs_of_neg hneg]
    dsimp [f]
    rw [div_neg]
    ring
  · have hf : Monotone (α := ℝᵒᵈ) f := by
      intro x y hxy
      exact (div_le_div_iff_of_pos_right hpos).2 (sub_le_sub_left hxy α)
    have hmax : (H.image f).max' (hH.image f) = f (H.min' hH) :=
      (hf.map_finset_max' hH).symm
    have hmin : (H.image f).min' (hH.image f) = f (H.max' hH) :=
      (hf.map_finset_min' hH).symm
    rw [width, hmax, hmin, width, abs_of_pos hpos]
    dsimp [f]
    ring

/-- With three distinct marked heights and inclinations repeated by distinct
unordered pairs in the slice, the marked abscissa is the mean of the other two. -/
theorem isolatedMarkedTriple_midpoint {H : Finset ℝ} {m a b α β : ℝ}
    (hCard : H.card = 3) (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b)
    (hRepeat : RepeatedSlopes (markedSlice H m a b α β)) :
    m = (a + b) / 2 := by
  have hH : H.Nonempty := Finset.card_pos.mp (by rw [hCard]; decide)
  have hw : 0 < width H hH := by
    apply sub_pos.mpr
    exact Finset.min'_lt_max'_of_card (s := H) (by rw [hCard]; decide)
  have heq := common_slopes hma hmb hab hRepeat
  have hwidth : width (slopes H m a α) (hH.image _) =
      width (slopes H m b β) (hH.image _) := by
    congr
  rw [slopes_width hH hma, slopes_width hH hmb] at hwidth
  have hdist : |a - m| = |b - m| := by
    have ha : |a - m| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hma.symm)
    have hb : |b - m| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hmb.symm)
    have hcross := (div_eq_div_iff ha hb).mp hwidth
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp ?_).resolve_left hw.ne'
    linear_combination -hcross
  rcases abs_eq_abs.mp hdist with h | h
  · exact (hab (sub_left_inj.mp h)).elim
  · linarith

abbrev QuotientPoint := ℝ × ℝ
abbrev LiftedPoint := QuotientPoint × ℝ

noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

/-- The label M has heights H. Each other label i has the single height z i. -/
def liftedConfiguration (q : Fin 8 → QuotientPoint) (M : Fin 8)
    (H : Finset ℝ) (z : Fin 8 → ℝ) : Set LiftedPoint :=
  {p | ∃ i, p.1 = q i ∧ if i = M then p.2 ∈ H else p.2 = z i}

/-- Every secant with nonzero quotient displacement has a different unordered
pair whose displacement is a nonzero real multiple of the first. -/
def RepeatedNonverticalSecants (P : Set LiftedPoint) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p.1 ≠ q.1 →
    ∃ r ∈ P, ∃ s ∈ P, ¬ SameUnorderedPair p q r s ∧
      ∃ t : ℝ, t ≠ 0 ∧ s - r = t • (q - p)

/-- In the direction AB, all pairs of distinct quotient labels belong to the
 triple M,A,B. Collinearity of the triple is a separate premise. -/
def IsolatedTripleDirection (q : Fin 8 → QuotientPoint) (M A B : Fin 8) : Prop :=
  ∀ i j, i ≠ j → (∃ t : ℝ, q j - q i = t • (q B - q A)) →
    (i = M ∨ i = A ∨ i = B) ∧ (j = M ∨ j = A ∨ j = B)

/-- Restricting a repeated nonvertical direction to the sole nontrivial quotient
line gives repeated slopes on the marked slice and hence an affine midpoint. -/
theorem isolatedMarkedTriple_affineMidpoint
    {q : Fin 8 → QuotientPoint} {M A B : Fin 8} {H : Finset ℝ} {z : Fin 8 → ℝ}
    (hq : Function.Injective q) (hCard : H.card = 3)
    (hMA : M ≠ A) (hMB : M ≠ B) (hAB : A ≠ B)
    (hCollinear : ∃ m : ℝ, q M = q A + m • (q B - q A))
    (hIsolated : IsolatedTripleDirection q M A B)
    (hRepeat : RepeatedNonverticalSecants (liftedConfiguration q M H z)) :
    q M = midpoint ℝ (q A) (q B) := by
  let d := q B - q A
  have hd : d ≠ 0 := sub_ne_zero.mpr (hq.ne hAB.symm)
  obtain ⟨m, hm⟩ := hCollinear
  change q M = q A + m • d at hm
  have hzero : q A + (0 : ℝ) • d = q A := by simp
  have hone : q A + (1 : ℝ) • d = q B := by
    dsimp [d]
    rw [one_smul]
    abel
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm
    exact hMA (hq (hm.trans hzero))
  have hm1 : m ≠ 1 := by
    intro h
    rw [h] at hm
    exact hMB (hq (hm.trans hone))
  let lift (p : ℝ × ℝ) : LiftedPoint := (q A + p.1 • d, p.2)
  have hproj : Function.Injective (fun x : ℝ => q A + x • d) := by
    intro x y hxy
    exact (smul_left_inj hd).mp (add_left_cancel hxy)
  have lift_mem {p} (hp : p ∈ markedSlice H m 0 1 (z A) (z B)) :
      lift p ∈ liftedConfiguration q M H z := by
    rcases hp with ⟨hp, hh⟩ | rfl | rfl
    · exact ⟨M, by simpa only [lift, hp] using hm.symm, by simpa [lift] using hh⟩
    · exact ⟨A, hzero, by simp [lift, hMA.symm]⟩
    · exact ⟨B, hone, by simp [lift, hMB.symm]⟩
  have exists_lift {r : LiftedPoint} {i : Fin 8} (hr : r.1 = q i)
      (hh : if i = M then r.2 ∈ H else r.2 = z i)
      (hi : i = M ∨ i = A ∨ i = B) :
      ∃ p ∈ markedSlice H m 0 1 (z A) (z B), lift p = r := by
    rcases hi with hi | hi | hi <;> subst i
    · exact ⟨(m, r.2), Or.inl ⟨rfl, by simpa using hh⟩,
        Prod.ext (hm.symm.trans hr.symm) rfl⟩
    · have hz : r.2 = z A := by simpa [hMA.symm] using hh
      exact ⟨(0, z A), Or.inr (Or.inl rfl), Prod.ext (hzero.trans hr.symm) hz.symm⟩
    · have hz : r.2 = z B := by simpa [hMB.symm] using hh
      exact ⟨(1, z B), Or.inr (Or.inr rfl), Prod.ext (hone.trans hr.symm) hz.symm⟩
  have lift_sub (u v : ℝ × ℝ) : (lift v).1 - (lift u).1 = (v.1 - u.1) • d := by
    dsimp [lift]
    rw [sub_smul]
    abel
  have hSlopes : RepeatedSlopes (markedSlice H m 0 1 (z A) (z B)) := by
    intro u hu v hv huv
    obtain ⟨r, hr, s, hs, hDifferent, t, ht, hDir⟩ :=
      hRepeat (lift u) (lift_mem hu) (lift v) (lift_mem hv) (fun he => huv (hproj he))
    obtain ⟨i, hri, hheight_r⟩ := hr
    obtain ⟨j, hsj, hheight_s⟩ := hs
    have hDirXY := congrArg Prod.fst hDir
    change s.1 - r.1 = t • ((lift v).1 - (lift u).1) at hDirXY
    rw [lift_sub, smul_smul] at hDirXY
    have hdx_ne : t * (v.1 - u.1) ≠ 0 :=
      mul_ne_zero ht (sub_ne_zero.mpr huv.symm)
    have hLabels : q j - q i = (t * (v.1 - u.1)) • d := by
      simpa only [hri, hsj] using hDirXY
    have hij : i ≠ j := by
      intro h
      rw [h, sub_self] at hLabels
      exact smul_ne_zero hdx_ne hd hLabels.symm
    obtain ⟨hi, hj⟩ := hIsolated i j hij ⟨_, hLabels⟩
    obtain ⟨r', hr', rfl⟩ := exists_lift hri hheight_r hi
    obtain ⟨s', hs', rfl⟩ := exists_lift hsj hheight_s hj
    rw [lift_sub] at hDirXY
    have hdx := (smul_left_inj hd).mp hDirXY
    have hdy : s'.2 - r'.2 = t * (v.2 - u.2) := congrArg Prod.snd hDir
    refine ⟨r', hr', s', hs', ?_, ?_, ?_⟩
    · intro h
      rw [h, sub_self] at hdx
      exact hdx_ne hdx.symm
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hDifferent (Or.inl ⟨rfl, rfl⟩)
      · exact hDifferent (Or.inr ⟨rfl, rfl⟩)
    · dsimp [secantSlope]
      rw [hdx, hdy]
      field_simp [ht, sub_ne_zero.mpr huv.symm]
  have hmid := isolatedMarkedTriple_midpoint hCard hm0 hm1 zero_ne_one hSlopes
  rw [hm, hmid, midpoint, AffineMap.lineMap_apply_module']
  norm_num [invOf_eq_inv, add_comm, d]

/-- The oriented determinant of qi and qj relative to the anchor. -/
noncomputable def anchoredDet (q : Fin 8 → QuotientPoint) (anchor i j : Fin 8) : ℝ :=
  ((q i).1 - (q anchor).1) * ((q j).2 - (q anchor).2) -
    ((q i).2 - (q anchor).2) * ((q j).1 - (q anchor).1)

/-- A midpoint yields a linear equality in the anchored determinant coordinates. -/
theorem midpoint_anchoredDet {q : Fin 8 → QuotientPoint} {M A B : Fin 8}
    (hMidpoint : q M = midpoint ℝ (q A) (q B)) (anchor probe : Fin 8) :
    2 * anchoredDet q anchor M probe -
      anchoredDet q anchor A probe - anchoredDet q anchor B probe = 0 := by
  have hsum : q M + q M = q A + q B := by rw [hMidpoint, midpoint_add_self]
  have hx : (q M).1 + (q M).1 = (q A).1 + (q B).1 := congrArg Prod.fst hsum
  have hy : (q M).2 + (q M).2 = (q A).2 + (q B).2 := congrArg Prod.snd hsum
  unfold anchoredDet
  linear_combination ((q probe).2 - (q anchor).2) * hx -
    ((q probe).1 - (q anchor).1) * hy

/-- Sparse determinant rows are lists of integer coefficients with pairs of column labels. -/
abbrev Row := List (ℤ × Fin 8 × Fin 8)

private def orientedTerm (anchor i j : Fin 8) (coeff : ℤ) : Row :=
  if i = anchor ∨ j = anchor ∨ i = j then []
  else if i < j then [(coeff, i, j)] else [(-coeff, j, i)]

/-- The row for a fixed anchor and probe, with increasing pairs as columns. -/
def midpointRow (anchor M A B probe : Fin 8) : Row :=
  orientedTerm anchor M probe 2 ++ orientedTerm anchor A probe (-1) ++
    orientedTerm anchor B probe (-1)

/-- Repeated columns in a sparse row contribute additively. -/
noncomputable def rowValue (q : Fin 8 → QuotientPoint) (anchor : Fin 8) (row : Row) : ℝ :=
  (row.map (fun (coeff, i, j) => (coeff : ℝ) * anchoredDet q anchor i j)).sum

private theorem rowValue_orientedTerm (q : Fin 8 → QuotientPoint)
    (anchor i j : Fin 8) (coeff : ℤ) :
    rowValue q anchor (orientedTerm anchor i j coeff) =
      (coeff : ℝ) * anchoredDet q anchor i j := by
  by_cases hzero : i = anchor ∨ j = anchor ∨ i = j
  · rcases hzero with h | h | h <;>
      simp [orientedTerm, rowValue, anchoredDet, h, mul_comm]
  · by_cases hlt : i < j
    · simp [orientedTerm, rowValue, hzero, hlt]
    · simp [orientedTerm, rowValue, hzero, hlt, anchoredDet]
      ring

theorem midpointRow_value (q : Fin 8 → QuotientPoint) (anchor M A B probe : Fin 8) :
    rowValue q anchor (midpointRow anchor M A B probe) =
      2 * anchoredDet q anchor M probe -
        anchoredDet q anchor A probe - anchoredDet q anchor B probe := by
  have append (s t : Row) :
      rowValue q anchor (s ++ t) = rowValue q anchor s + rowValue q anchor t := by
    simp [rowValue]
  simp only [midpointRow, append, rowValue_orientedTerm, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one]
  ring

theorem isolatedMarkedTriple_row
    {q : Fin 8 → QuotientPoint} {M A B : Fin 8} {H : Finset ℝ} {z : Fin 8 → ℝ}
    (hq : Function.Injective q) (hCard : H.card = 3)
    (hMA : M ≠ A) (hMB : M ≠ B) (hAB : A ≠ B)
    (hCollinear : ∃ m : ℝ, q M = q A + m • (q B - q A))
    (hIsolated : IsolatedTripleDirection q M A B)
    (hRepeat : RepeatedNonverticalSecants (liftedConfiguration q M H z))
    (anchor probe : Fin 8) :
    rowValue q anchor (midpointRow anchor M A B probe) = 0 := by
  rw [midpointRow_value]
  exact midpoint_anchoredDet
    (isolatedMarkedTriple_affineMidpoint hq hCard hMA hMB hAB hCollinear hIsolated hRepeat)
    anchor probe

end LineAllEven42059

#print axioms LineAllEven42059.isolatedMarkedTriple_midpoint
#print axioms LineAllEven42059.isolatedMarkedTriple_affineMidpoint
#print axioms LineAllEven42059.midpoint_anchoredDet
#print axioms LineAllEven42059.midpointRow_value
#print axioms LineAllEven42059.isolatedMarkedTriple_row
