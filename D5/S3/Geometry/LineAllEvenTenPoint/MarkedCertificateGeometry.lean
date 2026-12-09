/- GID: D5/S3/Geometry/LineAllEvenTenPoint/MarkedCertificateGeometry
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=checker; basis=consumer=D5/S3/Geometry/LineAllEvenTenPoint/Exclusion.no_spanning_tenPoint_lineAllEven; instance=D5/S3/Geometry/LineAllEvenTenPoint/Certificates/Mark3/Certificates/Part01.cases0_checked
   digest: Exact determinant row certificates and soundness for ranked real point configurations. -/
import D5.S3.Geometry.LineAllEvenTenPoint.MarkedCertificate

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section

/-- The quotient configuration with the numeric sweep labels. -/
def rankedPoints (x y : ℕ → ℝ) (i : Fin 8) : QuotientPoint := (x i, y i)

private theorem abscissa_ne {x : ℕ → ℝ} (hx : IncreasingAbscissaFor 8 x)
    {i j : ℕ} (hi : i < 8) (hj : j < 8) (hne : i ≠ j) : x i ≠ x j := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hx i hi j hj h).ne
  · exact (hx j hj i hi h).ne'

theorem rankedPoints_injective {x y : ℕ → ℝ} (hx : IncreasingAbscissaFor 8 x) :
    Function.Injective (rankedPoints x y) := by
  intro i j he
  by_contra hn
  exact abscissa_ne hx i.isLt j.isLt (fun h => hn (Fin.ext h)) (congrArg Prod.fst he)

private theorem middleAt_spec {mark : ℕ} {s : Schedule} {k a b j : ℕ}
    (h : middleAt mark s k a b j = true) :
    (mark < 8 ∧ a < 8 ∧ b < 8 ∧ j < 8 ∧ mark ≠ a ∧ mark ≠ b ∧ a ≠ b) ∧
      ∃ e l, s[k]? = some e ∧ e.filter (fun l => 1 < l.length) = [l] ∧
        mark ∈ l ∧ a ∈ l ∧ b ∈ l ∧ ∀ i ∈ l, i = mark ∨ i = a ∨ i = b := by
  unfold middleAt at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  cases he : s[k]? with
  | none => simp [he] at h
  | some e =>
    have h' := h.2
    simp only [he, Option.any_some] at h'
    cases hf : e.filter (fun l => 1 < l.length) with
    | nil => simp [hf] at h'
    | cons l rest =>
      cases rest with
      | nil =>
        simp only [hf, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
          Bool.or_eq_true, beq_iff_eq] at h'
        exact ⟨e, l, rfl, hf, h'.1.1.1, h'.1.1.2, h'.1.2,
          fun i hi => or_assoc.mp (h'.2 i hi)⟩
      | cons l' rest => simp [hf] at h'

private theorem blocks_at {x y : ℕ → ℝ} {s : Schedule} {k : ℕ} {e : Event}
    (hs : realSchedule (List.range 8) x y = s) (he : s[k]? = some e) :
    ∃ t, blocks (List.range 8) (score x y t) = e := by
  rw [← hs] at he
  have h : ∃ t, (eventTimes (List.range 8) x y)[k]? = some t ∧
      blocks (List.range 8) (score x y t) = e := by
    simpa only [realSchedule, List.getElem?_map, Option.map_eq_some_iff] using he
  obtain ⟨t, _, ht⟩ := h
  exact ⟨t, ht⟩

private theorem unique_nonsingleton {e : Event} {l : Order}
    (h : e.filter (fun l => 1 < l.length) = [l])
    {d : Order} (hd : d ∈ e) {i j : ℕ} (hi : i ∈ d) (hj : j ∈ d) (hn : i ≠ j) : d = l := by
  have hl : 1 < d.length := by
    cases d with
    | nil => simp at hi
    | cons v rest =>
      cases rest with
      | nil => simp_all
      | cons w rest => simp
  have hm : d ∈ e.filter (fun l => 1 < l.length) :=
    List.mem_filter.mpr ⟨hd, decide_eq_true hl⟩
  simpa [h] using hm

private theorem middleRow_implements (x y : ℕ → ℝ) (m a b j : Fin 8) :
    determinantRowValue x y (middleRow m a b j) =
      rowValue (rankedPoints x y) 0 (midpointRow 0 m a b j) := by
  have hterm (i j : ℕ) (c : ℤ) :
      determinantRowValue x y (orientedDetTerm i j c) =
        (c : ℝ) * anchoredDet x y i j := by
    by_cases hz : i = 0 ∨ j = 0 ∨ i = j
    · rcases hz with h | h | h <;>
        simp [orientedDetTerm, determinantRowValue, anchoredDet, h, mul_comm]
    · by_cases hl : i < j
      · simp [orientedDetTerm, determinantRowValue, hz, hl]
      · simp [orientedDetTerm, determinantRowValue, hz, hl, anchoredDet]
        ring
  have happ (r s : DeterminantRow) :
      determinantRowValue x y (r ++ s) =
        determinantRowValue x y r + determinantRowValue x y s := by
    simp [determinantRowValue]
  rw [midpointRow_value]
  simp only [middleRow, happ, hterm, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
  change _ = 2 * anchoredDet x y m j - anchoredDet x y a j - anchoredDet x y b j
  ring

private theorem middleRow_zero_of_lineAllEven {x y : ℕ → ℝ} {s : Schedule}
    {mark k a b j : ℕ} {M : Fin 8} {H : Finset ℝ} {z : Fin 8 → ℝ}
    (hx : IncreasingAbscissaFor 8 x) (hs : realSchedule (List.range 8) x y = s)
    (hMark : M.val = mark) (hH : H.card = 3)
    (hLines : LineAllEven (liftedFinset (rankedPoints x y) M H z))
    (h : middleAt mark s k a b j = true) :
    determinantRowValue x y (middleRow mark a b j) = 0 := by
  obtain ⟨⟨hm, ha, hb, hj, hma, hmb, hab⟩, e, l, he, hl, hmL, haL, hbL, hlabels⟩ :=
    middleAt_spec h
  let A : Fin 8 := ⟨a, ha⟩
  let B : Fin 8 := ⟨b, hb⟩
  let J : Fin 8 := ⟨j, hj⟩
  obtain ⟨t, ht⟩ := blocks_at hs he
  have hle : l ∈ e := by
    have : l ∈ e.filter (fun l => 1 < l.length) := by simp [hl]
    exact List.mem_of_mem_filter this
  have hpair {i j : ℕ} (hi : i ∈ l) (hj : j ∈ l) : score x y t i = score x y t j :=
    (same_block_iff.mp ⟨l, ht ▸ hle, hi, hj⟩).2.2
  have habScore := hpair haL hbL
  have hamScore := hpair haL hmL
  have hcol : ∃ u : ℝ, rankedPoints x y M =
      rankedPoints x y A + u • (rankedPoints x y B - rankedPoints x y A) := by
    let u := (x mark - x a) / (x b - x a)
    have hu : u * (x b - x a) = x mark - x a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (abscissa_ne hx hb ha hab.symm))
    refine ⟨u, Prod.ext ?_ ?_⟩
    · change x M.val = x a + u * (x b - x a)
      linarith only [hu, congrArg x hMark]
    · change y M.val = y a + u * (y b - y a)
      unfold score at habScore hamScore
      have hby : y b - y a = t * (x b - x a) := by linear_combination -habScore
      rw [hMark, hby, mul_left_comm u t, hu]
      linear_combination -hamScore
  have hiso : IsolatedTripleDirection (rankedPoints x y) M A B := by
    intro i j hij hpar
    obtain ⟨u, hu⟩ := hpar
    have hux : x j.val - x i.val = u * (x b - x a) := congrArg Prod.fst hu
    have huy : y j.val - y i.val = u * (y b - y a) := congrArg Prod.snd hu
    have hby : y b - y a = t * (x b - x a) := by
      unfold score at habScore
      linear_combination -habScore
    rw [hby, mul_left_comm u t, ← hux] at huy
    have hscore : score x y t i.val = score x y t j.val := by
      unfold score
      linear_combination -huy
    obtain ⟨d, hd, hi, hj⟩ := same_block_iff.mpr
      ⟨List.mem_range.mpr i.isLt, List.mem_range.mpr j.isLt, hscore⟩
    rw [ht] at hd
    have hdl := unique_nonsingleton hl hd hi hj (fun h => hij (Fin.ext h))
    subst d
    have hlabel (f : Fin 8) (hf : f.val ∈ l) : f = M ∨ f = A ∨ f = B := by
      rcases hlabels f.val hf with hf | hf | hf
      · exact Or.inl (Fin.ext (hf.trans hMark.symm))
      · exact Or.inr (Or.inl (Fin.ext hf))
      · exact Or.inr (Or.inr (Fin.ext hf))
    exact ⟨hlabel i hi, hlabel j hj⟩
  have hRow := isolatedMarkedTriple_row_of_lineAllEven (rankedPoints_injective (y := y) hx)
    hH (fun h => hma (hMark.symm.trans (congrArg Fin.val h)))
    (fun h => hmb (hMark.symm.trans (congrArg Fin.val h)))
    (fun h => hab (congrArg Fin.val h)) hcol hiso hLines 0 J
  rw [← hMark, ← show A.val = a from rfl, ← show B.val = b from rfl,
    ← show J.val = j from rfl, middleRow_implements]
  exact hRow

theorem checked_certificate_impossible {x y : ℕ → ℝ} {mark : ℕ} {s : Schedule}
    {c : Certificate} {M : Fin 8} {H : Finset ℝ} {z : Fin 8 → ℝ}
    (hx : IncreasingAbscissaFor 8 x) (hs : realSchedule (List.range 8) x y = s)
    (hMark : M.val = mark) (hH : H.card = 3)
    (hLines : LineAllEven (liftedFinset (rankedPoints x y) M H z))
    (h : checkCertificate mark s c = true) : False := by
  apply checked_certificate_contradiction (x := x) (y := y) h
  · intro r hr
    cases r with
    | same k e f =>
      simp only [EqualityRow.valid, Bool.and_eq_true] at hr
      exact sweep_same_event_row_eq_zero_for hx hs hr.1 hr.2
    | middle k a b j =>
      exact middleRow_zero_of_lineAllEven hx hs hMark hH hLines hr
  · intro r hr
    simp only [StrictRow.valid, Bool.and_eq_true] at hr
    exact sweep_later_event_row_pos_for hx hs (Nat.lt_succ_self r.event) hr.1 hr.2

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.checked_certificate_impossible
