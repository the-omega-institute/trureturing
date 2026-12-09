/- GID: D5/S3/Geometry/LineAllEvenTenPoint/SimultaneousLiftSweep
   generality: I
   mirror-B: none(waiver:covered-by-line-all-even-ten-point-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional]
   utility: kind=none
   digest: Supporting geometry or exact sweep identities for the ten-point exclusion (Simultaneous Lift Sweep). -/
import D5.S3.Geometry.LineAllEvenTenPoint.SpatialLiftDeficit

/-! Simultaneous affine sweeps on parallel quotient lines with repeated labels. -/

namespace LineAllEven42059.Sweep.RealSweep

noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {A : Type*} [LinearOrder A]

def liftTimes (labels : List A) (x y : A → ℝ) : Finset ℝ :=
  (((labels.toFinset ×ˢ labels.toFinset).filter fun p => x p.1 < x p.2).image
    fun p => slope x y p.1 p.2)

theorem mem_liftTimes {labels : List A} {x y : A → ℝ} {t : ℝ} :
    t ∈ liftTimes labels x y ↔
      ∃ i ∈ labels, ∃ j ∈ labels, x i < x j ∧ slope x y i j = t := by
  simp only [liftTimes, Finset.mem_image, Finset.mem_filter, Finset.mem_product, List.mem_toFinset]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, he⟩
    exact ⟨i, hi, j, hj, hij, he⟩
  · rintro ⟨i, hi, j, hj, hij, he⟩
    exact ⟨(i, j), ⟨⟨hi, hj⟩, hij⟩, he⟩

def globalLiftTimes (lines : List (List A)) (x y : A → ℝ) : Finset ℝ :=
  lines.toFinset.biUnion fun labels => liftTimes labels x y

theorem mem_globalLiftTimes {lines : List (List A)} {x y : A → ℝ} {t : ℝ} :
    t ∈ globalLiftTimes lines x y ↔ ∃ labels ∈ lines, t ∈ liftTimes labels x y := by
  simp [globalLiftTimes]

def liftLineEvent (labels : List A) (x y : A → ℝ) (index : A → ℕ) (t : ℝ) : Event :=
  (blocks labels (score x y t)).map (List.map index)

def simultaneousEvent (lines : List (List A)) (x y : A → ℝ) (index : A → ℕ)
    (t : ℝ) : LiftEvent :=
  lines.map fun labels => liftLineEvent labels x y index t

private theorem lift_before_perm {labels : List A} (h : labels.Pairwise (· < ·))
    (x y : A → ℝ) (t : ℝ) : (before labels x y t).Perm labels :=
  blocks_flatten_perm (h.imp fun h => ne_of_lt h) _

private theorem lift_after_perm {labels : List A} (h : labels.Pairwise (· < ·))
    (x y : A → ℝ) (t : ℝ) : (after labels x y t).Perm labels := by
  refine List.Perm.trans ?_ (lift_before_perm h x y t)
  unfold after before
  generalize blocks labels (score x y t) = bs
  induction bs with
  | nil => exact .nil
  | cons b bs ih => exact (List.reverse_perm b).append ih

def FiberOrder (x y : A → ℝ) (labels : List A) : Prop :=
  ∀ i ∈ labels, ∀ j ∈ labels, i < j → x i < x j ∨ (x i = x j ∧ y i < y j)

private theorem lt_of_abscissa_lt {labels : List A} {x y : A → ℝ}
    (h : FiberOrder x y labels) {i j : A} (hi : i ∈ labels) (hj : j ∈ labels)
    (hij : x i < x j) : i < j := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hlt
  · exact (lt_irrefl _ hij).elim
  · rcases h j hj i hi hgt with hp | ⟨hp, _⟩
    · exact (lt_asymm hij hp).elim
    · exact (hij.ne hp.symm).elim

private theorem height_ne_of_same_abscissa {labels : List A} {x y : A → ℝ}
    (h : FiberOrder x y labels) {i j : A} (hi : i ∈ labels) (hj : j ∈ labels)
    (hne : i ≠ j) (hx : x i = x j) : y i ≠ y j := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ((h i hi j hj hij).resolve_left (not_lt_of_ge hx.ge)).2.ne
  · exact ((h j hj i hi hji).resolve_left (not_lt_of_ge hx.le)).2.ne.symm

private theorem preRel_asymm_lift (f : A → ℝ) (i j : A) :
    preRel f i j → preRel f j i → i = j := by
  rintro (h | ⟨h, hij⟩) (g | ⟨g, hji⟩)
  · exact (lt_asymm h g).elim
  · exact (h.ne g.symm).elim
  · exact (g.ne h.symm).elim
  · exact (lt_asymm hij hji).elim

/-- The orders match across a gap in the common event list, including at
times when this particular quotient line has no local tie. -/
theorem lift_after_eq_before_of_adjacent {labels : List A} {x y : A → ℝ}
    (h : labels.Pairwise (· < ·)) (hxy : FiberOrder x y labels)
    {t u : ℝ} (htu : t < u)
    (hgap : ∀ r ∈ liftTimes labels x y, r ≤ t ∨ u ≤ r) :
    after labels x y t = before labels x y u := by
  have hp := lift_after_perm h x y t
  refine List.Perm.eq_of_pairwise (fun i j _ _ => preRel_asymm_lift _ i j)
    ?_ (before_sorted h x y u) (hp.trans (lift_before_perm h x y u).symm)
  apply (after_sorted h x y t).imp_of_mem
  intro i j hi hj hij
  have hi' := hp.mem_iff.mp hi
  have hj' := hp.mem_iff.mp hj
  rcases lt_trichotomy (x i) (x j) with hx | hx | hx
  · have hlt := lt_of_abscissa_lt hxy hi' hj' hx
    have hs : t < slope x y i j := by
      rcases hij with he | ⟨_, he⟩
      · exact (score_lt_iff x y hx).mp he
      · exact (lt_asymm hlt he).elim
    have hu := (hgap _ (mem_liftTimes.mpr ⟨i, hi', j, hj', hx, rfl⟩)).resolve_left hs.not_ge
    rcases lt_or_eq_of_le hu with hu | hu
    · exact Or.inl ((score_lt_iff x y hx).mpr hu)
    · exact Or.inr ⟨(score_eq_iff x y hx.ne.symm).mpr hu.symm, hlt⟩
  · rcases hij with he | ⟨he, hji⟩
    · left
      unfold score at he ⊢
      rw [hx, sub_lt_sub_iff_right] at he ⊢
      exact he
    · have hne := height_ne_of_same_abscissa hxy hi' hj' hji.ne.symm hx
      unfold score at he
      rw [hx, sub_left_inj] at he
      exact (hne he).elim
  · left
    apply (score_gt_iff x y hx).mpr
    rcases hij with he | ⟨he, _⟩
    · exact ((score_gt_iff x y hx).mp he).trans htu
    · exact ((score_eq_iff x y hx.ne.symm).mp he.symm).trans_lt htu

theorem lift_before_initial {labels : List A} {x y : A → ℝ}
    (h : labels.Pairwise (· < ·)) (hxy : FiberOrder x y labels)
    {t : ℝ} (ht : ∀ r ∈ liftTimes labels x y, t ≤ r) :
    before labels x y t = labels := by
  refine List.Perm.eq_of_pairwise (fun i j _ _ => preRel_asymm_lift _ i j)
    (before_sorted h x y t) ?_ (lift_before_perm h x y t)
  apply h.imp_of_mem
  intro i j hi hj hij
  rcases hxy i hi j hj hij with hx | ⟨hx, hy⟩
  · rcases lt_or_eq_of_le (ht _ (mem_liftTimes.mpr ⟨i, hi, j, hj, hx, rfl⟩)) with hs | hs
    · exact Or.inl ((score_lt_iff x y hx).mpr hs)
    · exact Or.inr ⟨(score_eq_iff x y hx.ne.symm).mpr hs.symm, hij⟩
  · left
    unfold score
    rwa [hx, sub_lt_sub_iff_right]

/-- The final physical order reverses the fibers while preserving increasing
height within each fiber. Together with the permutation this fixes the order. -/
theorem lift_after_final_physical_order {labels : List A} {x y : A → ℝ}
    (h : labels.Pairwise (· < ·)) (hxy : FiberOrder x y labels)
    {t : ℝ} (ht : ∀ r ∈ liftTimes labels x y, r ≤ t) :
    (after labels x y t).Perm labels ∧
      (after labels x y t).Pairwise (fun i j => x j < x i ∨ (x i = x j ∧ y i < y j)) := by
  have hp := lift_after_perm h x y t
  refine ⟨hp, (after_sorted h x y t).imp_of_mem ?_⟩
  intro i j hi hj hij
  have hi' := hp.mem_iff.mp hi
  have hj' := hp.mem_iff.mp hj
  rcases lt_trichotomy (x i) (x j) with hx | hx | hx
  · rcases hij with he | ⟨_, hji⟩
    · exact (((score_lt_iff x y hx).mp he).not_ge (ht _ (mem_liftTimes.mpr
        ⟨i, hi', j, hj', hx, rfl⟩))).elim
    · exact (lt_asymm hji (lt_of_abscissa_lt hxy hi' hj' hx)).elim
  · rcases hij with hlt | ⟨he, hji⟩
    · exact Or.inr ⟨hx, by simpa only [score, hx, sub_lt_sub_iff_right] using hlt⟩
    · have hy : y i = y j := by simpa only [score, hx, sub_left_inj] using he
      exact (height_ne_of_same_abscissa hxy hi' hj' hji.ne.symm hx hy).elim
  · exact Or.inl hx

theorem lift_after_final {labels : List A} {x y : A → ℝ} {index : A → ℕ}
    (h : labels.Pairwise (· < ·)) (hxy : FiberOrder x y labels)
    (hindex : ∀ i ∈ labels, ∀ j ∈ labels, x i < x j ↔ index i < index j)
    {t : ℝ} (ht : ∀ r ∈ liftTimes labels x y, r ≤ t) :
    (after labels x y t).map index = (labels.map index).reverse := by
  obtain ⟨hp, hfinal⟩ := lift_after_final_physical_order h hxy ht
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ hij hji => Nat.le_antisymm hji hij)
    ?_ ?_ ((hp.map index).trans (List.reverse_perm _).symm)
  · apply List.pairwise_map.mpr
    apply hfinal.imp_of_mem
    intro i j hi hj hij
    have hi' := hp.mem_iff.mp hi
    have hj' := hp.mem_iff.mp hj
    rcases hij with hlt | ⟨he, _⟩
    · exact ((hindex j hj' i hi').mp hlt).le
    · exact le_of_not_gt fun hlt => he.not_lt ((hindex i hi' j hj').mpr hlt)
  · apply List.pairwise_reverse.mpr
    apply List.pairwise_map.mpr
    apply h.imp_of_mem
    intro i j hi hj hij
    by_contra! hn
    exact lt_asymm hij (lt_of_abscissa_lt hxy hj hi ((hindex j hj i hi).mpr hn))

theorem liftLineEvent_partition {labels : List A} {x y : A → ℝ} {index : A → ℕ}
    (h : labels.Pairwise (· < ·)) (hxy : FiberOrder x y labels)
    (hindex : ∀ i ∈ labels, ∀ j ∈ labels, x i < x j ↔ index i < index j)
    (t : ℝ) :
    LinePartition ((before labels x y t).map index) (liftLineEvent labels x y index t) := by
  refine ⟨⟨(List.map_flatten).symm, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    exact fun he => blocks_nonempty hc (List.map_eq_nil_iff.mp he)
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    obtain ⟨v, _, rfl⟩ := mem_blocks.mp hc
    apply List.pairwise_map.mpr
    apply (h.filter _).imp_of_mem
    intro i j hi hj hij
    obtain ⟨hi, hei⟩ := mem_fiber.mp hi
    obtain ⟨hj, hej⟩ := mem_fiber.mp hj
    apply (hindex i hi j hj).mp
    rcases hxy i hi j hj hij with hx | ⟨hx, hy⟩
    · exact hx
    · have he := hei.trans hej.symm
      unfold score at he
      rw [hx, sub_left_inj] at he
      exact (hy.ne he).elim

theorem after_liftLineEvent (labels : List A) (x y : A → ℝ) (index : A → ℕ) (t : ℝ) :
    afterEvent (liftLineEvent labels x y index t) = (after labels x y t).map index := by
  simp only [afterEvent, after, liftLineEvent, List.map_flatten, List.map_map,
    Function.comp_def, List.map_reverse]

/-- On each line, filtering the before or after order to one fiber gives
the original ascending-height order of that fiber. -/
theorem stable_lift_fiber_order {labels : List A} {x y : A → ℝ} {index : A → ℕ}
    (h : labels.Pairwise (· < ·)) (hxy : FiberOrder x y labels)
    (hindex : ∀ i ∈ labels, ∀ j ∈ labels, x i < x j ↔ index i < index j)
    (t : ℝ) (k : ℕ) :
    let same := fun a => decide (index a = k)
    ((before labels x y t).filter same = labels.filter same) ∧
    ((after labels x y t).filter same = labels.filter same) := by
  dsimp
  let same := fun a => decide (index a = k)
  have hx (i j : A) (hi : i ∈ labels) (hj : j ∈ labels)
      (hsi : same i = true) (hsj : same j = true) : x i = x j := by
    have he := (of_decide_eq_true hsi).trans (of_decide_eq_true hsj).symm
    rcases lt_trichotomy (x i) (x j) with hlt | h | hgt
    · exact (((hindex i hi j hj).mp hlt).ne he).elim
    · exact h
    · exact (((hindex j hj i hi).mp hgt).ne he.symm).elim
  have hs : (labels.filter same).Pairwise (fun i j => y i < y j) := by
    apply (h.filter _).imp_of_mem
    intro i j hi hj hij
    obtain ⟨hi, hsi⟩ := List.mem_filter.mp hi
    obtain ⟨hj, hsj⟩ := List.mem_filter.mp hj
    exact ((hxy i hi j hj hij).resolve_left (hx i j hi hj hsi hsj).not_lt).2
  have aux (l : List A) (hp : l.Perm labels)
      (hpair : l.Pairwise (fun i j => score x y t i < score x y t j ∨
        (score x y t i = score x y t j ∧ i ≠ j))) : l.filter same = labels.filter same := by
    refine List.Perm.eq_of_pairwise (fun i j _ _ hij hji => (lt_asymm hij hji).elim)
      ?_ hs (hp.filter _)
    apply (hpair.filter _).imp_of_mem
    intro i j hi hj hij
    obtain ⟨hi, hsi⟩ := List.mem_filter.mp hi
    obtain ⟨hj, hsj⟩ := List.mem_filter.mp hj
    have hi' := hp.mem_iff.mp hi
    have hj' := hp.mem_iff.mp hj
    have hxe := hx i j hi' hj' hsi hsj
    rcases hij with hlt | ⟨he, hne⟩
    · simpa only [score, hxe, sub_lt_sub_iff_right] using hlt
    · have hye : y i = y j := by simpa only [score, hxe, sub_left_inj] using he
      exact (height_ne_of_same_abscissa hxy hi' hj' hne hxe hye).elim
  exact ⟨aux _ (lift_before_perm h x y t) ((before_sorted h x y t).imp
      fun h => h.imp_right fun ⟨he, hl⟩ => ⟨he, hl.ne⟩),
    aux _ (lift_after_perm h x y t) ((after_sorted h x y t).imp
      fun h => h.imp_right fun ⟨he, hl⟩ => ⟨he, hl.ne.symm⟩)⟩

def simultaneousBefore (lines : List (List A)) (x y : A → ℝ) (index : A → ℕ)
    (t : ℝ) : LineOrders :=
  lines.map fun labels => (before labels x y t).map index

theorem after_simultaneousEvent (lines : List (List A)) (x y : A → ℝ) (index : A → ℕ)
    (t : ℝ) :
    afterLiftEvent (simultaneousEvent lines x y index t) =
      lines.map fun labels => (after labels x y t).map index := by
  simp only [afterLiftEvent, simultaneousEvent, List.map_map, Function.comp_def, after_liftLineEvent]

theorem legal_simultaneousLiftSweep (lines : List (List A)) (x y : A → ℝ) (index : A → ℕ)
    (hsorted : ∀ labels ∈ lines, labels.Pairwise (· < ·))
    (hxy : ∀ labels ∈ lines, FiberOrder x y labels)
    (hindex : ∀ labels ∈ lines, ∀ i ∈ labels, ∀ j ∈ labels, x i < x j ↔ index i < index j)
    (hdeficit : ∀ t ∈ globalLiftTimes lines x y,
      0 < liftDeficit (simultaneousEvent lines x y index t) ∧
      liftDeficit (simultaneousEvent lines x y index t) % 2 = 0) :
    LegalLiftTo ((lines.map (List.map index)).map List.reverse) (lines.map (List.map index))
      ((globalLiftTimes lines x y).sort.map (simultaneousEvent lines x y index)) := by
  let global := globalLiftTimes lines x y
  let E := simultaneousEvent lines x y index
  let B := simultaneousBefore lines x y index
  let Aft := fun t => lines.map fun labels => (after labels x y t).map index
  let initial := lines.map (List.map index)
  let target := initial.map List.reverse
  have hsub (labels : List A) (hl : labels ∈ lines) {r : ℝ} (hr : r ∈ liftTimes labels x y) :
      r ∈ global := mem_globalLiftTimes.mpr ⟨labels, hl, hr⟩
  have hpart (t : ℝ) : LiftPartition (B t) (E t) := by
    have aux (ls : List (List A)) (hsub : ∀ l ∈ ls, l ∈ lines) :
        LiftPartition (simultaneousBefore ls x y index t) (simultaneousEvent ls x y index t) := by
      induction ls with
      | nil => trivial
      | cons l ls ih =>
        have hl := hsub l (by simp)
        exact ⟨liftLineEvent_partition (hsorted l hl) (hxy l hl) (hindex l hl) t,
          ih fun l hm => hsub l (List.mem_cons_of_mem _ hm)⟩
    exact aux lines fun _ h => h
  have hadm (t : ℝ) (ht : t ∈ global) : LiftAdmissible (B t) (E t) :=
    ⟨hpart t, hdeficit t ht⟩
  have hstart {t : ℝ} (h : ∀ r ∈ global, t ≤ r) : B t = initial := by
    apply List.map_congr_left
    intro labels hl
    rw [lift_before_initial (hsorted labels hl) (hxy labels hl) fun r hr => h r (hsub labels hl hr)]
  have hend {t : ℝ} (h : ∀ r ∈ global, r ≤ t) : Aft t = target := by
    dsimp [Aft, target, initial]
    rw [List.map_map]
    apply List.map_congr_left
    intro labels hl
    exact lift_after_final (hsorted labels hl) (hxy labels hl) (hindex labels hl)
      fun r hr => h r (hsub labels hl hr)
  have hstep {t u : ℝ} (htu : t < u) (hgap : ∀ r ∈ global, r ≤ t ∨ u ≤ r) : Aft t = B u := by
    apply List.map_congr_left
    intro labels hl
    rw [lift_after_eq_before_of_adjacent (hsorted labels hl) (hxy labels hl) htu
      fun r hr => hgap r (hsub labels hl hr)]
  have hpath (t : ℝ) (tail : List ℝ) (hs : (t :: tail).Pairwise (· < ·))
      (hmem : ∀ r ∈ t :: tail, r ∈ global)
      (hcover : ∀ r ∈ global, r ≤ t ∨ r ∈ tail) :
      LegalLiftTo target (B t) ((t :: tail).map E) := by
    induction tail generalizing t with
    | nil =>
      refine ⟨hadm t (hmem _ (by simp)), ?_⟩
      change afterLiftEvent (E t) = target
      rw [after_simultaneousEvent]
      exact hend fun r hr => (hcover r hr).resolve_right (by simp)
    | cons u tail ih =>
      obtain ⟨hbefore, hs'⟩ := List.pairwise_cons.mp hs
      have htu := hbefore u (by simp)
      refine ⟨hadm t (hmem _ (by simp)), ?_⟩
      have hgap : ∀ r ∈ global, r ≤ t ∨ u ≤ r := by
        intro r hr
        rcases hcover r hr with hr | hr
        · exact Or.inl hr
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact Or.inr le_rfl
          · exact Or.inr ((List.pairwise_cons.mp hs').1 r hr).le
      have he : afterLiftEvent (E t) = B u :=
        (after_simultaneousEvent lines x y index t).trans (hstep htu hgap)
      rw [he]
      apply ih u hs' (fun r hr => hmem r (List.mem_cons_of_mem _ hr))
      intro r hr
      rcases hcover r hr with he | he
      · exact Or.inl (he.trans htu.le)
      · exact (List.mem_cons.mp he).imp_left (fun he => he.le)
  have hs := (Finset.sortedLT_sort global).pairwise
  have hm : ∀ r : ℝ, r ∈ global.sort ↔ r ∈ global := fun _ => Finset.mem_sort _
  change LegalLiftTo target initial (global.sort.map E)
  generalize global.sort = ts at hs hm ⊢
  cases ts with
  | nil =>
    have hnone (r : ℝ) (hr : r ∈ global) : False := List.not_mem_nil (hm r |>.mpr hr)
    exact (hstart (t := 1) (fun r hr => (hnone r hr).elim)).symm.trans
      ((hstep (t := 0) (u := 1) (by norm_num) (fun r hr => (hnone r hr).elim)).symm.trans
        (hend (t := 0) (fun r hr => (hnone r hr).elim)))
  | cons t tail =>
    have hbot (r : ℝ) (hr : r ∈ global) : t ≤ r := by
      rcases List.mem_cons.mp ((hm r).mpr hr) with rfl | hr
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hs).1 r hr).le
    rw [← hstart hbot]
    exact hpath t tail hs (fun r => (hm r).mp)
      (fun r hr => (List.mem_cons.mp ((hm r).mpr hr)).imp_left (fun h => h.le))

end
end LineAllEven42059.Sweep.RealSweep

#print axioms LineAllEven42059.Sweep.RealSweep.mem_liftTimes
#print axioms LineAllEven42059.Sweep.RealSweep.mem_globalLiftTimes
#print axioms LineAllEven42059.Sweep.RealSweep.lift_after_eq_before_of_adjacent
#print axioms LineAllEven42059.Sweep.RealSweep.lift_before_initial
#print axioms LineAllEven42059.Sweep.RealSweep.lift_after_final_physical_order
#print axioms LineAllEven42059.Sweep.RealSweep.lift_after_final
#print axioms LineAllEven42059.Sweep.RealSweep.liftLineEvent_partition
#print axioms LineAllEven42059.Sweep.RealSweep.after_liftLineEvent
#print axioms LineAllEven42059.Sweep.RealSweep.stable_lift_fiber_order

#print axioms LineAllEven42059.Sweep.RealSweep.legal_simultaneousLiftSweep
