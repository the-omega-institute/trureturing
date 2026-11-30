/- GID: D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/CyclicStackedWindows
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: Short cyclic windows support small faces and a coherent clockwise order. -/

module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Fin
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel

/-!
The old vertices are the cyclic group `Fin n`, embedded by `Fin.castSucc`
into the ambient vertex set of the relative cone. The facets are the
windows of span `D` with one interior vertex deleted.
-/

set_option autoImplicit false

@[expose] public section

namespace D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedWindows

variable {n D : ℕ}

/-- Advance by a number of steps on the old cycle. -/
def advance [NeZero n] (i : Fin n) (k : ℕ) : Fin n :=
  i + Fin.ofNat n k

/-- Clockwise distance from the first vertex to the second. -/
def rank (i x : Fin n) : ℕ :=
  (x - i).val

@[simp] theorem rank_self [NeZero n] (i : Fin n) : rank i i = 0 := by
  simp [rank]

theorem rank_injective [NeZero n] (i : Fin n) : Function.Injective (rank i) := by
  intro x y h
  simpa only [sub_add_cancel] using congrArg (· + i) (Fin.ext h : x - i = y - i)

@[simp] theorem rank_advance [NeZero n] (i : Fin n) {k : ℕ} (hk : k < n) :
    rank i (advance i k) = k := by
  simp [rank, advance, Nat.mod_eq_of_lt hk]

@[simp] theorem advance_rank [NeZero n] (i x : Fin n) :
    advance i (rank i x) = x := by
  unfold advance rank
  rw [show Fin.ofNat n (x - i).val = x - i from
    Fin.ext (Nat.mod_eq_of_lt (x - i).isLt)]
  rw [add_comm, sub_add_cancel]

/-- The closed clockwise window of span `D`, as a set of ambient labels. -/
def window (D : ℕ) (i : Fin n) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun x => rank i x ≤ D).map Fin.castSuccEmb

theorem mem_window {i : Fin n} {v : Fin (n + 1)} :
    v ∈ window D i ↔ ∃ x : Fin n, rank i x ≤ D ∧ x.castSucc = v := by
  simp [window, Finset.mem_map]

@[simp] theorem castSucc_mem_window {i x : Fin n} :
    x.castSucc ∈ window D i ↔ rank i x ≤ D := by
  change Fin.castSuccEmb x ∈ _ ↔ _
  simp [window]

private def interior (D : ℕ) (i : Fin n) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun x => 1 ≤ rank i x ∧ rank i x < D).map Fin.castSuccEmb

private theorem rank_filter_card [NeZero n] (i : Fin n) (a b : ℕ) (hb : b ≤ n) :
    (Finset.univ.filter fun x => a ≤ rank i x ∧ rank i x < b).card = b - a := by
  let s := Finset.univ.filter fun x => a ≤ rank i x ∧ rank i x < b
  have h : s.image (rank i) = Finset.Ico a b := by
    ext k
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hk
      exact ⟨advance i k, by rwa [rank_advance i (hk.2.trans_le hb)],
        rank_advance i (hk.2.trans_le hb)⟩
  rw [← Nat.card_Ico, ← h, Finset.card_image_of_injective _ (rank_injective i)]

theorem window_card [NeZero n] (i : Fin n) (hD : D < n) :
    (window D i).card = D + 1 := by
  simpa [window, Nat.lt_succ_iff] using rank_filter_card i 0 (D + 1) (by omega)

private theorem interior_card [NeZero n] (i : Fin n) (hD : D ≤ n) :
    (interior D i).card = D - 1 := by
  simpa only [interior, Finset.card_map] using rank_filter_card i 1 D hD

/-- Delete the vertex at offset `d + 1` from the window starting at `i`. -/
def facet [NeZero n] (i : Fin n) (d : Fin (D - 1)) : Finset (Fin (n + 1)) :=
  (window D i).erase (advance i (d.val + 1)).castSucc

/-- The original cyclic stacked complex with `Fin.last n` available as the apex. -/
def cyclicStacked (D n : ℕ) [NeZero n] : PreAbstractSimplicialComplex (Fin (n + 1)) where
  faces := {s | s.Nonempty ∧ ∃ (i : Fin n) (d : Fin (D - 1)), s ⊆ facet i d}
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, d, hsub⟩
    exact ⟨hs, fun _ hts ht => ⟨ht, i, d, hts.trans hsub⟩⟩

theorem mem_cyclicStacked [NeZero n] {s : Finset (Fin (n + 1))} :
    s ∈ cyclicStacked D n ↔ s.Nonempty ∧ ∃ (i : Fin n) (d : Fin (D - 1)), s ⊆ facet i d :=
  Iff.rfl

theorem apex_fresh [NeZero n] {s : Finset (Fin (n + 1))}
    (hs : s ∈ cyclicStacked D n) : Fin.last n ∉ s := by
  obtain ⟨_, i, d, hsub⟩ := mem_cyclicStacked.mp hs
  intro h
  obtain ⟨x, _, hx⟩ := mem_window.mp (Finset.mem_of_mem_erase (hsub h))
  have hv := congrArg Fin.val hx
  exact x.isLt.ne (by simpa using hv)

theorem facet_card [NeZero n] (i : Fin n) (d : Fin (D - 1)) (hD : D < n) :
    (facet i d).card = D := by
  have hd := d.isLt
  have hmem : (advance i (d.val + 1)).castSucc ∈ window D i := by
    rw [castSucc_mem_window, rank_advance i (by omega : d.val + 1 < n)]
    omega
  rw [facet, Finset.card_erase_of_mem hmem, window_card i hD]
  omega

theorem facet_mem [NeZero n] (i : Fin n) (d : Fin (D - 1)) (hD : D < n) :
    facet i d ∈ cyclicStacked D n := by
  refine mem_cyclicStacked.mpr ⟨Finset.card_pos.mp ?_, i, d, Finset.Subset.rfl⟩
  rw [facet_card i d hD]
  have := d.isLt
  omega

private theorem window_four [NeZero n] (hn : 4 < n) (i : Fin n) :
    window 4 i = ({i, i + 1, i + 2, i + 3, i + 4} : Finset (Fin n)).image Fin.castSucc := by
  have hzero : advance i 0 = i := by simp [advance]
  have advance_le (k : ℕ) (hk : k ≤ 4) : rank i (advance i k) ≤ 4 := by
    rwa [rank_advance i (hk.trans_lt hn)]
  ext v
  simp only [mem_window, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨x, ?_, hv⟩
    have hk : rank i x = 0 ∨ rank i x = 1 ∨ rank i x = 2 ∨ rank i x = 3 ∨
        rank i x = 4 := by omega
    have h := advance_rank i x
    rcases hk with hk | hk | hk | hk | hk
    · rw [hk, hzero] at h
      exact Or.inl h.symm
    all_goals
      rw [hk] at h
      rw [← h]
      first
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rintro ⟨x, hx, hv⟩
    refine ⟨x, ?_, hv⟩
    change x = i ∨ x = advance i 1 ∨ x = advance i 2 ∨ x = advance i 3 ∨
      x = advance i 4 at hx
    rcases hx with hx | hx | hx | hx | hx
    · simp [hx]
    all_goals
      rw [hx]
      exact advance_le _ (by decide)

/-- At span four the generators are exactly the tetrahedral sets in the
original cyclic stacked cone model. -/
theorem facet_four [NeZero n] (hn : 4 < n) (i : Fin n) (d : Fin 3) :
    facet (D := 4) i d =
      (({i, i + 1, i + 2, i + 3, i + 4} : Finset (Fin n)).erase
        (i + Fin.ofNat n (d.val + 1))).image Fin.castSucc := by
  rw [facet, window_four hn]
  exact (Finset.image_erase Fin.castSuccEmb.injective _ _).symm

/-- On a window read from `i`, moving forward from `x` to `y` subtracts
their ranks at `i`. -/
theorem rank_eq_sub_of_le [NeZero n] {i x y : Fin n} (h : rank i x ≤ rank i y) :
    rank x y = rank i y - rank i x := by
  have he : (y - i) - (x - i) = y - x := by abel
  change (y - x).val = (y - i).val - (x - i).val
  rw [← he]
  exact Fin.sub_val_of_le h

theorem rank_add_rank_of_ne [NeZero n] {x y : Fin n} (h : x ≠ y) :
    rank x y + rank y x = n := by
  have hsum : (y - x) + (x - y) = 0 := by abel
  have hne : y - x ≠ 0 := sub_ne_zero.mpr h.symm
  have hp : 0 < (y - x).val := Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
  have hv := congrArg Fin.val hsum
  rw [Fin.val_add_eq_ite, Fin.val_zero] at hv
  unfold rank
  split at hv <;> omega

private theorem endpoint_mem_facet [NeZero n] (i : Fin n) (d : Fin (D - 1))
    (hn : D < n) {x : Fin n} (hx : rank i x = 0 ∨ rank i x = D) :
    x.castSucc ∈ facet i d := by
  have hd := d.isLt
  apply Finset.mem_erase.mpr
  refine ⟨?_, castSucc_mem_window.mpr (by omega)⟩
  intro he
  have h := congrArg (rank i) (Fin.castSuccEmb.injective he)
  rw [rank_advance i (by omega : d.val + 1 < n)] at h
  omega

/-- An old vertex and any different ambient label are separated by a facet.
The two windows extending in opposite directions from that old vertex
intersect only at the vertex when `2 * D < n`. -/
theorem facet_avoiding [NeZero n] (hD : 2 ≤ D) (hn : 2 * D < n)
    (i : Fin n) {v : Fin (n + 1)} (hv : v ≠ i.castSucc) :
    ∃ (j : Fin n) (d : Fin (D - 1)), i.castSucc ∈ facet j d ∧ v ∉ facet j d := by
  let d : Fin (D - 1) := ⟨0, by omega⟩
  by_cases hf : v ∈ window D i
  · obtain ⟨x, hix, rfl⟩ := mem_window.mp hf
    let j := i - Fin.ofNat n D
    have hj : advance j D = i := sub_add_cancel _ _
    have hji : rank j i = D := by
      rw [← hj, rank_advance j (by omega : D < n)]
    refine ⟨j, d, endpoint_mem_facet j d (by omega) (Or.inr hji), ?_⟩
    intro hx
    have hjx : rank j x ≤ D := castSucc_mem_window.mp (Finset.mem_of_mem_erase hx)
    have hxi := rank_eq_sub_of_le (hjx.trans_eq hji.symm)
    have hsum := rank_add_rank_of_ne (x := i) (y := x)
      (fun he => hv (congrArg Fin.castSucc he.symm))
    omega
  · exact ⟨i, d, endpoint_mem_facet i d (by omega) (Or.inl (rank_self i)),
      fun h => hf (Finset.mem_of_mem_erase h)⟩

/-- The retained base admits no domination of an old vertex by another
ambient label. -/
theorem old_vertex_undominated [NeZero n] (hD : 2 ≤ D) (hn : 2 * D < n)
    (i : Fin n) (v : Fin (n + 1))
    (h : ∀ s ∈ cyclicStacked D n, i.castSucc ∈ s → insert v s ∈ cyclicStacked D n) :
    v = i.castSucc := by
  by_contra hv
  obtain ⟨j, d, hi, hnot⟩ := facet_avoiding hD hn i hv
  have hn' : D < n := by omega
  obtain ⟨_, k, e, hsub⟩ := mem_cyclicStacked.mp (h _ (facet_mem j d hn') hi)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, facet_card j d hn', facet_card k e hn'] at hc
  omega

private theorem rank_successor [NeZero n] {i x : Fin n} (hn : 1 < n)
    (hx : 0 < rank i x) : rank (advance i 1) x = rank i x - 1 := by
  have h : rank i (advance i 1) ≤ rank i x := by rw [rank_advance i hn]; omega
  rw [rank_eq_sub_of_le h, rank_advance i hn]

/-- Every nonempty set of at most `D - 1` vertices supported in a window
of span `D` is a face of the original cyclic stacked complex. -/
theorem face_of_small_window [NeZero n] (hD : 2 ≤ D) (hn : D < n)
    {i : Fin n} {s : Finset (Fin (n + 1))} (hs : s.Nonempty)
    (hcard : s.card ≤ D - 1) (hsub : s ⊆ window D i) :
    s ∈ cyclicStacked D n := by
  apply mem_cyclicStacked.mpr
  refine ⟨hs, ?_⟩
  by_cases hi : interior D i ⊆ s
  · have he : interior D i = s :=
      Finset.eq_of_subset_of_card_le hi (by rwa [interior_card i hn.le])
    -- All interior vertices occur in s. Slide one step and omit the former right endpoint.
    let d : Fin (D - 1) := ⟨D - 2, by omega⟩
    refine ⟨advance i 1, d, ?_⟩
    rw [← he]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    have hx' : 1 ≤ rank i x ∧ rank i x < D := (Finset.mem_filter.mp hx).2
    have hr := rank_successor (by omega : 1 < n) (by omega : 0 < rank i x)
    have hd : d.val + 1 = D - 1 := by dsimp [d]; omega
    apply Finset.mem_erase.mpr
    refine ⟨?_, castSucc_mem_window.mpr (by omega)⟩
    intro heq
    have heq' : x = advance (advance i 1) (d.val + 1) := Fin.castSuccEmb.injective heq
    have hval := congrArg (rank (advance i 1)) heq'
    rw [hd, rank_advance _ (by omega : D - 1 < n)] at hval
    omega
  · obtain ⟨v, hv, hvs⟩ := Finset.not_subset.mp hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
    have hx' : 1 ≤ rank i x ∧ rank i x < D := (Finset.mem_filter.mp hx).2
    let d : Fin (D - 1) := ⟨rank i x - 1, by omega⟩
    refine ⟨i, d, fun y hy => Finset.mem_erase.mpr ⟨?_, hsub hy⟩⟩
    have hd : d.val + 1 = rank i x := by dsimp [d]; omega
    intro heq
    rw [hd, advance_rank] at heq
    change x.castSucc ∉ s at hvs
    exact hvs (heq ▸ hy)

theorem small_face_iff_window [NeZero n] (hD : 2 ≤ D) (hn : D < n)
    {s : Finset (Fin (n + 1))} (hs : s.Nonempty) (hcard : s.card ≤ D - 1) :
    s ∈ cyclicStacked D n ↔ ∃ i : Fin n, s ⊆ window D i := by
  constructor
  · intro h
    obtain ⟨_, i, _, hsub⟩ := mem_cyclicStacked.mp h
    exact ⟨i, hsub.trans (Finset.erase_subset _ _)⟩
  · rintro ⟨i, hsub⟩
    exact face_of_small_window hD hn hs hcard hsub

/-- The short clockwise direction is intrinsic to the pair. In every window
containing the pair it agrees with the order of their offsets. -/
theorem rank_lt_iff_short [NeZero n] (hn : 2 * D < n) {i x y : Fin n}
    (hx : rank i x ≤ D) (hy : rank i y ≤ D) :
    rank i x < rank i y ↔ 0 < rank x y ∧ rank x y ≤ D := by
  constructor
  · intro h
    rw [rank_eq_sub_of_le h.le]
    omega
  · rintro ⟨hpos, hshort⟩
    by_cases h : rank i x < rank i y
    · exact h
    have hne : x ≠ y := by
      rintro rfl
      simp at hpos
    have hrev := rank_eq_sub_of_le (Nat.le_of_not_gt h)
    have hsum := rank_add_rank_of_ne hne
    omega

theorem clockwise_order_agrees [NeZero n] (hn : 2 * D < n) {i j x y : Fin n}
    (hxi : x.castSucc ∈ window D i) (hyi : y.castSucc ∈ window D i)
    (hxj : x.castSucc ∈ window D j) (hyj : y.castSucc ∈ window D j) :
    rank i x < rank i y ↔ rank j x < rank j y :=
  (rank_lt_iff_short hn (castSucc_mem_window.mp hxi) (castSucc_mem_window.mp hyi)).trans
    (rank_lt_iff_short hn (castSucc_mem_window.mp hxj) (castSucc_mem_window.mp hyj)).symm

/-- A supported nonempty set has an intrinsic rightmost old vertex. -/
theorem existsUnique_rightmost [NeZero n] (hn : 2 * D < n) {i : Fin n}
    {s : Finset (Fin (n + 1))} (hs : s.Nonempty) (hsub : s ⊆ window D i) :
    ∃! r : Fin n, r.castSucc ∈ s ∧
      ∀ x : Fin n, x.castSucc ∈ s → x = r ∨ (0 < rank x r ∧ rank x r ≤ D) := by
  let old := Finset.univ.filter (fun x : Fin n => x.castSucc ∈ s)
  have mem_old (x : Fin n) : x ∈ old ↔ x.castSucc ∈ s := by simp [old]
  have old_nonempty : old.Nonempty := by
    obtain ⟨v, hv⟩ := hs
    obtain ⟨x, _, rfl⟩ := mem_window.mp (hsub hv)
    exact ⟨x, (mem_old x).mpr hv⟩
  have hb (x : Fin n) (hx : x.castSucc ∈ s) : rank i x ≤ D :=
    castSucc_mem_window.mp (hsub hx)
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image old (rank i) old_nonempty
  have hr' := (mem_old r).mp hr
  refine ⟨r, ⟨hr', ?_⟩, ?_⟩
  · intro x hx
    by_cases h : x = r
    · exact Or.inl h
    · have hlt := lt_of_le_of_ne (hmax x ((mem_old x).mpr hx))
        (fun he => h (rank_injective i he))
      exact Or.inr ((rank_lt_iff_short hn (hb x hx) (hb r hr')).mp hlt)
  · rintro t ⟨ht, hall⟩
    rcases hall r hr' with h | h
    · exact h.symm
    · exact (not_lt_of_ge (hmax t ((mem_old t).mpr ht))
        ((rank_lt_iff_short hn (hb r hr') (hb t ht)).mpr h)).elim

theorem face_existsUnique_rightmost [NeZero n] (hn : 2 * D < n)
    {s : Finset (Fin (n + 1))} (hs : s ∈ cyclicStacked D n) :
    ∃! r : Fin n, r.castSucc ∈ s ∧
      ∀ x : Fin n, x.castSucc ∈ s → x = r ∨ (0 < rank x r ∧ rank x r ≤ D) := by
  obtain ⟨hne, _, _, hsub⟩ := mem_cyclicStacked.mp hs
  exact existsUnique_rightmost hn hne (hsub.trans (Finset.erase_subset _ _))

#print axioms face_of_small_window
#print axioms face_existsUnique_rightmost
#print axioms facet_four
#print axioms old_vertex_undominated

end D5.S3.Topology.StableCategory.JoinAttachments.CyclicStackedWindows
