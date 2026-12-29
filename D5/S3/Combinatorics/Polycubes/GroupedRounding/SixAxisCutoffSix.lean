/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix.six_axis_cutoff_six; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix.certificateData; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisCutoffSix.six_axis_cutoff_six
   digest: The one-exception physical floor gap has period four at odd radii greater than six on six bilateral axes. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisAbsolutePairOptima
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SortedCoverCutoff

/-! The six-axis one-exception cutoff follows from two endpoint progressions. -/

set_option autoImplicit false

open Finset D5.S3.Combinatorics.Polycubes
open MembershipParityFill IntervalRowFiber IntervalGroupedScore GroupedFillTick

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix
private def decode (mask : ℕ) : Finset (Fin 6) :=
  univ.filter fun i => mask.testBit i.val

private def prefixCount (mask stop : ℕ) : ℕ :=
  ((List.range stop).filter mask.testBit).length

private def bit (mask i : ℕ) : ℤ :=
  if mask.testBit i then 1 else 0

private theorem prefix_exact : ∀ (mask : Fin 64) (stop : Fin 7),
    (∑ i ∈ range stop.val, bit mask.val i) = (prefixCount mask.val stop.val : ℤ) := by
  decide +kernel

private def extended (w : Fin 6 → ℕ) (i : ℕ) : ℤ :=
  if hi : i < 6 then w ⟨i, hi⟩ else 0

private theorem score_exact (w : Fin 6 → ℕ) (a : ℕ) :
    (∑ i ∈ range 6, extended w i * bit a i) = (∑ j ∈ decode a, w j : ℕ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => extended w i * bit a i) 6]
  simp only [decode, sum_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : a.testBit i.val = true <;> simp [extended, bit, i.isLt, h]

private theorem wins_monotone (w : Fin 6 → ℕ) (ordered : Antitone w) (a b : Fin 64)
    (prefixLe : ∀ j : Fin 7, prefixCount a.val j.val ≤ prefixCount b.val j.val) :
    (∑ i ∈ decode a.val, w i) ≤ ∑ i ∈ decode b.val, w i := by
  let f := extended w
  have allPrefix (j : Fin 7) :
      ∑ i ∈ range j.val, bit a.val i ≤ ∑ i ∈ range j.val, bit b.val i := by
    simpa only [prefix_exact, Int.ofNat_le] using
      (show ((prefixCount a.val j.val : ℕ) : ℤ) ≤ (prefixCount b.val j.val : ℕ) by
        exact_mod_cast prefixLe j)
  have last := mul_le_mul_of_nonneg_left (allPrefix 6)
    (show 0 ≤ f 5 by simp [f, extended])
  have subSum :
      ∑ i ∈ range (6 - 1), (f (i + 1) - f i) * (∑ j ∈ range (i + 1), bit b.val j) ≤
        ∑ i ∈ range (6 - 1), (f (i + 1) - f i) * (∑ j ∈ range (i + 1), bit a.val j) := by
    apply sum_le_sum
    intro i hi
    have h₁ := mem_range.mp hi
    have h₂ : i + 1 < 6 := by omega
    have dec : f (i + 1) ≤ f i := by
      have h₃ : i < 6 := by omega
      simpa only [f, extended, dite_eq_left h₂, dite_eq_left h₃, Int.ofNat_le] using
        ordered (show (⟨i, h₃⟩ : Fin 6) ≤ ⟨i + 1, h₂⟩ by exact Nat.le_succ i)
    exact mul_le_mul_of_nonpos_left (allPrefix ⟨i + 1, by omega⟩) (sub_nonpos.mpr dec)
  have expandA := sum_range_by_parts f (bit a.val) 6
  have expandB := sum_range_by_parts f (bit b.val) 6
  simp only [smul_eq_mul] at expandA expandB
  have h : ∑ i ∈ range 6, f i * bit a.val i ≤ ∑ i ∈ range 6, f i * bit b.val i := by
    rw [expandA, expandB]
    exact sub_le_sub last subSum
  simpa only [f, score_exact, Int.ofNat_le] using h

private def upsets (dominates : ℕ → ℕ → Bool) :
    ℕ → List ℕ → List ℕ → List (List ℕ)
  | 0, _, included => [included]
  | _, [], included => [included]
  | fuel + 1, pivot :: rest, included =>
    upsets dominates fuel (rest.filter fun mask => !dominates pivot mask)
        (pivot :: rest.filter (dominates pivot) ++ included) ++
      upsets dominates fuel (rest.filter fun mask => !dominates mask pivot) included

private theorem covers (dominates : ℕ → ℕ → Bool) (wins : ℕ → Prop)
    (closed : ∀ a b, dominates a b = true → wins a → wins b)
    (fuel : ℕ) (pending included : List ℕ) (size : pending.length ≤ fuel)
    (sound : ∀ a ∈ included, wins a)
    (complete : ∀ a, wins a → a ∈ pending ∨ a ∈ included) :
    ∃ family ∈ upsets dominates fuel pending included, ∀ a, a ∈ family ↔ wins a := by
  induction fuel generalizing pending included with
  | zero =>
    have empty : pending = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero size)
    subst pending
    exact ⟨included, by simp [upsets], fun a => ⟨sound a, fun ha => by simpa using complete a ha⟩⟩
  | succ fuel ih =>
    cases pending with
    | nil =>
      exact ⟨included, by simp [upsets], fun a => ⟨sound a, fun ha => by simpa using complete a ha⟩⟩
    | cons pivot rest =>
      have shorter : rest.length ≤ fuel := by simpa using size
      classical
      by_cases h : wins pivot
      · let forced := pivot :: rest.filter (dominates pivot) ++ included
        let remaining := rest.filter fun a => !dominates pivot a
        have sound' : ∀ a ∈ forced, wins a := by
          intro a ha
          simp only [forced, List.mem_cons, List.mem_append, List.mem_filter] at ha
          rcases ha with (rfl | ⟨_, hab⟩) | old
          · exact h
          · exact closed pivot a hab h
          · exact sound a old
        have complete' : ∀ a, wins a → a ∈ remaining ∨ a ∈ forced := by
          intro a ha
          rcases complete a ha with candidate | old
          · rcases List.mem_cons.mp candidate with rfl | inRest
            · exact Or.inr (by simp [forced])
            · cases test : dominates pivot a
              · exact Or.inl (by simp [remaining, inRest, test])
              · exact Or.inr (by simp [forced, inRest, test])
          · exact Or.inr (by simp [forced, old])
        obtain ⟨family, hfamily, exactFamily⟩ :=
          ih remaining forced ((List.length_filter_le ..).trans shorter) sound' complete'
        exact ⟨family, by simpa [upsets, remaining, forced] using Or.inl hfamily, exactFamily⟩
      · let remaining := rest.filter fun a => !dominates a pivot
        have complete' : ∀ a, wins a → a ∈ remaining ∨ a ∈ included := by
          intro a ha
          rcases complete a ha with candidate | old
          · rcases List.mem_cons.mp candidate with rfl | inRest
            · exact (h ha).elim
            · have notDominates : dominates a pivot ≠ true := fun hab => h (closed a pivot hab ha)
              exact Or.inl (by simp [remaining, inRest, notDominates])
          · exact Or.inr old
        obtain ⟨family, hfamily, exactFamily⟩ :=
          ih remaining included ((List.length_filter_le ..).trans shorter) sound complete'
        exact ⟨family, by simpa [upsets, remaining] using Or.inr hfamily, exactFamily⟩

private def dominates (a b : ℕ) : Bool :=
  (List.range 7).all fun i =>
    decide (((List.range i).filter a.testBit).length ≤ ((List.range i).filter b.testBit).length)

def certificateData := upsets dominates 64 (List.range 64) []


private def encode (s : Finset (Fin 6)) : ℕ := ∑ i ∈ s, 2^i.val

private theorem encode_lt : ∀ s : Finset (Fin 6), encode s < 64 := by decide +kernel
private theorem decode_encode : ∀ s : Finset (Fin 6), decode (encode s) = s := by decide +kernel

private theorem encode_decode : ∀ n : Fin 64, encode (decode n.val) = n.val := by
  decide +kernel

private theorem submask_iff_subset : ∀ a b : Fin 64,
    (a.val &&& b.val = a.val) ↔ decode a.val ⊆ decode b.val := by decide +kernel

private def pop6 (n : ℕ) : ℕ :=
  (n &&& 1) + ((n >>> 1) &&& 1) + ((n >>> 2) &&& 1) +
    ((n >>> 3) &&& 1) + ((n >>> 4) &&& 1) + ((n >>> 5) &&& 1)

private theorem pop_six_eq_card : ∀ a : Fin 64, pop6 a.val = (decode a.val).card := by
  decide +kernel

private theorem intersection_mask : ∀ (a b : Fin 64),
    decode (a.val &&& b.val) = decode a.val ∩ decode b.val := by
  decide +kernel

private theorem complement_union_mask : ∀ (a b : Fin 64),
    decode (63 ^^^ (a.val ||| b.val)) = (decode a.val ∪ decode b.val)ᶜ := by
  decide +kernel

private def minimalRows (family : List ℕ) : List ℕ :=
  family.filter fun a => !(family.any fun b => b != a && b &&& a == b)

private theorem minimal_mask_iff {family : List ℕ} (within : ∀ a ∈ family, a < 64)
    (a : Fin 64) :
    a.val ∈ minimalRows family ↔
      a.val ∈ family ∧ ∀ b ∈ family, decode b ⊆ decode a.val → b = a.val := by
  constructor
  · intro h
    have h' := List.mem_filter.mp h
    refine ⟨h'.1, fun b hb hba => ?_⟩
    by_contra different
    have incl := (submask_iff_subset ⟨b, within b hb⟩ a).mpr hba
    have bad : (family.any fun b => b != a.val && b &&& a.val == b) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [different, incl]⟩
    simp [minimalRows, bad] at h
  · rintro ⟨ha, hmin⟩
    apply List.mem_filter.mpr
    refine ⟨ha, ?_⟩
    have good : (family.any fun b => b != a.val && b &&& a.val == b) = false := by
      apply List.any_eq_false.mpr
      intro b hb
      by_cases inc : b &&& a.val = b
      · have equal := hmin b hb ((submask_iff_subset ⟨b, within b hb⟩ a).mp inc)
        simp [equal]
      · simp [inc]
    change (!(family.any fun b => b != a.val && b &&& a.val == b)) = true
    rw [good]
    rfl


/-- The minimal masks of a complete winning - family inventory represent
exactly the reduced antichain cover. -/
private theorem antichain_eq_minimal_masks (M : Finset (Finset (Fin 6))) (family : List ℕ)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin 6))))
    (within : ∀ a ∈ family, a < 64)
    (winning : ∀ a : Fin 64, a.val ∈ family ↔ ∃ U ∈ M, U ⊆ decode a.val) :
    M = ((minimalRows family).map decode).toFinset := by
  ext S
  constructor
  · intro hS
    let a : Fin 64 := ⟨encode S, encode_lt S⟩
    have same : decode a = S := decode_encode S
    have memWin : a.val ∈ family := (winning a).mpr ⟨S, hS, by rw [same]⟩
    have minimal : a.val ∈ minimalRows family := (minimal_mask_iff within a).mpr
      ⟨memWin, fun b hb hbS => ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a.val, minimal, same⟩)
    let b' : Fin 64 := ⟨b, within b hb⟩
    obtain ⟨T, hT, hTb⟩ := (winning b').mp hb
    have hTS : T ⊆ S := (hTb.trans hbS).trans (by rw [same])
    have equal : T = S := by_contra fun ne => anti hT hS ne hTS
    have both : decode b = S := le_antisymm (by simpa only [same] using hbS) (equal ▸ hTb)
    exact (encode_decode b').symm.trans (congrArg encode both)
  · intro hS
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hS)
    have bounded : a < 64 := within a (List.mem_filter.mp ha).1
    let a' : Fin 64 := ⟨a, bounded⟩
    have min := (minimal_mask_iff within a').mp ha
    obtain ⟨U, hU, inc⟩ := (winning a').mp min.1
    let b : Fin 64 := ⟨encode U, encode_lt U⟩
    have bU : decode b = U := decode_encode U
    have hb : b.val ∈ family := (winning b).mpr ⟨U, hU, by rw [bU]⟩
    have same : b.val = a'.val := min.2 b.val hb (by simpa only [bU] using inc)
    have eq : U = decode a := bU.symm.trans (congrArg decode same)
    exact eq ▸ hU


private theorem inventory_bounded (dom : ℕ → ℕ → Bool) (fuel : ℕ)
    (pending included : List ℕ) (hP : ∀ a ∈ pending, a < 64)
    (hI : ∀ a ∈ included, a < 64) :
    ∀ family ∈ upsets dom fuel pending included, ∀ a ∈ family, a < 64 := by
  induction fuel generalizing pending included with
  | zero =>
    intro family hF
    have eq : family = included := by simpa [upsets] using hF
    rwa [eq]
  | succ fuel ih =>
    cases pending with
    | nil =>
      intro family hF
      have eq : family = included := by simpa [upsets] using hF
      rwa [eq]
    | cons pivot rest =>
      intro family hF
      have boundedRest : ∀ b ∈ rest, b < 64 :=
        fun b hb => hP b (List.mem_cons_of_mem pivot hb)
      rcases List.mem_append.mp (show family ∈ _ ++ _ from hF) with positive | negative
      · refine ih _ _ (fun b hb => boundedRest b (List.mem_filter.mp hb).1)
          (fun b hb => ?_) family positive
        simp only [List.mem_cons, List.mem_append, List.mem_filter] at hb
        rcases hb with (rfl | ⟨hmem, _⟩) | old
        · exact hP _ (by simp)
        · exact boundedRest _ hmem
        · exact hI _ old
      · exact ih _ _ (fun b hb => boundedRest b (List.mem_filter.mp hb).1) hI family negative

private theorem family_bounded {family : List ℕ} (membership : family ∈ certificateData) :
    ∀ a ∈ family, a < 64 :=
  inventory_bounded _ _ _ _ (fun _ h => List.mem_range.mp h) (by simp) family membership

/-- Every threshold antichain with nonincreasing weights is recovered
as the minimal masks of an enumerated prefix - dominance upset. -/
private theorem sorted_cover_in_inventory (M : Finset (Finset (Fin 6)))
    (w : Fin 6 → ℕ) (q : ℕ)
    (anti : IsAntichain (· ⊆ ·) (M : Set (Finset (Fin 6))))
    (ordered : Antitone w)
    (represents : ∀ S, (∃ U ∈ M, U ⊆ S) ↔ q ≤ ∑ i ∈ S, w i) :
    ∃ family ∈ certificateData, M = ((minimalRows family).map decode).toFinset := by
  let wins (a : ℕ) : Prop := a < 64 ∧ q ≤ ∑ i ∈ decode a, w i
  have closed (a b : ℕ) (ha : a < 64) (hb : b < 64) (h : dominates a b = true)
      (won : wins a) : wins b := by
    have prefixes (j : Fin 7) : prefixCount a j.val ≤ prefixCount b j.val :=
      of_decide_eq_true (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt))
    exact ⟨hb, won.2.trans (wins_monotone w ordered ⟨a, ha⟩ ⟨b, hb⟩ prefixes)⟩
  let restricted (a b : ℕ) : Bool := decide (a < 64 ∧ b < 64) && dominates a b
  have closed' (a b : ℕ) (h : restricted a b = true) : wins a → wins b := by
    have hs := Bool.and_eq_true_iff.mp h
    have bounds : a < 64 ∧ b < 64 := of_decide_eq_true hs.1
    exact closed a b bounds.1 bounds.2 hs.2
  obtain ⟨family, member, exactFamily⟩ := covers restricted wins closed' 64 (List.range 64) []
    (by simp) (by simp) fun a ha => Or.inl (List.mem_range.mpr ha.1)
  have same (fuel : ℕ) (pending chosen : List ℕ) (bounded : ∀ b ∈ pending, b < 64) :
      upsets restricted fuel pending chosen = upsets dominates fuel pending chosen := by
    induction fuel generalizing pending chosen with
    | zero => simp [upsets]
    | succ fuel ih =>
      cases pending with
      | nil => simp [upsets]
      | cons a xs =>
        have ha : a < 64 := bounded _ (by simp)
        have tail (b : ℕ) (hb : b ∈ xs) : b < 64 := bounded _ (List.mem_cons_of_mem _ hb)
        have left : xs.filter (restricted a) = xs.filter (dominates a) :=
          List.filter_congr (fun b hb => by simp [restricted, ha, tail b hb])
        have remainLeft : (xs.filter fun b => !restricted a b) =
            (xs.filter fun b => !dominates a b) :=
          List.filter_congr (fun b hb => by simp [restricted, ha, tail b hb])
        have remainRight : (xs.filter fun b => !restricted b a) =
            (xs.filter fun b => !dominates b a) :=
          List.filter_congr (fun b hb => by simp [restricted, ha, tail b hb])
        simp only [upsets, left, remainLeft, remainRight]
        rw [ih _ _ (fun b hb => tail _ (List.mem_filter.mp hb).1),
          ih _ _ (fun b hb => tail _ (List.mem_filter.mp hb).1)]
  have enumerated : family ∈ certificateData := by
    rw [same _ _ _ (fun _ h => List.mem_range.mp h)] at member
    exact member
  exact ⟨family, enumerated, antichain_eq_minimal_masks M family anti (family_bounded enumerated)
    (fun a => (exactFamily a).trans (by simpa [wins, a.isLt] using (represents (decode a)).symm))⟩

private def realTerms (size radius : ℤ) : List ℤ → List ℤ
  | [l, n, h] => [2 * n, 2 * (l - size), 2 * (h + size * radius), l + h]
  | _ => []

private def gridTerms (size cap : ℤ) : List ℤ → List ℤ
  | [l, n, h] => [2 * (n / 2), 2 * ((l - size) / 2), 2 * ((h + size) / 2 + cap), (l - size) / 2 + (h + size) / 2]
  | _ => []

private def gridScore (terms : List (List ℤ)) : ℤ :=
  (terms.map fun bound => (bound.min?.getD 0) / 2).max?.getD 0

private def finalCheck (steps r₀ r₁ : ℕ) (size cap₀ cap₁ : ℤ)
    (realLow realHigh g₀₀ g₀₁ g₁₀ g₁₁ : List ℤ) : Bool :=
  let real₀ := realTerms size r₀ realLow
  let real₁ := realTerms size r₁ realHigh
  let m₀ := real₀.min?.getD 0
  let m₁ := real₁.min?.getD 0
  let grid₀ := [gridTerms size cap₀ g₀₀, gridTerms size cap₀ g₁₀]
  let grid₁ := [gridTerms size cap₁ g₀₁, gridTerms size cap₁ g₁₁]
  let z₀ := gridScore grid₀
  let z₁ := gridScore grid₁
  (real₀.zip real₁).any (fun (x, y) => x == m₀ && y == m₁) &&
    (grid₀.zip grid₁).any (fun (xs, ys) =>
      (xs.zip ys).all fun (x, y) => decide (2 * z₀ ≤ x ∧ 2 * z₁ ≤ y)) &&
    (grid₀.zip grid₁).all (fun (xs, ys) =>
      (xs.zip ys).any fun (x, y) => decide (x ≤ 2 * z₀+1 ∧ y ≤ 2 * z₁+1)) &&
    decide ((steps : ℤ) ∣ (z₁-z₀)) && m₁ - m₀ == 4 * (z₁-z₀)

private def between (steps t first last : ℤ) : ℤ :=
  (steps - t) * first + t * last

private theorem blend_le (steps t a b c d : ℤ)
    (h0 : 0 ≤ t) (h1 : t ≤ steps) (lo : a ≤ c) (hi : b ≤ d) :
    between steps t a b ≤ between steps t c d := by
  unfold between
  exact add_le_add (mul_le_mul_of_nonneg_left lo (by omega))
    (mul_le_mul_of_nonneg_left hi h0)

private theorem real_min_from_endpoints (cost : Fin 4 → ℤ) (lo hi : Fin 4 → ℤ)
    (score₀ score₁ steps t : ℤ) (positive : 0 < steps) (h0 : 0 ≤ t) (h1 : t ≤ steps)
    (align : ∀ i, steps * cost i = between steps t (lo i) (hi i))
    (loScore : ∀ i, score₀ ≤ lo i) (hiScore : ∀ i, score₁ ≤ hi i)
    (pick : Fin 4) (pickLo : lo pick = score₀) (pickHi : hi pick = score₁) :
    IsLeast (Set.range cost) (cost pick) ∧
      steps * cost pick = between steps t score₀ score₁ := by
  have pickScale : steps * cost pick = between steps t score₀ score₁ := by
    rw [align, pickLo, pickHi]
  refine ⟨⟨⟨pick, rfl⟩, ?_⟩, pickScale⟩
  rintro _ ⟨i, rfl⟩
  have le := blend_le steps t score₀ score₁ (lo i) (hi i) h0 h1 (loScore i) (hiScore i)
  rw [← align, ← pickScale] at le
  exact le_of_mul_le_mul_left le positive

private theorem grid_max_from_endpoints
    (bound lo hi : Fin 2 → Fin 4 → ℤ) (score₀ slope steps t : ℤ)
    (positive : 0 < steps) (h0 : 0 ≤ t) (h1 : t ≤ steps)
    (align : ∀ e i, steps * bound e i = between steps t (lo e i) (hi e i))
    (pick : Fin 2) (block : Fin 2 → Fin 4)
    (loScore : ∀ i, 2 * score₀ ≤ lo pick i)
    (hiScore : ∀ i, 2 * (score₀ + steps * slope) ≤ hi pick i)
    (loBlock : ∀ e, lo e (block e) ≤ 2 * score₀+1)
    (hiBlock : ∀ e, hi e (block e) ≤ 2 * (score₀+steps * slope) + 1) :
    IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ bound e i} (score₀+t * slope) := by
  have loScale :
      between steps t (2 * score₀) (2 * (score₀+steps * slope)) =
        steps * (2 * (score₀+t * slope)) := by unfold between; ring
  have hiScale :
      between steps t (2 * score₀+1) (2 * (score₀+steps * slope) + 1) =
        steps * (2 * (score₀+t * slope) + 1) := by unfold between; ring
  refine ⟨⟨pick, fun i => ?_⟩, ?_⟩
  · have le := blend_le steps t _ _ _ _ h0 h1 (loScore i) (hiScore i)
    rw [loScale, ← align] at le
    exact le_of_mul_le_mul_left le positive
  · rintro z ⟨e, hz⟩
    have le := blend_le steps t _ _ _ _ h0 h1 (loBlock e) (hiBlock e)
    rw [hiScale, ← align] at le
    have upper := le_of_mul_le_mul_left le positive
    have below := hz (block e)
    change z ≤ score₀+t * slope
    omega

private theorem common_floor_gap (steps t real₀ real₁ value grid₀ slope : ℤ) (positive : 0 < steps)
    (endpoint : real₁ - real₀ = 4 * (steps * slope))
    (valueAligned : steps * value = between steps t real₀ real₁) :
    (value - 4 * (grid₀+t * slope)) / 4 = (real₀ - 4 * grid₀) / 4 := by
  have rend : real₁ = real₀+4 * (steps * slope) := by omega
  rw [rend] at valueAligned
  have scaled : steps * value = steps * (real₀+4 * (t * slope)) := by
    calc
      _ = between steps t real₀ (real₀+4 * (steps * slope)) := valueAligned
      _ = _ := by unfold between; ring
  have actual : value = real₀+4 * (t * slope) :=
    mul_left_cancel₀ (ne_of_gt positive) scaled
  rw [actual]
  ring_nf


private def realBounds (size radius l n h : ℤ) : Fin 4 → ℤ :=
  ![2 * n, 2 * (l - size), 2 * (h + size * radius), l + h]

private def gridBounds (size cap l n h : ℤ) : Fin 4 → ℤ :=
  ![2 * (n / 2), 2 * ((l - size) / 2), 2 * ((h + size) / 2 + cap), (l - size) / 2 + (h + size) / 2]

private theorem realTerms_as_bounds (size radius l n h : ℤ) :
    realTerms size radius [l, n, h] = List.ofFn (realBounds size radius l n h) := by
  simp [realTerms, realBounds, List.ofFn_succ]

private theorem gridTerms_as_bounds (size cap l n h : ℤ) :
    gridTerms size cap [l, n, h] = List.ofFn (gridBounds size cap l n h) := by
  simp [gridTerms, gridBounds, List.ofFn_succ]

private theorem zip_ofFn {α β : Type} {n : ℕ} (u : Fin n → α) (v : Fin n → β) :
    (List.ofFn u).zip (List.ofFn v) = List.ofFn (fun i => (u i, v i)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_zip]

private theorem ofFn_all {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).all p = true ↔ ∀ i, p (f i) = true := by
  simp [List.all_eq_true, List.mem_ofFn]

private theorem ofFn_any {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    (List.ofFn f).any p = true ↔ ∃ i, p (f i) = true := by
  simp [List.any_eq_true, List.mem_ofFn]

private theorem min_list_le (f : Fin 4 → ℤ) (i : Fin 4) :
    (List.ofFn f).min?.getD 0 ≤ f i := by
  cases h : (List.ofFn f).min? with
  | none =>
    have e : List.ofFn f = [] := List.min?_eq_none_iff.mp h
    exact (by simpa using congrArg List.length e : False).elim
  | some x =>
    exact (List.min?_eq_some_iff.mp h).2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

private theorem eq_terms {steps r₀ r₁ : ℕ} (size cap₀ cap₁ : ℤ)
    (realLo realHi : Fin 3 → ℤ) (gridLo gridHi : Fin 2 → Fin 3 → ℤ)
    (ok : finalCheck steps r₀ r₁ size cap₀ cap₁ (List.ofFn realLo) (List.ofFn realHi)
      (List.ofFn (gridLo 0)) (List.ofFn (gridHi 0))
      (List.ofFn (gridLo 1)) (List.ofFn (gridHi 1)) = true) :
    let rf := fun (r : ℤ) (p : Fin 3 → ℤ) => realBounds size r (p 0) (p 1) (p 2)
    let gf := fun (cap : ℤ) (p : Fin 2 → Fin 3 → ℤ) (e : Fin 2) =>
      gridBounds size cap (p e 0) (p e 1) (p e 2)
    let a := rf r₀ realLo
    let b := rf r₁ realHi
    let c := gf cap₀ gridLo
    let d := gf cap₁ gridHi
    ∃ m₀ m₁ z₀ slope : ℤ,
      (∀ i, m₀ ≤ a i) ∧ (∀ i, m₁ ≤ b i) ∧
      (∃ i, a i = m₀ ∧ b i = m₁) ∧
      (∃ e, ∀ i, 2 * z₀ ≤ c e i ∧ 2 * (z₀+steps * slope) ≤ d e i) ∧
      (∀ e, ∃ i, c e i ≤ 2 * z₀+1 ∧ d e i ≤ 2 * (z₀+steps * slope) + 1) ∧
      m₁-m₀ = 4 * (steps * slope) := by
  intro rf gf a b c d
  let m₀ := (List.ofFn a).min?.getD 0
  let m₁ := (List.ofFn b).min?.getD 0
  let z₀ := gridScore (List.ofFn fun e => List.ofFn (c e))
  let z₁ := gridScore (List.ofFn fun e => List.ofFn (d e))
  have tc (f : Fin 3 → ℤ) : List.ofFn f = [f 0, f 1, f 2] := by
    simp [List.ofFn_succ]
  have pc {α : Type} (f : Fin 2 → α) : List.ofFn f = [f 0, f 1] := by
    simp [List.ofFn_succ]
  have check :
      (((List.ofFn a).zip (List.ofFn b)).any (fun (x, y) => x == m₀ && y == m₁) &&
      ((List.ofFn fun e => List.ofFn (c e)).zip (List.ofFn fun e => List.ofFn (d e))).any
        (fun (xs, ys) => (xs.zip ys).all fun (x, y) => decide (2 * z₀ ≤ x ∧ 2 * z₁ ≤ y)) &&
      ((List.ofFn fun e => List.ofFn (c e)).zip (List.ofFn fun e => List.ofFn (d e))).all
        (fun (xs, ys) => (xs.zip ys).any fun (x, y) => decide (x ≤ 2 * z₀+1 ∧ y ≤ 2 * z₁+1)) &&
      decide ((steps : ℤ) ∣ (z₁-z₀)) && m₁ - m₀ == 4 * (z₁-z₀)) = true := by
    simpa only [tc realLo, tc realHi, tc (gridLo 0), tc (gridLo 1),
      tc (gridHi 0), tc (gridHi 1), finalCheck, realTerms_as_bounds, gridTerms_as_bounds,
      pc (fun e => List.ofFn (c e)), pc (fun e => List.ofFn (d e)), m₀, m₁, z₀, z₁,
      a, b, c, d, rf, gf] using ok
  simp only [zip_ofFn, ofFn_any, ofFn_all, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    at check
  obtain ⟨⟨⟨⟨picked, works⟩, blocked⟩, divides⟩, gap⟩ := check
  obtain ⟨slope, ends⟩ := divides
  have equal : z₁ = z₀ + steps * slope := by omega
  refine ⟨m₀, m₁, z₀, slope, min_list_le a, min_list_le b, picked, ?_, ?_, ?_⟩
  · simpa only [← equal] using works
  · simpa only [← equal] using blocked
  · rwa [ends] at gap

private theorem half_shift (a b t : ℤ) : (a + 4 * b * t) / 2 = a / 2 + 2 * b * t := by
  rw [show a + 4 * b * t = a + (2 * b * t) * 2 by ring, Int.add_mul_ediv_right _ _ (by decide)]

private theorem real_affine (size start l n h dl dn dh steps t : ℤ) (i : Fin 4) :
    steps * realBounds size (start + 4 * t) (l + 4 * dl * t) (n + 4 * dn * t) (h + 4 * dh * t) i =
      between steps t (realBounds size start l n h i)
        (realBounds size (start + 4 * steps) (l + 4 * dl * steps) (n + 4 * dn * steps) (h + 4 * dh * steps) i) := by
  fin_cases i <;> simp [between, realBounds] <;> ring

private theorem grid_affine (size cap l n h dl dn dh steps t : ℤ) (i : Fin 4) :
    steps * gridBounds size (cap + 2 * size * t) (l + 4 * dl * t) (n + 4 * dn * t) (h + 4 * dh * t) i =
      between steps t (gridBounds size cap l n h i)
        (gridBounds size (cap + 2 * size * steps) (l + 4 * dl * steps) (n + 4 * dn * steps) (h + 4 * dh * steps) i) := by
  have hlo (u : ℤ) : (l + 4 * dl * u - size) / 2 = (l - size) / 2 + 2 * dl * u := by
    rw [show l + 4 * dl * u - size = l - size + 4 * dl * u by ring, half_shift]
  have hhi (u : ℤ) : (h + 4 * dh * u + size) / 2 = (h + size) / 2 + 2 * dh * u := by
    rw [show h + 4 * dh * u + size = h + size + 4 * dh * u by ring, half_shift]
  fin_cases i <;> simp [between, gridBounds, half_shift, hlo, hhi] <;> ring

private theorem floor_real_four (a : ℤ) : ⌊(a : ℝ) / 4⌋ = a / 4 := by
  apply Int.floor_eq_iff.mpr
  constructor
  · have h : a / 4 * 4 ≤ a := by omega
    have hr : ((a / 4 : ℤ) : ℝ) * 4 ≤ (a : ℝ) := by exact_mod_cast h
    linarith
  · have h : a < (a / 4 + 1) * 4 := by omega
    have hr : (a : ℝ) < (((a / 4 : ℤ) : ℝ) + 1) * 4 := by exact_mod_cast h
    linarith

private theorem gap_of_scores (real₂ grid : ℤ) :
    ⌊((real₂ : ℝ) / 2 - ((2 * grid : ℤ) : ℝ)) / 2⌋ = (real₂ - 4 * grid) / 4 := by
  have eq : ((real₂ : ℝ) / 2 - ((2 * grid : ℤ) : ℝ)) / 2 =
      ((real₂-4 * grid : ℤ) : ℝ) / 4 := by push_cast; ring
  rw [eq, floor_real_four]

private def slopeIntercept (regular a b layer : ℕ) : ℤ × ℤ :=
  let n : ℤ := pop6 (regular &&& a &&& b)
  let m : ℤ := pop6 (regular &&& (63 ^^^ (a ||| b)))
  let correction : ℤ := if layer = 0 then 0
    else ((pop6 a + layer - 1) % 2 : ℕ) + ((pop6 b + layer - 1) % 2 : ℕ)
  (n, -m - correction)
private def points (rows : List ℕ) (axis : ℕ) (left right : Bool) : List (ℕ × ℕ) :=
  (rows.filter fun a => a.testBit axis == left).flatMap fun a =>
    (rows.filter fun b => b.testBit axis == right).map fun b => (a, b)
private def prefer (x y : ℤ × ℤ) : ℤ × ℤ :=
  if y.1 < x.1 || (y.1 == x.1 && y.2 < x.2) then y else x

private def commonMinimum (lines : List (ℤ × ℤ)) (r s : ℕ) : Option (ℤ × ℤ) := do
  let first ← lines.head?
  let (n, b) := lines.foldl prefer first
  return (n * r + b, n * s + b)

private def layers (rows : List ℕ) (r s axis regular : ℕ) :
    Option (List (List (ℤ × ℤ))) :=
  [0, 1, 2].mapM fun layer =>
    [(false, false), (false, true), (true, true)].mapM fun bits =>
      let prices := (points rows axis bits.1 bits.2).map fun ab =>
        slopeIntercept regular ab.1 ab.2 layer
      commonMinimum prices r s

private def earlier (f g : ℤ × ℤ) : Prop :=
  f.1 < g.1 ∨ f.1 = g.1 ∧ f.2 ≤ g.2


private theorem earlier_trans {a b c : ℤ × ℤ} (hab : earlier a b) (hbc : earlier b c) :
    earlier a c := by
  rcases hab with h | ⟨h, i⟩ <;> rcases hbc with j | ⟨j, k⟩
  · exact Or.inl (h.trans j)
  · exact Or.inl (j ▸ h)
  · exact Or.inl (h ▸ j)
  · exact Or.inr ⟨h.trans j, i.trans k⟩

private theorem preferred (x y : ℤ × ℤ) :
    (prefer x y = x ∨ prefer x y = y) ∧ earlier (prefer x y) x ∧ earlier (prefer x y) y := by
  unfold prefer
  by_cases h : y.1 < x.1
  · simp [h, earlier]
  · by_cases eq : y.1 = x.1
    · by_cases second : y.2 < x.2
      · simp [eq, second, earlier, second.le]
      · simp [eq, second, earlier, le_of_not_gt second]
    · have gt : x.1 < y.1 := by omega
      simp [h, eq, earlier, gt]

private theorem earlier_fold (xs : List (ℤ × ℤ)) (start : ℤ × ℤ) :
    let result := xs.foldl prefer start
    (result = start ∨ result ∈ xs) ∧ earlier result start ∧ ∀ x ∈ xs, earlier result x := by
  induction xs generalizing start with
  | nil => simp [earlier]
  | cons a xs ih =>
    have h := ih (prefer start a)
    have p := preferred start a
    dsimp only at h
    refine ⟨?_, earlier_trans h.2.1 p.2.1, ?_⟩
    · rcases h.1 with eq | mem
      · rcases p.1 with hx | hy
        · exact Or.inl (eq.trans hx)
        · exact Or.inr (List.mem_cons.mpr (Or.inl (eq.trans hy)))
      · exact Or.inr (List.mem_cons.mpr (Or.inr mem))
    · intro b hb
      rcases List.mem_cons.mp hb with eq | hb
      · rw [eq]
        exact earlier_trans h.2.1 p.2.2
      · exact h.2.2 b hb

private theorem eval_mono (range : ℤ) (a b : ℤ × ℤ) (h : earlier a b)
    (x : 0 ≤ range) (ra : -range ≤ a.2 ∧ a.2 ≤ 0)
    (rb : -range ≤ b.2 ∧ b.2 ≤ 0) (r : ℤ) (rg : range ≤ r) :
    a.1 * r + a.2 ≤ b.1 * r + b.2 := by
  rcases h with lt | ⟨eq, le⟩
  · have diff : 0 ≤ b.1 - a.1 - 1 := by omega
    have hr : 0 ≤ r := x.trans rg
    have prod := mul_nonneg diff hr
    nlinarith only [prod, ra.2, rb.1, rg]
  · rw [eq]
    omega


private def priceAt (r : ℤ) (line : ℤ × ℤ) : ℤ := line.1 * r + line.2

private theorem small_intercept (regular a b layer : ℕ) (hr : regular < 63)
    :
    -7 ≤ (slopeIntercept regular a b layer).2 ∧ (slopeIntercept regular a b layer).2 ≤ 0 := by
  have finite : ∀ mask : Fin 63, pop6 mask.val ≤ 5 := by decide +kernel
  have maskLt : regular &&& (63 ^^^ (a ||| b)) < 63 :=
    (Nat.and_le_left).trans_lt hr
  have hp : pop6 (regular &&& (63 ^^^ (a ||| b))) ≤ 5 := finite ⟨_, maskLt⟩
  unfold slopeIntercept
  dsimp
  split <;> omega

private theorem minimum_of_selected (lines : List (ℤ × ℤ)) (selected : ℤ × ℤ)
    (mem : selected ∈ lines) (least : ∀ y ∈ lines, earlier selected y)
    (bound : ∀ y ∈ lines, -7 ≤ y.2 ∧ y.2 ≤ 0) (radius : ℤ) (large : 7 ≤ radius) :
    IsLeast {z : ℤ | ∃ y ∈ lines, z = priceAt radius y} (priceAt radius selected) := by
  refine ⟨⟨selected, mem, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact eval_mono 7 selected y (least y hy) (by decide) (bound selected mem) (bound y hy)
    radius large

private theorem add_radius (r t : ℕ) : (r + 4 * t) / 2 = r / 2 + 2 * t := by omega

private theorem endpoint_gap_constant (steps r : ℕ) (size : ℤ)
    (real : Fin 3 → ℤ × ℤ) (grid : Fin 2 → Fin 3 → ℤ × ℤ)
    (ok : finalCheck steps r (r + 4 * steps) size (size * (r / 2 : ℕ)) (size * ((r + 4 * steps) / 2 : ℕ))
      (List.ofFn fun i => priceAt r (real i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (real i))
      (List.ofFn fun i => priceAt r (grid 0 i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (grid 0 i))
      (List.ofFn fun i => priceAt r (grid 1 i))
      (List.ofFn fun i => priceAt (r + 4 * steps : ℕ) (grid 1 i)) = true)
    (pos : 0 < steps) :
    ∃ gap : ℤ, ∀ t : ℕ, t ≤ steps →
      let radius := r + 4 * t
      let re := fun i => priceAt (radius : ℕ) (real i)
      let gr := fun e i => priceAt (radius : ℕ) (grid e i)
      let a := realBounds size radius (re 0) (re 1) (re 2)
      let b := fun e => gridBounds size (size * (radius / 2 : ℕ)) (gr e 0) (gr e 1) (gr e 2)
      ∃ m z : ℤ, IsLeast (Set.range a) m ∧
        IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ b e i} z ∧ (m - 4 * z) / 4 = gap := by
  obtain ⟨m₀, m₁, z₀, slope, lo, hi, ⟨pick, pickLo, pickHi⟩, ⟨achieve, attain⟩, blockage, gap⟩ :=
    eq_terms size (size * (r / 2 : ℕ)) (size * ((r + 4 * steps) / 2 : ℕ))
      (fun i => priceAt r (real i)) (fun i => priceAt (r + 4 * steps : ℕ) (real i))
      (fun e i => priceAt r (grid e i)) (fun e i => priceAt (r + 4 * steps : ℕ) (grid e i)) ok
  classical
  choose block blockLo blockHi using blockage
  refine ⟨(m₀-4 * z₀) / 4, ?_⟩
  intro t ht radius re gr a b
  have posZ : (0 : ℤ) < steps := by exact_mod_cast pos
  have nonneg : (0 : ℤ) ≤ t := Int.natCast_nonneg t
  have leZ : (t : ℤ) ≤ steps := by exact_mod_cast ht
  have shift (line : ℤ × ℤ) (u : ℤ) :
      priceAt ((r : ℤ) + 4 * u) line = priceAt r line + 4 * line.1 * u := by
    simp [priceAt]
    ring
  have alignedReal (i : Fin 4) :
      (steps : ℤ) * a i =
      between steps t
        (realBounds size r (priceAt r (real 0)) (priceAt r (real 1)) (priceAt r (real 2)) i)
        (realBounds size (r + 4 * steps : ℕ) (priceAt (r + 4 * steps : ℕ) (real 0))
          (priceAt (r + 4 * steps : ℕ) (real 1)) (priceAt (r + 4 * steps : ℕ) (real 2)) i) := by
    simp only [a, re, radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, shift]
    exact real_affine _ _ _ _ _ _ _ _ _ _ i
  have alignedGrid (e : Fin 2) (i : Fin 4) :
      (steps : ℤ) * b e i =
      between steps t
        (gridBounds size (size * (r / 2 : ℕ)) (priceAt r (grid e 0))
          (priceAt r (grid e 1)) (priceAt r (grid e 2)) i)
        (gridBounds size (size * ((r + 4 * steps) / 2 : ℕ)) (priceAt (r + 4 * steps : ℕ) (grid e 0))
          (priceAt (r + 4 * steps : ℕ) (grid e 1)) (priceAt (r + 4 * steps : ℕ) (grid e 2)) i) := by
    simp only [b, gr, radius, add_radius, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, shift]
    have cap (u : ℤ) : size * (↑(r / 2) + 2 * u) = size * ↑(r / 2) + 2 * size * u := by ring
    rw [cap, cap]
    exact grid_affine _ _ _ _ _ _ _ _ _ _ i
  obtain ⟨least, value⟩ :=
    real_min_from_endpoints a _ _ m₀ m₁ steps t posZ nonneg leZ alignedReal lo hi pick pickLo pickHi
  refine ⟨a pick, z₀+t * slope, least, ?_, common_floor_gap steps t m₀ m₁ _ z₀ slope posZ gap value⟩
  exact grid_max_from_endpoints b _ _ z₀ slope steps t posZ nonneg leZ alignedGrid achieve block
    (fun i => (attain i).1) (fun i => (attain i).2) blockLo blockHi


private def sides : Fin 3 → Bool × Bool := ![(false, false), (false, true), (true, true)]

private def pairLines (rows : List ℕ) (axis regular layer : ℕ) (i : Fin 3) :
    List (ℤ × ℤ) :=
  (points rows axis (sides i).1 (sides i).2).map (fun ab => slopeIntercept regular ab.1 ab.2 layer)

private def selectedLine (lines : List (ℤ × ℤ)) : ℤ × ℤ :=
  lines.foldl prefer (lines.headD (0, 0))

private theorem commonMinimum_of_nonempty (lines : List (ℤ × ℤ)) (nonempty : lines ≠ [])
    (r s : ℕ) :
    commonMinimum lines r s =
      some (priceAt r (selectedLine lines), priceAt s (selectedLine lines)) := by
  cases lines with
  | nil => exact (nonempty rfl).elim
  | cons a as => rfl

private theorem pairLines_nonempty (rows : List ℕ) (axis regular layer : ℕ) (i : Fin 3)
    (both : ∀ b : Bool, ∃ a ∈ rows, a.testBit axis = b) :
    pairLines rows axis regular layer i ≠ [] := by
  obtain ⟨a, ha, abit⟩ := both (sides i).1
  obtain ⟨b, hb, bbit⟩ := both (sides i).2
  have mem : (a, b) ∈ points rows axis (sides i).1 (sides i).2 := by
    simp only [points, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map]
    exact ⟨a, ⟨ha, abit⟩, b, ⟨hb, bbit⟩, rfl⟩
  have has : slopeIntercept regular a b layer ∈ pairLines rows axis regular layer i :=
    List.mem_map_of_mem mem
  exact fun h => by simp [h] at has

private theorem layers_as_selected (rows : List ℕ) (axis regular r s : ℕ)
    (both : ∀ b : Bool, ∃ a ∈ rows, a.testBit axis = b) :
    let atLayer (layer : ℕ) := List.ofFn fun i : Fin 3 =>
      let pair := selectedLine (pairLines rows axis regular layer i)
      (priceAt r pair, priceAt s pair)
    layers rows r s axis regular = some [atLayer 0, atLayer 1, atLayer 2] := by
  intro atLayer
  have pair_layout (layer : ℕ) :
      [(false, false), (false, true), (true, true)].mapM
        (fun bits => commonMinimum ((points rows axis bits.1 bits.2).map
          fun ab => slopeIntercept regular ab.1 ab.2 layer) r s)
        = some (atLayer layer) := by
    have eq (i : Fin 3) :=
      commonMinimum_of_nonempty _ (pairLines_nonempty rows axis regular layer i both) r s
    have eq₀ := eq 0
    have eq₁ := eq 1
    have eq₂ := eq 2
    simp only [pairLines, sides, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      at eq₀ eq₁ eq₂
    simp [List.mapM_cons, eq₀, eq₁, eq₂, atLayer, List.ofFn_succ, pairLines, sides]
  simp [layers, List.mapM_cons, pair_layout]

private theorem selected_prices_sound (rows : List ℕ) (axis regular layer : ℕ) (i : Fin 3)
    (both : ∀ b : Bool, ∃ a ∈ rows, a.testBit axis = b) (limit : regular < 63)
    (radius : ℕ) (large : 7 ≤ radius) :
    let lines := pairLines rows axis regular layer i
    IsLeast {z : ℤ | ∃ y ∈ lines, z = priceAt radius y} (priceAt radius (selectedLine lines)) := by
  intro lines
  have facts : selectedLine lines ∈ lines ∧ ∀ y ∈ lines, earlier (selectedLine lines) y := by
    have ne : lines ≠ [] := pairLines_nonempty rows axis regular layer i both
    cases eq : lines with
    | nil => exact (ne eq).elim
    | cons x xs =>
      have hx := earlier_fold xs x
      have same : prefer x x = x := by simp [prefer]
      simp only [selectedLine, List.headD_cons, List.foldl_cons, same]
      refine ⟨List.mem_cons.mpr hx.1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx.2.1
      · exact hx.2.2 y hy
  apply minimum_of_selected lines _ facts.1 facts.2 _ radius (by exact_mod_cast large)
  intro y hy
  obtain ⟨⟨a, b⟩, _, rfl⟩ := List.mem_map.mp hy
  exact small_intercept regular a b layer limit

private def progression (rows : List ℕ) (axis exceptional initial steps : ℕ) : Bool :=
  let last := initial + 4 * steps
  let size := pop6 exceptional
  let cap₀ : ℤ := size * (initial / 2)
  let cap₁ : ℤ := size * (last / 2)
  match layers rows initial last axis (63 ^^^ exceptional) with
  | some [real, grid₀, grid₁] =>
    finalCheck steps initial last size cap₀ cap₁ (real.map Prod.fst) (real.map Prod.snd)
      (grid₀.map Prod.fst) (grid₀.map Prod.snd) (grid₁.map Prod.fst) (grid₁.map Prod.snd)
  | _ => false


private theorem progression_sound (rows : List ℕ) (axis exceptional initial steps : ℕ)
    (both : ∀ b : Bool, ∃ a ∈ rows, a.testBit axis = b) (pos : 0 < steps)
    (checked : progression rows axis exceptional initial steps = true) :
    let size : ℤ := pop6 exceptional
    let ordinary := 63 ^^^ exceptional
    let real i := selectedLine (pairLines rows axis ordinary 0 i)
    let grid (e : Fin 2) i := selectedLine (pairLines rows axis ordinary (e.val + 1) i)
    ∃ gap : ℤ, ∀ t : ℕ, t ≤ steps →
      let radius := initial + 4 * t
      let re := fun i => priceAt (radius : ℕ) (real i)
      let gr := fun e i => priceAt (radius : ℕ) (grid e i)
      let a := realBounds size radius (re 0) (re 1) (re 2)
      let b := fun e => gridBounds size (size * (radius / 2 : ℕ)) (gr e 0) (gr e 1) (gr e 2)
      ∃ m z : ℤ, IsLeast (Set.range a) m ∧
        IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ b e i} z ∧ (m - 4 * z) / 4 = gap := by
  intro size ordinary real grid
  have hl := layers_as_selected rows axis ordinary initial (initial + 4 * steps) both
  change layers rows initial (initial + 4 * steps) axis ordinary = _ at hl
  unfold progression at checked
  dsimp only at checked
  dsimp only [ordinary] at hl
  rw [hl] at checked
  have cap (r : ℕ) : ((r : ℤ) / 2) = ↑(r / 2) := by omega
  apply endpoint_gap_constant steps initial size real grid _ pos
  simpa only [List.map_ofFn, ordinary, real, grid, Function.comp_def, cap, size,
    Fin.val_zero, Fin.val_one, Nat.zero_add] using checked

private def bitRows (rows : List ℕ) (i j : Fin 6) : Bool :=
  rows.all fun a => a.testBit i.val == a.testBit j.val

private theorem finite_pattern_exact (rows : List ℕ) (M : Finset (Finset (Fin 6)))
    (complete : M = (rows.map decode).toFinset) (i j : Fin 6) :
    bitRows rows i j = true ↔ mask M i = mask M j := by
  constructor
  · intro same
    ext S
    simp only [mask, mem_filter]
    constructor
    · rintro ⟨hS, hi⟩
      refine ⟨hS, ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (by simpa [complete] using hS)
      have bits : a.testBit i.val = a.testBit j.val :=
        beq_iff_eq.mp (List.all_eq_true.mp same a ha)
      simpa [decode, ← bits] using hi
    · rintro ⟨hS, hj⟩
      refine ⟨hS, ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (by simpa [complete] using hS)
      have bits : a.testBit i.val = a.testBit j.val :=
        beq_iff_eq.mp (List.all_eq_true.mp same a ha)
      simpa [decode, bits] using hj
  · intro same
    apply List.all_eq_true.mpr
    intro a ha
    apply beq_iff_eq.mpr
    have hS : decode a ∈ M := by simp [complete, List.mem_map_of_mem ha]
    have eq := Finset.ext_iff.mp same (decode a)
    simp only [mask, mem_filter, hS, true_and] at eq
    simpa [decode] using eq


private def value (r : ℕ) (x y : Bool) : ℤ := if x && y then r else if !x && !y then -1 else 0

private def ordinaryAxes {k : ℕ} (M : Finset (Finset (Fin k))) (exception : ↥(groups M)) :
    Finset (Fin k) := univ.filter fun i => mask M i ≠ exception.val

private theorem regular_groups_as_axis_sum {k m : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (r : ℕ) (exception : ↥(groups M)) (a b : Fin (m + 1)) :
    (∑ g : {g : ↥(groups M) // g ≠ exception},
      ((axesAt M g.val.val).card : ℤ) * value r (groupMember rows a g.val)
        (groupMember rows b g.val)) =
    ∑ i ∈ ordinaryAxes M exception,
      value r (decide (i ∈ (rows a).val)) (decide (i ∈ (rows b).val)) := by
  classical
  let signed (g : Finset (Finset (Fin k))) : ℤ :=
    value r (decide ((rows a).val ∈ g)) (decide ((rows b).val ∈ g))
  have inGroup (i : Fin k) : mask M i ∈ groups M := mem_image_of_mem _ (mem_univ i)
  have term (i : Fin k) :
      value r (decide (i ∈ (rows a).val)) (decide (i ∈ (rows b).val)) =
      signed (mask M i) := by
    simp [signed, mask, (rows a).property, (rows b).property]
  simp_rw [term]
  have map_in (i : Fin k) (hi : i ∈ ordinaryAxes M exception) :
      mask M i ∈ (groups M).erase exception.val :=
    mem_erase.mpr ⟨(mem_filter.mp hi).2, inGroup i⟩
  rw [← Finset.sum_fiberwise_of_maps_to map_in]
  have fibre (W : Finset (Finset (Fin k))) (hW : W ∈ (groups M).erase exception.val) :
      (ordinaryAxes M exception).filter (fun i => mask M i = W) = axesAt M W := by
    have ne := (mem_erase.mp hW).1
    ext i
    simp only [ordinaryAxes, axesAt, mem_filter, mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨h.symm ▸ ne, h⟩⟩
  have sumPoint (W : Finset (Finset (Fin k))) (hW : W ∈ (groups M).erase exception.val) :
      (∑ i ∈ (ordinaryAxes M exception).filter (fun i => mask M i = W), signed (mask M i)) =
        ((axesAt M W).card : ℤ) * signed W := by
    rw [fibre W hW]
    exact (sum_congr rfl fun i hi =>
      congrArg signed (mem_filter.mp hi).2).trans (by rw [sum_const, nsmul_eq_mul]; rfl)
  rw [show (∑ g : {g : ↥(groups M) // g ≠ exception},
      ((axesAt M g.val.val).card : ℤ) * value r (groupMember rows a g.val)
        (groupMember rows b g.val)) =
      ∑ W ∈ (groups M).erase exception.val, ((axesAt M W).card : ℤ) * signed W by
    let f (W : Finset (Finset (Fin k))) : ℤ := ((axesAt M W).card : ℤ) * signed W
    have h (W : Finset (Finset (Fin k))) :
        W ∈ (groups M).erase exception.val ↔ ∃ g : ↥(groups M),
          ∃ (_ : g ≠ exception), g.val = W := by
      constructor
      · intro h
        exact ⟨⟨W, (mem_erase.mp h).2⟩, fun eq => (mem_erase.mp h).1
          (congrArg Subtype.val eq), rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact mem_erase.mpr ⟨fun eq => hg (Subtype.ext eq), g.property⟩
    let fset := (groups M).erase exception.val
    let embedding : {g : ↥(groups M) // g ≠ exception} ↪ Finset (Finset (Fin k)) :=
      ⟨fun g => g.val.val, fun x y eq => Subtype.ext (Subtype.ext eq)⟩
    have enumerates : Finset.univ.map embedding = fset := by
      ext W
      rw [mem_map, h]
      constructor
      · rintro ⟨g, _, hg⟩
        exact ⟨g.val, g.property, hg⟩
      · rintro ⟨g, hg, eq⟩
        exact ⟨⟨g, hg⟩, mem_univ _, eq⟩
    change _ = ∑ W ∈ fset, f W
    rw [← enumerates, Finset.sum_map]
    rfl]
  exact sum_congr rfl (fun W hW => (sumPoint W hW).symm)

private def axes : List ℕ := List.range 6

private def samePattern (rows : List ℕ) (a b : ℕ) : Bool :=
  rows.all fun row => row.testBit a == row.testBit b

private theorem allBits (i : Fin 6) : (63 : ℕ).testBit i.val = true := by
  fin_cases i <;> decide

private def groupMask (rows : List ℕ) (axis : ℕ) : ℕ :=
  axes.foldl (fun acc i => if samePattern rows axis i then acc ||| (1 <<< i) else acc) 0

private theorem testBit_fold (p : ℕ → Bool) (xs : List ℕ) (acc i : ℕ) :
    (xs.foldl (fun n j => if p j then n ||| (1 <<< j) else n) acc).testBit i =
      (acc.testBit i || xs.any (fun j => p j && (j == i))) := by
  induction xs generalizing acc with
  | nil => simp
  | cons j xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : p j = true
    · simp [h, Nat.shiftLeft_eq, Nat.testBit_two_pow, Bool.or_assoc, beq_eq_decide]
    · simp [h]

private theorem groupMask_bit (rows : List ℕ) (axis : ℕ) (i : Fin 6) :
    (groupMask rows axis).testBit i.val = samePattern rows axis i.val := by
  rw [groupMask, testBit_fold]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true_iff, beq_iff_eq]
  exact ⟨fun ⟨j, _, hp, eq⟩ => eq ▸ hp, fun h => ⟨i.val, List.mem_range.mpr i.isLt, h, rfl⟩⟩

private theorem groupMask_lt (rows : List ℕ) (axis : ℕ) : groupMask rows axis < 64 := by
  apply Nat.lt_pow_two_of_testBit (n := 6)
  intro i hi
  rw [groupMask, testBit_fold]
  simp only [Nat.zero_testBit, Bool.false_or]
  apply List.any_eq_false.mpr
  intro j hj
  have hj' : j < 6 := List.mem_range.mp hj
  have ne : j ≠ i := by omega
  simp [ne]

private theorem ordinaryMask_lt (rows : List ℕ) (axis : Fin 6) :
    (63 ^^^ groupMask rows axis.val) < 63 := by
  let ex := groupMask rows axis.val
  have bound : (63 ^^^ ex) < 2^6 :=
    Nat.xor_lt_two_pow (by decide) (groupMask_lt rows axis.val)
  have hx : ex.testBit axis.val = true := by
    rw [groupMask_bit]
    simp [samePattern]
  have lacks : (63 ^^^ ex).testBit axis.val = false := by
    rw [Nat.testBit_xor, hx, allBits axis]
    rfl
  have has := allBits axis
  have ne : (63 ^^^ ex) ≠ 63 := fun eq => by rw [eq, has] at lacks; contradiction
  change 63 ^^^ ex < 63
  omega

private theorem ordinary_group_masks (rows : List ℕ) (M : Finset (Finset (Fin 6)))
    (full : M = (rows.map decode).toFinset) (axis : Fin 6) (ex : ↥(groups M))
    (pattern : mask M axis = ex.val) :
    decode (groupMask rows axis.val) = axesAt M ex.val ∧
    decode (63 ^^^ groupMask rows axis.val) = ordinaryAxes M ex := by
  have bits (i : Fin 6) : (groupMask rows axis.val).testBit i.val = true ↔ mask M i = ex.val := by
    rw [groupMask_bit, ← pattern]
    exact (finite_pattern_exact rows M full axis i).trans eq_comm
  constructor
  · ext i
    exact (by simpa [decode, axesAt] using bits i)
  · ext i
    simp only [decode, ordinaryAxes, mem_filter, mem_univ, true_and, Nat.testBit_xor, allBits i]
    cases h : (groupMask rows axis.val).testBit i.val <;> simpa [h] using not_congr (bits i)

private theorem member_bit {m : ℕ} (M : Finset (Finset (Fin 6))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (axis : Fin 6) (pattern : mask M axis = ex.val) (j : Fin (m + 1))
    (a : ℕ) (decodes : decode a = (rows j).val) :
    groupMember rows j ex = a.testBit axis.val := by
  unfold groupMember
  rw [← pattern, ← decodes]
  have h : decode a ∈ M := decodes.symm ▸ (rows j).property
  simp only [mask, mem_filter, h, true_and]
  simp [decode]

private theorem regular_axis_formula {m : ℕ}
    (M : Finset (Finset (Fin 6))) (rows : Fin (m + 1) → ↥M)
    (ex : ↥(groups M)) (r : ℕ) (regular a b : Fin 64) (i j : Fin (m + 1))
    (axes_eq : decode regular = ordinaryAxes M ex)
    (ai : decode a = (rows i).val) (bj : decode b = (rows j).val) :
    (∑ g : {g : ↥(groups M) // g ≠ ex},
      ((axesAt M g.val.val).card : ℤ) * value r (groupMember rows i g.val)
        (groupMember rows j g.val)) =
    (pop6 (regular.val &&& a.val &&& b.val) : ℤ) * r -
      (pop6 (regular.val &&& (63 ^^^ (a.val ||| b.val))) : ℤ) := by
  have b₁ : regular.val &&& a.val &&& b.val < 64 := Nat.and_le_right.trans_lt b.isLt
  have b₂ : regular.val &&& (63 ^^^ (a.val ||| b.val)) < 64 :=
    Nat.and_le_left.trans_lt regular.isLt
  have b₃ : regular.val &&& a.val < 64 := Nat.and_le_left.trans_lt regular.isLt
  have b₄ : (63 ^^^ (a.val ||| b.val)) < 64 :=
    Nat.xor_lt_two_pow (n := 6) (by decide) (Nat.or_lt_two_pow a.isLt b.isLt)
  have card₁ : pop6 (regular.val &&& a.val &&& b.val) =
      ((ordinaryAxes M ex ∩ (rows i).val) ∩ (rows j).val).card := by
    rw [pop_six_eq_card ⟨_, b₁⟩, intersection_mask ⟨_, b₃⟩ b, intersection_mask regular a,
      axes_eq, ai, bj]
  have card₂ : pop6 (regular.val &&& (63 ^^^ (a.val ||| b.val))) =
      (ordinaryAxes M ex ∩ ((rows i).val ∪ (rows j).val)ᶜ).card := by
    rw [pop_six_eq_card ⟨_, b₂⟩, intersection_mask regular ⟨_, b₄⟩, complement_union_mask a b,
      axes_eq, ai, bj]
  rw [regular_groups_as_axis_sum M rows r ex i j, card₁, card₂]
  let reg := ordinaryAxes M ex
  have part₁ : (reg ∩ (rows i).val) ∩ (rows j).val =
      reg.filter (fun axis => axis ∈ (rows i).val ∧ axis ∈ (rows j).val) := by
    ext axis
    simp
  have part₂ : reg ∩ ((rows i).val ∪ (rows j).val)ᶜ =
      reg.filter (fun axis => axis ∉ (rows i).val ∧ axis ∉ (rows j).val) := by
    ext axis
    simp
  change _ = (((reg ∩ (rows i).val) ∩ (rows j).val).card : ℤ) * r -
    ((reg ∩ ((rows i).val ∪ (rows j).val)ᶜ).card : ℤ)
  rw [part₁, part₂]
  simp only [Finset.card_eq_sum_ones, Nat.cast_sum, sum_mul, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro axis _
  by_cases ai' : axis ∈ (rows i).val <;> by_cases bj' : axis ∈ (rows j).val <;>
    simp [value, ai', bj']

private theorem real_score (size r l n h m : ℤ)
    (least : IsLeast (Set.range (realBounds size r l n h)) m) :
    min (n : ℝ) (min (l - size : ℝ) (min (h + size * r : ℝ) ((l + h : ℝ) / 2))) =
      (m : ℝ) / 2 := by
  have below (i : Fin 4) : m ≤ realBounds size r l n h i := least.2 ⟨i, rfl⟩
  have p₀ : m ≤ 2 * n := below 0
  have p₁ : m ≤ 2 * (l - size) := below 1
  have p₂ : m ≤ 2 * (h + size * r) := below 2
  have p₃ : m ≤ l + h := below 3
  apply le_antisymm
  · obtain ⟨i, hi⟩ := least.1
    fin_cases i <;> simp [realBounds] at hi
    · subst m
      exact (min_le_left _ _).trans (by push_cast; linarith)
    · subst m
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by push_cast; linarith))
    · subst m
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by push_cast; linarith)))
    · subst m
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (by push_cast; linarith)))
  · apply le_min
    · linarith [show (m : ℝ) ≤ 2 * n by exact_mod_cast p₀]
    · apply le_min
      · linarith [show (m : ℝ) ≤ 2 * (l - size) by exact_mod_cast p₁]
      · apply le_min
        · linarith [show (m : ℝ) ≤ 2 * (h + size * r) by exact_mod_cast p₂]
        · linarith [show (m : ℝ) ≤ l + h by exact_mod_cast p₃]

private def integerScore (size cap l n h : ℤ) : ℤ :=
  min (n / 2) (min ((l - size) / 2) (min ((h + size) / 2 + cap) (((l - size) / 2 + (h + size) / 2) / 2)))

private theorem integer_score_iff (size cap l n h z : ℤ) :
    z ≤ integerScore size cap l n h ↔ ∀ i, 2 * z ≤ gridBounds size cap l n h i := by
  simp [integerScore, gridBounds, Fin.forall_fin_succ]
  omega

private theorem grid_score (size cap : ℤ) (l n h : Fin 2 → ℤ) (z : ℤ)
    (greatest : IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ gridBounds size cap (l e) (n e) (h e) i} z) :
    max (integerScore size cap (l 0) (n 0) (h 0))
        (integerScore size cap (l 1) (n 1) (h 1)) = z := by
  have bound (e : Fin 2) : integerScore size cap (l e) (n e) (h e) ≤ z :=
    greatest.2 ⟨e, (integer_score_iff ..).mp le_rfl⟩
  apply le_antisymm (max_le (bound 0) (bound 1))
  obtain ⟨e, ok⟩ := greatest.1
  have wins := (integer_score_iff ..).mpr ok
  fin_cases e
  · exact wins.trans (le_max_left _ _)
  · exact wins.trans (le_max_right _ _)

private def valid (family : List ℕ) : Bool :=
  let rows := minimalRows family
  axes.all fun axis =>
    if rows.any (fun a => a.testBit axis) && rows.any (fun a => !a.testBit axis) then
      let exceptional := groupMask rows axis
      progression rows axis exceptional 7 59 && progression rows axis exceptional 9 58
    else true


open GroupedRounding.OneExceptionOptima GroupedRounding.SixAxisAbsolutePairOptima
open GroupedRounding.FiniteOddRadiusOnset

set_option maxHeartbeats 1000000 in
private theorem pair_minimum_to_grouped {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (masks : List ℕ) (bounded : ∀ a ∈ masks, a < 64) (full : M = (masks.map decode).toFinset)
    (axis : Fin 6) (ex : ↥(groups M)) (pattern : mask M axis = ex.val)
    (radius layer : ℕ) (i : Fin 3) (both : ∀ b : Bool, ∃ a ∈ masks, a.testBit axis.val = b)
    (large : 7 ≤ radius) :
    let cost (j k : Fin (m + 1)) : ℝ :=
      (if layer = 0 then regularPrice M rows radius ex j k
       else gridPrice M rows radius ex (layer - 1 : ℕ) j k : ℤ)
    let lines := pairLines masks axis.val (63 ^^^ groupMask masks axis.val) layer i
    IsLeast (pairCostsWithBits cost (fun j => groupMember rows j ex) (sides i).1 (sides i).2)
      (priceAt radius (selectedLine lines) : ℝ) := by
  intro cost lines
  let ordinary := 63 ^^^ groupMask masks axis.val
  have ordLt : ordinary < 63 := ordinaryMask_lt masks axis
  have ax := (ordinary_group_masks masks M full axis ex pattern).2
  have prices (a b : ℕ) (ha : a ∈ masks) (hb : b ∈ masks)
      (j k : Fin (m + 1)) (aj : decode a = (rows j).val) (bk : decode b = (rows k).val) :
      cost j k = (priceAt radius (slopeIntercept ordinary a b layer) : ℤ) := by
    let A : Fin 64 := ⟨a, bounded a ha⟩
    let B : Fin 64 := ⟨b, bounded b hb⟩
    have raw := regular_axis_formula M rows ex radius
      ⟨ordinary, ordLt.trans (by decide)⟩ A B j k ax aj bk
    have base : regularPrice M rows radius ex j k =
        (pop6 (ordinary &&& a &&& b) : ℤ) * radius -
          (pop6 (ordinary &&& (63 ^^^ (a ||| b))) : ℤ) := raw
    have cA : pop6 a = (rows j).val.card := (pop_six_eq_card A).trans (congrArg Finset.card aj)
    have cB : pop6 b = (rows k).val.card := (pop_six_eq_card B).trans (congrArg Finset.card bk)
    have parity (n : ℕ) (nonzero : layer ≠ 0) :
        (((n + layer - 1) % 2 : ℕ) : ℤ) = ((n : ℤ) - (layer - 1 : ℕ)) % 2 := by omega
    apply congrArg (fun x : ℤ => (x : ℝ))
    by_cases zero : layer = 0
    · simp only [zero, ↓reduceIte, priceAt, slopeIntercept, sub_zero]
      exact base
    · simp only [zero, ↓reduceIte, gridPrice, priceAt, slopeIntercept, base, parity _ zero, cA, cB]
      ring
  have pick := selected_prices_sound masks axis.val ordinary layer i both ordLt radius large
  have represents (r : ℝ) :
      r ∈ pairCostsWithBits cost (fun j => groupMember rows j ex) (sides i).1 (sides i).2 ↔
        ∃ line ∈ lines, r = (priceAt radius line : ℤ) := by
    constructor
    · rintro ⟨j, k, js, ks, rfl⟩
      have rowmem (j' : Fin (m + 1)) : (rows j').val ∈ (masks.map decode).toFinset :=
        full ▸ (rows j').property
      obtain ⟨a, ha, aj⟩ := List.mem_map.mp (List.mem_toFinset.mp (rowmem j))
      obtain ⟨b, hb, bk⟩ := List.mem_map.mp (List.mem_toFinset.mp (rowmem k))
      have ja := member_bit M rows ex axis pattern j a aj
      have kb := member_bit M rows ex axis pattern k b bk
      have occurs : (a, b) ∈ points masks axis.val (sides i).1 (sides i).2 := by
        simp only [points, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map]
        exact ⟨a, ⟨ha, ja.symm.trans js⟩, b, ⟨hb, kb.symm.trans ks⟩, rfl⟩
      exact ⟨slopeIntercept ordinary a b layer, List.mem_map_of_mem occurs, prices a b ha hb j k aj bk⟩
    · rintro ⟨line, hLine, rfl⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hLine
      simp only [points, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map] at hab
      obtain ⟨a', ⟨ha, abit⟩, b', ⟨hb, bbit⟩, eq⟩ := hab
      cases eq
      have inCover (a : ℕ) (ha : a ∈ masks) : decode a ∈ M := by
        rw [full]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem ha)
      obtain ⟨j, aj⟩ := complete ⟨decode a, inCover a ha⟩
      obtain ⟨k, bk⟩ := complete ⟨decode b, inCover b hb⟩
      have aj' : decode a = (rows j).val := (congrArg Subtype.val aj).symm
      have bk' : decode b = (rows k).val := (congrArg Subtype.val bk).symm
      refine ⟨j, k, (member_bit M rows ex axis pattern j a aj').trans abit,
        (member_bit M rows ex axis pattern k b bk').trans bbit, (prices a b ha hb j k aj' bk').symm⟩
  refine ⟨(represents _).mpr ?_, ?_⟩
  · obtain ⟨chosen, mem, eq⟩ := pick.1
    exact ⟨chosen, mem, congrArg (fun x : ℤ => (x : ℝ)) eq⟩
  · intro p hp
    obtain ⟨line, hL, rfl⟩ := (represents p).mp hp
    have le := pick.2 (show priceAt radius line ∈ _ from ⟨line, hL, rfl⟩)
    exact_mod_cast le

set_option maxHeartbeats 1000000 in
private theorem checked_optima_to_floorGap {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (masks : List ℕ) (bounded : ∀ a ∈ masks, a < 64) (full : M = (masks.map decode).toFinset)
    (axis : Fin 6) (ex : ↥(groups M)) (pattern : mask M axis = ex.val)
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (both : ∀ b : Bool, ∃ a ∈ masks, a.testBit axis.val = b)
    (radius : ℕ) (large : 7 ≤ radius) (odd : radius % 2 = 1) :
    let exceptional := groupMask masks axis.val
    let size : ℤ := pop6 exceptional
    let line layer i := selectedLine (pairLines masks axis.val (63 ^^^ exceptional) layer i)
    let re i := priceAt radius (line 0 i)
    let gr (e : Fin 2) i := priceAt radius (line (e.val + 1) i)
    let a := realBounds size radius (re 0) (re 1) (re 2)
    let b := fun e => gridBounds size (size * (radius / 2 : ℕ)) (gr e 0) (gr e 1) (gr e 2)
    ∀ real grid : ℤ, IsLeast (Set.range a) real →
      IsGreatest {z : ℤ | ∃ e, ∀ i, 2 * z ≤ b e i} grid →
      floorGap M rows radius = (real - 4 * grid) / 4 := by
  intro exceptional size line re gr a b real grid realLeast gridGreatest
  have sizeNat : pop6 exceptional = (axesAt M ex.val).card :=
    (pop_six_eq_card ⟨exceptional, groupMask_lt masks axis.val⟩).trans
      (congrArg Finset.card (ordinary_group_masks masks M full axis ex pattern).1)
  have sizeEq : size = (axesAt M ex.val).card := congrArg (fun n : ℕ => (n : ℤ)) sizeNat
  have capEq : groupCapacity radius ex = size * ((radius / 2 : ℕ) : ℤ) := by
    simp [groupCapacity, sizeEq]
  have cert (layer : ℕ) (side : Fin 3) :=
    pair_minimum_to_grouped M rows complete masks bounded full axis ex pattern radius layer side both large
  have rc₀ := cert 0 0
  have rc₁ := cert 0 1
  have rc₂ := cert 0 2
  obtain ⟨l, n, h, hl, hn, hh, realMax⟩ := root_free_real_optimum M rows radius odd ex regular varies
  have lr : l = (re 0 : ℝ) := hl.unique rc₀
  have nr : n = (re 1 : ℝ) := hn.unique rc₁
  have hr : h = (re 2 : ℝ) := hh.unique rc₂
  have realOpt : sSup (realScores M radius rows) = (real : ℝ) / 2 := by
    rw [realMax.csSup_eq, lr, nr, hr]
    have solution := real_score size radius (re 0) (re 1) (re 2) real realLeast
    simpa only [absoluteClip, sizeEq, Int.cast_natCast] using solution
  obtain ⟨lg, ng, hg, gprices, gridOpt⟩ :=
    root_free_integer_optimum M rows radius odd complete ex regular varies
  have gcert (e : Fin 2) (side : Fin 3) :
      IsLeast (pairCostsWithBits (fun i j => (gridPrice M rows radius ex (e.val : ℤ) i j : ℝ))
        (fun j => groupMember rows j ex) (sides side).1 (sides side).2) (gr e side : ℝ) := by
    simpa only [Nat.add_sub_cancel, Nat.add_one_ne_zero, ↓reduceIte] using cert (e.val + 1) side
  have lg' (e : Fin 2) : lg e = gr e 0 := by exact_mod_cast (gprices e).1.unique (gcert e 0)
  have ng' (e : Fin 2) : ng e = gr e 1 := by exact_mod_cast (gprices e).2.1.unique (gcert e 1)
  have hg' (e : Fin 2) : hg e = gr e 2 := by exact_mod_cast (gprices e).2.2.unique (gcert e 2)
  have eq := grid_score size (size * (radius / 2 : ℕ))
    (fun e => gr e 0) (fun e => gr e 1) (fun e => gr e 2) grid gridGreatest
  rw [floorGap, realOpt, gridOpt]
  dsimp only [Option.getD]
  simp only [lg', ng', hg', ← sizeEq, capEq]
  change ⌊((real : ℝ) / 2 - ((2 * max
    (integerScore size (size * (radius / 2 : ℕ)) (gr 0 0) (gr 0 1) (gr 0 2))
    (integerScore size (size * (radius / 2 : ℕ)) (gr 1 0) (gr 1 1) (gr 1 2)) : ℤ) : ℝ)) / 2⌋ = _
  rw [eq, gap_of_scores]

open GroupedRounding.SortedCoverCutoff

private theorem eligible_cover_comparisons {m : ℕ} (M : Finset (Finset (Fin 6)))
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows)
    (family : List ℕ) (bound : ∀ a ∈ family, a < 64)
    (full : M = ((minimalRows family).map decode).toFinset) (checked : valid family = true)
    (ex : ↥(groups M))
    (regular : ∀ g, g ≠ ex → (changes (groupMember rows) g).card ≤ 2)
    (varies : ∃ i, groupMember rows i ex ≠ groupMember rows 0 ex)
    (radius : ℕ) (lower : 6 ≤ radius) (upper : radius < 32 * 6 + 48) (odd : radius % 2 = 1) :
    floorGap M rows (radius + 4) = floorGap M rows radius := by
  obtain ⟨axis, _, pattern⟩ := Finset.mem_image.mp ex.property
  let masks := minimalRows family
  let exceptional := groupMask masks axis.val
  have bitAt (j : Fin (m + 1)) : ∃ a ∈ masks, a.testBit axis.val = groupMember rows j ex := by
    have h : (rows j).val ∈ (masks.map decode).toFinset := full ▸ (rows j).property
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact ⟨a, ha, (member_bit M rows ex axis pattern j a eq).symm⟩
  obtain ⟨j, diff⟩ := varies
  have both (b : Bool) : ∃ a ∈ masks, a.testBit axis.val = b := by
    by_cases hb : groupMember rows 0 ex = b
    · simpa only [hb] using bitAt 0
    · have yes : groupMember rows j ex = b := by
        revert diff hb
        cases groupMember rows j ex <;> cases groupMember rows 0 ex <;> cases b <;> simp
      simpa only [yes] using bitAt j
  obtain ⟨a, ha, abit⟩ := both true
  obtain ⟨b, hb, bbit⟩ := both false
  have yes : masks.any (fun a => a.testBit axis.val) = true := List.any_eq_true.mpr ⟨a, ha, abit⟩
  have no : masks.any (fun a => !a.testBit axis.val) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [bbit]⟩
  have atAxis := List.all_eq_true.mp checked axis.val (List.mem_range.mpr axis.isLt)
  have checks :
      progression masks axis.val exceptional 7 59 = true ∧
      progression masks axis.val exceptional 9 58 = true := by
    simpa only [masks, exceptional, yes, no, Bool.and_self, ↓reduceIte, Bool.and_eq_true]
      using atAxis
  have band (start steps : ℕ) (atLeast : 7 ≤ start) (startOdd : start % 2 = 1)
      (pos : 0 < steps) (checkedBand : progression masks axis.val exceptional start steps = true) :
      ∃ gap : ℤ, ∀ t : ℕ, t ≤ steps → floorGap M rows (start + 4 * t) = gap := by
    obtain ⟨gap, values⟩ := progression_sound masks axis.val exceptional start steps both pos checkedBand
    refine ⟨gap, fun t ht => ?_⟩
    obtain ⟨real, grid, rleast, igreatest, eql⟩ := values t ht
    have maskBound (a : ℕ) (ha : a ∈ masks) : a < 64 :=
      bound a (List.mem_filter.mp ha).1
    rw [checked_optima_to_floorGap M rows complete masks maskBound full axis ex pattern regular
      ⟨j, diff⟩ both (start + 4 * t) (by omega) (by omega) real grid rleast igreatest]
    exact eql
  by_cases residue : radius % 4 = 3
  · obtain ⟨gap, eq⟩ := band 7 59 (by decide) (by decide) (by decide) checks.1
    let t := (radius - 7) / 4
    have atR : radius = 7 + 4 * t := by dsimp [t]; omega
    have next : radius + 4 = 7 + 4 * (t + 1) := by omega
    rw [next, atR, eq (t + 1) (by omega), eq t (by omega)]
  · obtain ⟨gap, eq⟩ := band 9 58 (by decide) (by decide) (by decide) checks.2
    let t := (radius - 9) / 4
    have atR : radius = 9 + 4 * t := by dsimp [t]; omega
    have next : radius + 4 = 9 + 4 * (t + 1) := by omega
    rw [next, atR, eq (t + 1) (by omega), eq t (by omega)]

private theorem cutoff_of_inventory (certificate : ∀ family ∈ certificateData, valid family = true) :
    PhysicalCutoff 6 6 := by
  apply (cutoff_window_sorted_weights 6 6).mpr
  intro M m rows ex w q anti sorted represents _ _ bij regular varies r lower upper odd
  obtain ⟨family, membership, full⟩ := sorted_cover_in_inventory M w q anti sorted represents
  exact eligible_cover_comparisons M rows bij.surjective family (family_bounded membership) full
    (certificate family membership) ex regular varies r lower upper odd


/-- Combine the checked slices, with an empty remainder proving complete coverage. -/
private theorem all_of_chunks {α : Type} (xs : List α) (valid : α → Bool) (width n : ℕ)
    (tail : xs.drop (width * n) = [])
    (chunks : ∀ i < n, ((xs.drop (width * i)).take width).all valid = true) :
    xs.all valid = true := by
  induction n generalizing xs with
  | zero =>
    have empty : xs = [] := by simpa using tail
    simp [empty]
  | succ n ih =>
    have cut (i : ℕ) : (xs.drop width).drop (width * i) = xs.drop (width * (i + 1)) := by
      rw [List.drop_drop, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have passedTail : (xs.drop width).all valid = true :=
      ih (xs.drop width) (by rwa [cut]) (fun i hi => by
        rw [cut]
        exact chunks (i + 1) (by omega))
    have first : (xs.take width).all valid = true := by simpa using chunks 0 (by omega)
    calc
      xs.all valid = ((xs.take width ++ xs.drop width).all valid) :=
        congrArg (fun ys => ys.all valid) (List.take_append_drop width xs).symm
      _ = true := by rw [List.all_append, first, passedTail]; rfl

/-- A batch has a bounded kernel reduction, independent of the other batches. -/
private def batch (i : ℕ) : Bool :=
  ((certificateData.drop (64 * i)).take 64).all valid

section
set_option maxRecDepth 4096
set_option maxHeartbeats 80000000

private theorem batch_00 : batch 0 = true := by
  decide +kernel

private theorem batch_01 : batch 1 = true := by
  decide +kernel

private theorem batch_02 : batch 2 = true := by
  decide +kernel

private theorem batch_03 : batch 3 = true := by
  decide +kernel

private theorem batch_04 : batch 4 = true := by
  decide +kernel

private theorem batch_05 : batch 5 = true := by
  decide +kernel

private theorem batch_06 : batch 6 = true := by
  decide +kernel

private theorem batch_07 : batch 7 = true := by
  decide +kernel

private theorem batch_08 : batch 8 = true := by
  decide +kernel

private theorem batch_09 : batch 9 = true := by
  decide +kernel

private theorem batch_10 : batch 10 = true := by
  decide +kernel

private theorem batch_11 : batch 11 = true := by
  decide +kernel

private theorem batch_12 : batch 12 = true := by
  decide +kernel

private theorem batch_13 : batch 13 = true := by
  decide +kernel

private theorem batch_14 : batch 14 = true := by
  decide +kernel

private theorem batch_15 : batch 15 = true := by
  decide +kernel

private theorem batch_16 : batch 16 = true := by
  decide +kernel

private theorem batch_17 : batch 17 = true := by
  decide +kernel

private theorem batch_18 : batch 18 = true := by
  decide +kernel

private theorem remainder_empty : certificateData.drop (64 * 19) = [] := by
  decide +kernel

end

private theorem batches_pass (i : Fin 19) : batch i.val = true := by
  fin_cases i
  · exact batch_00
  · exact batch_01
  · exact batch_02
  · exact batch_03
  · exact batch_04
  · exact batch_05
  · exact batch_06
  · exact batch_07
  · exact batch_08
  · exact batch_09
  · exact batch_10
  · exact batch_11
  · exact batch_12
  · exact batch_13
  · exact batch_14
  · exact batch_15
  · exact batch_16
  · exact batch_17
  · exact batch_18

/-- On six bilateral axes, a uniform cutoff of six gives period four under
the one - exception hypotheses, for every exact physical cover. -/
theorem six_axis_cutoff_six : PhysicalCutoff 6 6 := by
  apply cutoff_of_inventory
  have passed := all_of_chunks certificateData valid 64 19 remainder_empty
    (fun i hi => batches_pass ⟨i, hi⟩)
  exact List.all_eq_true.mp passed

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix
