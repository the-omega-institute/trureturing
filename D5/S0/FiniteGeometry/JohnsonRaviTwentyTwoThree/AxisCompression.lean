/- GID: D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/Maximum.result_twentythree; instance=D5/S0/FiniteGeometry/JohnsonRaviTwentyTwoThree/AxisCompression.ideals
   digest: Coordinate compression and simultaneous axial score bounds for cube slices. -/

import D5.S0.FiniteGeometry.JohnsonRaviTwentyOneShiftMaximum

/-! Coordinate compression and simultaneous axial score bounds for cube slices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

local notation "Triple" => ℕ × ℕ × ℕ

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
def heights : List Triple :=
  ((List.range 4).flatMap fun a => (List.range (a+1)).flatMap fun b =>
    (List.range (b+1)).map fun c => (a,b,c))

def below (p q : Triple) : Bool :=
  decide (p.1 ≤ q.1 ∧ p.2.1 ≤ q.2.1 ∧ p.2.2 ≤ q.2.2)

def mass (p : Triple) : ℕ := p.1+p.2.1+p.2.2
private def pairs (n : ℕ) : ℕ := n*(n-1)/2

def scoreAxes (p q r : Triple) : Triple :=
  (mass q + 2*mass r, p.2.1+q.2.1+r.2.1+2*(p.2.2+q.2.2+r.2.2),
    pairs p.1 + pairs p.2.1 + pairs p.2.2 +
    pairs q.1 + pairs q.2.1 + pairs q.2.2 +
    pairs r.1 + pairs r.2.1 + pairs r.2.2)

def sort (v : Triple) : Triple :=
  let a := min v.1 (min v.2.1 v.2.2)
  let c := max v.1 (max v.2.1 v.2.2)
  (a,mass v-a-c,c)

def pareto : ℕ → List Triple
  | 0 | 1 => [(0,0,0)]
  | 2 => [(0,0,1)]
  | 3 => [(0,0,3),(0,1,1)]
  | 4 => [(0,1,3),(0,2,2),(1,1,1)]
  | 5 => [(0,2,4),(0,3,3),(1,1,3),(1,2,2)]
  | 6 => [(0,3,6),(0,4,4),(1,2,4),(1,3,3),(2,2,3)]
  | 7 => [(0,5,6),(1,3,6),(1,4,4),(2,2,5),(2,3,4),(3,3,3)]
  | 8 => [(0,7,7),(1,5,6),(2,3,7),(2,4,6),(3,3,6),(4,4,4)]
  | 9 => [(0,9,9),(1,7,7),(2,5,7),(2,6,6),(3,3,9),(3,4,7),(3,5,6),(4,4,6)]
  | _ => []

private def ideals : List (Triple × Triple × Triple) :=
  heights.flatMap fun p => heights.flatMap fun q => heights.filterMap fun r =>
    if below q p && below r q then some (p,q,r) else none

private theorem checked :
    ideals.all (fun (p,q,r) =>
      let n := mass p + mass q + mass r
      if n ≤ 9 then (pareto n).any (below (sort (scoreAxes p q r))) else true) = true := by
  decide +kernel

theorem ideal_axis_profile (p q r : Triple)
    (hp : p ∈ heights) (hq : q ∈ heights) (hr : r ∈ heights)
    (hpq : below q p = true) (hqr : below r q = true)
    (hn : mass p + mass q + mass r ≤ 9) :
    ∃ v ∈ pareto (mass p + mass q + mass r), below (sort (scoreAxes p q r)) v = true := by
  have hmem : (p,q,r) ∈ ideals := by
    unfold ideals
    apply List.mem_flatMap.mpr
    refine ⟨p,hp, List.mem_flatMap.mpr ⟨q,hq, ?_⟩⟩
    apply List.mem_filterMap.mpr
    exact ⟨r,hr, by simp [hpq,hqr]⟩
  have h := List.all_eq_true.mp checked _ hmem
  simp only [ite_eq_left hn] at h
  exact List.any_eq_true.mp h

def perms (p : Triple) : List Triple :=
  let (a,b,c) := p
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

def plus (p q : Triple) : Triple := (p.1+q.1,p.2.1+q.2.1,p.2.2+q.2.2)

def idealUpper (a b c k : ℕ) : Bool :=
  !( (pareto a).flatMap perms |>.any fun p =>
     (pareto b).flatMap perms |>.any fun q =>
     (pareto c).flatMap perms |>.any fun r =>
       below (k,k,k) (plus p (plus q r)))

theorem equal_six_excluded : idealUpper 0 0 6 3 = true := by decide +kernel

theorem five_axis_pairs :
    ((pareto 5).flatMap perms).all (fun p =>
      ((pareto 5).flatMap perms).all fun q =>
        !below (4,4,4) (plus p q) ||
        (mass p == 6 && mass q == 6 &&
          (decide (p.1 + 4 ≤ q.1 ∨ q.1 + 4 ≤ p.1 ∨
            p.2.1 + 4 ≤ q.2.1 ∨ q.2.1 + 4 ≤ p.2.1 ∨
            p.2.2 + 4 ≤ q.2.2 ∨ q.2.2 + 4 ≤ p.2.2)))) = true := by decide +kernel

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23

open Finset Function
open scoped BigOperators

private abbrev Grid := Fin 3 → F
private abbrev Base (i : Fin 3) := {j : Fin 3 // j ≠ i} → F

private def point (i : Fin 3) (a : Base i) (t : F) : Grid :=
  (Equiv.funSplitAt i F).symm (t, a)

@[simp] private theorem point_same (i : Fin 3) (a : Base i) (t : F) :
    point i a t i = t := by simp [point, Equiv.funSplitAt]

@[simp] private theorem point_other (i : Fin 3) (a : Base i) (t : F) (j : Fin 3)
    (h : j ≠ i) : point i a t j = a ⟨j, h⟩ := by simp [point, Equiv.funSplitAt, h]

@[simp] private theorem point_split (i : Fin 3) (x : Grid) :
    point i (fun j => x j) (x i) = x :=
  (Equiv.funSplitAt i F).symm_apply_apply x

/-- The standard +1 shift in coordinate i, with the others held fixed. -/
private def coordinateAxis (i : Fin 3) : Grid := fun j => if j = i then 1 else 0

private theorem axis_point_same (i : Fin 3) (a : Base i) (t : F) :
    coordinateAxis i + point i a t = point i a (1 + t) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [coordinateAxis]
  · simp [coordinateAxis, h]

private theorem axis_point_other (i j : Fin 3) (h : i ≠ j) (a : Base i) (t : F) :
    coordinateAxis j + point i a t = point i (fun k => coordinateAxis j k + a k) t := by
  funext k
  by_cases hk : k = i
  · subst k
    simp [coordinateAxis, h]
  · simp [hk]

private def sectionAt (i : Fin 3) (X : Finset Grid) (a : Base i) : Finset F :=
  univ.filter fun t => point i a t ∈ X

@[simp] private theorem mem_sectionAt (i : Fin 3) (X : Finset Grid) (a : Base i) (t : F) :
    t ∈ sectionAt i X a ↔ point i a t ∈ X := by simp [sectionAt]

private def interval (n : ℕ) : Finset F := univ.filter fun t => t.val < n

@[simp] private theorem mem_interval (n : ℕ) (t : F) :
    t ∈ interval n ↔ t.val < n := by simp [interval]

private theorem line_facts (L : Finset F) :
    (interval L.card).card = L.card ∧
    shiftCount L 1 = L.card.choose 2 ∧
    (∑ t ∈ interval L.card, t.val) ≤ ∑ t ∈ L, t.val ∧
    (interval L.card ≠ L → (∑ t ∈ interval L.card, t.val) < ∑ t ∈ L, t.val) := by
  revert L
  decide +kernel

/-- Replace each i-line section with its initial interval of the same size. -/
private def compressCoordinate (i : Fin 3) (X : Finset Grid) : Finset Grid :=
  univ.filter fun x => (x i).val < (sectionAt i X fun j => x j).card

@[simp] private theorem sectionAt_compress (i : Fin 3) (X : Finset Grid) (a : Base i) :
    sectionAt i (compressCoordinate i X) a = interval (sectionAt i X a).card := by
  ext t
  have ha : (fun j : {j : Fin 3 // j ≠ i} => point i a t j) = a := by
    funext j
    exact point_other i a t j j.property
  simp [compressCoordinate, ha]

private theorem sum_sections (i : Fin 3) (X : Finset Grid) (f : Grid → ℕ) :
    (∑ x ∈ X, f x) = ∑ a : Base i, ∑ t ∈ sectionAt i X a, f (point i a t) := by
  classical
  conv_lhs => rw [show X = univ.filter (fun x => x ∈ X) by ext; simp]
  simp only [sectionAt, Finset.sum_filter]
  rw [← Equiv.sum_comp (Equiv.funSplitAt i F).symm
    (fun x : Grid => if x ∈ X then f x else 0), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem card_compressCoordinate (i : Fin 3) (X : Finset Grid) :
    (compressCoordinate i X).card = X.card := by
  simp only [card_eq_sum_ones, sum_sections i (compressCoordinate i X), sum_sections i X,
    sectionAt_compress]
  apply sum_congr rfl
  intro a _
  simpa only [← card_eq_sum_ones] using (line_facts (sectionAt i X a)).1

private theorem shiftCount_axis_same (i : Fin 3) (X : Finset Grid) :
    shiftCount X (coordinateAxis i) = ∑ a : Base i, shiftCount (sectionAt i X a) 1 := by
  rw [shiftCount, card_eq_sum_ones, sum_sections i]
  apply sum_congr rfl
  intro a _
  rw [shiftCount, card_eq_sum_ones]
  congr 1
  ext t
  simp [axis_point_same]

private theorem shiftCount_axis_other (i j : Fin 3) (h : i ≠ j) (X : Finset Grid) :
    shiftCount X (coordinateAxis j) =
      ∑ a : Base i, (sectionAt i X a ∩ sectionAt i X (fun k => coordinateAxis j k + a k)).card := by
  rw [shiftCount, card_eq_sum_ones, sum_sections i]
  apply sum_congr rfl
  intro a _
  rw [card_eq_sum_ones]
  congr 1
  ext t
  simp [axis_point_other i j h]

private theorem shiftCount_compressCoordinate_same (i : Fin 3) (X : Finset Grid) :
    shiftCount (compressCoordinate i X) (coordinateAxis i) = shiftCount X (coordinateAxis i) := by
  simp only [shiftCount_axis_same, sectionAt_compress]
  apply sum_congr rfl
  intro a _
  rw [(line_facts (interval (sectionAt i X a).card)).2.1, (line_facts (sectionAt i X a)).1,
    (line_facts (sectionAt i X a)).2.1]

private theorem card_inter_le_interval (L M : Finset F) :
    (L ∩ M).card ≤ (interval L.card ∩ interval M.card).card := by
  rcases le_total L.card M.card with h | h
  · have hsub : interval L.card ⊆ interval M.card := by
      intro x hx
      exact (mem_interval _ _).mpr (((mem_interval _ _).mp hx).trans_le h)
    rw [inter_eq_left.mpr hsub, (line_facts L).1]
    exact card_le_card inter_subset_left
  · have hsub : interval M.card ⊆ interval L.card := by
      intro x hx
      exact (mem_interval _ _).mpr (((mem_interval _ _).mp hx).trans_le h)
    rw [inter_eq_right.mpr hsub, (line_facts M).1]
    exact card_le_card inter_subset_right

private theorem shiftCount_le_compressCoordinate (i j : Fin 3) (X : Finset Grid) :
    shiftCount X (coordinateAxis j) ≤ shiftCount (compressCoordinate i X) (coordinateAxis j) := by
  rcases eq_or_ne i j with rfl | h
  · rw [shiftCount_compressCoordinate_same]
  · simp only [shiftCount_axis_other i j h, sectionAt_compress]
    exact sum_le_sum fun a _ => card_inter_le_interval _ _

/-- A downset in the product of the representative orders 0 < 1 < 2. -/
private def CoordinateIdeal (X : Finset Grid) : Prop :=
  ∀ ⦃x y : Grid⦄, x ∈ X → (∀ i, (y i).val ≤ (x i).val) → y ∈ X

private def coordinateWeight (X : Finset Grid) : ℕ :=
  ∑ x ∈ X, ∑ i : Fin 3, (x i).val

private theorem weight_sum_sections (i : Fin 3) (X : Finset Grid) :
    coordinateWeight X = ∑ a : Base i,
      ((sectionAt i X a).card * (∑ j : {j : Fin 3 // j ≠ i}, (a j).val) +
        ∑ t ∈ sectionAt i X a, t.val) := by
  unfold coordinateWeight
  rw [sum_sections i]
  apply sum_congr rfl
  intro a _
  have hs (t : F) : (∑ j : Fin 3, (point i a t j).val) =
      (∑ j : {j : Fin 3 // j ≠ i}, (a j).val) + t.val := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [point_same, add_left_inj]
    have he : ∀ j : Fin 3, j ∈ univ.erase i ↔ j ≠ i := by simp
    rw [Finset.sum_subtype (univ.erase i) he]
    exact sum_congr rfl fun j _ => by rw [point_other i a t j j.property]
  simp only [hs, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

private theorem weight_compress_lt (i : Fin 3) (X : Finset Grid)
    (h : compressCoordinate i X ≠ X) :
    coordinateWeight (compressCoordinate i X) < coordinateWeight X := by
  rw [weight_sum_sections i, weight_sum_sections i]
  simp only [sectionAt_compress]
  have hex : ∃ a : Base i, interval (sectionAt i X a).card ≠ sectionAt i X a := by
    by_contra! he
    apply h
    ext x
    have hm := Finset.ext_iff.mp (he (fun j => x j)) (x i)
    simpa [compressCoordinate] using hm
  obtain ⟨a, ha⟩ := hex
  refine sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ _, ?_⟩
  · rw [(line_facts (sectionAt i X b)).1]
    exact Nat.add_le_add_left (line_facts (sectionAt i X b)).2.2.1 _
  · rw [(line_facts (sectionAt i X a)).1]
    exact Nat.add_lt_add_left ((line_facts (sectionAt i X a)).2.2.2 ha) _

private theorem ideal_of_all_fixed (X : Finset Grid)
    (h : ∀ i, compressCoordinate i X = X) : CoordinateIdeal X := by
  have hupdate (x : Grid) (hx : x ∈ X) (i : Fin 3) (t : F)
      (ht : t.val ≤ (x i).val) : Function.update x i t ∈ X := by
    have hs : (x i).val < (sectionAt i X fun j => x j).card := by
      have hm : x ∈ compressCoordinate i X := (h i).symm ▸ hx
      simpa [compressCoordinate] using hm
    have he : (fun j : {j : Fin 3 // j ≠ i} => Function.update x i t j) = (fun j : {j : Fin 3 // j ≠ i} => x j) := by
      funext j
      exact Function.update_of_ne j.property t x
    rw [← h i]
    simpa [compressCoordinate, he] using ht.trans_lt hs
  intro x y hx hxy
  have h0 := hupdate x hx 0 (y 0) (hxy 0)
  have h1 := hupdate _ h0 1 (y 1) (by simpa using hxy 1)
  have h2 := hupdate _ h1 2 (y 2) (by simpa using hxy 2)
  have he : Function.update (Function.update (Function.update x 0 (y 0)) 1 (y 1)) 2 (y 2) = y := by
    funext j
    fin_cases j <;> simp
  exact he ▸ h2

/-- Simultaneous axial domination by a coordinatewise order ideal. -/
private theorem exists_coordinateIdeal (X : Finset Grid) :
    ∃ Y : Finset Grid, CoordinateIdeal Y ∧ Y.card = X.card ∧
      ∀ i, shiftCount X (coordinateAxis i) ≤ shiftCount Y (coordinateAxis i) := by
  classical
  induction X using (measure coordinateWeight).wf.induction with
  | h X ih =>
    by_cases h : ∀ i, compressCoordinate i X = X
    · exact ⟨X, ideal_of_all_fixed X h, rfl, fun _ => le_rfl⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨Y, hY, hcard, hs⟩ := ih (compressCoordinate i X) (weight_compress_lt i X hi)
      exact ⟨Y, hY, hcard.trans (card_compressCoordinate i X),
        fun j => (shiftCount_le_compressCoordinate i j X).trans (hs j)⟩

/-- The grid axes transported to the repository's product coordinates. -/
private def cubeCoordinateAxis (i : Fin 3) : Cube := cubeCoordinates (coordinateAxis i)

@[simp] private theorem cubeCoordinateAxis_zero : cubeCoordinateAxis 0 = cubeFirst := by decide +kernel
@[simp] private theorem cubeCoordinateAxis_one : cubeCoordinateAxis 1 = cubeSecond := by decide +kernel
@[simp] private theorem cubeCoordinateAxis_two : cubeCoordinateAxis 2 = cubeThird := by decide +kernel

private theorem shiftCount_cube_map (X : Finset Cube) (i : Fin 3) :
    shiftCount (X.map cubeCoordinates.symm.toAddEquiv.toEquiv.toEmbedding) (coordinateAxis i) =
      shiftCount X (cubeCoordinateAxis i) := by
  simpa [cubeCoordinateAxis] using
    shiftCount_map cubeCoordinates.symm.toAddEquiv X (cubeCoordinateAxis i)

/-- Simultaneous axial domination for the cube type used by the 23-shift reduction. -/
private theorem exists_cube_coordinateIdeal (X : Finset Cube) :
    ∃ Y : Finset Grid, CoordinateIdeal Y ∧ Y.card = X.card ∧
      ∀ i, shiftCount X (cubeCoordinateAxis i) ≤ shiftCount Y (coordinateAxis i) := by
  obtain ⟨Y, hY, hcard, hs⟩ :=
    exists_coordinateIdeal (X.map cubeCoordinates.symm.toAddEquiv.toEquiv.toEmbedding)
  exact ⟨Y, hY, hcard.trans (Finset.card_map _), fun i => shiftCount_cube_map X i ▸ hs i⟩

/-- The three scores in the order cubeFirst, cubeSecond, cubeThird. -/
def cubeAxisProfile (X : Finset Cube) : Triple :=
  (shiftCount X cubeFirst, shiftCount X cubeSecond, shiftCount X cubeThird)

private theorem initial_of_lower (L : Finset F)
    (h : ∀ t u : F, u ∈ L → t.val ≤ u.val → t ∈ L) : L = interval L.card := by
  revert L
  decide +kernel

private theorem interval_sum (L : Finset F) :
    (∑ t ∈ interval L.card, t.val) = L.card.choose 2 := by
  revert L
  decide +kernel

private theorem shiftCount_eq_coordSum (Y : Finset Grid) (hY : CoordinateIdeal Y) (i : Fin 3) :
    shiftCount Y (coordinateAxis i) = ∑ x ∈ Y, (x i).val := by
  rw [shiftCount_axis_same, sum_sections i]
  apply sum_congr rfl
  intro a _
  let L := sectionAt i Y a
  change shiftCount L 1 = ∑ t ∈ L, (point i a t i).val
  have hL : L = interval L.card := initial_of_lower L (by
    intro t u hu htu
    apply (mem_sectionAt i Y a t).mpr
    refine hY ((mem_sectionAt i Y a u).mp hu) fun j => ?_
    by_cases hj : j = i
    · subst j
      simpa only [point_same] using htu
    · simp [hj])
  rw [(line_facts L).2.1]
  simp only [point_same]
  calc
    L.card.choose 2 = ∑ t ∈ interval L.card, t.val := (interval_sum L).symm
    _ = ∑ t ∈ L, t.val := congrArg (fun S : Finset F => ∑ t ∈ S, t.val) hL.symm

private def gridPoint (x y z : F) : Grid := cubeCoordinates.symm ((x, y), z)

@[simp] private theorem gridPoint_zero (x y z : F) : gridPoint x y z 0 = x := rfl
@[simp] private theorem gridPoint_one (x y z : F) : gridPoint x y z 1 = y := rfl
@[simp] private theorem gridPoint_two (x y z : F) : gridPoint x y z 2 = z := rfl

private def column (Y : Finset Grid) (x y : F) : Finset F :=
  univ.filter fun z => gridPoint x y z ∈ Y

private def heightAt (Y : Finset Grid) (x y : F) : ℕ := (column Y x y).card

private def heightRow (Y : Finset Grid) (x : F) : Triple :=
  (heightAt Y x 0, heightAt Y x 1, heightAt Y x 2)

private theorem column_subset (Y : Finset Grid) (hY : CoordinateIdeal Y)
    {x y a b : F} (hx : x.val ≤ a.val) (hy : y.val ≤ b.val) :
    column Y a b ⊆ column Y x y := by
  intro z hz
  simp only [column, mem_filter, mem_univ, true_and] at hz ⊢
  apply hY hz
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact le_rfl

private theorem heightAt_mono (Y : Finset Grid) (hY : CoordinateIdeal Y)
    {x y a b : F} (hx : x.val ≤ a.val) (hy : y.val ≤ b.val) :
    heightAt Y a b ≤ heightAt Y x y :=
  card_le_card (column_subset Y hY hx hy)

private theorem heightAt_le_three (Y : Finset Grid) (x y : F) : heightAt Y x y ≤ 3 := by
  simpa [heightAt, ZMod.card] using (column Y x y).card_le_univ

private theorem mem_heights_of_le (a b c : ℕ) (ha : a ≤ 3) (hb : b ≤ a) (hc : c ≤ b) :
    (a, b, c) ∈ heights := by
  unfold heights
  exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨b, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩⟩⟩

private theorem heightRow_mem (Y : Finset Grid) (hY : CoordinateIdeal Y) (x : F) :
    heightRow Y x ∈ heights := by
  apply mem_heights_of_le _ _ _ (heightAt_le_three Y x 0)
  · exact heightAt_mono Y hY le_rfl (by decide : (0 : F).val ≤ (1 : F).val)
  · exact heightAt_mono Y hY le_rfl (by decide : (1 : F).val ≤ (2 : F).val)

private theorem heightRow_below (Y : Finset Grid) (hY : CoordinateIdeal Y)
    {x a : F} (h : x.val ≤ a.val) : below (heightRow Y a) (heightRow Y x) = true := by
  exact decide_eq_true ⟨heightAt_mono Y hY h le_rfl,
    heightAt_mono Y hY h le_rfl, heightAt_mono Y hY h le_rfl⟩

private theorem column_val_sum (Y : Finset Grid) (hY : CoordinateIdeal Y) (x y : F) :
    (∑ z ∈ column Y x y, z.val) = pairs (heightAt Y x y) := by
  let L := column Y x y
  change (∑ z ∈ L, z.val) = pairs L.card
  have hL : L = interval L.card := initial_of_lower L (by
    intro t u hu htu
    change u ∈ column Y x y at hu
    change t ∈ column Y x y
    simp only [column, mem_filter, mem_univ, true_and] at hu ⊢
    refine hY hu fun i => ?_
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact htu)
  change (∑ z ∈ L, z.val) = L.card * (L.card - 1) / 2
  calc
    (∑ z ∈ L, z.val) = ∑ z ∈ interval L.card, z.val :=
      congrArg (fun S : Finset F => ∑ z ∈ S, z.val) hL
    _ = _ := (interval_sum L).trans (Nat.choose_two_right _)

private theorem sum_columns (Y : Finset Grid) (f : Grid → ℕ) :
    (∑ v ∈ Y, f v) = ∑ x : F, ∑ y : F, ∑ z ∈ column Y x y, f (gridPoint x y z) := by
  classical
  conv_lhs => rw [show Y = univ.filter (fun v => v ∈ Y) by ext; simp]
  simp only [column, Finset.sum_filter]
  rw [← Equiv.sum_comp cubeCoordinates.symm.toEquiv
    (fun v : Grid => if v ∈ Y then f v else 0)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

private theorem mass_heightRows (Y : Finset Grid) :
    mass (heightRow Y 0) + mass (heightRow Y 1) + mass (heightRow Y 2) = Y.card := by
  rw [card_eq_sum_ones, sum_columns]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, ternary_sum, heightRow, mass, heightAt]

private theorem score_heightRows (Y : Finset Grid) (hY : CoordinateIdeal Y) :
    scoreAxes (heightRow Y 0) (heightRow Y 1) (heightRow Y 2) =
      (shiftCount Y (coordinateAxis 0), shiftCount Y (coordinateAxis 1),
        shiftCount Y (coordinateAxis 2)) := by
  have h0 : shiftCount Y (coordinateAxis 0) =
      mass (heightRow Y 1) + 2 * mass (heightRow Y 2) := by
    rw [shiftCount_eq_coordSum _ hY, sum_columns]
    simp only [gridPoint_zero, sum_const, nsmul_eq_mul, Nat.cast_id, ternary_sum, heightRow,
      mass, heightAt]
    change (_ * 0 + _ * 0 + _ * 0) + (_ * 1 + _ * 1 + _ * 1) +
      (_ * 2 + _ * 2 + _ * 2) = _
    omega
  have h1 : shiftCount Y (coordinateAxis 1) =
      (heightRow Y 0).2.1 + (heightRow Y 1).2.1 + (heightRow Y 2).2.1 +
        2 * ((heightRow Y 0).2.2 + (heightRow Y 1).2.2 + (heightRow Y 2).2.2) := by
    rw [shiftCount_eq_coordSum _ hY, sum_columns]
    simp only [gridPoint_one, sum_const, nsmul_eq_mul, Nat.cast_id, ternary_sum, heightRow,
      heightAt]
    change (_ * 0 + _ * 1 + _ * 2) + (_ * 0 + _ * 1 + _ * 2) +
      (_ * 0 + _ * 1 + _ * 2) = _
    omega
  have h2 : shiftCount Y (coordinateAxis 2) =
      pairs (heightRow Y 0).1 + pairs (heightRow Y 0).2.1 + pairs (heightRow Y 0).2.2 +
      pairs (heightRow Y 1).1 + pairs (heightRow Y 1).2.1 + pairs (heightRow Y 1).2.2 +
      pairs (heightRow Y 2).1 + pairs (heightRow Y 2).2.1 + pairs (heightRow Y 2).2.2 := by
    rw [shiftCount_eq_coordSum _ hY, sum_columns]
    simp only [gridPoint_two, column_val_sum Y hY, ternary_sum, heightRow]
    omega
  rw [h0, h1, h2]
  rfl

/-- The height encoding consumes an arbitrary slice through coordinate compression. -/
theorem exists_axis_profile_inputs (X : Finset Cube) :
    ∃ p q r : Triple, p ∈ heights ∧ q ∈ heights ∧ r ∈ heights ∧
      below q p = true ∧ below r q = true ∧ mass p + mass q + mass r = X.card ∧
      below (cubeAxisProfile X) (scoreAxes p q r) = true := by
  obtain ⟨Y, hY, hcard, h⟩ := exists_cube_coordinateIdeal X
  refine ⟨heightRow Y 0, heightRow Y 1, heightRow Y 2, heightRow_mem Y hY 0,
    heightRow_mem Y hY 1, heightRow_mem Y hY 2,
    heightRow_below Y hY (by decide : (0 : F).val ≤ (1 : F).val),
    heightRow_below Y hY (by decide : (1 : F).val ≤ (2 : F).val),
    (mass_heightRows Y).trans hcard, ?_⟩
  rw [score_heightRows Y hY]
  have h0 : shiftCount X cubeFirst ≤ shiftCount Y (coordinateAxis 0) := by simpa using h 0
  have h1 : shiftCount X cubeSecond ≤ shiftCount Y (coordinateAxis 1) := by simpa using h 1
  have h2 : shiftCount X cubeThird ≤ shiftCount Y (coordinateAxis 2) := by simpa using h 2
  exact decide_eq_true ⟨h0, h1, h2⟩

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.Transverse23
