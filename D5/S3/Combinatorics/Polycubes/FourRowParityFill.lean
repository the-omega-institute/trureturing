/- GID: D5/S3/Combinatorics/Polycubes/FourRowParityFill
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/FourRowParityFill
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A sharp two-unit rounding bound for four covering rows. -/
import D5.S3.Combinatorics.Polycubes.MembershipParityFill

/-! Omega original. A four-row optimum admits a common parity rounding with loss at most two. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.FourRowParityFill

open Finset Set
open D5.S3.Combinatorics.Polycubes.ParityScoreRounding
open D5.S3.Combinatorics.Polycubes.MembershipParityFill

private abbrev Triple := Bool × Bool × Bool

private def tripleChange (p : Triple) (x y z : ℝ) : ℝ :=
  (if p.1 then x else -x) + (if p.2.1 then y else -y) + (if p.2.2 then z else -z)

private def cornerChange (a b c : ℝ) (choice p : Triple) : ℝ :=
  tripleChange p (roundingError a choice.1) (roundingError b choice.2.1) (roundingError c choice.2.2)

private def nearestAndSingle : Finset Triple :=
  {(false,false,false), (true,false,false), (false,true,false), (false,false,true)}

private theorem missing_near_corner (a b c : ℝ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hs : 2 < a+b+c)
    (missing p : Triple) (hm : missing ∈ nearestAndSingle) (hne : p ≠ missing) :
    -2 ≤ cornerChange a b c missing p := by
  rcases missing with ⟨m₁,m₂,m₃⟩
  rcases p with ⟨p₁,p₂,p₃⟩
  cases m₁ <;> cases m₂ <;> cases m₃ <;>
    cases p₁ <;> cases p₂ <;> cases p₃ <;>
    simp [cornerChange, tripleChange, roundingError, nearestAndSingle] at hm hne ⊢ <;> linarith

private theorem two_flips (a b c : ℝ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hs : 2 < a+b+c)
    (p : Triple) (hp : p ∈ nearestAndSingle) :
    -2 ≤ cornerChange a b c (true,true,false) p := by
  rcases p with ⟨p,q,r⟩
  cases p <;> cases q <;> cases r <;>
    simp [cornerChange, tripleChange, roundingError, nearestAndSingle] at hp ⊢ <;> linarith

/-- If the nearest corner costs more than two, only its sign triple and the
three single-flip triples need to be tested. When all four occur, flipping
the first two coordinates avoids all four of these worst triples. -/
private theorem large_error_corner (R : Finset Triple) (hR : R.card ≤ 4)
    (a b c : ℝ)
    (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) (hc₁ : c ≤ 1) (hs : 2 < a+b+c) :
    ∃ choice : Triple, ∀ p ∈ R, -2 ≤ cornerChange a b c choice p := by
  by_cases hcover : nearestAndSingle ⊆ R
  · have heq : R = nearestAndSingle :=
      (eq_of_subset_of_card_le hcover (hR.trans_eq (by decide : 4 = nearestAndSingle.card))).symm
    exact ⟨(true,true,false), fun p hp => two_flips a b c ha₁ hb₁ hc₁ hs p (heq ▸ hp)⟩
  · have hex : ∃ m ∈ nearestAndSingle, m ∉ R := by
      by_contra! hall
      exact hcover hall
    obtain ⟨missing, hm, hmiss⟩ := hex
    refine ⟨missing, fun p hp => missing_near_corner a b c ha₁ hb₁ hc₁ hs missing p hm ?_⟩
    rintro rfl
    exact hmiss hp


variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- One common choice of the neighboring parity points controls all four rows. -/
private theorem round_vertex (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hκ : Fintype.card κ ≤ 4)
    (hp : ∀ i, (u i - l i) % 2 = 0) (ha : ∀ j i, a j i = 1 ∨ a j i = -1)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ) :
    ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
      ∀ j, x none - ((min (univ.filter (fun i => l i < u i)).card 2 : ℕ) : ℝ) ≤
        c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  obtain ⟨hbox,hscore⟩ := (mem_extremePoints_iff_left.mp hx).1
  choose z d e hd he he' hzlo hzhi hzpar hn hf using
    (fun i => neighboring_parity_points (l i) (u i) (hp i)
      (x (some i)) (hbox i).1 (hbox i).2)
  let I := univ.filter (fun i => 0 < e i)
  have hIc : I.card ≤ 3 := by
    have hv := vertex_interior_card (fun i => l i) (fun i => u i) a c x hx
    have hc : I.card ≤ Fintype.card (interiorAxes (fun i => l i) (fun i => u i) x) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_le_of_injective (fun i : I => ⟨i.val, ?_⟩)
        (fun i j h => Subtype.ext (show i.val = j.val from congrArg (fun k => k.val) h))
      have hi := (mem_filter.mp i.property).2
      obtain ⟨hl,hu,_,hother⟩ := hf i hi
      have hlo : (l i.val : ℝ) ≤ z i.val := by exact_mod_cast hzlo i.val
      have hhi : (z i.val : ℝ) ≤ u i.val := by exact_mod_cast hzhi i.val
      have hlo' : (l i.val : ℝ) ≤ (z i.val - 2*d i.val : ℤ) := by exact_mod_cast hl
      have hhi' : ((z i.val - 2*d i.val : ℤ) : ℝ) ≤ u i.val := by exact_mod_cast hu
      change (l i.val : ℝ) < x (some i.val) ∧ x (some i.val) < u i.val
      have hnear := hn i.val
      rcases hd i.val with h | h <;> rw [h] at hnear hother hlo' hhi' <;>
        push_cast at hlo' hhi' <;>
        norm_num at hnear hother hlo' hhi' <;> constructor <;> linarith [he' i.val]
    omega
  let sign (j : κ) (i : ι) := reorient (d i) (decide (a j i = 1))
  have hrow (j : κ) (i : ι) (v : ℤ) (g : ℝ) (hv : (v : ℝ) - x (some i) = d i * g) :
      a j i * (v : ℝ) - a j i * x (some i) = if sign j i then g else -g := by
    rw [← mul_sub, hv]
    have h := orient_change (d i) (hd i) (decide (a j i = 1)) g
    rcases ha j i with h₁|h₁ <;> norm_num [sign,h₁] at h ⊢ <;> exact h
  have hzero (i : ι) (hi : i ∉ I) : e i = 0 := by
    simp only [I, mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact le_antisymm hi (he i)
  have hsum (g : ι → ℝ) (hg : ∀ i, i ∉ I → g i = 0) :
      ∑ i, g i = ∑ i ∈ I, g i := by
    exact (sum_subset (subset_univ I) (fun i _ hi => hg i hi)).symm
  have hActive : I ⊆ univ.filter (fun i => l i < u i) := by
    intro i hi
    have hpos : 0 < e i := (mem_filter.mp hi).2
    obtain ⟨hl, hu, _, _⟩ := hf i hpos
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hzlo' := hzlo i
    have hzhi' := hzhi i
    rcases hd i with h | h <;> rw [h] at hl hu <;> omega
  have hsumActive : ∑ i ∈ I, e i ≤ ((univ.filter (fun i => l i < u i)).card : ℝ) := by
    calc
      _ ≤ (I.card : ℝ) := by simpa using (sum_le_sum (s := I) (fun i _ => he' i))
      _ ≤ _ := by exact_mod_cast (Finset.card_le_card hActive)
  by_cases hnear : ∑ i ∈ I, e i ≤ 2
  · refine ⟨z, fun i => ⟨hzlo i,hzhi i,hzpar i⟩, fun j => ?_⟩
    have hchange : -(∑ i ∈ I, e i) ≤
        ∑ i, (a j i * (z i : ℝ) - a j i * x (some i)) := by
      rw [← hsum e hzero, ← sum_neg_distrib]
      apply sum_le_sum
      intro i _
      rw [hrow j i _ _ (hn i)]
      split <;> linarith [he i]
    rw [sum_sub_distrib] at hchange
    have hbound : ∑ i ∈ I, e i ≤ ((min (univ.filter (fun i => l i < u i)).card 2 : ℕ) : ℝ) := by
      push_cast
      exact le_min hsumActive hnear
    linarith only [hchange,hbound,hscore j]
  have hLoss : min (univ.filter (fun i => l i < u i)).card 2 = 2 := by
    apply min_eq_right
    have hTwo : (2 : ℝ) ≤ ((univ.filter (fun i => l i < u i)).card : ℝ) :=
      (lt_of_not_ge hnear).le.trans hsumActive
    exact_mod_cast hTwo
  rw [hLoss, Nat.cast_ofNat]
  have ht : I.card = 3 := by
    have hb : ∑ i ∈ I, e i ≤ (I.card : ℝ) := by
      simpa using (sum_le_sum (s := I) (fun i _ => he' i))
    have hl : 2 < I.card := by exact_mod_cast (lt_of_not_ge hnear).trans_le hb
    omega
  obtain ⟨i₁,i₂,i₃,h12,h13,h23,hI⟩ := card_eq_three.mp ht
  have hthree (g : ι → ℝ) : ∑ i ∈ I, g i = g i₁ + g i₂ + g i₃ := by
    rw [hI, sum_insert (by simp [h12,h13]), sum_insert (by simp [h23]),
      sum_singleton, add_assoc]
  rw [hthree] at hnear
  let row (j : κ) := (sign j i₁, sign j i₂, sign j i₃)
  let rows := Finset.univ.image row
  have hRows : rows.card ≤ 4 := card_image_le.trans (by simpa using hκ)
  obtain ⟨flip,hflip⟩ := large_error_corner rows hRows (e i₁) (e i₂) (e i₃)
    (he' i₁) (he' i₂) (he' i₃) (lt_of_not_ge hnear)
  let pick (i : ι) := if i = i₁ then flip.1 else if i = i₂ then flip.2.1
    else if i = i₃ then flip.2.2 else false
  let v (i : ι) := if pick i then z i - 2 * d i else z i
  have hv (i : ι) : parityOK (l i) (u i) (v i) ∧
      (v i : ℝ) - x (some i) = d i * roundingError (e i) (pick i) := by
    cases hpick : pick i
    · exact ⟨by simpa [v,parityOK,hpick] using And.intro (hzlo i) (And.intro (hzhi i) (hzpar i)),
        by simpa [v,roundingError,hpick] using hn i⟩
    · have hi : i ∈ I := by
        by_contra h
        simp [hI] at h
        simp [pick,h.1,h.2.1,h.2.2] at hpick
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hf i (mem_filter.mp hi).2
      exact ⟨by simpa [v,parityOK,hpick] using And.intro h₁ (And.intro h₂ h₃),
        by simpa [v,roundingError,hpick] using h₄⟩
  refine ⟨v,fun i => (hv i).1,fun j => ?_⟩
  let changeAt (i : ι) := a j i * (v i : ℝ) - a j i * x (some i)
  have hchange : -2 ≤ ∑ i, changeAt i := by
    rw [hsum changeAt, hthree]
    · have hb := hflip (row j) (mem_image_of_mem _ (Finset.mem_univ j))
      dsimp only [changeAt]
      rw [hrow j i₁ _ _ (hv i₁).2, hrow j i₂ _ _ (hv i₂).2, hrow j i₃ _ _ (hv i₃).2]
      simpa [cornerChange, tripleChange, row, pick, h12.symm, h13.symm, h23.symm] using hb
    · intro i hi
      dsimp only [changeAt]
      rw [hrow j i _ _ (hv i).2, hzero i hi]
      simp [hI] at hi
      simp [roundingError,pick,hi.1,hi.2.1,hi.2.2]
  dsimp only [changeAt] at hchange
  rw [sum_sub_distrib] at hchange
  linarith only [hchange,hscore j]

/-- At an extreme optimum of up to four signed affine rows, the common parity
rounding loses at most two for four rows, one for two or three rows, and zero
for one row. The number of nondegenerate intervals also bounds the loss. -/
private theorem signed_rows [Nonempty κ]
    (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hκ : Fintype.card κ ≤ 4)
    (hlu : ∀ i, l i ≤ u i) (hp : ∀ i, (u i - l i) % 2 = 0)
    (ha : ∀ j i, a j i = 1 ∨ a j i = -1) :
    let m := Fintype.card κ
    let cap := if m = 4 then 2 else if m = 3 then 1 else m - 1
    let loss := min (univ.filter (fun i => l i < u i)).card cap
    ∃ x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
        ∀ j, x none - (loss : ℝ) ≤ c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  intro m cap loss
  obtain ⟨y,hy,hopt,w,hw,hrows⟩ := signed_parity_approximation l u a c hlu hp ha
  obtain ⟨x,hx,hmax⟩ := best_score_vertex _ _ a c ⟨y,hy⟩
  refine ⟨x,hx,hmax,?_⟩
  let n := (univ.filter (fun i => l i < u i)).card
  obtain ⟨z,hz,hzrows⟩ := round_vertex l u a c hκ hp ha x hx
  by_cases hcap : min n 2 ≤ loss
  · refine ⟨z,hz,fun j => ?_⟩
    have hcast : ((min n 2 : ℕ) : ℝ) ≤ (loss : ℝ) := by exact_mod_cast hcap
    linarith [hzrows j]
  · have hfour : m ≠ 4 := by
      intro h
      exact hcap (by simp [loss,n,cap,h])
    have hn : cap ≤ n := by
      by_contra! h
      exact hcap (by simp [loss,n,min_eq_left h.le])
    have hLoss : loss = (if m = 3 then 1 else m - 1) := by simp [loss,cap,hfour,min_eq_right hn,n]
    have hle : min (Fintype.card ι) (if m = 3 then 1 else m - 1) ≤ loss :=
      (min_le_right _ _).trans hLoss.ge
    have hcast : ((min (Fintype.card ι) (if m = 3 then 1 else m - 1) : ℕ) : ℝ) ≤
        (loss : ℝ) := by exact_mod_cast hle
    have heq : x none = y none := le_antisymm (hopt x (mem_extremePoints_iff_left.mp hx).1) (hmax y hy)
    refine ⟨w,hw,fun j => ?_⟩
    rw [heq]
    linarith [hrows j]

private theorem single_row [Nonempty κ] (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hκ : Fintype.card κ = 1) (hlu : ∀ i, l i ≤ u i) (hp : ∀ i, (u i - l i) % 2 = 0) :
    ∃ x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
        (∀ i, (z i : ℝ) = x (some i)) ∧
        ∀ j, x none ≤ c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  let b (j : κ) := c j + ∑ i, a j i * (l i : ℝ)
  let f : Option ι → ℝ := fun i =>
    i.elim ((Finset.univ.image b).min' (Finset.univ_nonempty.image b)) (fun i => l i)
  have hf : f ∈ boundedScore (fun i => l i) (fun i => u i) a c :=
    ⟨fun i => ⟨le_rfl, by change (l i : ℝ) ≤ (u i : ℝ); exact_mod_cast hlu i⟩,
      fun j => min'_le _ _ (mem_image_of_mem b (mem_univ j))⟩
  obtain ⟨x,hx,hmax⟩ := best_score_vertex _ _ a c ⟨f,hf⟩
  have hcard := vertex_interior_card (fun i => l i) (fun i => u i) a c x hx
  have hzero : Fintype.card (interiorAxes (fun i => l i) (fun i => u i) x) = 0 := by omega
  have hempty := Fintype.card_eq_zero_iff.mp hzero
  obtain ⟨hbox,hrow⟩ := (mem_extremePoints_iff_left.mp hx).1
  have hpoint (i : ι) : ∃ z : ℤ, parityOK (l i) (u i) z ∧ (z : ℝ) = x (some i) := by
    rcases eq_or_lt_of_le (hbox i).1 with he | hlt
    · exact ⟨l i, ⟨le_rfl, hlu i, by simp⟩, he⟩
    · have hn : ¬ x (some i) < (u i : ℝ) := fun hh => hempty.false ⟨i,hlt,hh⟩
      exact ⟨u i, ⟨hlu i, le_rfl, hp i⟩, le_antisymm (le_of_not_gt hn) (hbox i).2⟩
  choose z hz using hpoint
  exact ⟨x,hx,hmax,z,fun i => (hz i).1, fun i => (hz i).2,
    fun j => by simpa only [(fun i => (hz i).2)] using hrow j⟩

/-- Coefficients on fixed coordinates contribute only to the row offsets.
A single row admits exact rounding for arbitrary real coefficients. -/
theorem four_row_parity_approximation [Nonempty κ]
    (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hκ : Fintype.card κ ≤ 4) (hlu : ∀ i, l i ≤ u i)
    (hp : ∀ i, (u i - l i) % 2 = 0)
    (ha : 1 < Fintype.card κ → ∀ j i, l i < u i → a j i = 1 ∨ a j i = -1) :
    let m := Fintype.card κ
    let cap := if m = 4 then 2 else if m = 3 then 1 else m - 1
    let loss := min (univ.filter (fun i => l i < u i)).card cap
    ∃ x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
        (Fintype.card κ = 1 → ∀ i, (z i : ℝ) = x (some i)) ∧
        ∀ j, x none - (loss : ℝ) ≤ c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  intro m cap loss
  by_cases hOne : Fintype.card κ = 1
  · obtain ⟨x,hx,hmax,z,hz,he,hrow⟩ := single_row l u a c hOne hlu hp
    refine ⟨x,hx,hmax,z,hz,fun _ => he,fun j => ?_⟩
    simpa [loss, cap, m, hOne] using hrow j
  have hMany : 1 < Fintype.card κ := by have := Fintype.card_pos (α := κ); omega
  let aa (j : κ) (i : ι) := if l i = u i then 1 else a j i
  let cc (j : κ) := c j + ∑ i, (a j i - aa j i) * (l i : ℝ)
  have haa (j : κ) (i : ι) : aa j i = 1 ∨ aa j i = -1 := by
    by_cases he : l i = u i
    · exact Or.inl (by simp [aa, he])
    · simpa [aa, he] using ha hMany j i (lt_of_le_of_ne (hlu i) he)
  have heq (v : ι → ℝ) (hv : ∀ i, v i ∈ Icc (l i : ℝ) (u i : ℝ)) (j : κ) :
      cc j + ∑ i, aa j i * v i = c j + ∑ i, a j i * v i := by
    dsimp only [cc]
    rw [add_assoc, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases he : l i = u i
    · have hle := (hv i).2
      rw [← he] at hle
      rw [le_antisymm hle (hv i).1]
      ring
    · simp [aa, he]
  have hbox : boundedScore (fun i => l i) (fun i => u i) aa cc =
      boundedScore (fun i => l i) (fun i => u i) a c := by
    ext x
    change ((∀ i, x (some i) ∈ Icc (l i : ℝ) (u i : ℝ)) ∧ _) ↔
      ((∀ i, x (some i) ∈ Icc (l i : ℝ) (u i : ℝ)) ∧ _)
    refine and_congr_right fun hx => ?_
    exact forall_congr' fun j => by rw [heq (fun i => x (some i)) hx j]
  obtain ⟨x, hx, hmax, z, hz, hr⟩ := signed_rows l u aa cc hκ hlu hp haa
  rw [hbox] at hx hmax
  refine ⟨x, hx, hmax, z, hz, fun h => (hOne h).elim, ?_⟩
  intro j
  have hzr (i : ι) : (z i : ℝ) ∈ Icc (l i : ℝ) (u i : ℝ) :=
    ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2.1⟩
  simpa only [heq (fun i => (z i : ℝ)) hzr j] using hr j


open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

private theorem redundant_row [DecidableEq κ]
    (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hlu : ∀ i, l i ≤ u i) (hp : ∀ i, (u i - l i) % 2 = 0)
    (ha : ∀ j i, l i < u i → a j i = 1 ∨ a j i = -1)
    (j k : κ) (hjk : j ≠ k) (hc : Fintype.card {s : κ // s ≠ k} ≤ 3)
    (hdom : ∀ v : ι → ℝ, (∀ i, v i ∈ Icc (l i : ℝ) (u i : ℝ)) →
      c j + ∑ i, a j i * v i ≤ c k + ∑ i, a k i * v i) :
    ∃ x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
        ∀ s, x none - (min (univ.filter (fun i => l i < u i)).card 1 : ℕ) ≤
          c s + ∑ i, a s i * (z i : ℝ) := by
  classical
  let J := {s : κ // s ≠ k}
  let aa (s : J) := a s.val
  let cc (s : J) := c s.val
  let _ : Nonempty J := ⟨⟨j,hjk⟩⟩
  have heq : boundedScore (fun i => l i) (fun i => u i) aa cc =
      boundedScore (fun i => l i) (fun i => u i) a c := by
    ext x
    change ((∀ i, x (some i) ∈ Icc (l i : ℝ) (u i : ℝ)) ∧ _) ↔
      ((∀ i, x (some i) ∈ Icc (l i : ℝ) (u i : ℝ)) ∧ _)
    refine and_congr_right fun hbox => ⟨fun hr s => ?_, fun hr s => hr s.val⟩
    by_cases h : s = k
    · subst s
      exact (hr ⟨j,hjk⟩).trans (hdom _ hbox)
    · exact hr ⟨s,h⟩
  obtain ⟨x,hx,hmax,z,hz,_,hr⟩ := four_row_parity_approximation l u aa cc
    (hc.trans (by decide)) hlu hp (fun _ s => ha s.val)
  rw [heq] at hx hmax
  have hcap : (if Fintype.card J = 4 then 2 else if Fintype.card J = 3 then 1
      else Fintype.card J - 1) ≤ 1 := by
    change Fintype.card J ≤ 3 at hc
    split_ifs <;> omega
  have hreal : ((min (Finset.univ.filter (fun i => l i < u i)).card
      (if Fintype.card J = 4 then 2 else if Fintype.card J = 3 then 1 else Fintype.card J - 1) : ℕ) : ℝ) ≤
        (min (univ.filter (fun i => l i < u i)).card 1 : ℕ) := by
    exact_mod_cast min_le_min_left _ hcap
  have hbox (i) : (z i : ℝ) ∈ Icc (l i : ℝ) (u i : ℝ) :=
    ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2.1⟩
  refine ⟨x,hx,hmax,z,hz,fun s => ?_⟩
  by_cases h : s = k
  · subst s
    have hrow := (hr ⟨j,hjk⟩).trans (hdom _ hbox)
    linarith only [hrow,hreal]
  · linarith only [hr ⟨s,h⟩,hreal]

private theorem rectangle_row_le {k : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (S T : M) (hst : S.val ⊆ T.val)
    (x : mixed M → ℝ) (hx : ∀ i : mixed M, (low M r i.val : ℝ) ≤ x i) :
    ((∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ) : ℝ) +
        ∑ i : mixed M, (coefficient S.val i.val : ℝ) * x i ≤
      ((∑ W ∈ groups M \ mixed M, coefficient T.val W * fixedValue M r W : ℤ) : ℝ) +
        ∑ i : mixed M, (coefficient T.val i.val : ℝ) * x i := by
  have ho : (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W) =
      ∑ W ∈ groups M \ mixed M, coefficient T.val W * fixedValue M r W := by
    apply sum_congr rfl
    intro W hW
    by_cases he : W = M
    · simp [he,coefficient,S.property,T.property]
    · have h := (mem_sdiff.mp hW).2
      have hn : ¬ W.Nonempty := fun h' => h (mem_filter.mpr ⟨(mem_sdiff.mp hW).1,h',he⟩)
      simp [Finset.not_nonempty_iff_eq_empty.mp hn,coefficient]
  rw [ho]
  apply add_le_add_right
  apply sum_le_sum
  intro W _
  have hW := (mem_filter.mp W.property).1
  obtain ⟨i,_,hi⟩ := mem_image.mp hW
  have hh (U : M) : U.val ∈ W.val ↔ i ∈ U.val := by
    rw [← hi]
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨U.property,h⟩⟩
  have hz : 0 ≤ x W := (by unfold low; positivity : 0 ≤ (low M r W.val : ℝ)).trans (hx W)
  simp only [coefficient,hh]
  split_ifs with hS hT hT
  · rfl
  · exact (hT (hst hS)).elim
  · push_cast
    linarith
  · rfl

private theorem all_negative_grid_exact {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R) (hk : (bilateralAxes L R).card ≤ D)
    (hS : (signFamily L R D).Nonempty) (M : Finset (Finset (Fin k)))
    (s : M) (hneg : ∀ W : mixed M, s.val ∉ W.val) :
    let T := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := T.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let off (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a off
    ∀ x ∈ K, x none ≤ (gridLevel (signFamily L R D) hS r : ℝ) := by
  classical
  intro T F hMF hgen a off K x hx
  let S := s.val
  have hSm : S ∈ M := s.property
  have hOffTerm (U : M) (V : Finset (Finset (Fin k))) (hV : V ∈ groups M \ mixed M) :
      coefficient U.val V = coefficient S V := by
    have hsplit : V = M ∨ V = ∅ := by
      by_cases he : V = M
      · exact Or.inl he
      · right
        by_contra hn
        exact (mem_sdiff.mp hV).2 (mem_filter.mpr ⟨(mem_sdiff.mp hV).1, nonempty_iff_ne_empty.mpr hn, he⟩)
    rcases hsplit with rfl | rfl
    · simp [coefficient, U.property, hSm]
    · simp [coefficient]
  let z (i : mixed M) := low M r i.val
  have hz (i : mixed M) : parityOK (low M r i.val) (high M r i.val) (z i) := by
    have hs := span (axesAt M i.val).card r
    have hu : low M r i.val ≤ high M r i.val := by
      unfold low high
      omega
    exact ⟨le_rfl, hu, by simp [z]⟩
  obtain ⟨y, hy, hyScore⟩ := extend_mixed M r z hz
  let p : ℤ := ∑ V ∈ groups M, coefficient S V * y V
  have hp : p ≤ gridLevel (signFamily L R D) hS r := by
    apply (compressed_rectangle_scores L R D r e hS hk M p hMF hgen).2
    refine ⟨y, hy, fun U hU => ?_⟩
    change p ≤ ∑ V ∈ groups M, coefficient U V * y V
    have hoff : (∑ V ∈ groups M \ mixed M, coefficient U V * fixedValue M r V) =
        ∑ V ∈ groups M \ mixed M, coefficient S V * fixedValue M r V :=
      sum_congr rfl fun V hV => by rw [hOffTerm ⟨U,hU⟩ V hV]
    dsimp [p]
    rw [hyScore S, hyScore U, hoff]
    apply add_le_add_left
    apply sum_le_sum
    intro W _
    have hzW : 0 ≤ z W := by unfold z low; positivity
    simp only [coefficient, show S ∉ W.val from hneg W, ite_false]
    split <;> omega
  have hxrow := hx.2 s
  have hsrow (W : mixed M) : a s W = -1 := by
    simp [a, coefficient, hneg W]
  have hxlow (W : mixed M) : (z W : ℝ) ≤ x (some W) := (hx.1 W).1
  have hsum : (∑ W, a s W * x (some W)) ≤ ∑ W, a s W * (z W : ℝ) := by
    apply sum_le_sum
    intro W _
    rw [hsrow]
    linarith only [hxlow W]
  have hpcast : (p : ℝ) ≤ (gridLevel (signFamily L R D) hS r : ℝ) := by exact_mod_cast hp
  have hpval : (p : ℝ) = off s + ∑ W, a s W * (z W : ℝ) := by
    dsimp [p]
    rw [hyScore S, Int.cast_add, add_comm]
    congr 1
    push_cast
    rfl
  linarith only [hxrow, hsum, hpcast, hpval]


private theorem two_cover_even_exact {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ) (e : Fin k ≃ Axis L R)
    (hk : (bilateralAxes L R).card ≤ D) (M : Finset (Finset (Fin k)))
    (hs : (signFamily L R D).Nonempty) (hm : M.card = 2) (heven : r % 2 = 0) :
    let F := (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let off (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a off
    ∀ x ∈ K, x none ≤ (gridLevel (signFamily L R D) hs r : ℝ) := by
  classical
  intro F hsub hgen a off K x hx
  obtain ⟨A,B,hAB,hM⟩ := card_eq_two.mp hm
  have hA : A ∈ M := by simp [hM]
  have hB : B ∈ M := by simp [hM]
  let A' : M := ⟨A,hA⟩
  let B' : M := ⟨B,hB⟩
  let offset (S : Finset (Fin k)) : ℤ :=
    ∑ W ∈ groups M \ mixed M, coefficient S W * fixedValue M r W
  have hOff (S : Finset (Fin k)) (hS : S ∈ M) : offset S = offset A := by
    apply sum_congr rfl
    intro W hW
    have hsplit : W = M ∨ W = ∅ := by
      by_cases he : W = M
      · exact Or.inl he
      · right
        by_contra hn
        exact (mem_sdiff.mp hW).2
          (mem_filter.mpr ⟨(mem_sdiff.mp hW).1, Finset.nonempty_iff_ne_empty.mpr hn, he⟩)
    rcases hsplit with rfl | rfl
    · simp [coefficient, hS, hA]
    · simp [coefficient]
  have hcancel (W : mixed M) : a A' W + a B' W = 0 := by
    have hP := mem_filter.mp W.property
    have hAll (S : Finset (Fin k)) (hS : S ∈ W.val) : S = A ∨ S = B := by
      have hs : S ∈ M := by
        obtain ⟨i,_,hi⟩ := mem_image.mp hP.1
        rw [← hi] at hS
        exact (mem_filter.mp hS).1
      simpa [hM] using hs
    have hNot (hnA : A ∈ W.val) (hnB : B ∈ W.val) : False := by
      apply hP.2.2
      ext S
      have hs : S ∈ M ↔ S = A ∨ S = B := by simp [hM]
      exact ⟨fun h => hs.mpr (hAll S h), fun h => (hs.mp h).elim (fun h => h ▸ hnA) (fun h => h ▸ hnB)⟩
    obtain ⟨S,hS⟩ := hP.2.1
    rcases hAll S hS with rfl|rfl
    · have hnB : B ∉ W.val := fun h => hNot hS h
      norm_num [a,A',B',coefficient,hS,hnB]
    · have hnA : A ∉ W.val := fun h => hNot h hS
      norm_num [a,A',B',coefficient,hnA,hS]
  have hz (W : mixed M) : 0 ≤ high M r W.val := by
    unfold high
    positivity
  have hzero (W : mixed M) : low M r W.val = 0 := by simp [low,heven]
  obtain ⟨y,hy,hscore⟩ := extend_mixed M r (fun _ => 0) (fun W => by simp [hzero W,hz W])
  have hgrid : offset A ≤ gridLevel (signFamily L R D) hs r := by
    apply (compressed_rectangle_scores L R D r e hs hk M (offset A) hsub hgen).2
    refine ⟨y,hy,fun S hS => ?_⟩
    change offset A ≤ ∑ W ∈ groups M, coefficient S W * y W
    rw [hscore]
    simp [offset,hOff S hS]
  have hrows := hx.2
  have ha := hrows A'
  have hb := hrows B'
  have hsums : (∑ W, a A' W * x (some W)) + ∑ W, a B' W * x (some W) = 0 := by
    rw [← sum_add_distrib]
    simp only [← add_mul, hcancel, zero_mul, sum_const_zero]
  have haoff : off A' = (offset A : ℝ) := rfl
  have hboff : off B' = (offset A : ℝ) := by
    change (offset B : ℝ) = (offset A : ℝ)
    rw [hOff B hB]
  have hgridR : (offset A : ℝ) ≤ gridLevel (signFamily L R D) hs r := by exact_mod_cast hgrid
  linarith only [ha,hb,hsums,haoff,hboff,hgridR]

/-- A nonempty cover of at most four sets gives reachability and bounds the
relaxation loss by two and by the mixed-group count. A comparable pair reduces
the four-row bound to one. Two rows at even radius have no loss. -/
theorem four_group_rounding {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R)
    (hk : (bilateralAxes L R).card ≤ D) (M : Finset (Finset (Fin k)))
    (hM : M.Nonempty) (hm : M.card ≤ 4) :
    let T := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := T.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let offset (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let cap := if M.card = 4 ∧ ¬ ∃ S ∈ M, ∃ U ∈ M, S ⊂ U then 2
      else if M.card = 1 then 0 else 1
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a offset
    ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
        (gridLevel (signFamily L R D) hS r : ℝ) ≤ x none ∧
        x none ≤ (gridLevel (signFamily L R D) hS r : ℝ) +
          (if r < 2 ∨ (M.card = 2 ∧ r % 2 = 0) ∨
            (∃ S ∈ M, ∀ W : mixed M, S ∉ W.val) then 0 else min (mixed M).card cap : ℕ) := by
  classical
  intro T F hMF hgen a offset cap K
  have hS : (signFamily L R D).Nonempty := by
    obtain ⟨s,hs,_⟩ := mem_image.mp (hMF hM.choose_spec)
    obtain ⟨q,hq,_⟩ := exists_originalSign e hs
    exact ⟨q,hq⟩
  let _ : Nonempty M := ⟨⟨hM.choose,hM.choose_spec⟩⟩
  have hSpan (W : mixed M) : high M r W.val =
      low M r W.val + 2 * (((axesAt M W.val).card * (r/2) : ℕ) : ℤ) :=
    span (axesAt M W.val).card r
  have hLow (W : mixed M) : low M r W.val ≤ high M r W.val := by rw [hSpan]; omega
  have hParity (W : mixed M) : (high M r W.val-low M r W.val) % 2 = 0 := by
    rw [hSpan]
    omega
  have hCoeff (S : M) (W : mixed M) : a S W = 1 ∨ a S W = -1 := by
    dsimp [a, coefficient]
    split <;> norm_num
  let l (i : mixed M) := low M r i.val
  let u (i : mixed M) := high M r i.val
  let n := (Finset.univ.filter (fun i => l i < u i)).card
  have hround : ∃ x ∈ K.extremePoints ℝ, (∀ y ∈ K, y none ≤ x none) ∧
      ∃ z : mixed M → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
        ∀ S, x none - (min n cap : ℕ) ≤ offset S + ∑ i, a S i * (z i : ℝ) := by
    by_cases hdom : M.card = 4 ∧ ∃ S ∈ M, ∃ U ∈ M, S ⊂ U
    · obtain ⟨hc,S,hS',U,hU,hSU⟩ := hdom
      let j : M := ⟨S,hS'⟩
      let k' : M := ⟨U,hU⟩
      have hjk : j ≠ k' := fun h => hSU.ne (congrArg Subtype.val h)
      have hcard : Fintype.card {s : M // s ≠ k'} ≤ 3 := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hc]
        simp
      have hcap : cap = 1 := by
        simp [cap,hc,show ∃ S ∈ M, ∃ U ∈ M, S ⊂ U from ⟨S,hS',U,hU,hSU⟩]
      rw [hcap]
      exact redundant_row l u a offset hLow hParity (fun S W _ => hCoeff S W)
        j k' hjk hcard (fun v hv => rectangle_row_le M r j k' hSU.le v (fun i => (hv i).1))
    obtain ⟨x,hx,hmax,z,hz,_,hrows⟩ := four_row_parity_approximation l u a offset
      (by simpa using hm) hLow hParity (fun _ S W _ => hCoeff S W)
    refine ⟨x,hx,hmax,z,hz,?_⟩
    have hcap : (if M.card = 4 then 2 else if M.card = 3 then 1 else M.card - 1) = cap := by
      have hpos := card_pos.mpr hM
      by_cases hfour : M.card = 4
      · have hnone : ¬ ∃ S ∈ M, ∃ U ∈ M, S ⊂ U := fun h => hdom ⟨hfour,h⟩
        simp [cap,hfour,hnone]
      · simp only [cap,hfour,false_and,ite_false]
        split_ifs <;> omega
    simpa only [Fintype.card_coe,hcap] using hrows
  obtain ⟨x,hx,hmax,z,hz,hrows⟩ := hround
  refine ⟨hS, x, hx, hmax, ?_, ?_⟩
  · obtain ⟨y,hy,hbest,hgrid,_⟩ :=
      rectangle_signed_group_rounding L R D r e hS hk M hMF hgen
    exact hgrid.trans (hmax y hy)
  · by_cases heven : M.card = 2 ∧ r % 2 = 0
    · have hcase : r < 2 ∨ (M.card = 2 ∧ r % 2 = 0) ∨
          (∃ S ∈ M, ∀ W : mixed M, S ∉ W.val) := Or.inr (Or.inl heven)
      simp only [hcase, ite_true, Nat.cast_zero, add_zero]
      exact two_cover_even_exact L R D r e hk M hS heven.1 heven.2 hMF hgen x
        (mem_extremePoints_iff_left.mp hx).1
    by_cases hneg : ∃ S ∈ M, ∀ W : mixed M, S ∉ W.val
    · obtain ⟨S,hSm,hSn⟩ := hneg
      have hcase : r < 2 ∨ (M.card = 2 ∧ r % 2 = 0) ∨
          (∃ S ∈ M, ∀ W : mixed M, S ∉ W.val) := Or.inr (Or.inr ⟨S,hSm,hSn⟩)
      simp only [hcase, ite_true, Nat.cast_zero, add_zero]
      exact all_negative_grid_exact L R D r e hk hS M ⟨S,hSm⟩ hSn hMF hgen x
        (mem_extremePoints_iff_left.mp hx).1
    obtain ⟨y, hy, hsum⟩ := extend_mixed M r z hz
    let scores := M.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    have hscores := hM.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    let p := scores.min' hscores
    have hle : p ≤ gridLevel (signFamily L R D) hS r := by
      apply (compressed_rectangle_scores L R D r e hS hk M p hMF hgen).2
      exact ⟨y, hy, fun S hSm => min'_le scores _ (mem_image_of_mem _ hSm)⟩
    obtain ⟨S,hSm,hSscore⟩ := mem_image.mp (min'_mem scores hscores)
    change (∑ W ∈ groups M, coefficient S W * y W) = p at hSscore
    have hbound := hrows ⟨S,hSm⟩
    have hread : (p : ℝ) = offset ⟨S,hSm⟩ + ∑ i, a ⟨S,hSm⟩ i * (z i : ℝ) := by
      rw [← hSscore, hsum S, add_comm]
      dsimp [offset, a]
      push_cast
      rfl
    rw [← hread] at hbound
    have hcast : (p : ℝ) ≤ (gridLevel (signFamily L R D) hS r : ℝ) := by exact_mod_cast hle
    simp only [heven,hneg, or_false]
    have hcap : min (univ.filter (fun i : mixed M => low M r i.val < high M r i.val)).card cap ≤
        (if r < 2 then 0 else min (mixed M).card cap : ℕ) := by
      split_ifs with hr
      · have hd : r / 2 = 0 := by omega
        have he (i : mixed M) : high M r i.val = low M r i.val := by simp [hSpan i, hd]
        simp [he]
      · apply min_le_min_right
        simpa only [Finset.card_univ, Fintype.card_coe] using
          Finset.card_filter_le (Finset.univ : Finset (mixed M))
            (fun i : mixed M => low M r i.val < high M r i.val)
    have hlim :
        ((min (univ.filter (fun i : mixed M => low M r i.val < high M r i.val)).card cap : ℕ) : ℝ) ≤
          ((if r < 2 then 0 else min (mixed M).card cap : ℕ) : ℝ) := by exact_mod_cast hcap
    dsimp only [n,l,u] at hbound
    linarith only [hbound,hcast,hlim]

end D5.S3.Combinatorics.Polycubes.FourRowParityFill
