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
    (hκ : Fintype.card κ = 4)
    (hp : ∀ i, (u i-l i) % 2 = 0) (ha : ∀ j i, a j i = 1 ∨ a j i = -1)
    (x : Option ι → ℝ)
    (hx : x ∈ (boundedScore (fun i => l i) (fun i => u i) a c).extremePoints ℝ) :
    ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
      ∀ j, x none - 2 ≤ c j + ∑ i, a j i * (z i : ℝ) := by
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
    linarith only [hchange,hnear,hscore j]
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
  have hRows : rows.card ≤ 4 := card_image_le.trans (by simp [hκ])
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

/-- With four signed affine rows the loss from an attained real optimum to one
common parity vector is at most the smaller of two and the coordinate count. -/
theorem four_row_parity_approximation (l u : ι → ℤ) (a : κ → ι → ℝ) (c : κ → ℝ)
    (hκ : Fintype.card κ = 4)
    (hlu : ∀ i, l i ≤ u i) (hp : ∀ i, (u i-l i) % 2 = 0)
    (ha : ∀ j i, a j i = 1 ∨ a j i = -1) :
    let loss := min (Fintype.card ι) 2
    ∃ x ∈ boundedScore (fun i => l i) (fun i => u i) a c,
      (∀ y ∈ boundedScore (fun i => l i) (fun i => u i) a c, y none ≤ x none) ∧
      ∃ z : ι → ℤ, (∀ i, parityOK (l i) (u i) (z i)) ∧
        ∀ j, x none - (loss : ℝ) ≤ c j + ∑ i, a j i * (z i : ℝ) := by
  classical
  intro loss
  have hpos : 0 < Fintype.card κ := by omega
  let _ : Nonempty κ := Fintype.card_pos_iff.mp hpos
  obtain ⟨y,hy,hopt,z,hz,hrows⟩ := signed_parity_approximation l u a c hlu hp ha
  by_cases hdim : 2 ≤ Fintype.card ι
  · obtain ⟨x,hx,hmax⟩ := best_score_vertex _ _ a c ⟨y,hy⟩
    have hloss : loss = 2 := min_eq_right hdim
    rw [hloss, Nat.cast_ofNat]
    exact ⟨x,(mem_extremePoints_iff_left.mp hx).1,hmax,round_vertex l u a c hκ hp ha x hx⟩
  · have he : loss = min (Fintype.card ι) (if Fintype.card κ = 3 then 1 else Fintype.card κ - 1) := by
      dsimp [loss]
      rw [hκ]
      norm_num
      omega
    rw [he]
    exact ⟨y,hy,hopt,z,hz,hrows⟩

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

/-- A four-set cover gives reachability and bounds the loss of the attained
continuous optimum by the smaller of two and the mixed-group count. -/
theorem four_group_rounding {d k : ℕ} (L R : Fin d → ℕ) (D r : ℕ)
    (e : Fin k ≃ Axis L R)
    (hk : (bilateralAxes L R).card ≤ D) (M : Finset (Finset (Fin k))) (hm : M.card = 4) :
    let T := thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)
    let F := T.image posSet
    M ⊆ F → (∀ S ∈ F, ∃ U ∈ M, U ⊆ S) →
    let a (S : M) (W : mixed M) : ℝ := coefficient S.val W.val
    let offset (S : M) : ℝ := (∑ W ∈ groups M \ mixed M, coefficient S.val W * fixedValue M r W : ℤ)
    let K := boundedScore (fun i : mixed M => (low M r i.val : ℝ))
      (fun i : mixed M => (high M r i.val : ℝ)) a offset
    ∃ hS : (signFamily L R D).Nonempty,
      ∃ x ∈ K, (∀ y ∈ K, y none ≤ x none) ∧
        (gridLevel (signFamily L R D) hS r : ℝ) ≤ x none ∧
        x none ≤ (gridLevel (signFamily L R D) hS r : ℝ) + min (mixed M).card 2 := by
  classical
  intro T F hMF hgen a offset K
  have hM : M.Nonempty := card_pos.mp (by omega)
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
  obtain ⟨x, hx, hmax, z, hz, hrows⟩ := four_row_parity_approximation
    (fun i : mixed M => low M r i.val) (fun i : mixed M => high M r i.val)
    a offset (by simpa using hm) hLow hParity hCoeff
  refine ⟨hS, x, hx, hmax, ?_, ?_⟩
  · obtain ⟨y,hy,hbest,hgrid,_⟩ :=
      rectangle_signed_group_rounding L R D r e hS hk M hMF hgen
    exact hgrid.trans (hmax y hy)
  · obtain ⟨y, hy, hsum⟩ := extend_mixed M r z hz
    let scores := M.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    have hscores := hM.image (fun S => ∑ W ∈ groups M, coefficient S W * y W)
    let p := scores.min' hscores
    have hle : p ≤ gridLevel (signFamily L R D) hS r := by
      apply (compressed_rectangle_scores L R D r e hS hk M p hMF hgen).2
      exact ⟨y, hy, fun S hSm => min'_le scores _ (mem_image_of_mem _ hSm)⟩
    obtain ⟨S,hSm,hSscore⟩ := mem_image.mp (min'_mem scores hscores)
    change (∑ W ∈ groups M, coefficient S W * y W) = p at hSscore
    have hbound := hrows ⟨S,hSm⟩
    simp only [Fintype.card_coe] at hbound
    have hread : (p : ℝ) = offset ⟨S,hSm⟩ + ∑ i, a ⟨S,hSm⟩ i * (z i : ℝ) := by
      rw [← hSscore, hsum S, add_comm]
      dsimp [offset, a]
      push_cast
      rfl
    rw [← hread] at hbound
    have hcast : (p : ℝ) ≤ (gridLevel (signFamily L R D) hS r : ℝ) := by exact_mod_cast hle
    linarith only [hbound,hcast]

end D5.S3.Combinatorics.Polycubes.FourRowParityFill
