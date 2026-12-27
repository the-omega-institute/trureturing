/- GID: D5/S3/Combinatorics/Polycubes/GroupedFivePatternRounding
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedFivePatternRounding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five occupied patterns exclude a two-point gap under the even-radius two-exception hypotheses. -/

import D5.S3.Combinatorics.Polycubes.GroupedTwoExceptionTightRows
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation

/-! A five-pattern bound for grouped even-radius rounding. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding
namespace ResidueRounding
open Finset

private def compatible (A B : Finset (Fin 5)) : Prop :=
  (A ⊆ B → A = B) ∧ (B ⊆ A → B = A) ∧ (A ∩ B).Nonempty

private instance (A B : Finset (Fin 5)) : Decidable (compatible A B) := by
  unfold compatible
  infer_instance

private def columnSign (A : Finset (Fin 5)) (j : Fin 5) : ℤ :=
  if j ∈ A then 1 else -1

private def score (A : Finset (Fin 5)) (z : Fin 5 → ℤ) : ℤ :=
  ∑ j, columnSign A j * z j

private def oddColumns : Finset (Fin 5) := {0, 1, 2, 3}

private def residue (A : Finset (Fin 5)) (phase : Bool) : ℤ :=
  ((∑ j ∈ oddColumns, columnSign A j) - if phase then 2 else 0) % 4

private def row (a b phase : Bool) (tail : Fin 2 → Bool) : Finset (Fin 5) :=
  univ.filter fun j => ![a, b, tail 0, xor (xor (xor a b) (tail 0)) phase, tail 1] j = true

private def movement (d : Fin 4 → Bool) (j : Fin 5) : ℤ :=
  if h : j.val < 4 then (if d ⟨j.val, h⟩ then 1 else -1) else 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem four_tight_rows_round (phase : Bool) (u v w t : Fin 2 → Bool)
    (h01 : compatible (row false false phase u) (row false true phase v))
    (h02 : compatible (row false false phase u) (row true false phase w))
    (h03 : compatible (row false false phase u) (row true true phase t))
    (h12 : compatible (row false true phase v) (row true false phase w))
    (h13 : compatible (row false true phase v) (row true true phase t))
    (h23 : compatible (row true false phase w) (row true true phase t)) :
    ∃ d : Fin 4 → Bool, ∀ A : Finset (Fin 5),
      compatible A (row false false phase u) → compatible A (row false true phase v) →
      compatible A (row true false phase w) → compatible A (row true true phase t) →
      0 ≤ residue A phase + score A (movement d) := by
  revert phase u v w t h01 h02 h03 h12 h13 h23
  decide +kernel


private theorem row_of_residue (A : Finset (Fin 5)) (a b phase : Bool)
    (ha : decide (0 ∈ A) = a) (hb : decide (1 ∈ A) = b)
    (hres : residue A phase = 0) :
    A = row a b phase ![decide (2 ∈ A), decide (4 ∈ A)] := by
  have finite : ∀ (a b c d e phase : Bool),
      residue (univ.filter (fun j : Fin 5 => ![a,b,c,d,e] j = true)) phase = 0 →
      d = xor (xor (xor a b) c) phase := by decide +kernel
  have presentation : A = univ.filter (fun j : Fin 5 =>
      ![a,b,decide (2 ∈ A),decide (3 ∈ A),decide (4 ∈ A)] j = true) := by
    ext j
    fin_cases j <;> simp [← ha, ← hb]
  have bit := finite a b (decide (2 ∈ A)) (decide (3 ∈ A)) (decide (4 ∈ A)) phase
    (by rw [← presentation]; exact hres)
  calc
    A = univ.filter (fun j : Fin 5 =>
        ![a,b,decide (2 ∈ A),decide (3 ∈ A),decide (4 ∈ A)] j = true) := presentation
    _ = row a b phase ![decide (2 ∈ A), decide (4 ∈ A)] := by rw [bit]; rfl

private theorem score_mod (A : Finset (Fin 5)) (z : Fin 5 → ℤ) (phase : Bool)
    (hz : ∀ j, z j % 2 = if j ∈ oddColumns then 1 else 0) (s : ℤ)
    (hphase : ((s - ((∑ j, z j) - 4)) % 4) = if phase then 2 else 0) :
    (score A z - s) % 4 = residue A phase := by
  have one (j : Fin 5) :
      (columnSign A j - 1) * z j % 4 =
        (if j ∈ oddColumns then columnSign A j - 1 else 0) % 4 := by
    have hj := hz j
    by_cases hA : j ∈ A <;> by_cases hO : j ∈ oddColumns <;>
      simp [columnSign,hA,hO] at hj ⊢ <;> omega
  have adjusted (j : Fin 5) :
      ∃ n : ℤ, (columnSign A j - 1) * z j =
        (if j ∈ oddColumns then columnSign A j - 1 else 0) + 4 * n := by
    have h := one j
    refine ⟨((columnSign A j - 1) * z j -
      (if j ∈ oddColumns then columnSign A j - 1 else 0))/4, ?_⟩
    omega
  choose n hn using adjusted
  have sum_ht := sum_congr (s₁ := (univ : Finset (Fin 5))) rfl (fun j _ => hn j)
  simp only [sub_mul, one_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum] at sum_ht
  rw [← sum_filter] at sum_ht
  have uf : (univ.filter fun j : Fin 5 => j ∈ oddColumns) = oddColumns := by ext; simp
  rw [uf, sum_sub_distrib] at sum_ht
  have hc : (∑ _j ∈ oddColumns, (1 : ℤ)) = 4 := by decide +kernel
  rw [hc] at sum_ht
  unfold score residue
  omega

private theorem round_five (F : Finset (Finset (Fin 5))) (z cap : Fin 5 → ℤ) (s : ℤ)
    (hbox : ∀ j, 0 ≤ z j ∧ z j ≤ 2 * cap j)
    (hz : ∀ j, z j % 2 = if j ∈ oddColumns then 1 else 0)
    (even : s % 2 = 0)
    (feas : ∀ A ∈ F, s ≤ score A z)
    (cross : ∀ A ∈ F, ∀ B ∈ F, compatible A B)
    (tight : ∀ a b : Bool, ∃ A ∈ F, decide (0 ∈ A) = a ∧ decide (1 ∈ A) = b ∧
      score A z = s) :
    ∃ y : Fin 5 → ℤ, (∀ j, 0 ≤ y j ∧ y j ≤ cap j) ∧
      ∀ A ∈ F, s ≤ 2 * score A y := by
  have sumEven : (∑ j, z j) % 2 = 0 := by
    rw [Fin.sum_univ_five]
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    have h4 := hz 4
    simp [oddColumns] at h0 h1 h2 h3 h4
    omega
  let phase := decide ((s - ((∑ j, z j) - 4)) % 4 = 2)
  have hphase : ((s - ((∑ j, z j) - 4)) % 4) = if phase then 2 else 0 := by
    by_cases h : (s - ((∑ j, z j) - 4)) % 4 = 2
    · simp [phase,h]
    · simp [phase,h]
      omega
  have selected (a b : Bool) :
      ∃ u : Fin 2 → Bool, row a b phase u ∈ F := by
    obtain ⟨A,hA,ha,hb,hscore⟩ := tight a b
    have res := score_mod A z phase hz s hphase
    rw [hscore, Int.sub_self, Int.zero_emod] at res
    exact ⟨_, (row_of_residue A a b phase ha hb res.symm) ▸ hA⟩
  obtain ⟨u,hu⟩ := selected false false
  obtain ⟨v,hv⟩ := selected false true
  obtain ⟨w,hw⟩ := selected true false
  obtain ⟨t,ht⟩ := selected true true
  obtain ⟨d, hd⟩ := four_tight_rows_round phase u v w t
    (cross _ hu _ hv) (cross _ hu _ hw) (cross _ hu _ ht)
    (cross _ hv _ hw) (cross _ hv _ ht) (cross _ hw _ ht)
  have mov (j : Fin 5) :
      (j ∈ oddColumns ∧ (movement d j = 1 ∨ movement d j = -1)) ∨
      (j ∉ oddColumns ∧ movement d j = 0) := by
    fin_cases j <;> simp [oddColumns, movement]
  let y (j : Fin 5) := (z j + movement d j) / 2
  have equal (j : Fin 5) : 2 * y j = z j + movement d j := by
    dsimp [y]
    have h := hz j
    rcases mov j with ⟨hj, h | h⟩ | ⟨hj, h⟩ <;> simp [hj, h] at * <;> omega
  refine ⟨y, fun j => ?_, fun A hA => ?_⟩
  · have h := hz j
    have b := hbox j
    have e := equal j
    rcases mov j with ⟨hj, h' | h'⟩ | ⟨hj, h'⟩ <;> simp [hj, h'] at * <;> omega
  · have hmod := score_mod A z phase hz s hphase
    have smaller : residue A phase ≤ score A z - s := by
      have hs := feas A hA
      omega
    have change := hd A (cross _ hA _ hu) (cross _ hA _ hv) (cross _ hA _ hw) (cross _ hA _ ht)
    have hs : 2 * score A y = score A z + score A (movement d) := by
      unfold score
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← mul_assoc, mul_comm 2 (columnSign A j), mul_assoc, equal, mul_add]
    omega

private theorem not_two_odds (F : Finset (Finset (Fin 5))) (z : Fin 5 → ℤ) (s : ℤ)
    (_h : z 0 % 2 = 1) (h' : z 1 % 2 = 1)
    (hr : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → z j % 2 = 0)
    (tight : ∀ a b : Bool, ∃ A ∈ F, decide (0 ∈ A) = a ∧ decide (1 ∈ A) = b ∧ score A z = s) :
    False := by
  obtain ⟨A,_,ha,hb,sa⟩ := tight false false
  obtain ⟨B,_,hA,hB,sb⟩ := tight false true
  have regular (j : Fin 5) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
      (columnSign A j - columnSign B j) * z j % 4 = if j = 1 then 2 else 0 := by
    have he := hr j hj0 hj1
    by_cases pA : j ∈ A <;> by_cases pB : j ∈ B <;>
      simp [columnSign,pA,pB,hj1] <;> omega
  have hdiff (j : Fin 5) : (columnSign A j - columnSign B j) * z j % 4 =
      if j = 1 then 2 else 0 := by
    fin_cases j
    · have hnA := of_decide_eq_false ha
      have hnB := of_decide_eq_false hA
      simp [columnSign, hnA, hnB]
    · have hnA := of_decide_eq_false hb
      have hB := of_decide_eq_true hB
      simp [columnSign, hnA, hB]
      omega
    all_goals exact regular _ (by decide) (by decide)
  have eq : (∑ j : Fin 5, (columnSign A j - columnSign B j) * z j) = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    change score A z - score B z = 0
    rw [sa, sb, sub_self]
  rw [Fin.sum_univ_five] at eq
  have e0 := hdiff 0
  have e1 := hdiff 1
  have e2 := hdiff 2
  have e3 := hdiff 3
  have e4 := hdiff 4
  simp only [Fin.reduceEq, ite_false, ite_true] at e0 e1 e2 e3 e4
  omega

private theorem parity_count (z : Fin 5 → ℤ) (h : z 0 % 2 = 1) (h' : z 1 % 2 = 1)
    (s : ℤ) (hs : s % 2 = 0) (A : Finset (Fin 5)) (ha : score A z = s) :
    (z 2 % 2 + z 3 % 2 + z 4 % 2) % 2 = 0 := by
  have term (j : Fin 5) : (columnSign A j * z j) % 2 = z j % 2 := by
    by_cases h : j ∈ A <;> simp [columnSign,h]
  rw [score, Fin.sum_univ_five] at ha
  have p0 := term 0
  have p1 := term 1
  have p2 := term 2
  have p3 := term 3
  have p4 := term 4
  omega

private theorem round_any_five (F : Finset (Finset (Fin 5))) (z cap : Fin 5 → ℤ) (s : ℤ)
    (hbox : ∀ j, 0 ≤ z j ∧ z j ≤ 2 * cap j)
    (h0 : z 0 % 2 = 1) (h1 : z 1 % 2 = 1)
    (even : s % 2 = 0)
    (feas : ∀ A ∈ F, s ≤ score A z)
    (cross : ∀ A ∈ F, ∀ B ∈ F, compatible A B)
    (tight : ∀ a b : Bool, ∃ A ∈ F, decide (0 ∈ A) = a ∧ decide (1 ∈ A) = b ∧
      score A z = s) :
    ∃ y : Fin 5 → ℤ, (∀ j, 0 ≤ y j ∧ y j ≤ cap j) ∧
      ∀ A ∈ F, s ≤ 2 * score A y := by
  classical
  obtain ⟨A,_,_,_,hA⟩ := tight false false
  have e := parity_count z h0 h1 s even A hA
  have cases : (z 2 % 2 = 0 ∧ z 3 % 2 = 0 ∧ z 4 % 2 = 0) ∨
      ∃ i : Fin 5, i ≠ 0 ∧ i ≠ 1 ∧ z i % 2 = 0 ∧
        ∀ j : Fin 5, j ≠ i → z j % 2 = 1 := by
    have pattern :
      (z 2 % 2 = 0 ∧ z 3 % 2 = 0 ∧ z 4 % 2 = 0) ∨
      (z 2 % 2 = 0 ∧ z 3 % 2 = 1 ∧ z 4 % 2 = 1) ∨
      (z 2 % 2 = 1 ∧ z 3 % 2 = 0 ∧ z 4 % 2 = 1) ∨
      (z 2 % 2 = 1 ∧ z 3 % 2 = 1 ∧ z 4 % 2 = 0) := by omega
    rcases pattern with h | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
    · exact Or.inl h
    · refine Or.inr ⟨2, by decide, by decide, a, ?_⟩
      intro j hj
      fin_cases j <;> first | exact h0 | exact h1 | exact b | exact c | exact (hj rfl).elim
    · refine Or.inr ⟨3, by decide, by decide, b, ?_⟩
      intro j hj
      fin_cases j <;> first | exact h0 | exact h1 | exact a | exact c | exact (hj rfl).elim
    · refine Or.inr ⟨4, by decide, by decide, c, ?_⟩
      intro j hj
      fin_cases j <;> first | exact h0 | exact h1 | exact a | exact b | exact (hj rfl).elim
  rcases cases with ⟨a,b,c⟩ | ⟨i,hi0,hi1,hi,other⟩
  · exfalso
    apply not_two_odds F z s h0 h1 ?_ tight
    intro j h h'
    fin_cases j <;> (try contradiction) <;> assumption
  let p := Equiv.swap i 4
  have p0 : p 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi0) (by decide)
  have p1 : p 1 = 1 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi1) (by decide)
  have p4 : p 4 = i := Equiv.swap_apply_right i 4
  have pp (j : Fin 5) : p (p j) = j := Equiv.swap_apply_self i 4 j
  let image (U : Finset (Fin 5)) := U.map p.toEmbedding
  have mem (U : Finset (Fin 5)) (j : Fin 5) : j ∈ image U ↔ p j ∈ U := by
    simp only [image, mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨v,hv,he⟩ => by rw [← he, pp]; exact hv,
      fun h => ⟨p j,h,pp j⟩⟩
  have read (U : Finset (Fin 5)) (v : Fin 5 → ℤ) : score (image U) (v ∘ p) = score U v := by
    unfold score
    simp_rw [columnSign,mem,Function.comp_apply]
    exact Equiv.sum_comp p (fun j => (if j ∈ U then (1 : ℤ) else -1) * v j)
  have comp (U V : Finset (Fin 5)) (h : compatible U V) : compatible (image U) (image V) := by
    obtain ⟨u,v,w⟩ := h
    refine ⟨fun s => congrArg image (u (map_subset_map.mp s)),
      fun s => congrArg image (v (map_subset_map.mp s)), ?_⟩
    obtain ⟨j,hj⟩ := w
    refine ⟨p j, mem_inter.mpr ⟨(mem U (p j)).mpr ?_, (mem V (p j)).mpr ?_⟩⟩
    · rw [pp]; exact (mem_inter.mp hj).1
    · rw [pp]; exact (mem_inter.mp hj).2
  have hp : ∀ j, (z ∘ p) j % 2 = if j ∈ oddColumns then 1 else 0 := by
    intro j
    by_cases h : j = 4
    · subst j
      simpa [Function.comp_def, p4, oddColumns] using hi
    · have hne : p j ≠ i := fun he => h (p.injective (he.trans p4.symm))
      have jodd : j ∈ oddColumns := by
        fin_cases j <;> simp [oddColumns] at h ⊢
      simpa [Function.comp_def,jodd] using other (p j) hne
  have hs : ∀ U ∈ F.image image, s ≤ score U (z ∘ p) := by
    intro U hU
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
    rw [read]
    exact feas _ hV
  have hc : ∀ U ∈ F.image image, ∀ V ∈ F.image image, compatible U V := by
    intro U hU V hV
    obtain ⟨U',hU',rfl⟩ := mem_image.mp hU
    obtain ⟨V',hV',rfl⟩ := mem_image.mp hV
    exact comp _ _ (cross _ hU' _ hV')
  have ht : ∀ a b : Bool, ∃ A ∈ F.image image, decide (0 ∈ A) = a ∧
      decide (1 ∈ A) = b ∧ score A (z ∘ p) = s := by
    intro a b
    obtain ⟨U,hU,ha,hb,hscore⟩ := tight a b
    refine ⟨image U, mem_image_of_mem _ hU, ?_, ?_, (read _ _).trans hscore⟩
    · simpa [mem,p0] using ha
    · simpa [mem,p1] using hb

  obtain ⟨y,hy,scoreY⟩ := round_five (F.image image) (z ∘ p) (cap ∘ p) s
    (fun j => hbox (p j)) hp even hs hc ht
  refine ⟨y ∘ p, ?_, ?_⟩
  · intro j
    simpa [Function.comp_def, pp] using hy (p j)
  · intro U hU
    have h := scoreY (image U) (mem_image_of_mem _ hU)
    have back : (y ∘ p) ∘ p = y := by funext j; simp [Function.comp_def,pp]
    rw [← back, read] at h
    exact h
end ResidueRounding
open Finset

open D5.S3.Combinatorics.Polycubes
open MembershipParityFill

namespace GroupedRows

private def groupedRow {k : ℕ} (M : Finset (Finset (Fin k))) (S : Finset (Fin k)) :
    Finset ↥(groups M) := univ.filter (fun g => S ∈ g.val)

private theorem row_subset {k : ℕ} (M : Finset (Finset (Fin k)))
    {S T : Finset (Fin k)} (hS : S ∈ M)
    (h : groupedRow M S ⊆ groupedRow M T) : S ⊆ T := by
  intro i hi
  let g : ↥(groups M) := ⟨mask M i, mem_image_of_mem _ (mem_univ _)⟩
  have l : g ∈ groupedRow M S := mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨hS, hi⟩⟩
  exact (mem_filter.mp (mem_filter.mp (h l)).2).2

end GroupedRows

open GroupedFillTick IntervalGroupedScore IntervalRowFiber

private theorem positive_rows_intersect {k m r : ℕ} (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M)
    (onto : Function.Surjective rows) (even : r % 2 = 0) {s : ℝ} (pos : 0 < s)
    (hs : s ∈ realScores M r rows) :
    ∀ U ∈ M, ∀ V ∈ M, (U ∩ V).Nonempty := by
  classical
  obtain ⟨x,hx,hr⟩ := hs
  intro U hU V hV
  by_contra! empty
  obtain ⟨i, hi⟩ := onto ⟨U, hU⟩
  obtain ⟨j, hj⟩ := onto ⟨V, hV⟩
  have disjoint (g : ↥(groups M)) :
      ¬ (groupMember rows i g = true ∧ groupMember rows j g = true) := by
    rintro ⟨left, right⟩
    obtain ⟨a, _, ha⟩ := mem_image.mp g.property
    have l : (rows i).val ∈ g.val := of_decide_eq_true left
    have r : (rows j).val ∈ g.val := of_decide_eq_true right
    rw [hi, ← ha] at l
    rw [hj, ← ha] at r
    have hmem := mem_inter.mpr ⟨(mem_filter.mp l).2, (mem_filter.mp r).2⟩
    simp [empty] at hmem
  have pair (g : ↥(groups M)) :
      (coeff (groupMember rows i g) : ℝ) * x g +
      (coeff (groupMember rows j g) : ℝ) * x g ≤ 0 := by
    have no := disjoint g
    cases h₁ : groupMember rows i g <;> cases h₂ : groupMember rows j g <;>
      simp [h₁, h₂, coeff] at no ⊢
    linarith [(hx g).1]
  have hsum := sum_le_sum (s := univ) (fun g _ => pair g)
  rw [sum_add_distrib, sum_const_zero] at hsum
  have li := hr i
  have lj := hr j
  have off (i : Fin (m+1)) : rowOffset M r (fun j => (rows j).val) i = 0 := by
    simp [rowOffset, low, even]
  rw [originalRows, off, Int.cast_zero, zero_add] at li lj
  linarith

private theorem grid_of_counts {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows) (even : r % 2 = 0)
    (p : ℤ) (z : ↥(groups M) → ℤ) (box : ∀ g, 0 ≤ z g ∧ z g ≤ groupCapacity r g)
    (scores : ∀ i, p ≤ originalRows (groupMember rows) (fun _ => 0) z i) :
    achieves (groupedBest M r rows) p := by
  classical
  let y (W : Finset (Finset (Fin k))) := if h : W ∈ groups M then 2 * z ⟨W, h⟩ else 0
  refine (groupedBest_correct M r rows onto p).mpr ⟨y, ?_, ?_⟩
  · intro W hW
    have lowZero : low M r W = 0 := by simp [low, even]
    have highCap : high M r W = low M r W + 2 * groupCapacity r ⟨W, hW⟩ :=
      span (axesAt M W).card r
    rw [highCap, lowZero]
    simp only [y, dite_eq_left hW]
    have h := box ⟨W, hW⟩
    omega
  · intro S hS
    obtain ⟨i, hi⟩ := onto ⟨S, hS⟩
    have h := scores i
    unfold originalRows at h
    simp only [Int.cast_id, zero_add] at h
    rw [Finset.mul_sum] at h
    rw [← Finset.sum_coe_sort]
    apply h.trans_eq
    apply Finset.sum_congr rfl
    intro g _
    have eq : (rows i).val = S := congrArg Subtype.val hi
    by_cases mem : S ∈ g.val <;> simp [groupMember, coeff, eq, mem, y]



private theorem no_gap_five {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (antichain : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T)
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (e : ↥(groups M) ↪ Fin 5)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (ea : e a = 0) (eb : e b = 1)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (hs : s ∈ realScores M r rows) : s < (p : ℝ) + 2 := by
  classical
  by_contra! gap
  let t := p+2
  have tg : (p : ℝ) + 2 = (t : ℝ) := by simp [t]
  have feasible : (t : ℝ) ∈ realScores M r rows := by
    obtain ⟨x,hx,hrows⟩ := hs
    exact ⟨x,hx,fun i => by rw [← tg]; exact gap.trans (hrows i)⟩
  have tgap : (p : ℝ) + 2 ≤ (t : ℝ) := tg.le
  have pzero : 0 ≤ p := by
    obtain ⟨v,hv,lower⟩ := grid_of_counts M rows onto even 0 (fun _ => 0)
      (fun _ => ⟨le_rfl, by unfold groupCapacity; positivity⟩) (fun i => by simp [originalRows])
    rw [grid] at hv
    exact (Option.some.inj hv).symm ▸ lower
  have pos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by dsimp [t]; omega)
  have intersects := positive_rows_intersect M rows onto even pos feasible
  have off : rowOffset M r (fun j => (rows j).val) = (fun _ => 0) := by
    funext i
    simp [rowOffset,low,even]
  have peven : p % 2 = 0 := by
    obtain ⟨w,hbox,hreach⟩ := (cover_oriented_threshold M r rows onto p).1 ⟨p,grid,le_rfl⟩
    let member := groupMember rows
    let x := reflect member (groupCapacity r) w
    have xbox := reflect_bounds member (groupCapacity r) w hbox
    have read (i : Fin (m+1)) :
        originalRows member (fun _ => 0) x i = orientedRow member
          (rowOffset M r (fun j => (rows j).val)) (groupCapacity r) w i := by
      rw [off]
      simpa [x] using orient_exact (R := ℤ) member (fun _ => 0) (groupCapacity r) w i
    obtain ⟨i,_,imin⟩ := exists_min_image (univ : Finset (Fin (m+1)))
      (originalRows member (fun _ => 0) x) univ_nonempty
    let q := originalRows member (fun _ => 0) x i
    obtain ⟨v,hv,lower⟩ := grid_of_counts M rows onto even q x xbox
      (fun j => imin j (mem_univ _))
    rw [grid] at hv
    have lower' : q ≤ p := (Option.some.inj hv).symm ▸ lower
    have upper' : p ≤ q := by
      dsimp [q]
      rw [read]
      exact hreach i
    rw [le_antisymm upper' lower']
    simp [q,originalRows]
  obtain ⟨mid, Z, bounds, feasibleZ⟩ :=
    GroupedTwoExceptionGap.midpoints_and_half_grid_of_two_point_gap
      M rows onto a b ab bound even p grid (t : ℝ) feasible tgap
  let x (g : ↥(groups M)) := (Z g : ℝ) / 2
  have xbox (g : ↥(groups M)) : 0 ≤ x g ∧ x g ≤ (groupCapacity r g : ℝ) := by
    have lo : (0 : ℝ) ≤ (Z g : ℝ) := by exact_mod_cast (bounds g).1
    have hi : (Z g : ℝ) ≤ 2 * (groupCapacity r g : ℝ) := by exact_mod_cast (bounds g).2
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have ⟨ma,mb⟩ := mid x xbox feasibleZ
  have odd (g : ↥(groups M)) (mid : ∃ u : ℤ, 2 * x g = 2 * (u : ℝ) + 1) :
      Z g % 2 = 1 := by
    obtain ⟨u,h⟩ := mid
    have read : (Z g : ℝ) = 2 * (u : ℝ) + 1 := by dsimp [x] at h; linarith
    have eq : Z g = 2*u+1 := by exact_mod_cast read
    omega
  have corners := GroupedTwoExceptionTightRows.tight_exception_rows M rows onto
    a b ab bound even p grid (t : ℝ) tgap x xbox feasibleZ
  let label (S : Finset (Fin k)) := (GroupedRows.groupedRow M S).map e
  let F := M.image label
  let z := Function.extend e Z (fun _ => 0)
  let cap : Fin 5 → ℤ := Function.extend e (groupCapacity r) (fun _ => 0)
  have zE (g : ↥(groups M)) : z (e g) = Z g :=
    e.injective.extend_apply Z _ g
  have capE (g : ↥(groups M)) : cap (e g) = groupCapacity r g :=
    e.injective.extend_apply (groupCapacity r) _ g
  have memLabel (S : Finset (Fin k)) (g : ↥(groups M)) :
      e g ∈ label S ↔ S ∈ g.val := by simp [label, GroupedRows.groupedRow]
  have anti : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B := by
    intro A hA B hB sub
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    have hs : U ⊆ V := by
      apply GroupedRows.row_subset M hU
      intro g hg
      have hu : e g ∈ label U := mem_map.mpr ⟨g,hg,rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, (memLabel V _).mp (sub hu)⟩
    rw [antichain U hU V hV hs]
  have pair : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty := by
    intro A hA B hB
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    obtain ⟨i,hi⟩ := intersects U hU V hV
    let g : ↥(groups M) := ⟨mask M i, mem_image_of_mem _ (mem_univ _)⟩
    refine ⟨e g, mem_inter.mpr ⟨(memLabel U _).mpr ?_, (memLabel V _).mpr ?_⟩⟩
    · simpa [g,mask] using ⟨hU,(mem_inter.mp hi).1⟩
    · simpa [g,mask] using ⟨hV,(mem_inter.mp hi).2⟩
  have signedEq (w : Fin 5 → ℤ) (zero : ∀ j, (¬∃ g, e g = j) → w j = 0) (i : Fin (m+1)) :
      ResidueRounding.score (label (rows i).val) w =
        ∑ g, coeff (groupMember rows i g) * w (e g) := by
    unfold ResidueRounding.score
    let term (j : Fin 5) := ResidueRounding.columnSign (label (rows i).val) j * w j
    change (∑ j, term j) = _
    rw [show (∑ j, term j) = ∑ j ∈ (univ : Finset ↥(groups M)).map e, term j from
      (sum_subset (subset_univ _) (fun j _ missing => by
        have no : ¬∃ g, e g = j := by simpa using missing
        simp [term, zero j no])).symm, sum_map]
    apply sum_congr rfl
    intro g _
    have ml := memLabel (rows i).val g
    by_cases h : (rows i).val ∈ g.val <;> simp [term, ResidueRounding.columnSign,ml,coeff,groupMember,h]
  have zOutside (j : Fin 5) (h : ¬∃ g, e g = j) : z j = 0 :=
    Function.extend_apply' Z _ j h
  have capOutside (j : Fin 5) (h : ¬∃ g, e g = j) : cap j = 0 :=
    Function.extend_apply' (groupCapacity r) _ j h
  have box (j : Fin 5) : 0 ≤ z j ∧ z j ≤ 2 * cap j := by
    by_cases h : ∃ g, e g = j
    · obtain ⟨g,rfl⟩ := h
      rw [zE, capE]
      exact bounds g
    · simp [zOutside j h, capOutside j h]
  have scoreZ (i : Fin (m+1)) :
      (ResidueRounding.score (label (rows i).val) z : ℝ) =
        originalRows (groupMember rows) (rowOffset M r (fun j => (rows j).val)) x i := by
    rw [signedEq z zOutside, off, originalRows]
    simp only [Int.cast_zero, zero_add]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro g _
    rw [zE]
    dsimp [x]
    ring
  have feasible' (A : Finset (Fin 5)) (hA : A ∈ F) : t ≤ ResidueRounding.score A z := by
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hA
    obtain ⟨i,hi⟩ := onto ⟨S,hS⟩
    have h : (t : ℝ) ≤ (ResidueRounding.score (label (rows i).val) z : ℝ) :=
      (feasibleZ i).trans_eq (scoreZ i).symm
    have same : (rows i).val = S := congrArg Subtype.val hi
    rw [same] at h
    exact_mod_cast h
  have tight' (u v : Bool) :
      ∃ A ∈ F, decide (0 ∈ A) = u ∧ decide (1 ∈ A) = v ∧ ResidueRounding.score A z = t := by
    obtain ⟨i,hu,hv,eq⟩ := corners u v
    refine ⟨label (rows i).val,mem_image_of_mem _ (rows i).property,?_⟩
    have hu' : decide (0 ∈ label (rows i).val) = u := by
      rw [← ea]
      cases u
      · exact decide_eq_false (fun h => (of_decide_eq_false hu) ((memLabel _ a).mp h))
      · exact decide_eq_true ((memLabel _ a).mpr (of_decide_eq_true hu))
    have hv' : decide (1 ∈ label (rows i).val) = v := by
      rw [← eb]
      cases v
      · exact decide_eq_false (fun h => (of_decide_eq_false hv) ((memLabel _ b).mp h))
      · exact decide_eq_true ((memLabel _ b).mpr (of_decide_eq_true hv))
    refine ⟨hu',hv',?_⟩
    exact_mod_cast (scoreZ i).trans eq
  obtain ⟨y,hy,yrows⟩ := ResidueRounding.round_any_five F z cap t
    box
    (by rw [← ea, zE]; exact odd a ma)
    (by rw [← eb, zE]; exact odd b mb)
    (by dsimp [t]; omega)
    feasible' (fun A hA B hB => ⟨anti A hA B hB,anti B hB A hA,pair A hA B hB⟩) tight'
  let v : ↥(groups M) → ℤ := y ∘ e
  have vbox (g : ↥(groups M)) : 0 ≤ v g ∧ v g ≤ groupCapacity r g := by
    simpa [v,capE] using hy (e g)
  have yOutside (j : Fin 5) (h : ¬∃ g, e g = j) : y j = 0 := by
    have b := hy j
    rw [capOutside j h] at b
    omega
  have vrows (i : Fin (m+1)) : t ≤ originalRows (groupMember rows) (fun _ => 0) v i := by
    have row := yrows _ (mem_image_of_mem label (rows i).property)
    rw [signedEq y yOutside] at row
    simpa [originalRows,v] using row
  obtain ⟨v',ev,evle⟩ := grid_of_counts M rows onto even t v vbox vrows
  rw [grid] at ev
  have absurd : t ≤ p := (Option.some.inj ev).symm ▸ evle
  dsimp [t] at absurd
  omega


/-- At even radius, a complete order of an inclusion antichain on at most five occupied
membership patterns excludes a two-point gap when at most two changes occur in each pattern
other than the two distinct designated patterns. -/
theorem real_lt_grid_add_two_of_at_most_five_patterns {k m r : ℕ} (M : Finset (Finset (Fin k)))
    (antichain : ∀ S ∈ M, ∀ T ∈ M, S ⊆ T → S = T)
    (rows : Fin (m + 1) → ↥M) (onto : Function.Surjective rows)
    (small : (groups M).card ≤ 5)
    (a b : ↥(groups M)) (ab : a ≠ b)
    (bound : ∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2)
    (even : r % 2 = 0) (p : ℤ) (grid : groupedBest M r rows = some p)
    (s : ℝ) (hs : s ∈ realScores M r rows) : s < (p : ℝ) + 2 := by
  classical
  let f := (Fintype.equivFin ↥(groups M)).toEmbedding.trans
    (Fin.castLEEmb (show Fintype.card ↥(groups M) ≤ 5 by simpa using small))
  let u := Equiv.swap (f a) (0 : Fin 5)
  have ua : u (f a) = 0 := Equiv.swap_apply_left _ _
  have ub : u (f b) ≠ 0 := fun h =>
    ab (f.injective (u.injective (ua.trans h.symm)))
  let v := Equiv.swap (u (f b)) (1 : Fin 5)
  have va : v 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm ub) (by decide)
  have vb : v (u (f b)) = 1 := Equiv.swap_apply_left _ _
  let e := (f.trans u.toEmbedding).trans v.toEmbedding
  have e0 : e a = 0 := by change v (u (f a)) = 0; rw [ua,va]
  have e1 : e b = 1 := vb
  exact no_gap_five M antichain rows onto e a b ab e0 e1 bound even p grid s hs

end D5.S3.Combinatorics.Polycubes.GroupedFivePatternRounding
