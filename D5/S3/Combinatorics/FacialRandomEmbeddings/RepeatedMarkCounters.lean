/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/RepeatedMarkCounters
   mirror-E: none(waiver:literal-repeated-mark-observation)
   anchors: []
   utility: none
   digest: Actual repeated unconditioned physical mark likelihood factors through per-site counters and six sentinels. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.DiamondMarkTomography
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.RepeatedMarkCounters
open DiamondMarkTomography

noncomputable section

/-- The actual nonzero mark alphabet. It is exhaustive on every nonempty
physical cap-mask sector; zero is an exclusive observation of the empty sector. -/
def value (a : Fin 4) : ℕ :=
  if a = 0 then 1 else if a = 1 then 2 else if a = 2 then 3 else 6

def indicator (a : Fin 4) (b : ℕ) : ℂ :=
  if b = value a then 1 else 0

private def singletonRatio (a : Fin 4) : ℂ :=
  if a = 3 then 0 else if a = 0 then 23/42 else 115/72

private def bulkRatio (a : Fin 4) : ℂ :=
  if a = 0 then 23/7 else 0

private theorem probeC_ratio (a : Fin 4) :
    probeC (indicator a) = probeT (indicator a) * singletonRatio a := by
  fin_cases a <;> norm_num [probeC,probeT,indicator,value,singletonRatio]

private theorem probeB_ratio (a : Fin 4) :
    probeB (indicator a) = probeT (indicator a) * bulkRatio a := by
  fin_cases a <;> norm_num [probeB,probeT,indicator,value,bulkRatio]

/-- None is the sentinel (a six was actually seen), some j records the
number of 2/3 observations at that site. No observation order is retained. -/
def mid (a : Fin 4) : Prop := a = 1 ∨ a = 2

def midCount {r : ℕ} (z : Fin r → Fin 4) : ℕ := by
  classical
  exact (Finset.univ.filter fun t => mid (z t)).card

def counter {r : ℕ} (z : Fin r → Fin 4) : Option ℕ := by
  classical
  exact if ∃ t, z t = 3 then none else some (midCount z)

def singletonCounterWeight (r : ℕ) : Option ℕ → ℂ
  | none => 0
  | some j => (23/42:ℂ)^(r-j)*(115/72:ℂ)^j

def bulkCounterWeight (r : ℕ) (c : Option ℕ) : ℂ :=
  if c = some 0 then (23/7:ℂ)^r else 0

open Classical in
private theorem counter_complement {r : ℕ} (z : Fin r → Fin 4) :
    (Finset.univ.filter fun t => ¬mid (z t)).card = r-midCount z := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun t => mid (z t)
  have he : Finset.univ.filter (fun t => ¬mid (z t)) =
      Finset.univ \ S := by
    ext t
    simp [S]
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  simp [S,midCount]

private theorem singletonCounter_product {r : ℕ} (z : Fin r → Fin 4) :
    (∏ t, singletonRatio (z t)) = singletonCounterWeight r (counter z) := by
  classical
  unfold counter
  split
  · rename_i h
    obtain ⟨t,ht⟩ := h
    simp only [singletonCounterWeight]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [singletonRatio,ht])
  · rename_i h
    have hpoint (t : Fin r) : singletonRatio (z t) =
        if mid (z t) then (115/72:ℂ) else 23/42 := by
      have hn : z t ≠ 3 := fun h3 => h ⟨t,h3⟩
      generalize ht : z t = a at *
      fin_cases a <;> simp_all [singletonRatio,mid]
    simp_rw [hpoint]
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const,counter_complement]
    simp only [singletonCounterWeight,midCount]
    ring

private theorem bulkCounter_product {r : ℕ} (z : Fin r → Fin 4) :
    (∏ t, bulkRatio (z t)) = bulkCounterWeight r (counter z) := by
  classical
  by_cases hz : ∃ t,z t=3
  · obtain ⟨t,ht⟩ := hz
    rw [counter,if_pos ⟨t,ht⟩]
    simp [bulkCounterWeight]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [bulkRatio,ht])
  · rw [counter,if_neg hz]
    by_cases hj : midCount z=0
    · have hall (t : Fin r) : z t=0 := by
        have hn : ¬mid (z t) := by
          intro hmid
          have hp : 0 < midCount z :=
            Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmid⟩⟩
          exact (Nat.ne_of_gt hp) hj
        have hs : z t≠3 := fun h3 => hz ⟨t,h3⟩
        generalize ht : z t=a at *
        fin_cases a <;> simp_all [mid]
      simp [bulkCounterWeight,hj,bulkRatio,hall]
      rw [div_pow]
    · have hp : 0<midCount z := Nat.pos_of_ne_zero hj
      obtain ⟨t,ht⟩ := Finset.card_pos.mp hp
      have hmid : mid (z t) := (Finset.mem_filter.mp ht).2
      have hn : z t≠0 := by
        intro h0
        simp [mid,h0] at hmid
      simp only [bulkCounterWeight,Option.some.injEq,hj,ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [bulkRatio,hn])

/-- Repeated independent draws of one fixed cap mask, each factor
defined directly by the previously proved literal raw-word moment. -/
def law {m r : ℕ} (A : Finset (Fin (m+2)))
    (x : Fin r → Fin (m+2) → Fin 4) : ℂ :=
  ∏ t, moment (fun B => if B=A then 1 else 0) (fun i => indicator (x t i))

def throughReference {m r : ℕ} (x : Fin r → Fin (m+2) → Fin 4) : ℂ :=
  ∏ t,∏ i, probeT (indicator (x t i))

def observation {m r : ℕ} (x : Fin r → Fin (m+2) → Fin 4) :
    Fin (m+2) → Option ℕ := fun i=>counter (fun t=>x t i)

def counterLikelihood {m : ℕ} (r : ℕ) (A : Finset (Fin (m+2)))
    (c : Fin (m+2) → Option ℕ) : ℂ :=
  ∏ i, if i∈A then if A.card=1 then singletonCounterWeight r (c i)
                    else bulkCounterWeight r (c i)
       else 1

private theorem literal_row {m : ℕ} (A : Finset (Fin (m+2))) (hA : A.Nonempty)
    (y : Fin (m+2) → Fin 4) :
    moment (fun B=>if B=A then 1 else 0) (fun i=>indicator (y i)) =
      nonemptySectorProduct (fun i=>indicator (y i)) A := by
  classical
  rw [physical_all_regime_moment]
  have ha : (∅ : Finset (Fin (m+2))) ≠ A := by
    intro he
    exact hA.ne_empty he.symm
  simp only [if_neg ha,zero_mul,zero_div,zero_add]
  rw [Finset.sum_eq_single A]
  · simp [hA]
  · intro B _ hBA
    simp [hBA]
  · simp

private theorem local_ratio {m : ℕ} (A : Finset (Fin (m+2)))
    (y : Fin (m+2) → Fin 4) :
    nonemptySectorProduct (fun i=>indicator (y i)) A =
    (∏ i,probeT (indicator (y i))) *
      (∏ i,if i∈A then if A.card=1 then singletonRatio (y i)
         else bulkRatio (y i) else 1) := by
  classical
  rw [←Finset.prod_mul_distrib]
  unfold nonemptySectorProduct
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i∈A <;> by_cases hc : A.card=1 <;>
    simp [hi,hc,probeC_ratio,probeB_ratio]

/-- Exact physical likelihood factorization for every nonempty fixed mask.
The reference measure is the all-through product law, even though its
mask need not be a physical nonempty state. -/
theorem actual_repeated_nonempty_likelihood {m r : ℕ}
    (A : Finset (Fin (m+2))) (hA : A.Nonempty)
    (x : Fin r → Fin (m+2) → Fin 4) :
    law A x = throughReference x * counterLikelihood r A (observation x) := by
  classical
  unfold law throughReference
  simp_rw [literal_row A hA,local_ratio A,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  unfold counterLikelihood
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i∈A
  · by_cases hc : A.card=1
    · simpa [hi,hc,observation] using singletonCounter_product (fun t=>x t i)
    · simpa [hi,hc,observation] using bulkCounter_product (fun t=>x t i)
  · simp [hi]

/-- Exact source-weight reconstruction identity on every observation fibre.
It is the cross-multiplied form of a common conditional-reference lift;
in particular it is valid without division at zero-probability fibres. -/
theorem actual_nonempty_counter_reconstruction {m r : ℕ}
    (A : Finset (Fin (m+2))) (hA : A.Nonempty)
    (x : Fin r → Fin (m+2) → Fin 4) :
    law A x *
      (∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin (m+2) → Fin 4 =>
        observation y=observation x), throughReference y) =
    throughReference x *
      (∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin (m+2) → Fin 4 =>
        observation y=observation x), law A y) := by
  classical
  let F := Finset.univ.filter (fun y : Fin r → Fin (m+2) → Fin 4 =>
    observation y=observation x)
  let L := counterLikelihood r A (observation x)
  change law A x*(∑ y∈F,throughReference y)=throughReference x*(∑ y∈F,law A y)
  have h (y) (hy : y∈F) : law A y=throughReference y*L := by
    rw [actual_repeated_nonempty_likelihood A hA y]
    rw [(Finset.mem_filter.mp hy).2]
  rw [actual_repeated_nonempty_likelihood A hA x]
  change (throughReference x*L)*(∑ y∈F,throughReference y)=_
  have hs : (∑ y∈F,law A y)=(∑ y∈F,throughReference y*L) := Finset.sum_congr rfl h
  rw [hs,←Finset.sum_mul]
  ring

private def throughEntry (a : Fin 4) : ℝ :=
  if a=0 then 7/23 else if a=2 then 8/23 else 4/23

private theorem throughEntry_pos (a : Fin 4) : 0<throughEntry a := by
  fin_cases a <;> norm_num [throughEntry]

private theorem throughEntry_cast (a : Fin 4) :
    probeT (indicator a) = (throughEntry a : ℂ) := by
  fin_cases a <;> norm_num [probeT,indicator,value,throughEntry]

private def referenceReal {m r : ℕ} (x : Fin r → Fin (m+2) → Fin 4) : ℝ :=
  ∏ t,∏ i,throughEntry (x t i)

private theorem referenceReal_pos {m r : ℕ} (x : Fin r → Fin (m+2) → Fin 4) :
    0<referenceReal x := by
  unfold referenceReal
  exact Finset.prod_pos fun t _=>Finset.prod_pos fun i _=>throughEntry_pos (x t i)

private theorem referenceReal_cast {m r : ℕ} (x : Fin r → Fin (m+2) → Fin 4) :
    throughReference x = (referenceReal x : ℂ) := by
  simp only [throughReference,referenceReal,throughEntry_cast,Complex.ofReal_prod]

/-- The reference fibre denominator is strictly positive and the same
normalized conditional kernel reconstructs the literal physical distribution
for every nonempty fixed cap mask. -/
theorem actual_nonempty_counter_conditional_lift {m r : ℕ}
    (A : Finset (Fin (m+2))) (hA : A.Nonempty)
    (x : Fin r → Fin (m+2) → Fin 4) :
    law A x =
      (throughReference x /
        (∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin (m+2) → Fin 4 =>
          observation y=observation x), throughReference y)) *
        (∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin (m+2) → Fin 4 =>
          observation y=observation x), law A y) := by
  classical
  let F := Finset.univ.filter (fun y : Fin r → Fin (m+2) → Fin 4 =>
    observation y=observation x)
  have hx : x∈F := by simp [F]
  have hmass : 0<(∑ y∈F,referenceReal y) :=
    Finset.sum_pos (fun y _=>referenceReal_pos y) ⟨x,hx⟩
  have hcast : (∑ y∈F,throughReference y) =
      ((∑ y∈F,referenceReal y : ℝ):ℂ) := by
    simp only [referenceReal_cast,Complex.ofReal_sum]
  have hn : (∑ y∈F,throughReference y) ≠ 0 := by
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hmass)
  change law A x = (throughReference x/(∑ y∈F,throughReference y))*(∑ y∈F,law A y)
  have hcross := actual_nonempty_counter_reconstruction A hA x
  change law A x*(∑ y∈F,throughReference y) = throughReference x*(∑ y∈F,law A y) at hcross
  calc
    law A x = (law A x*(∑ y∈F,throughReference y))/(∑ y∈F,throughReference y) := by
      field_simp
    _ = (throughReference x*(∑ y∈F,law A y))/(∑ y∈F,throughReference y) := by rw [hcross]
    _ = _ := by ring

#print axioms actual_repeated_nonempty_likelihood
#print axioms actual_nonempty_counter_reconstruction
#print axioms actual_nonempty_counter_conditional_lift
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.RepeatedMarkCounters
