/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/GraphColoring/RoseWindow/RozmanSelfReverse
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: none
   digest: Rose window family (iii) admits no self-reverse distance magic labeling. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseAutBound
import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RozmanGraphExclusion

/-! # Self-reverse distance magic in Rose window family (iii) -/

namespace Rozman

open scoped BigOperators

instance paperGraphDecidableAdj (m : ℕ) (ε : ℤ) : DecidableRel (paperGraph m ε).Adj :=
  roseDecidableAdj _ _

/-- Negation of the symmetric set of odd integer labels for a graph on `2*n` vertices. -/
def labelNeg (n : ℕ) : Equiv.Perm (LabelValue n) where
  toFun z := ⟨-z.val, by
    obtain ⟨ho, hlo, hhi⟩ := z.prop
    exact ⟨ho.neg, by omega, by omega⟩⟩
  invFun z := ⟨-z.val, by
    obtain ⟨ho, hlo, hhi⟩ := z.prop
    exact ⟨ho.neg, by omega, by omega⟩⟩
  left_inv z := Subtype.ext (neg_neg z.val)
  right_inv z := Subtype.ext (neg_neg z.val)

private theorem rose_neighbor_sum {n : ℕ} [NeZero n] {a s : ZMod n}
    (ha : a ≠ 0) (hs : s ≠ 0) (hs₂ : s + s ≠ 0)
    (h₁ : (1 : ZMod n) ≠ 0) (h₂ : (1 : ZMod n) + 1 ≠ 0)
    (f : Vertex n → ℤ) (x : Vertex n) :
    ∑ y ∈ (rose a s).neighborFinset x, f y = ∑ j : Fin 4, f (port a s x j) := by
  let r := if x.1 then s else 1
  have hr : r ≠ 0 := by dsimp [r]; split <;> assumption
  have hr₂ : r + r ≠ 0 := by dsimp [r]; split <;> assumption
  have hstep : x.2 + r ≠ x.2 - r := by
    intro h
    apply hr₂
    linear_combination h
  have hspoke : x.2 ≠ (if x.1 then x.2 + a else x.2 - a) := by
    intro h
    apply ha
    split at h
    · linear_combination -h
    · linear_combination h
  have hi : Function.Injective (port a s x) := by
    intro j k h
    fin_cases j <;> fin_cases k <;>
      simp [port, ← show r = (if x.1 then s else 1) from rfl, hstep, hstep.symm,
        hspoke, hspoke.symm] at h ⊢
  have hn (j : Fin 4) : port a s x j ≠ x := by
    intro h
    fin_cases j
    · apply hr
      simpa [port, r] using congrArg Prod.snd h
    · apply hr
      simpa [port, r] using congrArg Prod.snd h
    · simpa [port] using congrArg Prod.fst h
    · simpa [port] using congrArg Prod.fst h
  symm
  apply Finset.sum_bij (fun j _ => port a s x j)
  · intro j _
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hn j, j, rfl⟩
  · intro j _ k _ h
    exact hi h
  · intro y hy
    obtain ⟨_, j, h⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
    exact ⟨j, Finset.mem_univ _, h⟩
  · intros
    rfl

private theorem small_intCast_ne_zero {n : ℕ} {z : ℤ}
    (hz : z ≠ 0) (hlt : |z| < (n : ℤ)) : (z : ZMod n) ≠ 0 :=
  fun h => hz (Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd z n).mp h) hlt)

/-- An ordinary distance magic labeling of the paper graph forces the surviving congruence. -/
theorem paper_labeling_necessary_congruence (m : ℕ) (ε : ℤ) (hm : 0 < m)
    (he : ε = 1 ∨ ε = -1) :
    letI : NeZero (12 * m) := ⟨by omega⟩
    ∀ l : Vertex (12 * m) ≃ LabelValue (12 * m),
      NeighborSumsZero (paperGraph m ε) (fun v => (l v).val) →
        (m : ℤ) ≡ 2 * ε [ZMOD 8] := by
  let : NeZero (12 * m) := ⟨by omega⟩
  intro l hz
  let q : ℤ := 3 * ε * (m : ℤ)
  let a : ZMod (12 * m) := (-(q + 2) : ℤ)
  let s : ZMod (12 * m) := (1 - q : ℤ)
  have hq : q = 3 * (m : ℤ) ∨ q = -(3 * (m : ℤ)) := by
    rcases he with h | h <;> simp [q, h, neg_mul]
  have e : rose a s ≃g paperGraph m ε := by
    unfold a s paperGraph
    by_cases h : ε = 1
    · subst ε
      push_cast
      convert negateIndices (-(3 * (m : ZMod (12 * m)) + 2))
        (-(3 * (m : ZMod (12 * m)) - 1)) using 1 <;> simp [q, sub_eq_add_neg, add_comm]
    · have hneg := he.resolve_left h
      subst ε
      have eq : rose ((-(q + 2) : ℤ) : ZMod (12 * m)) ((1 - q : ℤ) : ZMod (12 * m)) =
          rose (3 * (m : ZMod (12 * m)) + 2 * ((-1 : ℤ) : ZMod (12 * m)))
            (3 * (m : ZMod (12 * m)) - ((-1 : ℤ) : ZMod (12 * m))) := by
        push_cast
        simp only [q, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_natCast]
        congr 1 <;> ring
      rw [eq]
  let f (v : Vertex (12 * m)) : ℤ := (l (e v)).val
  have hz' : NeighborSumsZero (rose a s) f := labeling_transport e _ hz
  have ha : a ≠ 0 := by
    apply small_intCast_ne_zero
    · rcases hq with h | h <;> omega
    · rw [abs_lt]
      push_cast
      rcases hq with h | h <;> omega
  have hs : s ≠ 0 := by
    apply small_intCast_ne_zero
    · rcases hq with h | h <;> omega
    · rw [abs_lt]
      push_cast
      rcases hq with h | h <;> omega
  have hs₂ : s + s ≠ 0 := by
    change ((1 - q : ℤ) : ZMod (12 * m)) + ((1 - q : ℤ) : ZMod (12 * m)) ≠ 0
    rw [← Int.cast_add]
    apply small_intCast_ne_zero
    · rcases hq with h | h <;> omega
    · rw [abs_lt]
      push_cast
      rcases hq with h | h <;> omega
  have h₁ : (1 : ZMod (12 * m)) ≠ 0 := by
    rw [← Int.cast_one]
    apply small_intCast_ne_zero <;> norm_num <;> omega
  have h₂ : (1 : ZMod (12 * m)) + 1 ≠ 0 := by
    rw [← Int.cast_one, ← Int.cast_add]
    apply small_intCast_ne_zero <;> norm_num <;> omega
  let x (i : ℤ) := f (false, (i : ZMod (12 * m)))
  let y (i : ℤ) := f (true, (i : ZMod (12 * m)))
  have period (b : Bool) : Function.Periodic (fun i : ℤ => f (b, (i : ZMod (12 * m)))) (12 * m) := by
    intro i
    have hp : ((12 * (m : ℤ) : ℤ) : ZMod (12 * m)) = 0 := by
      rw [show 12 * (m : ℤ) = ((12 * m : ℕ) : ℤ) by simp, Int.cast_natCast,
        ZMod.natCast_self]
    dsimp only
    rw [Int.cast_add, hp, add_zero]
  have hEq : KernelEquations q x y := by
    constructor <;> intro i
    · have h := hz' (false, (i : ZMod (12 * m)))
      rw [rose_neighbor_sum ha hs hs₂ h₁ h₂] at h
      have hspoke : (i : ZMod (12 * m)) - a = ((i + (q + 1 + 1) : ℤ) : ZMod (12 * m)) := by
        simp only [a, Int.cast_neg, Int.cast_add, Int.cast_one]
        ring
      rw [Fin.sum_univ_four] at h
      simpa [x, y, port, hspoke, add_assoc] using h
    · have h := hz' (true, (i : ZMod (12 * m)))
      rw [rose_neighbor_sum ha hs hs₂ h₁ h₂] at h
      have hspoke : (i : ZMod (12 * m)) + a = ((i - (q + 1 + 1) : ℤ) : ZMod (12 * m)) := by
        simp only [a, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_one]
        ring
      rw [Fin.sum_univ_four] at h
      simpa [x, y, s, port, hspoke, add_assoc] using h
  have hne : x 0 ≠ x (0 + 6 * (m : ℤ)) := by
    intro h
    have hidx := congrArg Prod.snd (e.injective (l.injective (Subtype.ext h)))
    change ((0 : ℤ) : ZMod (12 * m)) = ((0 + 6 * (m : ℤ) : ℤ) : ZMod (12 * m)) at hidx
    have hshift : ((6 * (m : ℤ) : ℤ) : ZMod (12 * m)) ≠ 0 := by
      apply small_intCast_ne_zero
      · omega
      · rw [abs_lt]
        push_cast
        omega
    exact hshift (by simpa using hidx.symm)
  have h := kernel_necessary_congruence hq (period false) (period true)
    (fun i => (l (e (false, i))).prop.1) (fun i => (l (e (true, i))).prop.1) hEq ⟨0, hne⟩
  change (m : ℤ) % 8 = (2 * ε) % 8
  rcases he with he | he
  · simp only [q, he, mul_one] at h ⊢
    omega
  · simp only [q, he, mul_neg, mul_one] at h ⊢
    omega

/-- No member of Rose window family (iii) admits a self-reverse distance magic labeling. -/
theorem no_paper_self_reverse_labeling (m : ℕ) (ε : ℤ) (hm : 0 < m)
    (he : ε = 1 ∨ ε = -1) :
    letI : NeZero (12 * m) := ⟨by omega⟩
    ¬ ∃ l : Vertex (12 * m) ≃ LabelValue (12 * m),
      (∀ x, ∑ y ∈ (paperGraph m ε).neighborFinset x, (l y).val = 0) ∧
      ∀ x y, (paperGraph m ε).Adj (l.symm (labelNeg _ (l x))) (l.symm (labelNeg _ (l y))) ↔
        (paperGraph m ε).Adj x y := by
  let : NeZero (12 * m) := ⟨by omega⟩
  rintro ⟨l, hz, hadj⟩
  have hc := paper_labeling_necessary_congruence m ε hm he l hz
  obtain ⟨t, hmt, ho, htc, ⟨e⟩⟩ := paperGraph_normalizes he hc
  let : NeZero t := ⟨by obtain ⟨k, hk⟩ := ho; omega⟩
  change paperGraph m ε ≃g rose (a t ε) (s t ε) at e
  let τ : Equiv.Perm (Vertex (12 * m)) := (l.trans (labelNeg _)).trans l.symm
  have hτ (x y : Vertex (12 * m)) :
      (paperGraph m ε).Adj (τ x) (τ y) ↔ (paperGraph m ε).Adj x y := hadj x y
  let g : NormalizedAut t ε :=
    ⟨(e.symm.toEquiv.trans τ).trans e.toEquiv, by
      intro x y
      change (rose (a t ε) (s t ε)).Adj (e (τ (e.symm x))) (e (τ (e.symm y))) ↔ _
      rw [e.map_adj_iff, hτ, e.symm.map_adj_iff]⟩
  have hN : 12 * m = N t := hmt ▸ paperGraph_even t
  let c : LabelValue (12 * m) ≃ LabelValue (N t) :=
    { toFun := fun z => ⟨z.val, by simpa only [← hN] using z.prop⟩
      invFun := fun z => ⟨z.val, by simpa only [hN] using z.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let L : Vertex (N t) ≃ LabelValue (N t) := (e.symm.toEquiv.trans l).trans c
  have hzL : NeighborSumsZero (rose (a t ε) (s t ε)) (fun x => (L x).val) :=
    labeling_transport e.symm (fun x => (l x).val) hz
  have hrL (x : Vertex (N t)) : (L (g.val x)).val = -(L x).val := by
    change (l (e.symm (e (τ (e.symm x))))).val = -(l (e.symm x)).val
    rw [e.symm_apply_apply]
    change (l (l.symm (labelNeg _ (l (e.symm x))))).val = _
    rw [l.apply_symm_apply]
    rfl
  have hinj : Function.Injective (fun x => (L x).val) :=
    fun _ _ h => L.injective (Subtype.ext h)
  have hnonzero (x : Vertex (N t)) : (L x).val ≠ 0 := by
    obtain ⟨i, hi⟩ := (L x).prop.1
    omega
  obtain ⟨hsq, hfp⟩ := reversal_square_and_fixedPointFree g hinj hnonzero hrL
  obtain ⟨j, k, hk⟩ := normalized_all_involutions_of_odd_parameter ho he htc g hsq hfp
  let L' : Vertex (N t) ≃ LabelValue (N t) := k.val.symm.trans L
  have hzL' : NeighborSumsZero (rose (a t ε) (s t ε)) (fun x => (L' x).val) :=
    labeling_transport (autToIso k).symm (fun x => (L x).val) hzL
  have hrL' (x : Vertex (N t)) :
      (L' ((normalizedRepresentative htc j).val x)).val = -(L' x).val :=
    reversal_after_conjugation (l := fun v => (L v).val) hrL hk x
  exact no_normalized_representative_labeling he htc j ⟨L', hzL', hrL'⟩

end Rozman
