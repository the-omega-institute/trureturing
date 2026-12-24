/- GID: D5/S3/Combinatorics/Polycubes/BalancedFillProbe
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/BalancedFillProbe
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equal-gap axes admit optimal probes within one parity step, and the bound is sharp. -/
import D5.S3.Combinatorics.Polycubes.OrderedFillProbe

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.BalancedFillProbe

open Function
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open scoped BigOperators

section ParityTransfer

private theorem total_update {d : ℕ} (f : Fin d → ℤ) (i : Fin d) (v : ℤ) :
    ∑ j, update f i v j = (∑ j, f j) + v - f i := by
  have hi : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
  rw [← Finset.sum_erase_add _ _ hi, ← Finset.sum_erase_add _ f hi, update_self]
  have hrest : (∑ j ∈ Finset.univ.erase i, update f i v j) =
      ∑ j ∈ Finset.univ.erase i, f j :=
    Finset.sum_congr rfl fun j hj => update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [hrest]
  ring

private theorem probeDot_update {d r : ℕ} (t : Fin d → Fin (r+1)) (s : Fin d → ℤ)
    (i : Fin d) (x : Fin (r+1)) :
    probeDot (update t i x) s = probeDot t s + 2*s i*((x.val : ℤ)-(t i).val) := by
  let f (j : Fin d) (a : Fin (r+1)) := s j * (2 * (a.val : ℤ) - r)
  change (∑ j, f j (update t i x j)) = (∑ j, f j (t j)) + _
  simp_rw [Function.apply_update]
  rw [total_update]
  dsimp [f]
  ring

private theorem probeDot_swap {d r : ℕ} (t : Fin d → Fin (r+1)) (s : Fin d → ℤ)
    {i j : Fin d} (hij : i ≠ j) :
    probeDot t (s ∘ Equiv.swap i j) = probeDot t s +
      2*((t j).val-(t i).val : ℤ)*(s i-s j) := by
  have hcomp : t ∘ Equiv.swap i j = update (update t i (t j)) j (t i) := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [hij]
    · by_cases hkj : k = j
      · subst k
        simp
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
  have htrans : probeDot t (s ∘ Equiv.swap i j) = probeDot (t ∘ Equiv.swap i j) s := by
    apply Fintype.sum_equiv (Equiv.swap i j)
    simp
  rw [htrans, hcomp, probeDot_update, probeDot_update, update_of_ne hij.symm]
  ring

private theorem probeMin_le_stepToward {d r : ℕ} (A : Finset (Fin d → ℤ)) (hA : A.Nonempty)
    (t : Fin d → Fin (r+1)) {i j : Fin d} (hij : i ≠ j)
    (hSym : ∀ s ∈ A, s ∘ Equiv.swap i j ∈ A)
    (hgap : (t i).val + 1 < (t j).val)
    (x y : Fin (r+1)) (hx : x.val = (t i).val+1) (hy : y.val = (t j).val-1) :
    probeMin A hA t ≤ probeMin A hA (update (update t i x) j y) := by
  classical
  let u := update (update t i x) j y
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hA.image (probeDot u)))
  change probeDot u s = probeMin A hA u at he
  rw [← he]
  have hu : probeDot u s = probeDot t s + 2*(s i-s j) := by
    unfold u
    rw [probeDot_update, probeDot_update, update_of_ne hij.symm, hx, hy]
    rw [Nat.cast_sub (by omega : 1 ≤ (t j).val)]
    push_cast
    ring
  by_cases hsign : s j ≤ s i
  · exact (probeMin_le_dot A hA t hs).trans (by rw [hu]; omega)
  · refine (probeMin_le_dot A hA t (hSym s hs)).trans ?_
    rw [probeDot_swap t s hij, hu]
    have hstep : (1 : ℤ) ≤ (t j).val - (t i).val := by omega
    have hprod := mul_le_mul_of_nonpos_right hstep (show s i-s j ≤ 0 by omega)
    nlinarith only [hprod]

end ParityTransfer

section SortedTransfer

/-- Move one step from an upper to a lower level without losing monotonicity.
The indices move inside the interval on which a given weight is constant. -/
private theorem exists_sorted_transfer_indices {d r : ℕ} (w : Fin d → ℤ)
    (t : Fin d → Fin (r+1)) (hw : Monotone w) (ht : Monotone t)
    (i j : Fin d) (hwEq : w i = w j) (hgap : (t i).val+1 < (t j).val) :
    ∃ a b : Fin d, a < b ∧ w a = w b ∧
      t a = t i ∧ t b = t j ∧
      ∃ x y : Fin (r+1), x.val = (t a).val+1 ∧ y.val = (t b).val-1 ∧
        Monotone (update (update t a x) b y) := by
  classical
  have hij : i < j := by
    by_contra! h
    have hle := ht h
    exact (Nat.not_lt_of_ge (show (t j).val ≤ (t i).val+1 from
      (show (t j).val ≤ (t i).val from hle).trans (Nat.le_succ _))) hgap
  let lower := Finset.univ.filter (fun k => t k = t i)
  let upper := Finset.univ.filter (fun k => t k = t j)
  have hl : lower.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hu : upper.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let a := lower.max' hl
  let b := upper.min' hu
  have ha : t a = t i := (Finset.mem_filter.mp (Finset.max'_mem lower hl)).2
  have hb : t b = t j := (Finset.mem_filter.mp (Finset.min'_mem upper hu)).2
  have hi : i ∈ lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hj : j ∈ upper := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hia : i ≤ a := Finset.le_max' lower i hi
  have hbj : b ≤ j := Finset.min'_le upper j hj
  have hab : a < b := by
    by_contra! h
    have hle : (t b).val ≤ (t a).val := ht h
    rw [ha,hb] at hle
    omega
  have hweights : w a = w b :=
    le_antisymm (hw hab.le) ((hw hbj).trans (hwEq.ge.trans (hw hia)))
  have hgap' : (t a).val + 1 < (t b).val := by rw [ha,hb]; exact hgap
  have hra := (t a).isLt
  have hrb := (t b).isLt
  let x : Fin (r+1) := ⟨(t a).val+1, by omega⟩
  let y : Fin (r+1) := ⟨(t b).val-1, by omega⟩
  have hxy : x ≤ y := by change (t a).val+1 ≤ (t b).val-1; omega
  have hAfter (k : Fin d) (hk : a < k) : x ≤ t k := by
    have hne : t k ≠ t a := by
      intro he
      have hMem : k ∈ lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans ha⟩
      exact hk.not_ge (Finset.le_max' _ _ hMem)
    have hlt : t a < t k := lt_of_le_of_ne (ht hk.le) hne.symm
    exact hlt
  have hBefore (k : Fin d) (hk : k < b) : t k ≤ y := by
    have hne : t k ≠ t b := by
      intro he
      have hMem : k ∈ upper := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans hb⟩
      exact hk.not_ge (Finset.min'_le _ _ hMem)
    have hlt : t k < t b := lt_of_le_of_ne (ht hk.le) hne
    change (t k).val ≤ (t b).val-1
    have hlt' : (t k).val < (t b).val := hlt
    omega
  refine ⟨a,b,hab,hweights,ha,hb,x,y,rfl,rfl,?_⟩
  intro α β hle
  obtain he | hlt := hle.eq_or_lt
  · subst β
    rfl
  by_cases haα : α = a
  · subst α
    by_cases hbβ : β = b
    · subst β
      simpa [update_of_ne hab.ne] using hxy
    · simp only [update_of_ne hab.ne, update_self, update_of_ne hbβ, update_of_ne hlt.ne.symm]
      exact hAfter _ hlt
  · by_cases hbα : α = b
    · subst α
      simp only [update_self, update_of_ne hlt.ne.symm,
        update_of_ne (hab.trans hlt).ne.symm]
      exact le_trans (by change (t b).val-1 ≤ (t b).val; omega) (ht hlt.le)
    · by_cases haβ : β = a
      · subst β
        simp only [update_of_ne hbα, update_of_ne haα, update_of_ne hab.ne, update_self]
        exact le_trans (ht hlt.le) (by change (t a).val ≤ (t a).val+1; omega)
      · by_cases hbβ : β = b
        · subst β
          simp only [update_of_ne hbα, update_of_ne haα, update_self]
          exact hBefore _ hlt
        · simpa only [update_of_ne haα, update_of_ne hbα, update_of_ne haβ,
            update_of_ne hbβ] using ht hlt.le

end SortedTransfer

section ParityTransfer

private def energy {d r : ℕ} (t : Fin d → Fin (r+1)) : ℤ := ∑ i, ((t i).val : ℤ)^2

private theorem energy_update {d r : ℕ} (t : Fin d → Fin (r+1)) (i : Fin d)
    (x : Fin (r+1)) :
    energy (update t i x) = energy t + (x.val : ℤ)^2 - ((t i).val : ℤ)^2 := by
  let f (_ : Fin d) (a : Fin (r+1)) : ℤ := (a.val : ℤ)^2
  change (∑ j, f j (update t i x j)) = (∑ j, f j (t j)) + f i x - f i (t i)
  simp_rw [Function.apply_update]
  exact total_update _ _ _

private theorem exists_balanced_dominating {d r : ℕ} (w : Fin d → ℤ)
    (A : Finset (Fin d → ℤ)) (hA : A.Nonempty)
    (hw : Monotone w) (hsym : ∀ i j, w i = w j → ∀ s ∈ A, s ∘ Equiv.swap i j ∈ A)
    (t : Fin d → Fin (r+1)) (ht : Monotone t) (hpos : ∀ i, r ≤ 2 * (t i).val) :
    ∃ u : Fin d → Fin (r+1), Monotone u ∧ (∀ i, r ≤ 2*(u i).val) ∧
      (∀ i j, w i = w j → (u j).val ≤ (u i).val+1) ∧
      probeMin A hA t ≤ probeMin A hA u := by
  classical
  let available : Finset (Fin d → Fin (r+1)) :=
    Finset.univ.filter fun u => Monotone u ∧ (∀ i, r ≤ 2*(u i).val) ∧
      probeMin A hA t ≤ probeMin A hA u
  have hmem : t ∈ available := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hpos, le_rfl⟩
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image available energy ⟨t,hmem⟩
  obtain ⟨humono, hupos, huscore⟩ := (Finset.mem_filter.mp hu).2
  refine ⟨u, humono, hupos, ?_, huscore⟩
  intro i j he
  by_contra! hgap
  obtain ⟨a,b,hab,hwEq,ha,hb,x,y,hx,hy,hm⟩ :=
    exists_sorted_transfer_indices w u hw humono i j he hgap
  let v := update (update u a x) b y
  have hgap' : (u a).val+1 < (u b).val := by rw [ha,hb]; exact hgap
  have hposv (k : Fin d) : r ≤ 2*(v k).val := by
    have hp := hupos a
    by_cases hk : k = b
    · subst k
      simp only [v, update_self, hy]
      omega
    · by_cases haK : k = a
      · subst k
        simp only [v, update_of_ne hab.ne, update_self, hx]
        omega
      · simp [v, haK, hk, hupos]
  have hscorev : probeMin A hA t ≤ probeMin A hA v :=
    huscore.trans (probeMin_le_stepToward A hA u hab.ne (hsym a b hwEq) hgap' x y hx hy)
  have hv : v ∈ available := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, hposv, hscorev⟩
  have henergy : energy v = energy u + 2 * ((u a).val-(u b).val+1 : ℤ) := by
    unfold v
    rw [energy_update, energy_update, update_of_ne hab.ne.symm, hx, hy]
    rw [Nat.cast_sub (by omega : 1 ≤ (u b).val)]
    push_cast
    ring
  have hle := hmin v hv
  omega

end ParityTransfer

section Rectangle

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.FillTimePeriodicity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

variable {d k r : ℕ} {left right : Fin d → ℕ}

private theorem aligned_formula (e : Fin k ≃ Axis left right)
    (t : Axis left right → Fin (r+1)) (i : Fin k) :
    alignedCoordinate t (e i) = 2*((alignProbe e t i).val : ℤ) - r := by
  let a := t (e i)
  let p := left (e i).val ≤ right (e i).val
  let b : Fin (r+1) := ⟨r-a.val, by have h := a.isLt; omega⟩
  change (if p then (-1 : ℤ) else 1) * (2 * (a.val : ℤ) - (r : ℤ)) =
    2 * (((if p then b else a) : Fin (r+1)).val : ℤ) - (r : ℤ)
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    change _ = 2 * (((r-a.val : ℕ) : ℤ)) - (r : ℤ)
    rw [Nat.cast_sub (Nat.le_of_lt_succ a.isLt)]
    ring
  · simp [hp]

private def unalign (e : Fin k ≃ Axis left right)
    (u : Fin k → Fin (r+1)) (i : Axis left right) : Fin (r+1) :=
  let a := u (e.symm i)
  if left i.val ≤ right i.val then ⟨r-a.val, by have h := a.isLt; omega⟩ else a

private theorem align_unalign (e : Fin k ≃ Axis left right)
    (u : Fin k → Fin (r+1)) : alignProbe e (unalign e u) = u := by
  funext i
  let p := left (e i).val ≤ right (e i).val
  let a := unalign e u (e i)
  change (if p then (⟨r-a.val, _⟩ : Fin (r+1)) else a) = u i
  by_cases hp : p
  · rw [ite_eq_left hp]
    apply Fin.ext
    have h : a.val = r-(u i).val := by simp [a, unalign, p] at hp ⊢; simp [hp]
    change r-a.val = (u i).val
    rw [h]
    have hu := (u i).isLt
    omega
  · rw [ite_eq_right hp]
    have h : ¬ left (e i).val ≤ right (e i).val := hp
    simp [a, unalign, h]

private theorem threshold_symmetry (w : Fin k → ℤ) (H : ℤ)
    {i j : Fin k} (hij : w i = w j) (s : Fin k → ℤ) (hs : s ∈ thresholdSigns w H) :
    s ∘ Equiv.swap i j ∈ thresholdSigns w H := by
  have hs' := (mem_thresholdSigns w H s).mp hs
  apply (mem_thresholdSigns w H _).mpr
  refine ⟨fun k => hs'.1 _, ?_⟩
  change H ≤ ∑ k, w k * s (Equiv.swap i j k)
  have he : (∑ k, w k * s (Equiv.swap i j k)) = ∑ k, w k * s k := by
    apply Fintype.sum_equiv (Equiv.swap i j)
    intro k
    change w k * s (Equiv.swap i j k) = w (Equiv.swap i j k) * s (Equiv.swap i j k)
    have h : w k = w (Equiv.swap i j k) := by
      by_cases hki : k = i
      · subst k; simpa using hij
      · by_cases hkj : k = j
        · subst k; simpa using hij.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [← h]
  rw [he]
  exact hs'.2

/-- Every margin-ordered rectangle admits an optimal probe with at most one parity
step between coordinates on axes with the same absolute margin gap. -/
theorem balanced_fill_probe (e : Fin k ≃ Axis left right)
    (he : Monotone (marginGap left right ∘ e)) (D r : ℕ)
    (hA : (signFamily left right D).Nonempty) (hk : (bilateralAxes left right).card ≤ D) :
    ∃ t : Axis left right → Fin (r+1),
      (∀ i, 0 ≤ alignedCoordinate t i) ∧ Monotone (alignedCoordinate t ∘ e) ∧
      (∀ i j, marginGap left right i = marginGap left right j →
        alignedCoordinate t j ≤ alignedCoordinate t i + 2) ∧
      probeMin (signFamily left right D) hA t = gridLevel (signFamily left right D) hA r ∧
      ∀ n, AttainableBy left right (r+1) D n ↔
        (2 : ℤ)*(r+1)*D + probeMin (signFamily left right D) hA t ≤
          2*n+(bilateralAxes left right).card*(r : ℤ) := by
  classical
  let A := signFamily left right D
  let w := marginGap left right ∘ e
  let H := 2*(D : ℤ)-baseCapacity left right
  let B := thresholdSigns w H
  have hB : B.Nonempty := by
    obtain ⟨s,hs⟩ := hA
    have h := D5.S3.Combinatorics.Polycubes.OrderedFillProbe.alignedSigns_mem e hs
    exact ⟨_, h⟩
  obtain ⟨t, htpos, htmono, hmax, _⟩ := ordered_fill_probe e he D r hA hk
  have hmono : Monotone (alignProbe e t) := by
    intro i j hij
    have h := htmono hij
    change alignedCoordinate t (e i) ≤ alignedCoordinate t (e j) at h
    rw [aligned_formula e t i, aligned_formula e t j] at h
    change (alignProbe e t i).val ≤ (alignProbe e t j).val
    omega
  have hpos (i : Fin k) : r ≤ 2*(alignProbe e t i).val := by
    have h := htpos (e i)
    rw [aligned_formula e t] at h
    omega
  obtain ⟨u, huMono, huPos, huBalance, huScore⟩ :=
    exists_balanced_dominating w B hB he
      (fun _ _ hij s hs => threshold_symmetry w H hij s hs) (alignProbe e t) hmono hpos
  let v := unalign e u
  have hv : alignProbe e v = u := align_unalign e u
  have hcoord (i : Fin k) : alignedCoordinate v (e i) = 2*((u i).val : ℤ) - r := by
    rw [aligned_formula e v i, hv]
  have hvScore : probeMin A hA v = gridLevel A hA r := by
    refine le_antisymm ?_ ?_
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
    rw [← hmax, min_aligned e D hA hB t, min_aligned e D hA hB v, hv]
    exact huScore
  refine ⟨v, fun i => ?_, fun i j hij => ?_, fun i j heq => ?_, hvScore, fun n => ?_⟩
  · rw [← e.apply_symm_apply i, hcoord]
    have h := huPos (e.symm i)
    omega
  · change alignedCoordinate v (e i) ≤ alignedCoordinate v (e j)
    rw [hcoord, hcoord]
    have h : (u i).val ≤ (u j).val := huMono hij
    omega
  · rw [← e.apply_symm_apply i, ← e.apply_symm_apply j, hcoord, hcoord]
    have h : w (e.symm i) = w (e.symm j) := by simpa [w] using heq
    have hh := huBalance _ _ h
    omega
  · rw [hvScore]
    exact exact_timing_inequality left right D r n hk hA

#print axioms balanced_fill_probe

end Rectangle

section Tightness

open D5.S3.Combinatorics.Polycubes.CooperativeFillTime
open D5.S3.Combinatorics.Polycubes.ConvexFillRate
open D5.S3.Combinatorics.Polycubes.OddBoundaryCapacity
open D5.S3.Combinatorics.Polycubes.OrderedFillProbe

private def L : Fin 4 → ℕ := ![1, 1, 1, 1]
private def R : Fin 4 → ℕ := ![2, 2, 3, 3]
private theorem axes : bilateralAxes L R = Finset.univ := by decide
private def e : Fin 4 ≃ Axis L R where
  toFun i := ⟨i, by rw [axes]; exact Finset.mem_univ _⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

private def easy : Fin 4 → Bool := ![false, false, true, true]
private def upper : Fin 4 → Bool := ![true, true, false, true]
private def lower : Fin 4 → Bool := ![true, true, true, false]

private def y {r : ℕ} (t : Axis L R → Fin (r+1)) (i : Fin 4) : ℤ :=
  (r : ℤ) - 2*(t (e i)).val

private theorem y_aligned {r : ℕ} (t : Axis L R → Fin (r+1)) (i : Fin 4) :
    y t i = alignedCoordinate t (e i) := by
  have h : L i ≤ R i := by fin_cases i <;> decide
  change (r : ℤ) - 2*(t (e i)).val =
    (if L i ≤ R i then -1 else 1) * (2*(t (e i)).val - (r : ℤ))
  rw [ite_eq_left h]
  ring

private def sign (b : Bool) : ℤ := if b then 1 else -1

private theorem dot {r : ℕ} (t : Axis L R → Fin (r+1)) (σ : Fin 4 → Bool) :
    probeDot t (reversedSign L R σ) = ∑ i, sign (σ i)*y t i := by
  unfold probeDot
  symm
  apply Fintype.sum_equiv e
  intro i
  change sign (σ i) * ((r : ℤ) - 2*(t (e i)).val) =
    reversedSign L R σ (e i) * (2*(t (e i)).val - (r : ℤ))
  change (if σ i then (1 : ℤ) else -1) * _ = (if σ i then (-1 : ℤ) else 1) * _
  split <;> ring

private theorem cap (σ : Fin 4 → Bool) :
    (∑ i, orientedCapacity L R σ i) =
      (if σ 0 then 2 else 1) + (if σ 1 then 2 else 1) +
        (if σ 2 then 3 else 1) + (if σ 3 then 3 else 1) := by
  simp only [Fin.sum_univ_succ, orientedCapacity, axes, Finset.mem_univ, ite_true]
  simp [L, R, add_assoc]

private theorem feasible_iff (σ : Fin 4 → Bool) : feasible L R 8 σ ↔
    (σ 2 = true ∧ σ 3 = true) ∨
    (σ 0 = true ∧ σ 1 = true ∧ (σ 2 = true ∨ σ 3 = true)) := by
  rw [feasible, cap]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> cases σ 3 <;> decide


private theorem easyFeasible : feasible L R 8 easy := by
  rw [feasible_iff]
  decide

private theorem upperFeasible : feasible L R 8 upper := by
  rw [feasible_iff]
  decide

private theorem lowerFeasible : feasible L R 8 lower := by
  rw [feasible_iff]
  decide

private theorem hA : (signFamily L R 8).Nonempty :=
  ⟨reversedSign L R easy, mem_signFamily.mpr ⟨easy, easyFeasible, rfl⟩⟩

private theorem two_bounds (t : Axis L R → Fin 3) :
    probeMin (signFamily L R 8) hA (r := 2) t ≤ y t 0 + y t 1 ∧
    probeMin (signFamily L R 8) hA (r := 2) t ≤ 4 - (y t 0 + y t 1) := by
  have read (σ : Fin 4 → Bool) (hf : feasible L R 8 σ) :=
    probeMin_le_dot (signFamily L R 8) hA (r := 2) t
      (mem_signFamily.mpr ⟨σ,hf,rfl⟩)
  have hEasy := read easy easyFeasible
  have hUpper := read upper upperFeasible
  have hLower := read lower lowerFeasible
  rw [dot] at hEasy hUpper hLower
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hEasy hUpper hLower
  change probeMin _ hA (r := 2) t ≤ (-1)*y t 0 + ((-1)*y t 1 + (1*y t 2 + (1*y t 3 + 0))) at hEasy
  change probeMin _ hA (r := 2) t ≤ 1*y t 0 + (1*y t 1 + ((-1)*y t 2 + (1*y t 3 + 0))) at hUpper
  change probeMin _ hA (r := 2) t ≤ 1*y t 0 + (1*y t 1 + (1*y t 2 + ((-1)*y t 3 + 0))) at hLower
  have hy (i : Fin 4) : y t i ≤ 2 := by unfold y; omega
  have hy2 := hy 2
  have hy3 := hy 3
  constructor <;> omega

private theorem restricted_score (t : Axis L R → Fin 3)
    (he : alignedCoordinate (r := 2) t (e 0) = alignedCoordinate (r := 2) t (e 1)) :
    probeMin (signFamily L R 8) hA (r := 2) t ≤ 0 := by
  rw [← y_aligned, ← y_aligned] at he
  have h := two_bounds t
  unfold y at he h
  omega

private def probe (i : Axis L R) : Fin 3 := if i.val = 0 then 1 else 0

private theorem value_probe : 2 ≤ probeMin (signFamily L R 8) hA (r := 2) probe := by
  classical
  obtain ⟨s, hs, he⟩ := Finset.mem_image.mp
    (Finset.min'_mem _ (hA.image (probeDot (r := 2) probe)))
  change probeDot (r := 2) probe s = probeMin (signFamily L R 8) hA (r := 2) probe at he
  rw [← he]
  obtain ⟨σ, hσ, rfl⟩ := mem_signFamily.mp hs
  rw [feasible_iff] at hσ
  rw [dot]
  change (2 : ℤ) ≤ sign (σ 0) * 0 + (sign (σ 1) * 2 + (sign (σ 2) * 2 + (sign (σ 3) * 2 + 0)))
  cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
    simp_all [sign]

private theorem score : gridLevel (signFamily L R 8) hA 2 = 2 := by
  classical
  apply le_antisymm
  · obtain ⟨t, _, h⟩ := Finset.mem_image.mp (Finset.max'_mem _
      (Finset.univ_nonempty.image (probeMin (signFamily L R 8) hA (r := 2))))
    change probeMin _ hA (r := 2) t = gridLevel (signFamily L R 8) hA 2 at h
    have hb := two_bounds t
    omega
  · exact value_probe.trans
      (Finset.le_max' _ _ (Finset.mem_image.mpr ⟨probe, Finset.mem_univ _, rfl⟩))

private theorem exact_tick (n : ℕ) : AttainableBy L R 3 8 n ↔ 21 ≤ n := by
  have h := exact_timing_inequality L R 8 2 n (by rw [axes]; decide) hA
  rw [score, axes] at h
  norm_num at h
  exact h.trans (by omega)

/-- Equal scores on tied axes need not attain the full parity-grid maximum. -/
theorem equality_on_tied_axes_loses_score :
    let L : Fin 4 → ℕ := ![1, 1, 1, 1]
    let R : Fin 4 → ℕ := ![2, 2, 3, 3]
    ∃ i j : Axis L R, i ≠ j ∧ marginGap L R i = marginGap L R j ∧
      ∃ hA : (signFamily L R 8).Nonempty,
        gridLevel (signFamily L R 8) hA 2 = 2 ∧
        (∀ t : Axis L R → Fin 3,
          alignedCoordinate (r := 2) t i = alignedCoordinate (r := 2) t j →
          probeMin (signFamily L R 8) hA (r := 2) t ≤ 0) ∧
        ∀ n : ℕ, AttainableBy L R 3 8 n ↔ 21 ≤ n := by
  change ∃ i j : Axis L R, i ≠ j ∧ marginGap L R i = marginGap L R j ∧ _
  refine ⟨e 0, e 1, e.injective.ne (by decide), by decide, hA, score, restricted_score, exact_tick⟩

#print axioms equality_on_tied_axes_loses_score

end Tightness


end D5.S3.Combinatorics.Polycubes.BalancedFillProbe
