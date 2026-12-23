/- GID: D5/S3/Combinatorics/Polycubes/CooperativeFillTime
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Polycubes/CooperativeFillTime
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp cooperative full-block fill time under wall-free Manhattan dilation. -/
module

public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Int.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Polycubes.CooperativeFillTime

variable {d w : ℕ}

abbrev Offset (d : ℕ) := Fin d → ℤ
abbrev Point (d w : ℕ) := Fin d → Fin w

def coarseDist (s : Offset d) : ℕ := ∑ k : Fin d, (s k).natAbs

def activeAxes (s : Offset d) : Finset (Fin d) := Finset.univ.filter (fun k => s k ≠ 0)

def saving {w : ℕ} (a : ℤ) (t : Fin w) : ℕ :=
  if 0 < a then t.val else if a < 0 then w - 1 - t.val else 0

def axisCost {w : ℕ} (a : ℤ) (t : Fin w) : ℕ := w * a.natAbs - saving a t

def sourceDist (s : Offset d) (t : Point d w) : ℕ := ∑ k : Fin d, axisCost (s k) (t k)

def FillBy (S : Set (Offset d)) (n : ℕ) (w : ℕ) : Prop :=
  ∀ t : Point d w, ∃ s ∈ S, sourceDist s t ≤ n

def Closest (S : Set (Offset d)) (D : ℕ) : Prop :=
  (∀ s ∈ S, D ≤ coarseDist s) ∧ ∃ s ∈ S, coarseDist s = D

def threshold (d w D : ℕ) : ℕ := w * D - min d D * (w / 2)

private theorem saving_le {w : ℕ} (a : ℤ) (t : Fin w) :
    saving a t ≤ w * a.natAbs := by
  have ht := t.isLt
  unfold saving
  split
  · rename_i ha
    have hh : 1 ≤ a.natAbs := by omega
    have hm := Nat.mul_le_mul_left w hh
    simp only [Nat.mul_one] at hm
    omega
  · split
    · rename_i ha'
      have hh : 1 ≤ a.natAbs := by omega
      have hm := Nat.mul_le_mul_left w hh
      simp only [Nat.mul_one] at hm
      omega
    · simp

private theorem source_sum (s : Offset d) (t : Point d w) :
    sourceDist s t + (∑ k : Fin d, saving (s k) (t k)) = w * coarseDist s := by
  unfold sourceDist coarseDist
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (saving_le (s k) (t k))

private theorem card_active_le (s : Offset d) :
    (activeAxes s).card ≤ min d (coarseDist s) := by
  apply le_min
  · simpa [activeAxes] using Finset.card_filter_le (Finset.univ : Finset (Fin d)) (fun k => s k ≠ 0)
  · unfold coarseDist
    calc
      (activeAxes s).card = ∑ k : Fin d, if s k ≠ 0 then (1 : ℕ) else 0 := by
        rw [← Finset.sum_filter]
        simp [activeAxes]
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        split <;> omega

private theorem middle_saving (hw : 0 < w) (s : Offset d) :
    (∑ k : Fin d, saving (s k) (⟨w / 2, by omega⟩ : Fin w)) ≤
      min d (coarseDist s) * (w / 2) := by
  calc
    _ ≤ ∑ k : Fin d, if s k ≠ 0 then w / 2 else 0 := Finset.sum_le_sum fun k _ => by
      change (if 0 < s k then w / 2 else if s k < 0 then w - 1 - w / 2 else 0) ≤
        (if s k ≠ 0 then w / 2 else 0)
      split <;> (try split) <;> (try split) <;> omega
    _ = (activeAxes s).card * (w / 2) := by
      rw [← Finset.sum_filter]
      simp [activeAxes]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_active_le s)

private theorem threshold_mono (d w : ℕ) : Monotone (threshold d w) := by
  intro N M h
  have hmin : min d M ≤ min d N + (M - N) := by omega
  have hm := Nat.mul_le_mul_right (w / 2) hmin
  rw [Nat.add_mul] at hm
  have hm' := Nat.mul_le_mul_left (M - N) (Nat.div_le_self w 2)
  have hM : w * M = w * N + (M - N) * w := by
    conv_lhs => rw [← Nat.add_sub_of_le h]
    rw [Nat.mul_add,Nat.mul_comm w (M - N)]
  unfold threshold
  omega

private theorem fillBounds (hw : 0 < w) {D n : ℕ} {S : Set (Offset d)} (h : Closest S D) :
    (FillBy S n w → threshold d w D ≤ n) ∧ FillBy S (w * D) w := by
  constructor
  · intro hf
    let t : Point d w := fun _ => ⟨w / 2, by omega⟩
    obtain ⟨s,hs,ht⟩ := hf t
    have hsum := source_sum s t
    have hbound := middle_saving hw s
    have hbase := threshold_mono d w (h.1 s hs)
    unfold threshold at hbase ⊢
    change (∑ k : Fin d, saving (s k) (t k)) ≤ _ at hbound
    omega
  · intro t
    obtain ⟨s,hs,hD⟩ := h.2
    have hh := source_sum s t
    rw [hD] at hh
    exact ⟨s,hs,by omega⟩


noncomputable def reflected (a : Fin d → ℕ) : Set (Offset d) :=
  {s | ∀ k, (s k).natAbs = a k}

private theorem reflected_closest (a : Fin d → ℕ) :
    Closest (reflected a) (∑ k : Fin d, a k) := by
  constructor
  · intro s hs
    have hh : coarseDist s = ∑ k : Fin d, a k :=
      Finset.sum_congr rfl fun k _ => hs k
    exact hh.symm.le
  · refine ⟨fun k => (a k : ℤ), ?_, ?_⟩
    · intro k
      simp
    · simp [coarseDist]

private theorem reflected_upper (a : Fin d → ℕ) :
    FillBy (reflected a)
      (w * (∑ k : Fin d, a k) - (Finset.univ.filter (fun k => a k ≠ 0)).card * (w / 2)) w := by
  intro t
  let s : Offset d := fun k => if w - 1 - (t k).val ≤ (t k).val then (a k : ℤ) else -(a k : ℤ)
  have hs : s ∈ reflected a := by
    intro k
    change (if w - 1 - (t k).val ≤ (t k).val then (a k : ℤ) else -(a k : ℤ)).natAbs = a k
    split <;> simp
  have hD : coarseDist s = ∑ k : Fin d, a k :=
    Finset.sum_congr rfl fun k _ => hs k
  have hsavings : (Finset.univ.filter (fun k => a k ≠ 0)).card * (w / 2) ≤
      ∑ k : Fin d, saving (s k) (t k) := by
    calc
      _ = ∑ k : Fin d, if a k ≠ 0 then w / 2 else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by
        have ht := (t k).isLt
        by_cases ha : a k = 0
        · simp [ha]
        · have hap : 0 < a k := Nat.pos_of_ne_zero ha
          have hap' : (0 : ℤ) < (a k : ℤ) := by omega
          by_cases hh : w - 1 - (t k).val ≤ (t k).val
          · change (if a k ≠ 0 then w / 2 else 0) ≤ saving (if _ then _ else _) (t k)
            rw [ite_eq_left ha, ite_eq_left hh]
            unfold saving
            rw [ite_eq_left hap']
            omega
          · change (if a k ≠ 0 then w / 2 else 0) ≤ saving (if _ then _ else _) (t k)
            have han : -(a k : ℤ) < 0 := by omega
            have hnot : ¬ (0 : ℤ) < -(a k : ℤ) := by omega
            rw [ite_eq_left ha, ite_eq_right hh]
            unfold saving
            rw [ite_eq_right hnot, ite_eq_left han]
            omega
  have hh := source_sum s t
  rw [hD] at hh
  exact ⟨s,hs,by omega⟩

def magnitudes (d D : ℕ) : Fin d → ℕ :=
  fun k => if k.val < min d D then if k.val = 0 then D - min d D + 1 else 1 else 0

private theorem magnitudes_active (d D : ℕ) :
    (Finset.univ.filter (fun k => magnitudes d D k ≠ 0)).card = min d D := by
  classical
  have he : (Finset.univ.filter (fun k => magnitudes d D k ≠ 0)) =
      Finset.univ.filter (fun k : Fin d => k.val < min d D) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    unfold magnitudes
    split <;> (try split) <;> omega
  rw [he]
  have hb : min d D ≤ d := min_le_left _ _
  rw [Fin.card_filter_val_lt, Nat.min_eq_right hb]

private theorem magnitudes_sum (hd : 0 < d) (D : ℕ) :
    ∑ k : Fin d, magnitudes d D k = D := by
  by_cases hD : D = 0
  · simp [magnitudes,hD]
  let a : Fin d → ℕ := magnitudes d D
  have hmin : 0 < min d D := lt_min hd (Nat.pos_of_ne_zero hD)
  have he : ∑ k : Fin d, a k =
      ∑ k : Fin d, ((if k.val < min d D then (1 : ℕ) else 0) +
      (if k.val = 0 then D - min d D else 0)) := by
    apply Finset.sum_congr rfl
    intro k _
    unfold a magnitudes
    by_cases h0 : k.val = 0
    · simp [h0,hmin,Nat.add_comm]
    · by_cases hk : k.val < min d D <;> simp [hk,h0]
  change (∑ k, a k) = D
  refine Eq.trans he ?_
  rw [Finset.sum_add_distrib]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun k : Fin d => k.val < min d D)]
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun k : Fin d => k.val = 0)]
  have hcard : (Finset.univ.filter (fun k : Fin d => k.val < min d D)).card = min d D := by
    have hb : min d D ≤ d := min_le_left _ _
    rw [Fin.card_filter_val_lt, Nat.min_eq_right hb]
  have hzero : (Finset.univ.filter (fun k : Fin d => k.val = 0)).card = 1 := by
    let z : Fin d := ⟨0,hd⟩
    have hz : (Finset.univ.filter (fun k : Fin d => k.val = 0)) = {z} := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      change k.val = z.val ↔ k = z
      exact Fin.ext_iff.symm
    rw [hz,Finset.card_singleton]
  rw [Finset.sum_const, Finset.sum_const, hcard, hzero]
  simp only [nsmul_eq_mul, mul_one]
  change min d D + 1 * (D - min d D) = D
  rw [Nat.one_mul]
  exact Nat.add_sub_of_le (min_le_right d D)



def fineDist (p q : Offset d) : ℕ := ∑ k : Fin d, (p k - q k).natAbs

def physical (w : ℕ) (s : Offset d) (t : Point d w) : Offset d :=
  fun k => (w : ℤ) * s k + (t k).val

private theorem axis_exact (hw : 0 < w) (s : ℤ) (t : Fin w) :
    (∀ q : Fin w, axisCost s t ≤ ((w : ℤ) * s + (q.val : ℤ) - (t.val : ℤ)).natAbs) ∧
      ∃ q : Fin w, ((w : ℤ) * s + (q.val : ℤ) - (t.val : ℤ)).natAbs = axisCost s t := by
  have ht := t.isLt
  rcases lt_trichotomy s 0 with hneg | hzero | hpos
  · have hn : ((s.natAbs : ℕ) : ℤ) = -s := by
      rw [← Int.natAbs_neg s, Int.natAbs_of_nonneg (by omega)]
    have hm : ((w * s.natAbs : ℕ) : ℤ) = -(w : ℤ) * s := by
      rw [Nat.cast_mul, hn, mul_neg, neg_mul]
    have hA : w ≤ w * s.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left w (show 1 ≤ s.natAbs by omega)
    have hdist (q : Fin w) : ((w : ℤ) * s + (q.val : ℤ) - (t.val : ℤ)) ≤ 0 := by
      have hq := q.isLt
      rw [neg_mul] at hm
      omega
    have hf (q : Fin w) : ((((w : ℤ) * s + (q.val : ℤ) - (t.val : ℤ)).natAbs : ℕ) : ℤ) =
        -((w : ℤ) * s + (q.val : ℤ) - (t.val : ℤ)) := by
      rw [← Int.natAbs_neg ((w : ℤ) * s + (q.val : ℤ) - (t.val : ℤ))]
      exact Int.natAbs_of_nonneg (by have := hdist q; omega)
    have hcost : axisCost s t = w * s.natAbs - (w - 1 - t.val) := by
      unfold axisCost saving
      rw [ite_eq_right (by omega : ¬ 0 < s), ite_eq_left hneg]
    rw [neg_mul] at hm
    constructor
    · intro q
      have hq := q.isLt
      rw [hcost]
      have hh := hf q
      omega
    · let q : Fin w := ⟨w-1, by omega⟩
      refine ⟨q,?_⟩
      have hh := hf q
      change ((((w : ℤ) * s + ((w - 1 : ℕ) : ℤ) - ↑t.val).natAbs : ℕ) : ℤ) = _ at hh
      rw [hcost]
      omega
  · subst s
    constructor
    · intro q
      simp [axisCost,saving]
    · refine ⟨t,?_⟩
      simp [axisCost,saving]
  · have hn : ((s.natAbs : ℕ) : ℤ) = s := Int.natAbs_of_nonneg (by omega)
    have hm : ((w * s.natAbs : ℕ) : ℤ) = (w : ℤ) * s := by
      rw [Nat.cast_mul,hn]
    have hA : w ≤ w * s.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left w (show 1 ≤ s.natAbs by omega)
    have hcost : axisCost s t = w * s.natAbs - t.val := by
      simp [axisCost,saving,hpos]
    have hf (q : Fin w) : ((((w : ℤ) * s + (q.val : ℤ) - (t.val : ℤ)).natAbs : ℕ) : ℤ) =
        (w : ℤ) * s + (q.val : ℤ) - (t.val : ℤ) := by
      exact Int.natAbs_of_nonneg (by omega)
    constructor
    · intro q
      rw [hcost]
      have hh := hf q
      omega
    · let q : Fin w := ⟨0,hw⟩
      refine ⟨q,?_⟩
      have hh := hf q
      change ((((w : ℤ) * s + 0 - ↑t.val).natAbs : ℕ) : ℤ) = _ at hh
      rw [hcost]
      omega

private theorem distance_exact (hw : 0 < w) (s : Offset d) (t : Point d w) :
    (∀ q : Point d w, sourceDist s t ≤ fineDist (physical w s q) (physical w (fun _ => 0) t)) ∧
    ∃ q : Point d w, fineDist (physical w s q) (physical w (fun _ => 0) t) = sourceDist s t := by
  classical
  constructor
  · intro q
    unfold sourceDist fineDist
    apply Finset.sum_le_sum
    intro k _
    simpa only [physical, mul_zero, zero_add] using (axis_exact hw (s k) (t k)).1 (q k)
  · choose q hq using fun k : Fin d => (axis_exact hw (s k) (t k)).2
    refine ⟨q,?_⟩
    unfold fineDist sourceDist
    apply Finset.sum_congr rfl
    intro k _
    simpa only [physical, mul_zero, zero_add] using hq k

def box (lo hi : Offset d) (p : Offset d) : Prop :=
  ∀ k, lo k ≤ p k ∧ p k ≤ hi k

def Reached (lo hi : Offset d) (seed : Set (Offset d)) : ℕ → Offset d → Prop
  | 0, p => box lo hi p ∧ p ∈ seed
  | n+1, p => box lo hi p ∧ ∃ q, Reached lo hi seed n q ∧ fineDist p q ≤ 1

private theorem fineDist_comm (p q : Offset d) : fineDist p q = fineDist q p := by
  unfold fineDist
  apply Finset.sum_congr rfl
  intro k _
  rw [← Int.natAbs_neg, neg_sub]

private theorem fineDist_triangle (p q z : Offset d) :
    fineDist p z ≤ fineDist p q + fineDist q z := by
  unfold fineDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  have h : p k - z k = (p k - q k) + (q k - z k) := by omega
  rw [h]
  exact Int.natAbs_add_le _ _

private theorem fineDist_zero {p q : Offset d} (h : fineDist p q = 0) : p = q := by
  unfold fineDist at h
  funext k
  have hk := (Finset.sum_eq_zero_iff.mp h) k (Finset.mem_univ _)
  have hh := Int.natAbs_eq_zero.mp hk
  omega

private theorem fineDist_self (p : Offset d) : fineDist p p = 0 := by
  simp [fineDist]

private theorem step_toward (lo hi p q : Offset d) (hp : box lo hi p) (hq : box lo hi q)
    {n : ℕ} (hd : fineDist p q ≤ n+1) :
    ∃ r, box lo hi r ∧ fineDist p r ≤ 1 ∧ fineDist r q ≤ n := by
  classical
  by_cases hz : fineDist p q = 0
  · exact ⟨p,hp,by simp [fineDist],by omega⟩
  have hpq : p ≠ q := fun hh => hz (by rw [hh, fineDist_self])
  obtain ⟨k,hk⟩ : ∃ k, p k ≠ q k := by
    by_contra! hh
    exact hpq (funext hh)
  let r := Function.update p k (if p k < q k then p k + 1 else p k - 1)
  have hrk : r k = if p k < q k then p k+1 else p k-1 := by simp [r]
  have hrother (j : Fin d) (hj : j ≠ k) : r j = p j := by simp [r,hj]
  have hr : box lo hi r := by
    intro j
    by_cases hj : j = k
    · subst j
      rw [hrk]
      obtain ⟨hpl,hph⟩ := hp k
      obtain ⟨hql,hqh⟩ := hq k
      split <;> omega
    · rw [hrother j hj]
      exact hp j
  have hpr : fineDist p r = 1 := by
    unfold fineDist
    rw [Finset.sum_eq_single k]
    · rw [hrk]
      split <;> omega
    · intro j _ hj
      simp [hrother j hj]
    · simp
  have hrq : fineDist r q + 1 = fineDist p q := by
    unfold fineDist
    rw [← Finset.sum_erase_add Finset.univ (fun j => (r j - q j).natAbs) (Finset.mem_univ k),
      ← Finset.sum_erase_add Finset.univ (fun j => (p j - q j).natAbs) (Finset.mem_univ k)]
    have he : (∑ j ∈ Finset.univ.erase k, (r j - q j).natAbs) =
        ∑ j ∈ Finset.univ.erase k, (p j - q j).natAbs := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hrother j (Finset.ne_of_mem_erase hj)]
    rw [he,hrk]
    split <;> omega
  exact ⟨r,hr,by omega,by omega⟩

private theorem reached_distance (lo hi : Offset d) (seed : Set (Offset d)) (n : ℕ) (p : Offset d) :
    Reached lo hi seed n p ↔ box lo hi p ∧
      ∃ q ∈ seed, box lo hi q ∧ fineDist p q ≤ n := by
  induction n generalizing p with
  | zero =>
    constructor
    · rintro ⟨hp, hs⟩
      exact ⟨hp,p,hs,hp,by simp [fineDist]⟩
    · rintro ⟨hp,q,hq,_,hd⟩
      have he := fineDist_zero (Nat.eq_zero_of_le_zero hd)
      exact ⟨hp,he.symm ▸ hq⟩
  | succ n ih =>
    constructor
    · rintro ⟨hp,r,hr,hstep⟩
      obtain ⟨_,q,hq,hbox,hd⟩ := (ih r).mp hr
      have ht := fineDist_triangle p r q
      exact ⟨hp,q,hq,hbox,by omega⟩
    · rintro ⟨hp,q,hq,hbox,hd⟩
      obtain ⟨r,hr,hstep,hd'⟩ := step_toward lo hi p q hp hbox hd
      exact ⟨hp,r,(ih r).mpr ⟨hr,q,hq,hbox,hd'⟩,hstep⟩


/-- A coarse bounding box, translated so that the target index is zero. -/
def coarseBox (left right : Fin d → ℕ) (s : Offset d) : Prop :=
  ∀ k, -(left k : ℤ) ≤ s k ∧ s k ≤ (right k : ℤ)

def lowerCorner (w : ℕ) (left : Fin d → ℕ) : Offset d :=
  fun k => -(left k : ℤ) * (w : ℤ)

def upperCorner (w : ℕ) (right : Fin d → ℕ) : Offset d :=
  fun k => (right k : ℤ) * (w : ℤ) + w - 1

def inflated (w : ℕ) (S : Set (Offset d)) : Set (Offset d) :=
  {p | ∃ s ∈ S, ∃ t : Point d w, p = physical w s t}

def FullAfter (left right : Fin d → ℕ) (w : ℕ) (S : Set (Offset d)) (n : ℕ) : Prop :=
  ∀ t : Point d w,
    Reached (lowerCorner w left) (upperCorner w right) (inflated w S) n (physical w (fun _ => 0) t)

private theorem physical_inside (left right : Fin d → ℕ) (s : Offset d)
    (hs : coarseBox left right s) (t : Point d w) :
    box (lowerCorner w left) (upperCorner w right) (physical w s t) := by
  intro k
  obtain ⟨hl,hr⟩ := hs k
  have hwl := mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg w)
  have hwr := mul_le_mul_of_nonneg_right hr (Int.natCast_nonneg w)
  have ht := (t k).isLt
  unfold lowerCorner upperCorner physical
  rw [mul_comm (w : ℤ) (s k)]
  omega

private theorem fullAfter_iff_fillBy (hw : 0 < w) (left right : Fin d → ℕ)
    (S : Set (Offset d)) (hS : ∀ s ∈ S, coarseBox left right s) (n : ℕ) :
    FullAfter left right w S n ↔ FillBy S n w := by
  constructor
  · intro h t
    have hh := (reached_distance _ _ _ n _).mp (h t)
    obtain ⟨_,_,⟨s,hs,u,rfl⟩,_,hd⟩ := hh
    rw [fineDist_comm] at hd
    exact ⟨s,hs,((distance_exact hw s t).1 u).trans hd⟩
  · intro h t
    obtain ⟨s,hs,hd⟩ := h t
    obtain ⟨u,hu⟩ := (distance_exact hw s t).2
    have hzero : coarseBox left right (fun _ => 0) := fun k => by
      change -(left k : ℤ) ≤ 0 ∧ 0 ≤ (right k : ℤ)
      omega
    apply (reached_distance _ _ _ n _).mpr
    refine ⟨physical_inside left right _ hzero t,physical w s u,⟨s,hs,u,rfl⟩,
      physical_inside left right s (hS s hs) u,?_⟩
    rw [fineDist_comm,hu]
    exact hd

def bilateralAxes (left right : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun k => 0 < left k ∧ 0 < right k)

private def boundaryProbe (hw : 0 < w) (left right : Fin d → ℕ) : Point d w :=
  fun k => ⟨if left k = 0 then 0 else if right k = 0 then w-1 else w/2, by
    split <;> (try split) <;> omega⟩

private theorem boundary_savings (hw : 0 < w) (left right : Fin d → ℕ) (s : Offset d)
    (hs : coarseBox left right s) :
    (∑ k : Fin d, saving (s k) (boundaryProbe hw left right k)) ≤
      min (bilateralAxes left right).card (coarseDist s) * (w/2) := by
  classical
  let A := Finset.univ.filter (fun k : Fin d => 0 < left k ∧ 0 < right k ∧ s k ≠ 0)
  calc
    _ ≤ ∑ k : Fin d, if 0 < left k ∧ 0 < right k ∧ s k ≠ 0 then w/2 else 0 := by
      apply Finset.sum_le_sum
      intro k _
      obtain ⟨hl,hr⟩ := hs k
      unfold boundaryProbe saving
      by_cases hL : left k = 0
      · have hsn : ¬ s k < 0 := by rw [hL] at hl; omega
        simp [hL,hsn]
      · by_cases hR : right k = 0
        · have hsp : ¬ 0 < s k := by rw [hR] at hr; omega
          simp [hL,hR,hsp]
        · have hL' : 0 < left k := Nat.pos_of_ne_zero hL
          have hR' : 0 < right k := Nat.pos_of_ne_zero hR
          change (if 0 < s k then (if left k = 0 then 0 else if right k = 0 then w-1 else w/2)
            else if s k < 0 then w-1-(if left k = 0 then 0 else if right k = 0 then w-1 else w/2)
            else 0) ≤ _
          rw [ite_eq_right hL,ite_eq_right hR]
          simp only [hL',hR',true_and]
          split <;> (try split) <;> (try split) <;> omega
    _ = A.card * (w/2) := by
      rw [← Finset.sum_filter]
      simp [A]
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply le_min
      · apply Finset.card_le_card
        intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.1,
          (Finset.mem_filter.mp hk).2.2.1⟩
      · have hA : A ⊆ activeAxes s := by
          intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.2.2⟩
        exact (Finset.card_le_card hA).trans ((card_active_le s).trans (min_le_right _ _))

private theorem boundary_lower (hw : 0 < w) (left right : Fin d → ℕ)
    (S : Set (Offset d)) (hS : ∀ s ∈ S, coarseBox left right s) (D n : ℕ)
    (hD : Closest S D) (h : FullAfter left right w S n) :
    threshold (bilateralAxes left right).card w D ≤ n := by
  obtain ⟨s,hs,ht⟩ := (fullAfter_iff_fillBy hw left right S hS n).mp h (boundaryProbe hw left right)
  have hsum := source_sum s (boundaryProbe hw left right)
  have hbound := boundary_savings hw left right s (hS s hs)
  have hbase := threshold_mono (bilateralAxes left right).card w (hD.1 s hs)
  unfold threshold at hbase ⊢
  omega

/-- Every wall-free rectangle obeys the two-sided coarse-time bound. -/
theorem actual_bounds (hw : 0 < w) (left right : Fin d → ℕ)
    (S : Set (Offset d)) (hS : ∀ s ∈ S, coarseBox left right s)
    (D : ℕ) (hD : Closest S D) :
    (∀ n, FullAfter left right w S n →
      threshold (bilateralAxes left right).card w D ≤ n) ∧
    (∀ n, FullAfter left right w S n → threshold d w D ≤ n) ∧
      FullAfter left right w S (w*D) := by
  exact ⟨fun n h => boundary_lower hw left right S hS D n hD h,
    fun n h => (fillBounds hw hD).1 ((fullAfter_iff_fillBy hw left right S hS n).mp h),
    (fullAfter_iff_fillBy hw left right S hS _).mpr (fillBounds (n := w*D) hw hD).2⟩

private theorem reflected_middle_bound (hw : 0 < w) (a : Fin d → ℕ) (n : ℕ)
    (h : FillBy (reflected a) n w) :
    w * (∑ k : Fin d, a k) - (Finset.univ.filter (fun k => a k ≠ 0)).card * (w/2) ≤ n := by
  classical
  let t : Point d w := fun _ => ⟨w/2,by omega⟩
  obtain ⟨s,hs,hdist⟩ := h t
  have hD : coarseDist s = ∑ k : Fin d, a k := Finset.sum_congr rfl fun k _ => hs k
  have hsum := source_sum s t
  rw [hD] at hsum
  have hb : (∑ k : Fin d, saving (s k) (t k)) ≤
      (Finset.univ.filter (fun k => a k ≠ 0)).card * (w/2) := by
    calc
      _ ≤ ∑ k : Fin d, if a k ≠ 0 then w/2 else 0 := Finset.sum_le_sum fun k _ => by
        have hsk : (s k).natAbs = a k := hs k
        have he : a k = 0 ↔ s k = 0 := by rw [← hsk,Int.natAbs_eq_zero]
        change (if 0 < s k then w/2 else if s k < 0 then w-1-w/2 else 0) ≤ _
        by_cases h : a k = 0
        · have hz := he.mp h
          simp [h,hz]
        · rw [ite_eq_left h]
          split <;> (try split) <;> omega
      _ = _ := by rw [← Finset.sum_filter]; simp
  omega

/-- A reflected source configuration reaches its exact first full-target time. -/
theorem reflected_fill_iff (hw : 0 < w) (a left right : Fin d → ℕ)
    (hroom : ∀ k, a k ≤ left k ∧ a k ≤ right k) (n : ℕ) :
    FullAfter left right w (reflected a) n ↔
      w * (∑ k : Fin d, a k) - (Finset.univ.filter (fun k => a k ≠ 0)).card * (w/2) ≤ n := by
  have hS : ∀ s ∈ reflected a, coarseBox left right s := by
    intro s hs k
    obtain ⟨hl,hr⟩ := hroom k
    have hh : (s k).natAbs = a k := hs k
    omega
  rw [fullAfter_iff_fillBy hw left right _ hS n]
  refine ⟨reflected_middle_bound hw a n,?_⟩
  intro hn t
  obtain ⟨s,hs,hdist⟩ := reflected_upper (w := w) a t
  exact ⟨s,hs,hdist.trans hn⟩

/-- The universal lower fill-time bound is attained when the reflected pattern fits. -/
theorem actual_sharp (hd : 0 < d) (hw : 0 < w) (D : ℕ) (left right : Fin d → ℕ)
    (hroom : ∀ k, magnitudes d D k ≤ left k ∧ magnitudes d D k ≤ right k) :
    ∃ S : Set (Offset d), (∀ s ∈ S, coarseBox left right s) ∧ Closest S D ∧
      ∀ n, FullAfter left right w S n ↔ threshold d w D ≤ n := by
  let a := magnitudes d D
  have ha : (∑ k : Fin d, a k) = D := magnitudes_sum hd D
  have hk : (Finset.univ.filter (fun k => a k ≠ 0)).card = min d D := magnitudes_active d D
  have hS : ∀ s ∈ reflected a, coarseBox left right s := by
    intro s hs k
    obtain ⟨hl,hr⟩ := hroom k
    change a k ≤ left k at hl
    change a k ≤ right k at hr
    have hh : (s k).natAbs = a k := hs k
    omega
  have hc : Closest (reflected a) D := by simpa only [a,ha] using reflected_closest a
  refine ⟨reflected a,hS,hc,fun n => ?_⟩
  have h := reflected_fill_iff hw a left right hroom n
  rw [ha,hk] at h
  exact h

#print axioms actual_bounds
#print axioms reflected_fill_iff
#print axioms actual_sharp

end D5.S3.Combinatorics.Polycubes.CooperativeFillTime
