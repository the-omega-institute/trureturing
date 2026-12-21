/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectedBalance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/ProjectedBalance
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Projected Fano mass balance implies additive separability. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.TernaryRigidity

/-! Exterior incidence from Research 23, comment 7907124443. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

namespace AffineCover

def projected (R : Rows) : Prop :=
  ∀ x y, x ≠ y → ∀ t : Fin 3,
    7 ∣ ∑ a ∈ univ.filter (fun a => R x a - R y a = t), weight x a * weight y a

def centered (R : Rows) : Rows := fun x a => R x a - ∑ i, R x i

set_option maxHeartbeats 3000000 in
-- Check all pairs of Fano positions in the kernel.
private theorem large (x y : Fin 7) (ne : x ≠ y) (S : Finset (Fin 7))
    (h : 7 ∣ ∑ a ∈ S, weight x a * weight y a) :
    S.card = 0 ∨ 3 ≤ S.card := by
  have one : ∀ i j a : Fin 7, ¬ 7 ∣ weight i a * weight j a := by decide +kernel
  have two : ∀ i j a b : Fin 7, i ≠ j → a ≠ b →
      ¬ 7 ∣ weight i a * weight j a + weight i b * weight j b := by decide +kernel
  by_cases p : S.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp p
    rw [sum_singleton] at h
    exact (one x y a h).elim
  by_cases q : S.card = 2
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp q
    rw [sum_insert (by simpa using ab),sum_singleton] at h
    exact (two x y a b ne ab h).elim
  omega

private theorem partition (d : Word) (h : ∑ i, d i = 0)
    (big : ∀ t, (univ.filter fun a => d a = t).card = 0 ∨
      3 ≤ (univ.filter fun a => d a = t).card)
    (nz : ∃ a, d a ≠ 0) :
    ∃ t, t ≠ 0 ∧ (univ.filter fun a => d a = t).card = 3 ∧
      ∀ a, d a ≠ 0 → d a = t := by
  let n := fun t => (univ.filter fun a => d a = t).card
  have counts : n 0 + n 1 + n 2 = 7 := by
    have e : ∀ z : Fin 3, (if z = 0 then 1 else (0 : ℕ)) +
        (if z = 1 then 1 else 0) + (if z = 2 then 1 else 0) = 1 := by decide
    have s := sum_congr (s₁ := univ) rfl (fun i _ => e (d i))
    simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at s
    exact s
  have val : n 1 • (1 : Fin 3) + n 2 • (2 : Fin 3) = 0 := by
    have e : ∀ z : Fin 3, (if z = 1 then 1 else (0 : Fin 3)) +
        (if z = 2 then 2 else 0) = z := by decide
    have s := sum_congr (s₁ := univ) rfl (fun i _ => e (d i))
    rw [h,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const] at s
    exact s
  have pos (a) : 0 < n (d a) := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have cases3 : ∀ z : Fin 3, z ≠ 0 → z = 1 ∨ z = 2 := by decide
  have pn : 0 < n 1 ∨ 0 < n 2 := by
    obtain ⟨a,ha⟩ := nz
    have b := pos a
    rcases cases3 _ ha with e | e <;> rw [e] at b <;> omega
  have rule : ∀ i j : Fin 8, i.val + j.val ≤ 7 →
      (i.val + j.val = 7 ∨ i.val + j.val ≤ 4) →
      (i.val = 0 ∨ i.val ≥ 3) → (j.val = 0 ∨ j.val ≥ 3) →
      (i.val > 0 ∨ j.val > 0) → i.val • (1 : Fin 3) + j.val • (2 : Fin 3) = 0 →
      (i.val = 3 ∧ j.val = 0) ∨ (j.val = 3 ∧ i.val = 0) := by decide +kernel
  have zero : n 0 = 0 ∨ 3 ≤ n 0 := big 0
  have alt := rule ⟨n 1,by omega⟩ ⟨n 2,by omega⟩ (by dsimp; omega)
    (by dsimp; omega) (big 1) (big 2) pn val
  dsimp only at alt
  rcases alt with ⟨a,b⟩ | ⟨a,b⟩
  · refine ⟨1,by decide,a,?_⟩
    intro i hi
    apply (cases3 _ hi).resolve_right
    intro e
    have z := pos i
    rw [e,b] at z
    contradiction
  · refine ⟨2,by decide,a,?_⟩
    intro i hi
    apply (cases3 _ hi).resolve_left
    intro e
    have z := pos i
    rw [e,b] at z
    contradiction

private theorem zeroSum (R : Rows) (x : Fin 7) : ∑ a, centered R x a = 0 := by
  unfold centered
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
  exact (by decide : ∀ z : Fin 3, z - 7 • z = 0) _

set_option maxHeartbeats 2000000 in
-- Normalize ternary differences and verify the finite weight bounds.
private theorem derive (R : Rows) (h : projected R) : rigidData (centered R) := by
  intro x y ne
  have xy : x ≠ y := fun e => ne (by rw [e])
  let d : Word := fun i => centered R x i - centered R y i
  have zero : ∑ i, d i = 0 := by
    unfold d
    rw [sum_sub_distrib,zeroSum,zeroSum,sub_self]
  have dv (t) : 7 ∣ ∑ a ∈ univ.filter (fun i => d i = t), weight x a * weight y a := by
    have e : univ.filter (fun i => d i = t) = univ.filter
        (fun i => R x i - R y i = t + ((∑ j, R x j) - ∑ j, R y j)) := by
      apply filter_congr
      intro i _
      unfold d centered
      exact (by decide +kernel : ∀ a b c e t : Fin 3,
        a - b - (c - e) = t ↔ a - c = t + (b - e)) _ _ _ _ _
    rw [e]
    exact h x y xy _
  have nz : ∃ i, d i ≠ 0 := by
    by_contra! k
    exact ne (funext fun i => sub_eq_zero.mp (k i))
  obtain ⟨t,nt,card,same⟩ := partition d zero (fun t => large x y xy _ (dv t)) nz
  have eq : delta (centered R x) (centered R y) = univ.filter fun i => d i = t := by
    ext i
    simp only [delta,mem_filter,mem_univ,true_and]
    constructor
    · exact fun p => same i (sub_ne_zero.mpr p)
    · exact fun e p => nt (e.symm.trans (sub_eq_zero.mpr p))
  rw [eq]
  refine ⟨card,?_,fun i hi j hj => (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm⟩
  let S := univ.filter fun i => d i = t
  have le : (∑ a ∈ S, weight x a * weight y a) ≤ S.card * 4 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => (by decide : ∀ a b : Fin 7, ∀ i,
      weight a i * weight b i ≤ 4) x y i
  have lo : S.card * 1 ≤ ∑ a ∈ S, weight x a * weight y a := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i _ => (by decide : ∀ a b : Fin 7, ∀ i,
      1 ≤ weight a i * weight b i) x y i
  unfold S at le lo
  have := dv t
  omega

theorem projected_balance (R : Rows) (x : Fin 7) (v : Word)
    (h : projected R) (hv : centered R x = v) :
    ∀ y a, R y a = v a + ∑ j, R y j := by
  intro y a
  have e := congrFun (ternary_rigidity (centered R) x v (derive R h) hv y) a
  exact sub_eq_iff_eq_add.mp e

end AffineCover
end CPECCBridge.Biplane
