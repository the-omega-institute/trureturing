/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/TenPointCover
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Ten point labels suffice to transport the six-row obstruction. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.SixRowObstruction
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.VecNotation

/-! Ten-point witnesses from Research 23, comment 7787264200. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {W : Type*}

def TenWitness (P : Finset W) (R : Finset (Finset W)) : Prop :=
  ∃ (r : Fin 6 → Finset W) (c : Fin 10 → W),
    Function.Injective r ∧ Function.Injective c ∧
    (∀ i, r i ∈ R) ∧ (∀ j, c j ∈ P) ∧
    ∀ (i : Fin 6) (j : Fin 10), (sixRows[i.val]?.getD 0).testBit (55 - j.val) = true → c j ∈ r i

def TenCover (U : Type*) [DecidableEq U] : Prop :=
  ∀ (P : Finset U) (R : Finset (Finset U)), P.card = 56 → R.card = 56 →
    (∀ A ∈ R, A ⊆ P) → (∀ A ∈ R, A.card = 11) →
    (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) → TenWitness P R

private theorem column_bound :
    ∀ i : Fin 6, ∀ j : Fin 56,
      (sixRows[i.val]?.getD 0).testBit (55 - j.val) = true → j.val < 10 := by
  decide +kernel

theorem ten_iff_six [DecidableEq W] : TenCover W ↔ SixCover W := by
  classical
  constructor
  · intro h P R np nr sub sz pair
    obtain ⟨r,c,ir,ic,hr,hc,inc⟩ := h P R np nr sub sz pair
    let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥P = 56 by simpa using np)).symm
    let a : Fin 10 → Fin 56 := fun j => ⟨j.val, by omega⟩
    let b : Fin 10 → ↥P := fun j => ⟨c j, hc j⟩
    have ia : Function.Injective a := by
      intro i j eq
      have same := congrArg (fun z : Fin 56 => z.val) eq
      exact Fin.ext same
    have ib : Function.Injective b := fun _ _ eq => ic (congrArg Subtype.val eq)
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (e ∘ a) b
      (e.injective.comp ia) ib
    let x := fun n : ℕ => if h : n < 56 then (⟨n,h⟩ : Fin 56) else 0
    let y := fun n : ℕ => if h : n < 6 then (⟨n,h⟩ : Fin 6) else 0
    refine ⟨r ∘ y, fun j => (σ (e (x j))).val, fun i _ => hr _, ?_,
      fun j _ => (σ (e (x j))).property, ?_, ?_⟩
    · intro i hi j hj lt eq
      have hh := congrArg Fin.val (ir eq)
      simp [y, mem_range.mp hi, mem_range.mp hj] at hh
      omega
    · intro i j lt hj eq
      have hh := congrArg Fin.val (e.injective (σ.injective (Subtype.ext eq)))
      simp [x, hj, lt_trans lt hj] at hh
      omega
    · intro i hi j hj bit
      have hi' := mem_range.mp hi
      have hj' := column_bound ⟨i,hi'⟩ ⟨j,hj⟩ bit
      have eq : σ (e (x j)) = b ⟨j,hj'⟩ := by
        simpa [x,hj,a] using hσ ⟨j,hj'⟩
      change (σ (e (x j))).val ∈ r (y i)
      rw [eq]
      simpa [Function.comp, y, hi', b] using inc ⟨i,hi'⟩ ⟨j,hj'⟩ bit
  · intro h P R np nr sub sz pair
    obtain ⟨r,c,hr,ir,hc,ic,inc⟩ := h P R np nr sub sz pair
    refine ⟨fun i => r i.val, fun j => c j.val, ?_, ?_, fun i => hr _ (mem_range.mpr i.isLt),
      fun j => hc _ (by omega), fun i j => inc _ (mem_range.mpr i.isLt) _ (by omega)⟩
    · intro i j eq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with l | l | l
      · exact (ir _ (mem_range.mpr i.isLt) _ (mem_range.mpr j.isLt) l eq).elim
      · exact l
      · exact (ir _ (mem_range.mpr j.isLt) _ (mem_range.mpr i.isLt) l eq.symm).elim
    · intro i j eq
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with l | l | l
      · exact (ic _ _ l (by omega) eq).elim
      · exact l
      · exact (ic _ _ l (by omega) eq.symm).elim

private def MapOK (M : List ℕ) (a : Fin 6 → Fin 56) (b : Fin 10 → Fin 56) : Prop :=
  (∀ i j, a i = a j → i = j) ∧ (∀ i j, b i = b j → i = j) ∧
    ∀ (i : Fin 6) (j : Fin 10), (sixRows[i.val]?.getD 0).testBit (55 - j.val) = true →
      (M[(a i).val]?.getD 0).testBit (55 - (b j).val) = true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
-- Kernel reduction checks all five explicit pairs of row and column maps.
private theorem maps (M : List ℕ)
    (listed : M = supportA ∨ M = supportB ∨ M = supportC ∨ M = supportD ∨ M = supportE) :
    ∃ a b, MapOK M a b := by
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · refine ⟨![0,7,8,11,35,45], ![12,25,30,32,37,41,46,50,52,53], ?_⟩
    unfold MapOK
    decide +kernel
  · refine ⟨![0,16,18,35,53,34], ![41,6,45,50,52,4,10,23,46,21], ?_⟩
    unfold MapOK
    decide +kernel
  · refine ⟨![1,3,16,32,30,33], ![41,10,4,13,51,20,24,6,48,52], ?_⟩
    unfold MapOK
    decide +kernel
  · refine ⟨![0,7,11,34,44,35], ![3,12,41,50,46,38,37,28,52,53], ?_⟩
    unfold MapOK
    decide +kernel
  · refine ⟨![0,3,8,35,16,36], ![41,39,24,50,23,4,17,52,46,21], ?_⟩
    unfold MapOK
    decide +kernel

theorem transport_ten (P : Finset W) (R : Finset (Finset W)) (M : List ℕ)
    (listed : M = supportA ∨ M = supportB ∨ M = supportC ∨ M = supportD ∨ M = supportE)
    (r : Fin 56 → Finset W) (c : Fin 56 → W)
    (ir : Function.Injective r) (ic : Function.Injective c)
    (hr : ∀ i, r i ∈ R) (hc : ∀ j, c j ∈ P)
    (inc : ∀ i j : Fin 56, (M[i.val]?.getD 0).testBit (55 - j.val) = true → c j ∈ r i) :
    TenWitness P R := by
  obtain ⟨a,b,ha,hb,h⟩ := maps M listed
  exact ⟨r ∘ a, c ∘ b, ir.comp (fun _ _ => ha _ _), ic.comp (fun _ _ => hb _ _),
    fun i => hr _, fun j => hc _, fun i j bit => inc _ _ (h i j bit)⟩

theorem ten_cover_bound {V : Type*} [Fintype V] [DecidableEq V]
    (cover : TenCover (Finset V)) (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) : C.card ≤ 102 :=
  six_cover_bound (ten_iff_six.mp cover) hv C hk hl f inv free act

end CPECCBridge.Biplane
