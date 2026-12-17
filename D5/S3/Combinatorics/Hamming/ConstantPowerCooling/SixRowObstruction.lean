/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/SixRowObstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: One six-row incidence pattern obstructs all five supports and their free lifts. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.OrbitCover

/-! The common six-row obstruction from Research 23, comment 7783181781.
The orbit lifting and parity arguments follow OrbitCover. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

def sixRows : List ℕ := [0x1b800000000000, 0x2e400000000000, 0x61c00000000000, 0x94c00000000000, 0xc7000000000000, 0xf8000000000000]

def matchesSix (M rows cols : List ℕ) : Bool :=
  decide (rows.length = 6 ∧ cols.length = 10 ∧ rows.Nodup ∧ cols.Nodup) &&
    rows.all (fun i => decide (i < 56)) && cols.all (fun j => decide (j < 56)) &&
    (List.range 6).all fun i => (List.range 10).all fun j =>
      (sixRows[i]?.getD 0).testBit (55 - j) ==
        (M[rows[i]?.getD 0]?.getD 0).testBit (55 - (cols[j]?.getD 0))

set_option maxRecDepth 8000 in
theorem common_pattern :
    matchesSix supportA [0,7,8,11,35,45] [12,25,30,32,37,41,46,50,52,53] = true ∧
    matchesSix supportB [0,16,18,35,53,34] [41,6,45,50,52,4,10,23,46,21] = true ∧
    matchesSix supportC [1,3,16,32,30,33] [41,10,4,13,51,20,24,6,48,52] = true ∧
    matchesSix supportD [0,7,11,34,44,35] [3,12,41,50,46,38,37,28,52,53] = true ∧
    matchesSix supportE [0,3,8,35,16,36] [41,39,24,50,23,4,17,52,46,21] = true := by
  decide +kernel

private def rectangles : List Rectangle :=
  [(0,1,4,6), (0,2,7,8), (0,3,3,8), (0,4,6,7), (0,5,3,4), (1,2,2,9), (1,3,5,9), (1,4,5,6), (1,5,2,4), (2,3,8,9), (2,4,1,7), (2,5,1,2), (3,4,0,5), (3,5,0,3), (4,5,0,1)]

private def paired : List ℕ → Bool
  | [] => true
  | [_] => false
  | a :: b :: xs => a == b && paired xs

private theorem cancel (s : ℕ → ZMod 2) (xs : List ℕ) (h : paired xs = true) :
    (xs.map s).sum = 0 := by
  match xs with
  | [] => rfl
  | [_] => contradiction
  | a :: b :: ys =>
    simp only [paired, Bool.and_eq_true, beq_iff_eq] at h
    have twice : ∀ t : ZMod 2, t + t = 0 := by decide
    simp [h.1, cancel s ys h.2, twice]


set_option maxRecDepth 8000 in
theorem six_inconsistent : ¬ SignsAfter sixRows ((range 56) \ (range 6)).toList := by
  rintro ⟨s,hs⟩
  have ok : rectangles.all (fun r => supported sixRows r &&
      decide (r.1 < 6 ∧ r.2.1 < 6)) = true := by decide +kernel
  have count (K : List Rectangle) (hk : ∀ r ∈ K, r ∈ rectangles) :
      ((K.flatMap corners).map s).sum = (K.length : ZMod 2) := by
    induction K with
    | nil => simp
    | cons r rs ih =>
      have h := List.all_eq_true.mp ok r (hk r (by simp))
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have eq := hs r h.1 (by simp [h.2.1]) (by simp [h.2.2])
      have recEq := ih (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      simp [eq, recEq, add_comm]
  have pairs : paired (List.insertionSort (· ≤ ·) (rectangles.flatMap corners)) = true := by
    decide +kernel
  have odd : (rectangles.length : ZMod 2) = 1 := by decide +kernel
  have e := ((List.perm_insertionSort (· ≤ ·) (rectangles.flatMap corners)).map s).sum_eq
  rw [cancel s _ pairs, count rectangles (fun _ h => h), odd] at e
  exact zero_ne_one e

def SixCover (W : Type*) [DecidableEq W] : Prop :=
  ∀ (P : Finset W) (R : Finset (Finset W)), P.card = 56 → R.card = 56 →
    (∀ A ∈ R, A ⊆ P) → (∀ A ∈ R, A.card = 11) →
    (∀ A ∈ R, ∀ B ∈ R, A ≠ B → (A ∩ B).card = 2) →
    ∃ (r : ℕ → Finset W) (c : ℕ → W),
      (∀ i ∈ range 6, r i ∈ R) ∧
      (∀ i ∈ range 6, ∀ j ∈ range 6, i < j → r i ≠ r j) ∧
      (∀ j, j < 56 → c j ∈ P) ∧ (∀ i j, i < j → j < 56 → c i ≠ c j) ∧
      ∀ i ∈ range 6, ∀ j : ℕ, j < 56 → (sixRows[i]?.getD 0).testBit (55 - j) = true → c j ∈ r i

private theorem even_six_orbits {U : Type*} [Finite U] (B : Finset U)
    (f : U → U) (inv : Function.Involutive f)
    (map : ∀ x ∈ B, f x ∈ B) (free : ∀ x ∈ B, f x ≠ x) :
    ∃ n : ℕ, B.card = n + n := by
  classical
  letI := Fintype.ofFinite U
  let g := Fintype.equivFin U
  let p := fun x => g x < g (f x)
  have flip (x : U) (xb : x ∈ B) : p (f x) ↔ ¬ p x := by
    have h : g x ≠ g (f x) := fun a => free x xb (g.injective a.symm)
    unfold p
    rw [inv, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (Ne.symm h))
  have same : (B.filter p).card = (B.filter fun x => ¬ p x).card := by
    apply card_bij (fun x _ => f x)
    · intro x hx
      obtain ⟨xb, px⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨map x xb, fun h => (flip x xb).mp h px⟩
    · exact fun _ _ _ _ h => inv.injective h
    · intro x hx
      obtain ⟨xb, px⟩ := mem_filter.mp hx
      exact ⟨f x, mem_filter.mpr ⟨map x xb, (flip x xb).mpr px⟩, inv x⟩
  have := card_filter_add_card_filter_not (s := B) p
  exact ⟨(B.filter p).card, by omega⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exclude_six_full (cover : SixCover (Finset V)) (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (nc : C.card = 112) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) : False := by
  classical
  let q := fun x => ({x, f x} : Finset V)
  have flip (x : V) : q (f x) = q x := by simp [q, inv x, pair_comm]
  obtain ⟨np,nr,sub,size,over⟩ := involution_quotient hv C nc hk hl f inv free act
  let I := range 6
  obtain ⟨r,c,hr,ir,hc,ic,inc⟩ :=
    cover (univ.image q) (C.image fun A => A.image q) np nr sub size over
  have pick (i : ℕ) : ∃ A : Finset V, i ∈ I → A ∈ C ∧ A.image q = r i := by
    by_cases h : i ∈ I
    · obtain ⟨A,ha,e⟩ := mem_image.mp (hr i h)
      exact ⟨A, fun _ => ⟨ha,e⟩⟩
    · exact ⟨∅, fun hi => (h hi).elim⟩
  choose A ha using pick
  have point (j : ℕ) : ∃ x : V, j < 56 → q x = c j := by
    obtain ⟨x,_,e⟩ := mem_image.mp (hc (j % 56) (Nat.mod_lt _ (by decide)))
    exact ⟨x, fun h => by simpa [Nat.mod_eq_of_lt h] using e⟩
  choose x hx using point
  let B := fun i (t : ZMod 2) => if t = 0 then A i else (A i).image f
  let P := fun j (t : ZMod 2) => if t = 0 then x j else f (x j)
  have proj (j : ℕ) (hj : j < 56) (t : ZMod 2) : q (P j t) = c j := by
    unfold P
    split <;> simp [flip, hx j hj]
  have lift (i : ℕ) (hi : i ∈ I) (t : ZMod 2) : B i t ∈ C ∧ (B i t).image q = r i := by
    unfold B
    split
    · exact ha i hi
    · refine ⟨act _ (ha i hi).1, ?_⟩
      rw [image_image, show q ∘ f = q from funext flip, (ha i hi).2]
  apply six_inconsistent
  refine paired_signs sixRows I (fun i t => (B i t : Set V)) P ?_ ?_ ?_
  · intro i j ij hj u v e
    exact ic i j ij hj ((proj i (lt_trans ij hj) u).symm.trans
      ((congrArg q e).trans (proj j hj v)))
  · intro i hi j hj ij t u v ui vi uj vj
    have ne : B i 0 ≠ B j t := by
      intro e
      exact ir i hi j hj ij ((lift i hi 0).2.symm.trans
        ((congrArg (fun S : Finset V => S.image q) e).trans (lift j hj t).2))
    exact card_le_one.mp (hl (lift i hi 0).1 (lift j hj t).1 ne)
      u (mem_inter.mpr ⟨ui,uj⟩) v (mem_inter.mpr ⟨vi,vj⟩)
  · intro i hi j hj bit
    have mem := inc i hi j hj bit
    rw [← (ha i hi).2] at mem
    obtain ⟨y,hy,e⟩ := mem_image.mp mem
    have yy : y ∈ q (x j) := by rw [hx j hj, ← e]; simp [q]
    have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    simp only [q, mem_insert, mem_singleton] at yy
    rcases yy with h | h
    · subst y
      refine ⟨0, fun t => ?_⟩
      rcases two t with rfl | rfl
      · simpa [P,B] using hy
      · simpa [P,B] using mem_image_of_mem f hy
    · subst y
      refine ⟨1, fun t => ?_⟩
      rcases two t with rfl | rfl
      · simpa [P,B] using hy
      · have sum : (1 : ZMod 2) + 1 = 0 := by decide
        simpa [P,B,sum,inv (x j)] using mem_image_of_mem f hy

theorem six_cover_bound (cover : SixCover (Finset V)) (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) : C.card ≤ 102 := by
  classical
  let r := fun x : V => (C.filter fun B => x ∈ B).card
  have cap (x : V) : r x ≤ 11 := by
    have h := card_le_univ ((packedGraph C id).neighborFinset x)
    rw [SimpleGraph.card_neighborFinset_eq_degree, packedGraph_degree C id 11 hk hl, hv] at h
    change (11 - 1) * r x ≤ 112 at h
    omega
  have total : ∑ x, r x = C.card * 11 := by
    calc
      _ = ∑ x, ∑ B ∈ C, if x ∈ B then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ _B ∈ C, 11 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro B hb
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        simpa using hk B hb
      _ = _ := by rw [sum_const, smul_eq_mul]
  have ub : ∑ x, r x ≤ ∑ _x : V, 11 := sum_le_sum (fun x _ => cap x)
  rw [total, sum_const, smul_eq_mul, card_univ, hv] at ub
  have mov (B : Finset V) (hb : B ∈ C) : B.image f ≠ B := by
    intro e
    obtain ⟨m,hm⟩ := even_six_orbits B f inv
      (fun x h => e ▸ mem_image_of_mem f h) (fun x _ => free x)
    have := hk B hb
    omega
  have twice : Function.Involutive (fun B : Finset V => B.image f) := by
    intro B
    change (B.image f).image f = B
    rw [image_image, show f ∘ f = id from funext inv, image_id]
  obtain ⟨n,hn⟩ := even_six_orbits C _ twice act mov
  by_contra bad
  obtain ⟨D,_,nd,sd,ld,fd,_⟩ :=
    free_involution_completion hv C hk hl (by omega) (by omega) f inv free act
  exact exclude_six_full cover hv D nd sd ld f inv free fd

end CPECCBridge.Biplane
