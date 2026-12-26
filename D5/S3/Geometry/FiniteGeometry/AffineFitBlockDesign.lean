/- GID: D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign
   generality: G
   mirror-B: D5/B/S3/Geometry/FiniteGeometry/AffineFitBlockDesign
   mirror-E: none(waiver:symbolic-block-incidence)
   anchors: [mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Basic]
   utility: none
   digest: Sharp lower bound on affine-fit failures via balanced triple incidences. -/

import D5.S3.Geometry.FiniteGeometry.AffinePlaneLines
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteGeometry.AffineFitBlockDesign

open D5.S3.Geometry.FiniteGeometry.AffinePlaneLines
open scoped BigOperators

variable {X I K : Type*}

/-- The columns agree with a scalar affine function on the given rows. -/
def Fits [Field K] (x y : X → K) (S : Set X) : Prop :=
  ∃ a b : K, ∀ i ∈ S, y i = a * x i + b

/-- Number of block indices whose block contains every row of the test set. -/
noncomputable def incidence [Fintype I] (blocks : I → Finset X) (test : Finset X) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => test ⊆ blocks i).card

/-- The failing block indices, retaining repeated blocks at distinct indices. -/
noncomputable def failures [Fintype I] [Field K] (blocks : I → Finset X) (x y : X → K) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ¬Fits x y (blocks i : Set X)

private def triangle [DecidableEq X] (t : X × X × X) : Finset X :=
  {t.1, t.2.1, t.2.2}

private theorem triangle_subset [DecidableEq X] (t : X × X × X) (s : Finset X) :
    triangle t ⊆ s ↔ t.1 ∈ s ∧ t.2.1 ∈ s ∧ t.2.2 ∈ s := by
  simp [triangle, Finset.insert_subset_iff]

private theorem triangle_card [DecidableEq X] {a b c : X}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (triangle (a,b,c)).card = 3 := by
  simp [triangle, hab, hac, hbc]

private theorem intersect_card_sum [DecidableEq X] {A B C s : Finset X}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (A ∩ s).card + (B ∩ s).card + (C ∩ s).card ≤ s.card := by
  have hab : Disjoint (A ∩ s) (B ∩ s) :=
    hAB.mono Finset.inter_subset_left Finset.inter_subset_left
  have hac : Disjoint (A ∩ s) (C ∩ s) :=
    hAC.mono Finset.inter_subset_left Finset.inter_subset_left
  have hbc : Disjoint (B ∩ s) (C ∩ s) :=
    hBC.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hab,
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac,hbc⟩)]
  exact Finset.card_le_card (Finset.union_subset
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) Finset.inter_subset_right)

private theorem positive_prod_ge_sum_sub_two {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a+b+c-2 ≤ a*b*c := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a from ha)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b from hb)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ c from hc)
  have h : (a+1)*(b+1)*(c+1) =
      (a+b+c+1)+(a*b+a*c+b*c+a*b*c) := by ring
  omega

private theorem small_prod {a b c : ℕ} (h : a+b+c ≤ 4) : a*b*c ≤ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  have h1 : a = 1 ∨ b = 1 ∨ c = 1 := by omega
  rcases h1 with rfl | rfl | rfl <;> simp only [one_mul, mul_one]
  · have h2 : b = 1 ∨ c = 1 := by omega
    rcases h2 with rfl | rfl <;> simp only [one_mul, mul_one] <;> omega
  · have h2 : a = 1 ∨ c = 1 := by omega
    rcases h2 with rfl | rfl <;> simp only [one_mul, mul_one] <;> omega
  · have h2 : a = 1 ∨ b = 1 := by omega
    rcases h2 with rfl | rfl <;> simp only [one_mul, mul_one] <;> omega

private theorem sum_transversals [Fintype I] [DecidableEq X] (blocks : I → Finset X)
    (A B C : Finset X) :
    (∑ i, (A ∩ blocks i).card * (B ∩ blocks i).card * (C ∩ blocks i).card) =
      ∑ t ∈ A.product (B.product C), incidence blocks (triangle t) := by
  classical
  let T := A.product (B.product C)
  calc
    _ = ∑ i, ∑ t ∈ T, (if triangle t ⊆ blocks i then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_boole]
      have hsets : (T.filter fun t => triangle t ⊆ blocks i) =
          (A ∩ blocks i).product ((B ∩ blocks i).product (C ∩ blocks i)) := by
        ext t
        rw [Finset.mem_filter, triangle_subset]
        constructor
        · rintro ⟨ht,ha,hb,hc⟩
          obtain ⟨hA,ht'⟩ := Finset.mem_product.mp ht
          obtain ⟨hB,hC⟩ := Finset.mem_product.mp ht'
          exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hA,ha⟩,Finset.mem_product.mpr
            ⟨Finset.mem_inter.mpr ⟨hB,hb⟩,Finset.mem_inter.mpr ⟨hC,hc⟩⟩⟩
        · intro ht
          obtain ⟨hA,ht'⟩ := Finset.mem_product.mp ht
          obtain ⟨hB,hC⟩ := Finset.mem_product.mp ht'
          obtain ⟨hA,ha⟩ := Finset.mem_inter.mp hA
          obtain ⟨hB,hb⟩ := Finset.mem_inter.mp hB
          obtain ⟨hC,hc⟩ := Finset.mem_inter.mp hC
          exact ⟨Finset.mem_product.mpr ⟨hA, Finset.mem_product.mpr ⟨hB,hC⟩⟩,ha,hb,hc⟩
      rw [hsets]
      simp [mul_assoc]
    _ = ∑ t ∈ T, ∑ i, (if triangle t ⊆ blocks i then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_boole]
      unfold incidence
      apply congrArg Finset.card
      ext i
      simp

private theorem pair_failure [Field K] (x y : X → K) (a b : X)
    (hx : x a = x b) (hy : y a ≠ y b) (S : Set X) (ha : a ∈ S) (hb : b ∈ S) :
    ¬Fits x y S := by
  rintro ⟨s,t,hs⟩
  exact hy ((hs a ha).trans (hx.symm ▸ hs b hb).symm)

private theorem partition_witness [Fintype X] [DecidableEq X] [Field K] (x y : X → K)
    (hcard : 3 ≤ Fintype.card X) (hbad : ¬Fits x y Set.univ) :
    ∃ A B C : Finset X, A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      (A ∪ B ∪ C = Finset.univ) ∧
      ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ¬Fits x y ({a,b,c} : Set X) := by
  classical
  by_cases hp : ∃ a b, x a = x b ∧ y a ≠ y b
  · obtain ⟨a,b,hx,hy⟩ := hp
    have hab : a ≠ b := fun h => hy (congrArg y h)
    refine ⟨{a},{b},(Finset.univ.erase a).erase b,by simp,by simp,?_,?_,?_,?_,?_,?_⟩
    · have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
      have h := Finset.card_erase_add_one hb
      have h' := Finset.card_erase_add_one (Finset.mem_univ a)
      rw [Finset.card_univ] at h'
      exact Finset.card_pos.mp (by omega)
    · simpa using hab
    · simp
    · simp
    · ext s
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true,
        iff_true]
      tauto
    · intro i hi j hj k _
      have hi' : i = a := Finset.mem_singleton.mp hi
      have hj' : j = b := Finset.mem_singleton.mp hj
      subst i
      subst j
      exact pair_failure x y a b hx hy _ (by simp) (by simp)
  · push Not at hp
    have hd : ∃ a b, x a ≠ x b := by
      by_contra! same
      apply hbad
      by_cases hX : Nonempty X
      · obtain ⟨a⟩ := hX
        exact ⟨0,y a,fun i _ => by simpa using hp i a (same i a)⟩
      · exact ⟨0,0,fun i _ => (hX ⟨i⟩).elim⟩
    obtain ⟨a,b,hab⟩ := hd
    let point (j : X) : K × K := (x j,y j)
    have hne : point a ≠ point b := fun h => hab (congrArg Prod.fst h)
    obtain ⟨line,hlab,hunique⟩ := exists_unique_line_through_distinct_points (point a) (point b) hne
    have exterior : ∃ c, point c ∉ line := by
      by_contra! all
      cases line with
      | graph slope intercept => exact hbad ⟨slope,intercept,fun j _ => all j⟩
      | vertical u => exact hab ((show x a = u from hlab.1).trans
          (show x b = u from hlab.2).symm)
    let A : Finset X := Finset.univ.filter fun i => point i = point a
    let B : Finset X := Finset.univ.filter fun i => point i ∈ line ∧ point i ≠ point a
    let C : Finset X := Finset.univ.filter fun i => point i ∉ line
    refine ⟨A,B,C,⟨a,by simp [A]⟩,⟨b,by simp [B,hlab.2,hne.symm]⟩,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨c,hc⟩ := exterior
      exact ⟨c,by simp [C,hc]⟩
    · rw [Finset.disjoint_left]
      intro i hi hj
      exact ((Finset.mem_filter.mp hj).2.2) ((Finset.mem_filter.mp hi).2)
    · rw [Finset.disjoint_left]
      intro i hi hj
      exact (Finset.mem_filter.mp hj).2 ((Finset.mem_filter.mp hi).2.symm ▸ hlab.1)
    · rw [Finset.disjoint_left]
      intro i hi hj
      exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2.1
    · ext i
      simp only [A,B,C,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      by_cases hmem : point i ∈ line
      · tauto
      · exact Or.inr hmem
    · intro i hi j hj k hk
      have hei : point i = point a := (Finset.mem_filter.mp hi).2
      obtain ⟨hmj,hnj⟩ := (Finset.mem_filter.mp hj).2
      have hmk : point k ∉ line := (Finset.mem_filter.mp hk).2
      rintro ⟨s,t,hfit⟩
      have hn : point i ≠ point j := fun h => hnj (h.symm.trans hei)
      obtain ⟨line',_,hu⟩ := exists_unique_line_through_distinct_points (point i) (point j) hn
      have he : (AffineLine.graph s t : AffineLine K) = line := by
        refine (hu _ ⟨?_,?_⟩).trans (hu line ⟨hei.symm ▸ hlab.1,hmj⟩).symm
        · exact hfit i (by simp)
        · exact hfit j (by simp)
      apply hmk
      rw [← he]
      exact hfit k (by simp)

/-- Lower bound with a size cap on failing blocks and a multiplicity lower
bound on failing triples. Both counts include repeated blocks. -/
theorem failure_bound [Fintype X] [Fintype I] [Field K] (x y : X → K)
    (blocks : I → Finset X) (multiplicity : ℕ)
    (hsize : ∀ i ∈ failures blocks x y, (blocks i).card ≤ 4)
    (hcoverage : ∀ s : Finset X, s.card = 3 →
      ¬Fits x y (s : Set X) → multiplicity ≤ incidence blocks s)
    (hbad : ¬Fits x y Set.univ) :
    multiplicity * (Fintype.card X - 2) ≤ 2 * (failures blocks x y).card := by
  classical
  by_cases hcard : Fintype.card X < 3
  · have hz : Fintype.card X - 2 = 0 := by omega
    simp [hz]
  obtain ⟨A,B,C,hA,hB,hC,hab,hac,hbc,hcover,hfail⟩ :=
    partition_witness x y (by omega) hbad
  let transversals := A.product (B.product C)
  have htri (t : X × X × X) (ht : t ∈ transversals) : (triangle t).card = 3 := by
    obtain ⟨ha, hbc'⟩ := Finset.mem_product.mp ht
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc'
    rcases t with ⟨a,b,c⟩
    exact triangle_card (fun h => Finset.disjoint_left.mp hab ha (h.symm ▸ hb))
      (fun h => Finset.disjoint_left.mp hac ha (h.symm ▸ hc))
      (fun h => Finset.disjoint_left.mp hbc hb (h.symm ▸ hc))
  have htrifail (t : X × X × X) (ht : t ∈ transversals) : ¬Fits x y (triangle t : Set X) := by
    obtain ⟨ha, hbc'⟩ := Finset.mem_product.mp ht
    obtain ⟨hb, hc⟩ := Finset.mem_product.mp hbc'
    rcases t with ⟨a,b,c⟩
    simpa [triangle] using hfail a ha b hb c hc
  have hprod : Fintype.card X - 2 ≤ transversals.card := by
    have hsum : A.card + B.card + C.card = Fintype.card X := by
      rw [← Finset.card_union_of_disjoint hab,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac,hbc⟩),
        hcover, Finset.card_univ]
    rw [← hsum]
    change _ ≤ (A ×ˢ (B ×ˢ C)).card
    rw [Finset.card_product, Finset.card_product, ← mul_assoc]
    exact positive_prod_ge_sum_sub_two hA.card_pos hB.card_pos hC.card_pos
  have local_bound (i : I) :
      (A ∩ blocks i).card * (B ∩ blocks i).card * (C ∩ blocks i).card ≤
        if i ∈ failures blocks x y then 2 else 0 := by
    by_cases hi : i ∈ failures blocks x y
    · simp only [hi, ite_true]
      exact small_prod ((intersect_card_sum hab hac hbc).trans (hsize i hi))
    · simp only [hi, ite_false]
      by_contra! hn
      have hf : Fits x y (blocks i : Set X) := by
        by_contra hf
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)
      have hab' : 0 < (A ∩ blocks i).card * (B ∩ blocks i).card := Nat.pos_of_mul_pos_right hn
      have hc' : 0 < (C ∩ blocks i).card := Nat.pos_of_mul_pos_left hn
      have ha' : 0 < (A ∩ blocks i).card := Nat.pos_of_mul_pos_right hab'
      have hb' : 0 < (B ∩ blocks i).card := Nat.pos_of_mul_pos_left hab'
      obtain ⟨a,ha⟩ := Finset.card_pos.mp ha'
      obtain ⟨b,hb⟩ := Finset.card_pos.mp hb'
      obtain ⟨c,hc⟩ := Finset.card_pos.mp hc'
      obtain ⟨s,t,hm⟩ := hf
      exact hfail a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 c
        (Finset.mem_inter.mp hc).1 ⟨s,t,fun j hj => hm j (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hj
          rcases hj with rfl | rfl | rfl
          · exact (Finset.mem_inter.mp ha).2
          · exact (Finset.mem_inter.mp hb).2
          · exact (Finset.mem_inter.mp hc).2)⟩
  calc
    _ ≤ multiplicity * transversals.card := Nat.mul_le_mul_left _ hprod
    _ = ∑ _ ∈ transversals, multiplicity := by simp [mul_comm]
    _ ≤ ∑ t ∈ transversals, incidence blocks (triangle t) :=
      Finset.sum_le_sum fun t ht => hcoverage _ (htri t ht) (htrifail t ht)
    _ = ∑ i, (A ∩ blocks i).card * (B ∩ blocks i).card * (C ∩ blocks i).card :=
      (sum_transversals blocks A B C).symm
    _ ≤ ∑ i, if i ∈ failures blocks x y then 2 else 0 :=
      Finset.sum_le_sum fun i _ => local_bound i
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [mul_comm]



/-- The marked-pair construction attains the bound when blocks containing
that pair have size four and triples containing it have exact multiplicity. -/
theorem failure_attainment [Fintype X] [Fintype I] [Field K] (a b : X) (hab : a ≠ b)
    (blocks : I → Finset X) (multiplicity : ℕ)
    (hsize : ∀ i, a ∈ blocks i → b ∈ blocks i → (blocks i).card = 4)
    (hcoverage : ∀ s : Finset X, s.card = 3 → a ∈ s → b ∈ s → incidence blocks s = multiplicity) :
    ∃ x y : X → K, x a = x b ∧ y a ≠ y b ∧ ¬Fits x y Set.univ ∧
      (∀ i, i ∈ failures blocks x y ↔ a ∈ blocks i ∧ b ∈ blocks i) ∧
      2 * (failures blocks x y).card = multiplicity * (Fintype.card X - 2) := by
  classical
  let x : X → K := fun i => if i = a ∨ i = b then 0 else 1
  let y : X → K := fun i => if i = b then 1 else 0
  have hx : x a = x b := by simp [x]
  have hy : y a ≠ y b := by simp [y,hab]
  have iff_bad (i : I) : i ∈ failures blocks x y ↔ a ∈ blocks i ∧ b ∈ blocks i := by
    simp only [failures, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hf
      by_contra! hn
      apply hf
      by_cases hb : b ∈ blocks i
      · refine ⟨-1,1,fun j hj => ?_⟩
        have ha : a ∉ blocks i := fun ha => hn ha hb
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        by_cases hjb : j = b <;> simp [x,y,hja,hjb]
      · refine ⟨0,0,fun j hj => ?_⟩
        have hjb : j ≠ b := fun h => hb (h ▸ hj)
        simp [y,hjb]
    · rintro ⟨ha,hb⟩
      exact pair_failure x y a b hx hy _ ha hb
  refine ⟨x,y,hx,hy,pair_failure x y a b hx hy _ trivial trivial,iff_bad,?_⟩
  let rest := (Finset.univ.erase a).erase b
  let transversals := ({a} : Finset X).product (({b} : Finset X).product rest)
  have hrest : rest.card = Fintype.card X - 2 := by
    have ha := Finset.card_erase_add_one (Finset.mem_univ a)
    have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
    have hk := Finset.card_erase_add_one hb
    rw [Finset.card_univ] at ha
    change _ = _
    unfold rest
    omega
  have htransversals : transversals.card = Fintype.card X - 2 := by
    change (({a} : Finset X) ×ˢ (({b} : Finset X) ×ˢ rest)).card = _
    simp [hrest]
  have local_count (i : I) :
      ({a} ∩ blocks i).card * ({b} ∩ blocks i).card * (rest ∩ blocks i).card =
        if i ∈ failures blocks x y then 2 else 0 := by
    simp only [iff_bad]
    have sing (j : X) : ({j} ∩ blocks i).card = if j ∈ blocks i then 1 else 0 := by
      by_cases hj : j ∈ blocks i
      · have he : {j} ∩ blocks i = ({j} : Finset X) := by ext v; simp [hj]
        simp [he,hj]
      · have he : {j} ∩ blocks i = (∅ : Finset X) := by ext v; simp [hj]
        simp [he,hj]
    rw [sing a,sing b]
    by_cases ha : a ∈ blocks i <;> by_cases hb : b ∈ blocks i <;> simp [ha,hb]
    have hrest' : rest ∩ blocks i = ((blocks i).erase a).erase b := by
      ext j
      simp only [rest,Finset.mem_inter,Finset.mem_erase,Finset.mem_univ,and_true,and_assoc]
    have hm : b ∈ (blocks i).erase a := by simp [hab.symm,hb]
    have e₁ := Finset.card_erase_add_one ha
    have e₂ := Finset.card_erase_add_one hm
    rw [hsize i ha hb] at e₁
    rw [hrest']
    omega
  calc
    _ = ∑ i, (if i ∈ failures blocks x y then 2 else 0 : ℕ) := by
      rw [← Finset.sum_filter]
      simp [mul_comm]
    _ = ∑ i, ({a} ∩ blocks i).card * ({b} ∩ blocks i).card * (rest ∩ blocks i).card :=
      Finset.sum_congr rfl fun i _ => (local_count i).symm
    _ = ∑ t ∈ transversals, incidence blocks (triangle t) := sum_transversals blocks _ _ _
    _ = ∑ _ ∈ transversals, multiplicity := by
      apply Finset.sum_congr rfl
      rintro ⟨i,j,k⟩ ht
      obtain ⟨hi,hjk⟩ := Finset.mem_product.mp ht
      obtain ⟨hj,hk⟩ := Finset.mem_product.mp hjk
      have hi' : i = a := Finset.mem_singleton.mp hi
      have hj' : j = b := Finset.mem_singleton.mp hj
      subst i
      subst j
      have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
      exact hcoverage _ (triangle_card hab hka.symm hkb.symm) (by simp [triangle]) (by simp [triangle])
    _ = _ := by simp [htransversals,mul_comm]



end D5.S3.Geometry.FiniteGeometry.AffineFitBlockDesign
