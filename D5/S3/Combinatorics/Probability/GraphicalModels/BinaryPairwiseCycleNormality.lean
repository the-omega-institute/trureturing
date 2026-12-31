/- GID: D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleNormality
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Constructive integer normality and exact floor attainment for arbitrary feasible binary pairwise cycle margins, by integer path endpoint elimination and column gluing. -/
import D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleGap
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleNormality
open D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleGap
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

def Box (N p a x : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ p ∧ x ≤ a ∧ p+a-N ≤ x

def Step (N p a b r x y : ℤ) : Prop :=
  Box N p a x ∧ Box N p b y ∧
  r-a ≤ y-x ∧ y-x ≤ b-r ∧ p+b-r-N+a ≤ x+y ∧ x+y ≤ p+r

theorem triple_count_interval (N p a b r x y : ℤ)
    (hr : Box N a b r) (hs : Step N p a b r x y) :
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ x ∧
      0 ≤ y-z ∧ y-z ≤ p-x ∧
      0 ≤ r-z ∧ r-z ≤ a-x ∧
      0 ≤ b-y-r+z ∧ b-y-r+z ≤ N-p-a+x := by
  rcases hr with ⟨hr0,hra,hrb,hrN⟩
  rcases hs with ⟨⟨hx0,hxp,hxa,hxN⟩,⟨hy0,hyp,hyb,hyN⟩,h1,h2,h3,h4⟩
  let z := max (max 0 (y-p+x)) (max (r-a+x) (y+r-b))
  have h0 : 0 ≤ z := by unfold z; omega
  have hz1 : y-p+x ≤ z := by unfold z; omega
  have hz2 : r-a+x ≤ z := by unfold z; omega
  have hz3 : y+r-b ≤ z := by unfold z; omega
  have hzx : z ≤ x := by unfold z; omega
  have hzy : z ≤ y := by unfold z; omega
  have hzr : z ≤ r := by unfold z; omega
  have hzw : z ≤ N-p-a+x-b+y+r := by unfold z; omega
  exact ⟨z,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem subset_int_card {A : Type} [DecidableEq A] (S : Finset A) (k : ℤ)
    (hk : 0 ≤ k) (hs : k ≤ (S.card : ℤ)) :
    ∃ T ⊆ S, (T.card : ℤ) = k := by
  have h : k.toNat ≤ S.card := by omega
  obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq h
  exact ⟨T,hT,by rw [hc,Int.toNat_of_nonneg hk]⟩

theorem glue_integer_columns {A : Type} [Fintype A] [DecidableEq A]
    (P B : Finset A) (b r y : ℤ)
    (hr : Box (Fintype.card A) B.card b r)
    (hs : Step (Fintype.card A) P.card B.card b r (P∩B).card y) :
    ∃ C : Finset A, (C.card : ℤ) = b ∧ (B∩C).card = r ∧ (P∩C).card = y := by
  obtain ⟨z,hz,hzx,hyz,hyzc,hrz,hrzc,hw,hwc⟩ :=
    triple_count_interval _ _ _ _ _ _ _ hr hs
  let S11 := P∩B
  let S10 := P\B
  let S01 := B\P
  let S00 := (P∪B)ᶜ
  have h10 : (S10.card : ℤ) = (P.card : ℤ)-(S11.card : ℤ) := by
    have hle := Finset.card_le_card (Finset.inter_subset_left : P∩B ⊆ P)
    dsimp [S10,S11]; rw [Finset.card_sdiff,Finset.inter_comm B P]
    omega
  have h01 : (S01.card : ℤ) = (B.card : ℤ)-(S11.card : ℤ) := by
    have hle := Finset.card_le_card (Finset.inter_subset_right : P∩B ⊆ B)
    dsimp [S01,S11]; rw [Finset.card_sdiff]
    omega
  have h00 : (S00.card : ℤ) = (Fintype.card A : ℤ)-P.card-B.card+S11.card := by
    have hle := Finset.card_le_univ (P∪B)
    have h := Finset.card_union_add_card_inter P B
    dsimp [S00,S11]; rw [Finset.card_compl]
    omega
  obtain ⟨T11,ht11,hc11⟩ := subset_int_card S11 z hz hzx
  obtain ⟨T10,ht10,hc10⟩ := subset_int_card S10 (y-z) hyz (by rw [h10]; exact hyzc)
  obtain ⟨T01,ht01,hc01⟩ := subset_int_card S01 (r-z) hrz (by rw [h01]; exact hrzc)
  obtain ⟨T00,ht00,hc00⟩ := subset_int_card S00 (b-y-r+z) hw (by rw [h00]; exact hwc)
  have h11B : T11 ⊆ B := ht11.trans Finset.inter_subset_right
  have h11P : T11 ⊆ P := ht11.trans Finset.inter_subset_left
  have h10P : T10 ⊆ P := ht10.trans Finset.sdiff_subset
  have h01B : T01 ⊆ B := ht01.trans Finset.sdiff_subset
  have hn10B : Disjoint T10 B := by
    rw [Finset.disjoint_left]; intro u hu hb
    exact (Finset.mem_sdiff.mp (ht10 hu)).2 hb
  have hn01P : Disjoint T01 P := by
    rw [Finset.disjoint_left]; intro u hu hp
    exact (Finset.mem_sdiff.mp (ht01 hu)).2 hp
  have hn00P : Disjoint T00 P := by
    rw [Finset.disjoint_left]; intro u hu hp
    exact (Finset.mem_compl.mp (ht00 hu)) (Finset.mem_union_left B hp)
  have hn00B : Disjoint T00 B := by
    rw [Finset.disjoint_left]; intro u hu hb
    exact (Finset.mem_compl.mp (ht00 hu)) (Finset.mem_union_right P hb)
  let C := (T11∪T10)∪(T01∪T00)
  have hdis1 : Disjoint T11 T10 := by
    rw [Finset.disjoint_left]; intro u hu hhu
    exact (Finset.disjoint_left.mp hn10B hhu) (h11B hu)
  have hdis2 : Disjoint T01 T00 := by
    rw [Finset.disjoint_left]; intro u hu hhu
    exact (Finset.disjoint_left.mp hn00B hhu) (h01B hu)
  have hdis3 : Disjoint (T11∪T10) (T01∪T00) := by
    rw [Finset.disjoint_left]; intro u hu hhu
    have hp : u∈P := (Finset.mem_union.mp hu).elim (fun h => h11P h) (fun h => h10P h)
    rcases Finset.mem_union.mp hhu with h1|h2
    · exact (Finset.disjoint_left.mp hn01P h1) hp
    · exact (Finset.disjoint_left.mp hn00P h2) hp
  have hB : B∩C = T11∪T01 := by
    ext u
    simp only [C,Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨hu,h|h⟩
      · rcases h with h|h
        · exact Or.inl h
        · exact False.elim ((Finset.disjoint_left.mp hn10B h) hu)
      · rcases h with h|h
        · exact Or.inr h
        · exact False.elim ((Finset.disjoint_left.mp hn00B h) hu)
    · rintro (h|h)
      · exact ⟨h11B h,Or.inl (Or.inl h)⟩
      · exact ⟨h01B h,Or.inr (Or.inl h)⟩
  have hP : P∩C = T11∪T10 := by
    ext u
    simp only [C,Finset.mem_inter,Finset.mem_union]
    constructor
    · rintro ⟨hu,h|h⟩
      · exact h
      · rcases h with h|h
        · exact False.elim ((Finset.disjoint_left.mp hn01P h) hu)
        · exact False.elim ((Finset.disjoint_left.mp hn00P h) hu)
    · intro h
      exact ⟨h.elim (fun h => h11P h) (fun h => h10P h),Or.inl h⟩
  have hdisB : Disjoint T11 T01 := by
    rw [Finset.disjoint_left]; intro u hu hhu
    exact (Finset.disjoint_left.mp hn01P hhu) (h11P hu)
  refine ⟨C,?_,?_,?_⟩
  · unfold C
    rw [Finset.card_union_of_disjoint hdis3,Finset.card_union_of_disjoint hdis1,
      Finset.card_union_of_disjoint hdis2]
    push_cast
    omega
  · rw [hB,Finset.card_union_of_disjoint hdisB]
    push_cast
    omega
  · rw [hP,Finset.card_union_of_disjoint hdis1]
    push_cast
    omega

def RealBox (N p a x : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ p ∧ x ≤ a ∧ p+a-N ≤ x

def RealStep (N p a b r x y : ℝ) : Prop :=
  RealBox N p a x ∧ RealBox N p b y ∧
  r-a ≤ y-x ∧ y-x ≤ b-r ∧ p+b-r-N+a ≤ x+y ∧ x+y ≤ p+r

def nextLo (N p a b r l u : ℤ) : ℤ :=
  max (max 0 (p+b-N)) (max (l+r-a) (p+b-r-N+a-u))

def nextHi (_N p _a b r l u : ℤ) : ℤ :=
  min (min p b) (min (p+r-l) (u+b-r))

theorem next_real_sound (N p a b r l u : ℤ) (x y : ℝ)
    (hxL : (l:ℝ) ≤ x) (hxU : x ≤ (u:ℝ))
    (hs : RealStep N p a b r x y) :
    (nextLo N p a b r l u : ℝ) ≤ y ∧ y ≤ (nextHi N p a b r l u : ℝ) := by
  rcases hs with ⟨_,⟨hy0,hyp,hyb,hyN⟩,h1,h2,h3,h4⟩
  unfold nextLo nextHi
  push_cast
  simp only [max_le_iff,le_min_iff]
  constructor <;> constructor <;> constructor <;> linarith

/-- Eliminating a preceding binary endpoint overlap leaves an integer-ended
interval. Every integer in the new interval has an integer predecessor. -/
theorem next_integer_predecessor (N p a b r l u y : ℤ)
    (hlu : l ≤ u) (hr : Box N a b r)
    (hbox : ∀ x : ℤ, l ≤ x → x ≤ u → Box N p a x)
    (hyL : nextLo N p a b r l u ≤ y) (hyU : y ≤ nextHi N p a b r l u) :
    ∃ x : ℤ, l ≤ x ∧ x ≤ u ∧ Step N p a b r x y := by
  rcases hr with ⟨hr0,hra,hrb,hrN⟩
  unfold nextLo nextHi at *
  simp only [max_le_iff,le_min_iff] at hyL hyU
  rcases hyL with ⟨⟨hy0,hyN⟩,hy1,hy2⟩
  rcases hyU with ⟨⟨hyp,hyb⟩,hy3,hy4⟩
  let x := max l (max (y-b+r) (p+b-r-N+a-y))
  have hxl : l ≤ x := by unfold x; omega
  have hxu : x ≤ u := by unfold x; omega
  have h1 : x ≤ y-r+a := by unfold x; omega
  have h2 : y-b+r ≤ x := by unfold x; omega
  have h3 : p+b-r-N+a-y ≤ x := by unfold x; omega
  have h4 : x ≤ p+r-y := by unfold x; omega
  exact ⟨x,hxl,hxu,hbox x hxl hxu,⟨hy0,hyp,hyb,hyN⟩,by omega,by omega,by omega,by omega⟩

def ranges (N p : ℤ) (a e : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (p,p)
  | i+1 =>
      let (l,u) := ranges N p a e i
      (nextLo N p (a i) (a (i+1)) (e i) l u,
       nextHi N p (a i) (a (i+1)) (e i) l u)

theorem ranges_contain_real (N p : ℤ) (a e : ℕ → ℤ) (s : ℕ → ℝ)
    (h0 : s 0 = p) (n : ℕ)
    (hs : ∀ i < n, RealStep N p (a i) (a (i+1)) (e i) (s i) (s (i+1))) :
    ((ranges N p a e n).1 : ℝ) ≤ s n ∧ s n ≤ ((ranges N p a e n).2 : ℝ) := by
  induction n with
  | zero => simp [ranges,h0]
  | succ i ih =>
    obtain ⟨hL,hU⟩ := ih (fun j hj => hs j (by omega))
    exact next_real_sound N p (a i) (a (i+1)) (e i)
      (ranges N p a e i).1 (ranges N p a e i).2 (s i) (s (i+1))
      hL hU (hs i (by omega))

theorem ranges_real_nonempty (N p : ℤ) (a e : ℕ → ℤ) (s : ℕ → ℝ)
    (h0 : s 0 = p) (n : ℕ)
    (hs : ∀ i < n, RealStep N p (a i) (a (i+1)) (e i) (s i) (s (i+1))) :
    (ranges N p a e n).1 ≤ (ranges N p a e n).2 := by
  obtain ⟨hL,hU⟩ := ranges_contain_real N p a e s h0 n hs
  exact_mod_cast hL.trans hU

theorem ranges_in_box (N p : ℤ) (a e : ℕ → ℤ)
    (h0 : a 0 = p) (hp : 0 ≤ p ∧ p ≤ N)
    (i : ℕ) (x : ℤ)
    (hL : (ranges N p a e i).1 ≤ x) (hU : x ≤ (ranges N p a e i).2) :
    Box N p (a i) x := by
  cases i with
  | zero =>
      simp only [ranges] at hL hU
      unfold Box
      rw [h0]
      omega
  | succ i =>
      change nextLo N p (a i) (a (i+1)) (e i)
        (ranges N p a e i).1 (ranges N p a e i).2 ≤ x at hL
      change x ≤ nextHi N p (a i) (a (i+1)) (e i)
        (ranges N p a e i).1 (ranges N p a e i).2 at hU
      unfold nextLo at hL
      unfold nextHi at hU
      simp only [max_le_iff,le_min_iff] at hL hU
      unfold Box
      omega


/-- Construct the entire integer row-column incidence on a path, with a
prescribed integer endpoint overlap in the real reachable interval. -/
theorem realize_integer_path {A : Type} [Fintype A] [DecidableEq A]
    (P : Finset A) (a e : ℕ → ℤ) (h0 : a 0 = P.card) (n : ℕ)
    (he : ∀ i < n, Box (Fintype.card A) (a i) (a (i+1)) (e i))
    (hne : ∀ i ≤ n, (ranges (Fintype.card A) P.card a e i).1 ≤
      (ranges (Fintype.card A) P.card a e i).2)
    (y : ℤ) (hyL : (ranges (Fintype.card A) P.card a e n).1 ≤ y)
    (hyU : y ≤ (ranges (Fintype.card A) P.card a e n).2) :
    ∃ C : ℕ → Finset A, C 0 = P ∧
      (∀ i ≤ n, (C i).card = a i) ∧
      (∀ i < n, (C i ∩ C (i+1)).card = e i) ∧ (P∩C n).card = y := by
  induction n generalizing y with
  | zero =>
    simp only [ranges] at hyL hyU
    have hy : y = (P.card : ℤ) := by omega
    refine ⟨fun _ => P,rfl,?_,?_,?_⟩
    · intro i hi
      have : i=0 := by omega
      simpa [this] using h0.symm
    · intro i hi
      omega
    · simp [hy]
  | succ n ih =>
    let N : ℤ := Fintype.card A
    let p : ℤ := P.card
    have hp : 0 ≤ p ∧ p ≤ N := by
      unfold p N
      exact ⟨by positivity,by exact_mod_cast Finset.card_le_univ P⟩
    obtain ⟨x,hxL,hxU,hs⟩ := next_integer_predecessor N p (a n) (a (n+1)) (e n)
      (ranges N p a e n).1 (ranges N p a e n).2 y
      (hne n (by omega)) (he n (by omega))
      (ranges_in_box N p a e h0 hp n) hyL hyU
    obtain ⟨C,hC0,hCv,hCe,hCx⟩ := ih (fun j hj => he j (by omega))
      (fun j hj => hne j (by omega)) x hxL hxU
    have hCn := hCv n (by omega)
    have hr : Box (Fintype.card A) (C n).card (a (n+1)) (e n) := by
      rw [hCn]
      exact he n (by omega)
    have hs' : Step (Fintype.card A) P.card (C n).card (a (n+1)) (e n)
        (P∩C n).card y := by
      rw [hCn,hCx]
      exact hs
    obtain ⟨S,hS,hSS,hPS⟩ := glue_integer_columns P (C n) (a (n+1)) (e n) y hr hs'
    let D := Function.update C (n+1) S
    refine ⟨D,?_,?_,?_,?_⟩
    · simp [D,hC0]
    · intro i hi
      by_cases heq : i=n+1
      · subst i; simpa [D] using hS
      · rw [show D i = C i from Function.update_of_ne heq _ _]
        exact hCv i (by omega)
    · intro i hi
      by_cases hi' : i=n
      · subst i
        simp [D,hSS]
      · have h1 : i ≠ n+1 := by omega
        have h2 : i+1 ≠ n+1 := by omega
        rw [show D i = C i from Function.update_of_ne h1 _ _,
          show D (i+1) = C (i+1) from Function.update_of_ne h2 _ _]
        exact hCe i (by omega)
    · simpa [D] using hPS


section ActualMargins
variable {V : Type} [Fintype V] [DecidableEq V]

def oneMass (t : (V → Bool) → ℝ) (a : V) : ℝ :=
  ∑ x, if x a = true then t x else 0

def pair11Mass (t : (V → Bool) → ℝ) (a b : V) : ℝ :=
  ∑ x, if x a = true ∧ x b = true then t x else 0

theorem oneMass_nonneg (t : (V → Bool) → ℝ) (ht : ∀ x, 0 ≤ t x) (a : V) :
    0 ≤ oneMass t a := by
  unfold oneMass
  apply Finset.sum_nonneg
  intro x hx
  split
  · exact ht x
  · exact le_rfl

theorem oneMass_le_total (t : (V → Bool) → ℝ) (ht : ∀ x, 0 ≤ t x) (a : V) :
    oneMass t a ≤ total t := by
  unfold oneMass total
  apply Finset.sum_le_sum
  intro x hx
  split
  · exact le_rfl
  · exact ht x

theorem pair11_self (t : (V → Bool) → ℝ) (a : V) :
    pair11Mass t a a = oneMass t a := by simp [pair11Mass,oneMass]

theorem pair11_symm (t : (V → Bool) → ℝ) (a b : V) :
    pair11Mass t a b = pair11Mass t b a := by simp [pair11Mass,and_comm]

theorem actual_pair_box (t : (V → Bool) → ℝ) (ht : ∀ x,0 ≤ t x) (a b : V) :
    RealBox (total t) (oneMass t a) (oneMass t b) (pair11Mass t a b) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold pair11Mass
    apply Finset.sum_nonneg
    intro x hx
    split
    · exact ht x
    · exact le_rfl
  · unfold pair11Mass oneMass
    apply Finset.sum_le_sum
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb,ht x]
  · unfold pair11Mass oneMass
    apply Finset.sum_le_sum
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb,ht x]
  · unfold pair11Mass oneMass total
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb,ht x]

theorem actual_triple_step (t : (V → Bool) → ℝ) (ht : ∀ x,0 ≤ t x)
    (p a b : V) :
    RealStep (total t) (oneMass t p) (oneMass t a) (oneMass t b)
      (pair11Mass t a b) (pair11Mass t p a) (pair11Mass t p b) := by
  refine ⟨actual_pair_box t ht p a,actual_pair_box t ht p b,?_,?_,?_,?_⟩
  · unfold pair11Mass oneMass
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rcases Bool.eq_false_or_eq_true (x p) with hp|hp <;>
      rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [hp,ha,hb,ht x]
  · unfold pair11Mass oneMass
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rcases Bool.eq_false_or_eq_true (x p) with hp|hp <;>
      rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [hp,ha,hb,ht x]
  · unfold pair11Mass oneMass total
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rcases Bool.eq_false_or_eq_true (x p) with hp|hp <;>
      rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [hp,ha,hb,ht x]
  · unfold pair11Mass oneMass
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    rcases Bool.eq_false_or_eq_true (x p) with hp|hp <;>
      rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [hp,ha,hb,ht x]

end ActualMargins


section CycleCarrier
def cyclicVertex (n i : ℕ) : Fin (n+1) := ⟨i%(n+1),Nat.mod_lt _ (by omega)⟩

def successor (n : ℕ) (v : Fin (n+1)) : Fin (n+1) := cyclicVertex n (v.val+1)

def cycleGraph (n : ℕ) : SimpleGraph (Fin (n+1)) :=
  SimpleGraph.fromRel (fun a b => b = successor n a)

theorem cyclicVertex_val (n i : ℕ) (hi : i ≤ n) : (cyclicVertex n i).val = i := by
  unfold cyclicVertex
  exact Nat.mod_eq_of_lt (by omega)

theorem cyclicVertex_self (n : ℕ) (v : Fin (n+1)) : cyclicVertex n v.val = v := by
  apply Fin.ext
  exact cyclicVertex_val n v.val (by have h := v.isLt; omega)

theorem cyclicVertex_successor (n i : ℕ) (hi : i ≤ n) :
    successor n (cyclicVertex n i) = cyclicVertex n (i+1) := by
  unfold successor
  rw [cyclicVertex_val n i hi]

theorem closing_successor (n : ℕ) : successor n (cyclicVertex n n) = cyclicVertex n 0 := by
  rw [cyclicVertex_successor n n (by omega)]
  apply Fin.ext
  simp [cyclicVertex]

def columnRow {N n : ℕ} (C : ℕ → Finset (Fin N)) (j : Fin N) (v : Fin (n+1)) : Bool :=
  decide (j∈C v.val)

def columnTable {N n : ℕ} {R : Type} [AddCommMonoidWithOne R]
    (C : ℕ → Finset (Fin N)) (x : Fin (n+1) → Bool) : R :=
  ∑ j, if columnRow C j = x then 1 else 0

theorem columnTable_push {N n : ℕ} {R : Type} [AddCommMonoidWithOne R]
    (C : ℕ → Finset (Fin N))
    (P : (Fin (n+1) → Bool) → Prop) [DecidablePred P] :
    (∑ x, if P x then columnTable (R:=R) C x else 0) =
      ∑ j : Fin N, if P (columnRow C j) then 1 else 0 := by
  classical
  unfold columnTable
  have H (x : Fin (n+1) → Bool) : (if P x then
      (∑ j : Fin N, if columnRow C j = x then (1:R) else 0) else 0) =
      ∑ j : Fin N, if P x then (if columnRow C j = x then 1 else 0) else 0 := by
    by_cases h : P x <;> simp [h]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : P (columnRow C j)
  · have H' (x : Fin (n+1) → Bool) :
        (if P x then (if columnRow C j = x then (1:R) else 0) else 0) =
        if columnRow C j = x then 1 else 0 := by
      by_cases he : columnRow C j = x
      · subst x; simp [h]
      · simp [he]
    simp_rw [H']
    simp [h]
  · have H' (x : Fin (n+1) → Bool) :
        (if P x then (if columnRow C j = x then (1:R) else 0) else 0) = 0 := by
      by_cases he : columnRow C j = x
      · subst x; simp [h]
      · simp [he]
    simp_rw [H']
    simp [h]

theorem columnTable_nonneg {N n : ℕ} (C : ℕ → Finset (Fin N)) (x : Fin (n+1) → Bool) :
    0 ≤ columnTable (R:=ℤ) C x := by
  unfold columnTable
  apply Finset.sum_nonneg
  intro j hj
  split <;> norm_num

theorem columnTable_cast {N n : ℕ} (C : ℕ → Finset (Fin N)) (x : Fin (n+1) → Bool) :
    (columnTable (R:=ℤ) C x : ℝ) = columnTable (R:=ℝ) C x := by
  unfold columnTable
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  split <;> simp

theorem columnTable_total {N n : ℕ} (C : ℕ → Finset (Fin N)) :
    total (fun x : Fin (n+1) → Bool => (columnTable (R:=ℤ) C x : ℝ)) = N := by
  unfold total
  simp_rw [columnTable_cast]
  have H := columnTable_push (R:=ℝ) C (fun _ : Fin (n+1) → Bool => True)
  simpa using H

theorem columnTable_one {N n : ℕ} (C : ℕ → Finset (Fin N)) (v : Fin (n+1)) :
    oneMass (fun x : Fin (n+1) → Bool => (columnTable (R:=ℤ) C x : ℝ)) v =
      (C v.val).card := by
  unfold oneMass
  simp_rw [columnTable_cast]
  rw [columnTable_push C (fun x : Fin (n+1) → Bool => x v = true)]
  simp [columnRow]

theorem columnTable_pair11 {N n : ℕ} (C : ℕ → Finset (Fin N)) (a b : Fin (n+1)) :
    pair11Mass (fun x : Fin (n+1) → Bool => (columnTable (R:=ℤ) C x : ℝ)) a b =
      (C a.val ∩ C b.val).card := by
  unfold pair11Mass
  simp_rw [columnTable_cast]
  rw [columnTable_push C (fun x : Fin (n+1) → Bool => x a = true ∧ x b = true)]
  simp [columnRow,← Finset.mem_inter]


def CycleFits (n N : ℕ) (a e : Fin (n+1) → ℤ)
    (t : (Fin (n+1) → Bool) → ℝ) : Prop :=
  total t = N ∧ (∀ v, oneMass t v = a v) ∧
    ∀ v, pair11Mass t v (successor n v) = e v

theorem box_of_real_cast (N p a x : ℤ)
    (h : RealBox N p a x) : Box N p a x := by
  rcases h with ⟨h1,h2,h3,h4⟩
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

/-- Every nonnegative real full binary cycle table with integer total,
singleton and edge 11 margins has a completely integral table with identical
margins. The proof constructs finite integer columns, not merely a numerical
certificate or a semigroup-normality hypothesis. -/
theorem actual_cycle_integer_normality (n N : ℕ) (a e : Fin (n+1) → ℤ)
    (t : (Fin (n+1) → Bool) → ℝ) (ht : ∀ x,0 ≤ t x) (hf : CycleFits n N a e t) :
    ∃ z : (Fin (n+1) → Bool) → ℤ, (∀ x,0 ≤ z x) ∧
      CycleFits n N a e (fun x => (z x : ℝ)) := by
  let aa (i : ℕ) := a (cyclicVertex n i)
  let ee (i : ℕ) := e (cyclicVertex n i)
  let p := aa 0
  let s (i : ℕ) := pair11Mass t (cyclicVertex n 0) (cyclicVertex n i)
  have h0 : s 0 = (p:ℝ) := by
    unfold s p aa
    rw [pair11_self,hf.2.1]
  have heq (i : ℕ) (hi : i < n) :
      pair11Mass t (cyclicVertex n i) (cyclicVertex n (i+1)) = (ee i:ℝ) := by
    rw [← cyclicVertex_successor n i (by omega)]
    exact hf.2.2 _
  have hstep (i : ℕ) (hi : i < n) : RealStep (N:ℤ) p (aa i) (aa (i+1))
      (ee i) (s i) (s (i+1)) := by
    have H := actual_triple_step t ht (cyclicVertex n 0) (cyclicVertex n i) (cyclicVertex n (i+1))
    rw [hf.1,hf.2.1,hf.2.1,hf.2.1,heq i hi] at H
    push_cast
    exact H
  have hed (i : ℕ) (hi : i < n) : Box N (aa i) (aa (i+1)) (ee i) := by
    have H := actual_pair_box t ht (cyclicVertex n i) (cyclicVertex n (i+1))
    rw [hf.1,hf.2.1,hf.2.1,heq i hi] at H
    apply box_of_real_cast
    push_cast
    exact H
  have hpn : 0 ≤ p ∧ p ≤ (N:ℤ) := by
    have H := oneMass_nonneg t ht (cyclicVertex n 0)
    have H' := oneMass_le_total t ht (cyclicVertex n 0)
    rw [hf.2.1] at H
    rw [hf.2.1,hf.1] at H'
    exact ⟨by exact_mod_cast H,by exact_mod_cast H'⟩
  obtain ⟨P,_,hP⟩ := subset_int_card (Finset.univ : Finset (Fin N)) p hpn.1
    (by simpa using hpn.2)
  have hne (i : ℕ) (hi : i ≤ n) :
      (ranges (N:ℤ) p aa ee i).1 ≤ (ranges (N:ℤ) p aa ee i).2 :=
    ranges_real_nonempty N p aa ee s h0 i (fun j hj => hstep j (by omega))
  have hclose : s n = (ee n:ℝ) := by
    unfold s ee
    rw [pair11_symm,← closing_successor n]
    exact hf.2.2 _
  obtain ⟨hL,hU⟩ := ranges_contain_real N p aa ee s h0 n hstep
  rw [hclose] at hL hU
  have hyL : (ranges (N:ℤ) p aa ee n).1 ≤ ee n := by exact_mod_cast hL
  have hyU : ee n ≤ (ranges (N:ℤ) p aa ee n).2 := by exact_mod_cast hU
  have hNcard : (Fintype.card (Fin N) : ℤ) = N := by simp
  have h0' : aa 0 = (P.card:ℤ) := hP.symm
  obtain ⟨C,hC0,hCv,hCe,hCx⟩ := realize_integer_path P aa ee h0' n
    (by rw [hNcard]; exact hed)
    (by rw [hNcard,hP]; exact hne)
    (ee n) (by rw [hNcard,hP]; exact hyL) (by rw [hNcard,hP]; exact hyU)
  refine ⟨columnTable (R:=ℤ) C,columnTable_nonneg C,?_,?_,?_⟩
  · exact columnTable_total C
  · intro v
    rw [columnTable_one]
    exact_mod_cast (show ((C v.val).card:ℤ) = a v from by
      rw [hCv v.val (by have h := v.isLt; omega)]
      simp [aa,cyclicVertex_self])
  · intro v
    have hv := v.isLt
    rw [columnTable_pair11]
    by_cases hlast : v.val = n
    · have he : v = cyclicVertex n n := by
        apply Fin.ext
        rw [cyclicVertex_val n n (by omega),hlast]
      rw [he,closing_successor,cyclicVertex_val n n (by omega),cyclicVertex_val n 0 (by omega),
        hC0,Finset.inter_comm]
      exact_mod_cast hCx
    · have hi : v.val<n := by omega
      have hsucc : (successor n v).val = v.val+1 := cyclicVertex_val n (v.val+1) (by omega)
      rw [hsucc]
      have H := hCe v.val hi
      exact_mod_cast (show ((C v.val∩C (v.val+1)).card:ℤ) = e v from by
        rw [H]
        simp [ee,cyclicVertex_self])


def shiftZero {V : Type} [Fintype V] [DecidableEq V]
    (t : (V → Bool) → ℝ) (d : ℝ) (x : V → Bool) : ℝ :=
  t x + if x = (fun _ => false) then d else 0

theorem shiftZero_total {V : Type} [Fintype V] [DecidableEq V]
    (t : (V → Bool) → ℝ) (d : ℝ) : total (shiftZero t d) = total t+d := by
  unfold total shiftZero
  rw [Finset.sum_add_distrib]
  simp

theorem shiftZero_one {V : Type} [Fintype V] [DecidableEq V]
    (t : (V → Bool) → ℝ) (d : ℝ) (v : V) :
    oneMass (shiftZero t d) v = oneMass t v := by
  unfold oneMass shiftZero
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : x = (fun _ => false)
  · subst x; simp
  · simp [he]

theorem shiftZero_pair11 {V : Type} [Fintype V] [DecidableEq V]
    (t : (V → Bool) → ℝ) (d : ℝ) (v w : V) :
    pair11Mass (shiftZero t d) v w = pair11Mass t v w := by
  unfold pair11Mass shiftZero
  apply Finset.sum_congr rfl
  intro x hx
  by_cases he : x = (fun _ => false)
  · subst x; simp
  · simp [he]

/-- Removing an integer amount from the real target cell, applying actual
cycle normality to the residual margins, then restoring that many integer
zero rows constructs an integer table attaining at least that amount. -/
theorem actual_cycle_integer_target_attainment (n N k : ℕ) (a e : Fin (n+1) → ℤ)
    (t : (Fin (n+1) → Bool) → ℝ) (ht : ∀ x,0 ≤ t x) (hf : CycleFits n N a e t)
    (hk : (k:ℝ) ≤ t (fun _ => false)) :
    ∃ z : (Fin (n+1) → Bool) → ℤ, (∀ x,0 ≤ z x) ∧
      CycleFits n N a e (fun x => (z x : ℝ)) ∧ (k:ℤ) ≤ z (fun _ => false) := by
  have hT : t (fun _ => false) ≤ total t :=
    Finset.single_le_sum (fun x _ => ht x) (Finset.mem_univ _)
  have hkN : k ≤ N := by
    rw [hf.1] at hT
    exact_mod_cast hk.trans hT
  let t' := shiftZero t (-(k:ℝ))
  have ht' (x : Fin (n+1) → Bool) : 0 ≤ t' x := by
    unfold t' shiftZero
    by_cases he : x = (fun _ => false)
    · subst x; simp; linarith
    · simp [he,ht x]
  have hf' : CycleFits n (N-k) a e t' := by
    refine ⟨?_,?_,?_⟩
    · unfold t'
      rw [shiftZero_total,hf.1,Nat.cast_sub hkN]
      ring
    · intro v
      unfold t'; rw [shiftZero_one]
      exact hf.2.1 v
    · intro v
      unfold t'; rw [shiftZero_pair11]
      exact hf.2.2 v
  obtain ⟨z,hz,hzf⟩ := actual_cycle_integer_normality n (N-k) a e t' ht' hf'
  let z' := fun x : Fin (n+1) → Bool => z x + if x = (fun _ => false) then (k:ℤ) else 0
  have hcast : (fun x => (z' x:ℝ)) = shiftZero (fun x => (z x:ℝ)) (k:ℝ) := by
    funext x
    unfold z' shiftZero
    by_cases he : x = (fun _ => false) <;> simp [he]
  refine ⟨z',?_,?_,?_⟩
  · intro x
    have hx := hz x
    unfold z'
    split <;> omega
  · rw [hcast]
    refine ⟨?_,?_,?_⟩
    · rw [shiftZero_total,hzf.1,Nat.cast_sub hkN]
      ring
    · intro v; rw [shiftZero_one]; exact hzf.2.1 v
    · intro v; rw [shiftZero_pair11]; exact hzf.2.2 v
  · have hx := hz (fun _ => false)
    unfold z'
    simp
    omega

/-- Any attained real optimum has its exact integer floor attained on the
same actual cycle and the same pairwise margins. -/
theorem actual_cycle_real_optimum_floor (n N : ℕ) (a e : Fin (n+1) → ℤ)
    (t : (Fin (n+1) → Bool) → ℝ) (ht : ∀ x,0 ≤ t x) (hf : CycleFits n N a e t)
    (hmax : ∀ w, (∀ x,0 ≤ w x) → CycleFits n N a e w →
      w (fun _ => false) ≤ t (fun _ => false)) :
    ∃ z : (Fin (n+1) → Bool) → ℤ, (∀ x,0 ≤ z x) ∧
      CycleFits n N a e (fun x => (z x : ℝ)) ∧
      z (fun _ => false) = ⌊t (fun _ => false)⌋ ∧
      (∀ w : (Fin (n+1) → Bool) → ℤ, (∀ x,0 ≤ w x) →
        CycleFits n N a e (fun x => (w x:ℝ)) → w (fun _ => false) ≤ z (fun _ => false)) := by
  let k : ℕ := ⌊t (fun _ => false)⌋₊
  have hk : (k:ℝ) ≤ t (fun _ => false) := Nat.floor_le (ht _)
  obtain ⟨z,hz,hzf,hkz⟩ := actual_cycle_integer_target_attainment n N k a e t ht hf hk
  have hzu := hmax (fun x => (z x:ℝ)) (fun x => by exact_mod_cast hz x) hzf
  have hkl : t (fun _ => false) < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hZk : z (fun _ => false) = (k:ℤ) := by
    have H : (z (fun _ => false):ℝ) < (k:ℝ)+1 := hzu.trans_lt hkl
    have H' : z (fun _ => false) < (k:ℤ)+1 := by exact_mod_cast H
    omega
  have hfloor : (k:ℤ) = ⌊t (fun _ => false)⌋ := by
    unfold k
    exact Int.natCast_floor_eq_floor (ht _)
  refine ⟨z,hz,hzf,hZk.trans hfloor,?_⟩
  intro w hw hwf
  have H := hmax (fun x => (w x:ℝ)) (fun x => by exact_mod_cast hw x) hwf
  have Hw : (w (fun _ => false):ℝ) < (k:ℝ)+1 := H.trans_lt hkl
  have Hw' : w (fun _ => false) < (k:ℤ)+1 := by exact_mod_cast Hw
  omega


def fullPairMass {V : Type} [Fintype V] [DecidableEq V]
    (t : (V → Bool) → ℝ) (a b : V) (y : Bool × Bool) : ℝ :=
  ∑ x, if (x a,x b)=y then t x else 0

theorem fullPair_reconstruct {V : Type} [Fintype V] [DecidableEq V]
    (t : (V → Bool) → ℝ) (a b : V) (y : Bool × Bool) :
    fullPairMass t a b y =
      match y with
      | (true,true) => pair11Mass t a b
      | (true,false) => oneMass t a-pair11Mass t a b
      | (false,true) => oneMass t b-pair11Mass t a b
      | (false,false) => total t-oneMass t a-oneMass t b+pair11Mass t a b := by
  rcases y with ⟨u,v⟩
  cases u <;> cases v
  · simp only [fullPairMass,pair11Mass,oneMass,total]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp only [fullPairMass,pair11Mass,oneMass]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp only [fullPairMass,pair11Mass,oneMass]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x a) with ha|ha <;>
      rcases Bool.eq_false_or_eq_true (x b) with hb|hb <;> simp [ha,hb]
  · simp [fullPairMass,pair11Mass]

def fullSingletonMass {V : Type} [Fintype V] [DecidableEq V]
    (t : (V → Bool) → ℝ) (v : V) (b : Bool) : ℝ :=
  ∑ x, if x v=b then t x else 0

theorem fullSingleton_reconstruct {V : Type} [Fintype V] [DecidableEq V]
    (t : (V → Bool) → ℝ) (v : V) (b : Bool) :
    fullSingletonMass t v b = if b then oneMass t v else total t-oneMass t v := by
  cases b
  · simp only [fullSingletonMass,total,oneMass,Bool.false_eq_true,ite_false]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases Bool.eq_false_or_eq_true (x v) with h|h <;> simp [h]
  · rfl

theorem successor_ne (n : ℕ) (hn : 0 < n) (v : Fin (n+1)) : v ≠ successor n v := by
  intro H
  have h := congrArg Fin.val H
  have hv := v.isLt
  change v.val=(v.val+1)%(n+1) at h
  by_cases hl : v.val=n
  · rw [hl,Nat.mod_self] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem cycleGraph_successor_edge (n : ℕ) (hn : 0 < n) (v : Fin (n+1)) :
    (cycleGraph n).Adj v (successor n v) :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨successor_ne n hn v,Or.inl rfl⟩

def SameGraphMargins (n : ℕ)
    (t u : (Fin (n+1) → Bool) → ℝ) : Prop :=
  total t=total u ∧
  (∀ v b, fullSingletonMass t v b = fullSingletonMass u v b) ∧
  ∀ a b, (cycleGraph n).Adj a b → ∀ y, fullPairMass t a b y=fullPairMass u a b y

/-- Compact cycle parameterization equals literal full pairwise graphical
margins on the actual simple graph cycle (all singleton and all edge cells). -/
theorem cycleFits_iff_same_graph (n N : ℕ) (hn : 0 < n) (a e : Fin (n+1) → ℤ)
    (t u : (Fin (n+1) → Bool) → ℝ) (hf : CycleFits n N a e t) :
    CycleFits n N a e u ↔ SameGraphMargins n t u := by
  constructor
  · intro hu
    refine ⟨hf.1.trans hu.1.symm,?_,?_⟩
    · intro v b
      rw [fullSingleton_reconstruct,fullSingleton_reconstruct,hf.1,hu.1,hf.2.1,hu.2.1]
    · intro v w hab y
      have H : pair11Mass t v w = pair11Mass u v w := by
        rcases (SimpleGraph.fromRel_adj _ _ _).mp hab with ⟨_,hs|hs⟩
        · rw [hs,hf.2.2,hu.2.2]
        · rw [hs,pair11_symm t (successor n w) w,pair11_symm u (successor n w) w,hf.2.2,hu.2.2]
      rw [fullPair_reconstruct,fullPair_reconstruct]
      rcases y with ⟨i,j⟩
      cases i <;> cases j <;> simp [H,hf.1,hu.1,hf.2.1,hu.2.1]
  · rintro ⟨hN,hv,he⟩
    refine ⟨hN.symm.trans hf.1,?_,?_⟩
    · intro v
      have H := (hv v true).symm
      rw [fullSingleton_reconstruct,fullSingleton_reconstruct] at H
      simpa [hf.2.1] using H
    · intro v
      have H := (he v (successor n v) (cycleGraph_successor_edge n hn v) (true,true)).symm
      rw [fullPair_reconstruct,fullPair_reconstruct] at H
      simpa [hf.2.2] using H

theorem actual_cycle_full_margin_normality (n N : ℕ) (hn : 0 < n)
    (a e : Fin (n+1) → ℤ) (t : (Fin (n+1) → Bool) → ℝ)
    (ht : ∀ x,0 ≤ t x) (hf : CycleFits n N a e t) :
    ∃ z : (Fin (n+1) → Bool) → ℤ, (∀ x,0 ≤ z x) ∧
      SameGraphMargins n t (fun x => (z x:ℝ)) := by
  obtain ⟨z,hz,hzf⟩ := actual_cycle_integer_normality n N a e t ht hf
  exact ⟨z,hz,(cycleFits_iff_same_graph n N hn a e t _ hf).mp hzf⟩

/-- Exact floor optimum in the actual full graph-margin model. -/
theorem actual_cycle_full_margin_optimum_floor (n N : ℕ) (hn : 0 < n)
    (a e : Fin (n+1) → ℤ) (t : (Fin (n+1) → Bool) → ℝ)
    (ht : ∀ x,0 ≤ t x) (hf : CycleFits n N a e t)
    (hmax : ∀ w, (∀ x,0 ≤ w x) → SameGraphMargins n t w →
      w (fun _ => false) ≤ t (fun _ => false)) :
    ∃ z : (Fin (n+1) → Bool) → ℤ, (∀ x,0 ≤ z x) ∧
      SameGraphMargins n t (fun x => (z x : ℝ)) ∧
      z (fun _ => false) = ⌊t (fun _ => false)⌋ ∧
      (∀ w : (Fin (n+1) → Bool) → ℤ, (∀ x,0 ≤ w x) →
        SameGraphMargins n t (fun x => (w x:ℝ)) → w (fun _ => false) ≤ z (fun _ => false)) := by
  obtain ⟨z,hz,hzf,hzi,hzu⟩ := actual_cycle_real_optimum_floor n N a e t ht hf
    (fun w hw hwf => hmax w hw ((cycleFits_iff_same_graph n N hn a e t w hf).mp hwf))
  exact ⟨z,hz,(cycleFits_iff_same_graph n N hn a e t _ hf).mp hzf,hzi,
    fun w hw hwf => hzu w hw ((cycleFits_iff_same_graph n N hn a e t _ hf).mpr hwf)⟩


theorem total_continuous {V : Type} [Fintype V] [DecidableEq V] :
    Continuous (fun t : (V → Bool) → ℝ => total t) := by
  unfold total
  exact continuous_finsetSum _ (fun x _ => continuous_apply x)

theorem oneMass_continuous {V : Type} [Fintype V] [DecidableEq V] (v : V) :
    Continuous (fun t : (V → Bool) → ℝ => oneMass t v) := by
  unfold oneMass
  apply continuous_finsetSum
  intro x hx
  by_cases h : x v = true
  · simpa [h] using (continuous_apply x : Continuous (fun t : (V→Bool)→ℝ => t x))
  · simp [h]
    exact continuous_const

theorem pair11Mass_continuous {V : Type} [Fintype V] [DecidableEq V] (v w : V) :
    Continuous (fun t : (V → Bool) → ℝ => pair11Mass t v w) := by
  unfold pair11Mass
  apply continuous_finsetSum
  intro x hx
  by_cases h : x v = true ∧ x w = true
  · simpa [h] using (continuous_apply x : Continuous (fun t : (V→Bool)→ℝ => t x))
  · simp [h]
    exact continuous_const

/-- Finite graphical real margin polytope is compact: existence of the real
optimum follows from the supplied feasible real table, not an extra premise. -/
theorem actual_cycle_real_max_exists (n N : ℕ) (a e : Fin (n+1) → ℤ)
    (t : (Fin (n+1) → Bool) → ℝ) (ht : ∀ x,0 ≤ t x) (hf : CycleFits n N a e t) :
    ∃ u : (Fin (n+1) → Bool) → ℝ, (∀ x,0 ≤ u x) ∧ CycleFits n N a e u ∧
      ∀ w, (∀ x,0 ≤ w x) → CycleFits n N a e w → w (fun _ => false) ≤ u (fun _ => false) := by
  let T := (Fin (n+1) → Bool) → ℝ
  let S : Set T := {u | (∀ x,0 ≤ u x) ∧ CycleFits n N a e u}
  have H : S = (⋂ x : Fin (n+1) → Bool, {u : T | 0 ≤ u x}) ∩
      ({u : T | total u = N} ∩
       ((⋂ v : Fin (n+1), {u : T | oneMass u v = a v}) ∩
        (⋂ v : Fin (n+1), {u : T | pair11Mass u v (successor n v) = e v}))) := by
    ext u
    simp [S,CycleFits]
  have hClosed : IsClosed S := by
    rw [H]
    refine (isClosed_iInter (fun x => isClosed_le continuous_const (continuous_apply x))).inter ?_
    refine (isClosed_eq total_continuous continuous_const).inter ?_
    exact (isClosed_iInter (fun v => isClosed_eq (oneMass_continuous v) continuous_const)).inter
      (isClosed_iInter (fun v => isClosed_eq (pair11Mass_continuous v (successor n v)) continuous_const))
  have hsubset : S ⊆ Set.Icc (fun _ : Fin (n+1) → Bool => (0:ℝ)) (fun _ => (N:ℝ)) := by
    intro u hu
    change (∀ x, 0 ≤ u x) ∧ CycleFits n N a e u at hu
    refine ⟨hu.1,?_⟩
    intro x
    have h : u x ≤ total u := Finset.single_le_sum (fun y _ => hu.1 y) (Finset.mem_univ x)
    rw [hu.2.1] at h
    exact h
  have hCompact : IsCompact S := isCompact_Icc.of_isClosed_subset hClosed hsubset
  obtain ⟨u,hu,hmax⟩ := hCompact.exists_isMaxOn ⟨t,ht,hf⟩
    (continuous_apply (fun _ : Fin (n+1) => false)).continuousOn
  exact ⟨u,hu.1,hu.2,fun w hw hwf => hmax ⟨hw,hwf⟩⟩

/-- Every feasible integer-margin cycle has both real and integer maxima.
The integer optimum equals the floor of the real optimum. -/
theorem actual_cycle_upper_real_integer_optima (n N : ℕ) (a e : Fin (n+1) → ℤ)
    (t : (Fin (n+1) → Bool) → ℝ) (ht : ∀ x,0 ≤ t x) (hf : CycleFits n N a e t) :
    ∃ u : (Fin (n+1) → Bool) → ℝ, ∃ z : (Fin (n+1) → Bool) → ℤ,
      (∀ x,0 ≤ u x) ∧ CycleFits n N a e u ∧
      (∀ w, (∀ x,0 ≤ w x) → CycleFits n N a e w → w (fun _ => false) ≤ u (fun _ => false)) ∧
      (∀ x,0 ≤ z x) ∧ CycleFits n N a e (fun x => (z x:ℝ)) ∧
      z (fun _ => false)=⌊u (fun _ => false)⌋ ∧
      (∀ w : (Fin (n+1) → Bool) → ℤ, (∀ x,0 ≤ w x) →
        CycleFits n N a e (fun x => (w x:ℝ)) → w (fun _ => false) ≤ z (fun _ => false)) := by
  obtain ⟨u,hu,huf,hum⟩ := actual_cycle_real_max_exists n N a e t ht hf
  obtain ⟨z,hz,hzf,hzz,hzm⟩ := actual_cycle_real_optimum_floor n N a e u hu huf hum
  exact ⟨u,z,hu,huf,hum,hz,hzf,hzz,hzm⟩

end CycleCarrier

#print axioms triple_count_interval
#print axioms glue_integer_columns
#print axioms next_real_sound
#print axioms next_integer_predecessor
#print axioms ranges_contain_real
#print axioms ranges_real_nonempty
#print axioms ranges_in_box
#print axioms realize_integer_path
#print axioms actual_pair_box
#print axioms actual_triple_step
#print axioms columnTable_pair11
#print axioms actual_cycle_integer_normality
#print axioms actual_cycle_integer_target_attainment
#print axioms actual_cycle_real_optimum_floor
#print axioms cycleFits_iff_same_graph
#print axioms actual_cycle_full_margin_normality
#print axioms actual_cycle_full_margin_optimum_floor
#print axioms actual_cycle_real_max_exists
#print axioms actual_cycle_upper_real_integer_optima

end D5.S3.Combinatorics.Probability.GraphicalModels.BinaryPairwiseCycleNormality
