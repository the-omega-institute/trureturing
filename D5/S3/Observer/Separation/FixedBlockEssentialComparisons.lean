/- GID: D5/S3/Observer/Separation/FixedBlockEssentialComparisons
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/FixedBlockEssentialComparisons
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Binary Cartesian interval adjacency gives the unique smallest universal comparison graph for arbitrary observed support and exact weighted Hamming propagation. -/

import D5.S3.Observer.Separation.FixedBlockIsometricCompletion

set_option autoImplicit false

namespace D5.S3.Observer.Separation.FixedBlockEssentialComparisons

open Function Finset
open D5.S3.Observer.Separation.FixedBlockIsometricCompletion

universe u v w z
variable {I : Type u} {X : I → Type v} {Y : Type w} {C : I → Type z}

/-- The smallest Cartesian interval containing two product points. -/
def Between (x z y : ((i : I) → X i)) : Prop := ∀ i, z i = x i ∨ z i = y i

/-- An essential comparison has no third observed point in its binary interval. -/
def Essential (S : Set ((i : I) → X i)) (x y : ((i : I) → X i)) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ ∀ z ∈ S, Between x z y → z = x ∨ z = y

/-- A comparison graph is applied only to observed pairs sharing a product code. -/
def ComparisonLocal (S : Set ((i : I) → X i)) (R : ((i : I) → X i) → ((i : I) → X i) → Prop) (F : ((i : I) → X i) → Y)
    (b : ∀ i, X i → C i) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, R x y → (∀ i, b i (x i) = b i (y i)) → F x = F y

theorem essential_symm (S : Set ((i : I) → X i)) {x y : ((i : I) → X i)} (h : Essential S x y) :
    Essential S y x := by
  refine ⟨h.2.1,h.1,Ne.symm h.2.2.1,?_⟩
  intro z hz hb
  exact (h.2.2.2 z hz (fun i => (hb i).symm)).symm

/-- A third point between the endpoints strictly reduces both Hamming distances. -/
theorem between_lt [Fintype I] [DecidableEq I] [∀ i, DecidableEq (X i)]
    (x z y : ((i : I) → X i)) (hb : Between x z y) (hx : z ≠ x) (hy : z ≠ y) :
    (Finset.univ.filter (fun i => x i ≠ z i)).card <
      (Finset.univ.filter (fun i => x i ≠ y i)).card ∧
    (Finset.univ.filter (fun i => z i ≠ y i)).card <
      (Finset.univ.filter (fun i => x i ≠ y i)).card := by
  classical
  have hx' : ∃ i, z i ≠ x i := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hy' : ∃ i, z i ≠ y i := by
    by_contra h
    push Not at h
    exact hy (funext h)
  obtain ⟨i,hi⟩ := hx'
  obtain ⟨j,hj⟩ := hy'
  constructor
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
      rcases hb k with h | h
      · exact (hk h.symm).elim
      · exact fun e => hk (e.trans h.symm)
    · intro he
      have hz : z j = x j := (hb j).resolve_right hj
      have hm : j ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
        simp [← hz,hj]
      rw [← he] at hm
      simp [hz] at hm
  · apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro k hk
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
      rcases hb k with h | h
      · exact fun e => hk (h.trans e)
      · exact (hk h).elim
    · intro he
      have hz : z i = y i := (hb i).resolve_left hi
      have hm : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
        simp [← hz,Ne.symm hi]
      rw [← he] at hm
      simp [hz] at hm

/-- Every essential comparison is necessary: already Boolean labels and
Boolean per-axis codes expose a missing essential edge. -/
theorem essential_of_universal_binary (S : Set ((i : I) → X i)) (R : ((i : I) → X i) → ((i : I) → X i) → Prop)
    (hR : ∀ ⦃x y⦄, R x y → R y x)
    (h : ∀ (F : ((i : I) → X i) → Bool) (b : ∀ i, X i → Bool),
      ComparisonLocal S R F b → FibreConstant S F b)
    {x y : ((i : I) → X i)} (he : Essential S x y) : R x y := by
  classical
  by_contra hxy
  let b (i : I) (a : X i) : Bool := if a = x i ∨ a = y i then false else true
  let F (z : ((i : I) → X i)) : Bool := if z = x then true else false
  have atom {z : ((i : I) → X i)} (hz : z ∈ S) (hc : ∀ i, b i (x i) = b i (z i)) :
      z = x ∨ z = y := by
    apply he.2.2.2 z hz
    intro i
    have hh := hc i
    simp [b] at hh
    by_cases hzx : z i = x i
    · exact Or.inl hzx
    · exact Or.inr (hh hzx)
  have hl : ComparisonLocal S R F b := by
    intro p hp q hq hr hc
    by_cases hpx : p = x
    · subst p
      rcases atom hq hc with hqx | hqy
      · simp [F,hqx]
      · subst q
        exact (hxy hr).elim
    · by_cases hqx : q = x
      · subst q
        rcases atom hp (fun i => (hc i).symm) with hpx' | hpy
        · exact (hpx hpx').elim
        · subst p
          exact (hxy (hR hr)).elim
      · simp [F,hpx,hqx]
  have bad := h F b hl x he.1 y he.2.1 (fun i => by simp [b])
  simp [F, Ne.symm he.2.2.1] at bad

/-- All essential edges suffice; recursive interpolation stays in the
same Cartesian code fibre even when the original support is not geodesic. -/
theorem fibre_of_contains_essential [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (X i)] (S : Set ((i : I) → X i)) (R : ((i : I) → X i) → ((i : I) → X i) → Prop)
    (F : ((i : I) → X i) → Y) (b : ∀ i, X i → C i)
    (hR : ∀ x y, Essential S x y → R x y)
    (h : ComparisonLocal S R F b) : FibreConstant S F b := by
  classical
  let D (x y : ((i : I) → X i)) := (Finset.univ.filter (fun i => x i ≠ y i)).card
  have aux (n : ℕ) : ∀ x ∈ S, ∀ y ∈ S, (∀ i, b i (x i) = b i (y i)) →
      D x y = n → F x = F y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx y hy hb hn
      by_cases he : x = y
      · simp [he]
      by_cases hes : Essential S x y
      · exact h x hx y hy (hR x y hes) hb
      · have ht : ∃ z ∈ S, Between x z y ∧ z ≠ x ∧ z ≠ y := by
          by_contra ht
          push Not at ht
          apply hes
          exact ⟨hx,hy,he,fun z hz hbetween => by
            by_cases heq : z = x
            · exact Or.inl heq
            · exact Or.inr (ht z hz hbetween heq)⟩
        obtain ⟨z,hz,hbetween,hzx,hzy⟩ := ht
        have hh := between_lt x z y hbetween hzx hzy
        have h1 : D x z < n := by simpa [D,← hn] using hh.1
        have h2 : D z y < n := by simpa [D,← hn] using hh.2
        have hb1 (i : I) : b i (x i) = b i (z i) := by
          rcases hbetween i with e | e
          · rw [e]
          · rw [e,hb i]
        have hb2 (i : I) : b i (z i) = b i (y i) := by
          rcases hbetween i with e | e
          · rw [e,hb i]
          · rw [e]
        exact (ih _ h1 x hx z hz hb1 rfl).trans (ih _ h2 z hz y hy hb2 rfl)
  intro x hx y hy hb
  exact aux (D x y) x hx y hy hb rfl

/-- Unique minimal universal comparison graph on an arbitrary finite-axis support. -/
theorem universal_binary_iff_contains_essential [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (X i)] (S : Set ((i : I) → X i)) (R : ((i : I) → X i) → ((i : I) → X i) → Prop) (hR : ∀ ⦃x y⦄, R x y → R y x) :
    (∀ (F : ((i : I) → X i) → Bool) (b : ∀ i, X i → Bool),
      ComparisonLocal S R F b → FibreConstant S F b) ↔
    ∀ x y, Essential S x y → R x y := by
  exact ⟨fun h x y he => essential_of_universal_binary S R hR h he,
    fun h F b hl => fibre_of_contains_essential S R F b h hl⟩

/-- Essential comparisons suffice for a compatible total outer table,
reusing the actual predecessor's observed-fibre extension theorem. -/
theorem outer_of_essential [Fintype I] [DecidableEq I] [∀ i, DecidableEq (X i)]
    [Nonempty Y] (S : Set ((i : I) → X i)) (F : ((i : I) → X i) → Y) (b : ∀ i, X i → C i)
    (h : ComparisonLocal S (Essential S) F b) :
    ∃ H : ((i : I) → C i) → Y, ∀ x ∈ S, F x = H (fun i => b i (x i)) :=
  (fibre_iff_outer S F b).mp (fibre_of_contains_essential S (Essential S) F b
    (fun _ _ h => h) h)


/-- A Cartesian intermediate point splits coordinate-weighted Hamming cost
exactly, since each differing coordinate lies in just one of the two parts. -/
theorem between_weight_split [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (X i)] (x z y : (i : I) → X i)
    (hb : Between x z y) (eps : I → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i => x i ≠ z i), eps i) +
      (∑ i ∈ Finset.univ.filter (fun i => z i ≠ y i), eps i) =
      ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), eps i := by
  classical
  let A := Finset.univ.filter (fun i => x i ≠ z i)
  let B := Finset.univ.filter (fun i => z i ≠ y i)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i ha hb'
    simp [A] at ha
    simp [B] at hb'
    rcases hb i with h | h
    · exact ha h.symm
    · exact hb' h
  have hu : A ∪ B = Finset.univ.filter (fun i => x i ≠ y i) := by
    ext i
    rcases hb i with h | h <;> simp [A,B,h]
  change (∑ i ∈ A,eps i) + (∑ i ∈ B,eps i) = _
  rw [← Finset.sum_union hd,hu]

/-- The unique minimal comparison graph propagates weighted real-label
errors along Cartesian geodesics even if ordinary rook connectivity fails. -/
theorem weighted_of_essential [Fintype I] [DecidableEq I]
    [∀ i, DecidableEq (X i)] (S : Set ((i : I) → X i))
    (F : ((i : I) → X i) → ℝ) (b : ∀ i, X i → C i) (eps : I → ℝ)
    (h : ∀ x y, Essential S x y → (∀ i, b i (x i) = b i (y i)) →
      |F x - F y| ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i),eps i)
    (x y : (i : I) → X i) (hx : x ∈ S) (hy : y ∈ S)
    (hb : ∀ i,b i (x i) = b i (y i)) :
    |F x - F y| ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i),eps i := by
  classical
  let D (x y : (i : I) → X i) := (Finset.univ.filter (fun i => x i ≠ y i)).card
  have aux (n : ℕ) : ∀ x ∈ S, ∀ y ∈ S, (∀ i,b i (x i) = b i (y i)) →
      D x y = n →
      |F x - F y| ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i),eps i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx y hy hb hn
      by_cases he : x = y
      · simp [he]
      by_cases hes : Essential S x y
      · exact h x y hes hb
      · have ht : ∃ z ∈ S, Between x z y ∧ z ≠ x ∧ z ≠ y := by
          by_contra ht
          push Not at ht
          apply hes
          exact ⟨hx,hy,he,fun z hz hbetween => by
            by_cases heq : z = x
            · exact Or.inl heq
            · exact Or.inr (ht z hz hbetween heq)⟩
        obtain ⟨z,hz,hbetween,hzx,hzy⟩ := ht
        have hh := between_lt x z y hbetween hzx hzy
        have h1 : D x z < n := by simpa [D,← hn] using hh.1
        have h2 : D z y < n := by simpa [D,← hn] using hh.2
        have hb1 (i : I) : b i (x i) = b i (z i) := by
          rcases hbetween i with e | e
          · rw [e]
          · rw [e,hb i]
        have hb2 (i : I) : b i (z i) = b i (y i) := by
          rcases hbetween i with e | e
          · rw [e,hb i]
          · rw [e]
        calc
          |F x - F y| ≤ |F x - F z| + |F z - F y| := abs_sub_le _ _ _
          _ ≤ (∑ i ∈ Finset.univ.filter (fun i => x i ≠ z i),eps i) +
              (∑ i ∈ Finset.univ.filter (fun i => z i ≠ y i),eps i) :=
            add_le_add (ih _ h1 x hx z hz hb1 rfl) (ih _ h2 z hz y hy hb2 rfl)
          _ = _ := between_weight_split x z y hbetween eps
  exact aux (D x y) x hx y hy hb rfl

/-- Boolean coordinatewise majority, written as the common first-two bit
when they agree and otherwise the third bit. -/
def majority (x y z : I → Bool) : I → Bool := fun i => if x i = y i then x i else z i

/-- On a majority-closed Boolean support every essential comparison
changes only observationally identical or complementary coordinate cuts. -/
theorem essential_differing_cuts_equiv (S : Set (I → Bool))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, majority x y z ∈ S)
    {x y : I → Bool} (h : Essential S x y)
    {i j : I} (hi : x i ≠ y i) (hj : x j ≠ y j) :
    ∀ z ∈ S, z i = x i ↔ z j = x j := by
  intro z hz
  have hbetween : Between x (majority x y z) y := by
    intro k
    unfold majority
    split
    · exact Or.inl rfl
    · cases hx : x k <;> cases hy : y k <;> cases hz' : z k <;> simp_all
  rcases h.2.2.2 _ (hS x h.1 y h.2.1 z hz) hbetween with he | he
  · have hzi : z i = x i := by simpa [majority,hi] using congrFun he i
    have hzj : z j = x j := by simpa [majority,hj] using congrFun he j
    simp [hzi,hzj]
  · have hzi : z i = y i := by simpa [majority,hi] using congrFun he i
    have hzj : z j = y j := by simpa [majority,hj] using congrFun he j
    simp [hzi,hzj,Ne.symm hi,Ne.symm hj]

/-- Agreement with a reference bit determines binary equality, so a
common relative cut is an identical equality partition on the support. -/
theorem essential_differing_same_partition (S : Set (I → Bool))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, majority x y z ∈ S)
    {x y : I → Bool} (h : Essential S x y)
    {i j : I} (hi : x i ≠ y i) (hj : x j ≠ y j) :
    ∀ p ∈ S, ∀ q ∈ S, p i = q i ↔ p j = q j := by
  intro p hp q hq
  have h1 := essential_differing_cuts_equiv S hS h hi hj p hp
  have h2 := essential_differing_cuts_equiv S hS h hi hj q hq
  cases hxi : x i <;> cases hxj : x j <;> cases hpi : p i <;> cases hpj : p j <;>
    cases hqi : q i <;> cases hqj : q j <;> simp_all


/-- The converse does not need majority closure: if differing coordinates
all induce the same equality partition, the Cartesian interval has no
third observed point. -/
theorem essential_of_same_partition (S : Set (I → Bool)) {x y : I → Bool}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hcut : ∀ i j, x i ≠ y i → x j ≠ y j →
      ∀ p ∈ S, ∀ q ∈ S, p i = q i ↔ p j = q j) :
    Essential S x y := by
  classical
  refine ⟨hx,hy,hxy,?_⟩
  intro z hz hb
  have hh : ∃ i,x i ≠ y i := by
    by_contra hh
    push Not at hh
    exact hxy (funext hh)
  obtain ⟨i,hi⟩ := hh
  by_cases he : z i = x i
  · left
    funext j
    by_cases hj : x j = y j
    · rcases hb j with h | h
      · exact h
      · exact h.trans hj.symm
    · exact (hcut i j hi hj z hz x hx).mp he
  · right
    funext j
    by_cases hj : x j = y j
    · rcases hb j with h | h
      · exact h.trans hj
      · exact h
    · have hn : z j ≠ x j := fun h => he ((hcut i j hi hj z hz x hx).mpr h)
      exact (hb j).resolve_left hn

/-- Exact one-cut-class characterization for majority-closed Boolean data. -/
theorem essential_iff_same_partition (S : Set (I → Bool))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, majority x y z ∈ S)
    {x y : I → Bool} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) :
    Essential S x y ↔ ∀ i j, x i ≠ y i → x j ≠ y j →
      ∀ p ∈ S, ∀ q ∈ S, p i = q i ↔ p j = q j := by
  exact ⟨fun h i j hi hj => essential_differing_same_partition S hS h hi hj,
    essential_of_same_partition S hx hy hxy⟩

#print axioms essential_symm
#print axioms between_lt
#print axioms essential_of_universal_binary
#print axioms fibre_of_contains_essential
#print axioms universal_binary_iff_contains_essential
#print axioms outer_of_essential
#print axioms between_weight_split
#print axioms weighted_of_essential
#print axioms essential_differing_cuts_equiv
#print axioms essential_differing_same_partition
#print axioms essential_of_same_partition
#print axioms essential_iff_same_partition

end D5.S3.Observer.Separation.FixedBlockEssentialComparisons
