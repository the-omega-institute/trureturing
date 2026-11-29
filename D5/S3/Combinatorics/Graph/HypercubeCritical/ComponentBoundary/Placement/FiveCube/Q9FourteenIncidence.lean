/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9FourteenIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Closed stars and transverse incidences exclude the fourteen-slot local profiles. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureFibreBudget
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TwoHoleBank
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FourteenSquareCapacity

/-! The global pure-fibre budget excludes both types of fourteen-slot edge. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenIncidence

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
local notation "flip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9EightPureOppositeEdges (interiors)
open private sum_le_cap pure_subset_joint_lower_bound pure_pair_joint_lower_bound
  outside_pair_opposite_bound from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureFibreBudget

private theorem sum_le_const {α : Type*} (f : α → ℕ) (S : Finset α) (cap : ℕ)
    (h : ∀ a ∈ S, f a ≤ cap) : (∑ a ∈ S, f a) ≤ S.card * cap := by
  calc
    _ ≤ ∑ _a ∈ S, cap := sum_le_sum h
    _ = _ := by simp

/-- Removing a pure pair leaves a joint budget on any set of outside pure fibres. -/
private theorem outside_pair_subset_budget (P : Finset (Q 4)) (hP : P.card = 8)
    (n m : Q 4 → ℕ) (hTotal : (∑ r : Q 4, (2 * n r + m r)) = 387)
    (hMixed : ∀ r ∉ P, 2 * n r + m r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → 2 * n r + m r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, 2 * n r + m r ≤ 30)
    (hlocal : ∀ r, n r + m r ≤ 17)
    {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q)
    (K : Finset (Q 4)) (hKP : K ⊆ P) (hKp : p ∉ K) (hKq : q ∉ K) :
    let L := (2 * n p + m p) + (2 * n q + m q)
    (∑ r ∈ K, m r) + 43 ≤ 5 * K.card + L ∧
      43 + 12 * K.card ≤ (∑ r ∈ K, n r) + L ∧
      43 + 29 * K.card ≤ (∑ r ∈ K, (2 * n r + m r)) + L := by
  classical
  let E := insert p (insert q K)
  have hpE : p ∉ insert q K := by simp [hpq, hKp]
  have hEP : E ⊆ P := insert_subset hp (insert_subset hq hKP)
  have hEc : E.card = K.card + 2 := by
    dsimp [E]
    rw [card_insert_of_notMem hpE, card_insert_of_notMem hKq]
  have h := pure_subset_joint_lower_bound P hP (fun r => 2 * n r + m r)
    hTotal hMixed hExposed hInterior E hEP
  have hcard := card_le_card hEP
  rw [hEc, hP] at hcard
  rw [hEc] at h
  dsimp only [E] at h
  rw [sum_insert hpE, sum_insert hKq] at h
  have hsum := sum_le_cap (fun r => n r + m r) K 17 (fun r _ => hlocal r)
  simp only [sum_add_distrib, ← mul_sum] at h hsum ⊢
  omega

open private flipNeighbors six_le_card_union_flipNeighbors from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity
open private cubeParity cubeParity_ne_of_adj from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum

open Classical in
private theorem no_two_interiors_at_other_endpoint (P : Finset (Q 4)) (hP : P.card = 8)
    {p q r s : Q 4} (hp : p ∈ P) (hr : r ∈ interiors P) (hs : s ∈ interiors P)
    (hpq : (hypercube 4).Adj q p) (hqr : (hypercube 4).Adj q r)
    (hqs : (hypercube 4).Adj q s)
    (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s) : False := by
  let T : Finset (Q 4) := {p, r, s}
  let N := flipNeighbors r ∪ flipNeighbors s
  have hT : T.card = 3 := by
    dsimp [T]
    rw [card_insert_of_notMem (by simp [hpr, hps]), card_pair hrs]
  have hTP : T ⊆ P := by
    exact insert_subset hp (insert_subset (mem_filter.mp hr).1
      (singleton_subset_iff.mpr (mem_filter.mp hs).1))
  have hNP : N ⊆ P := by
    have hstar {u : Q 4} (hu : u ∈ interiors P) : flipNeighbors u ⊆ P := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hu).2 i
    exact union_subset (hstar hr) (hstar hs)
  have hpar {x : Q 4} (hx : (hypercube 4).Adj q x) : cubeParity x = !cubeParity q :=
    Bool.eq_not_of_ne (Ne.symm (cubeParity_ne_of_adj hx))
  have hNp (x : Q 4) (hx : x ∈ N) : cubeParity x ≠ !cubeParity q := by
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      rw [← hpar hqr]
      exact Ne.symm (cubeParity_ne_of_adj (BalancedCriticalSpectrum.flip_adj r a))
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      rw [← hpar hqs]
      exact Ne.symm (cubeParity_ne_of_adj (BalancedCriticalSpectrum.flip_adj s a))
  have hdis : Disjoint T N := by
    rw [disjoint_left]
    intro x hx hy
    rcases mem_insert.mp hx with rfl | hx
    · exact hNp _ hy (hpar hpq)
    · rcases mem_insert.mp hx with rfl | hx
      · exact hNp _ hy (hpar hqr)
      · obtain rfl := mem_singleton.mp hx
        exact hNp _ hy (hpar hqs)
  have hN := six_le_card_union_flipNeighbors hrs
  have hsize := card_le_card (union_subset hTP hNP)
  rw [card_union_of_disjoint hdis, hT, hP] at hsize
  change 6 ≤ N.card at hN
  omega


/-- The joint budget and the transverse incidences exclude a two-sided
fourteen-slot profile with at least twelve slots on one endpoint. -/
theorem no_large_side_fourteen (P : Finset (Q 4)) (hP : P.card = 8)
    (n m : Q 4 → ℕ) (hTotal : (∑ r : Q 4, (2 * n r + m r)) = 387)
    (hMixed : ∀ r ∉ P, 2 * n r + m r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → 2 * n r + m r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, 2 * n r + m r ≤ 30)
    (hlocal : ∀ r, n r + m r ≤ 17)
    {p q : Q 4} (hp : p ∈ P) (hq : q ∈ P) (hpq : (hypercube 4).Adj q p)
    (hpqNe : p ≠ q) (hn : n p + n q = 14) (hl : 12 ≤ n p) (hm : m p + m q ≤ 16)
    (T : Q 4 → Fin 4 → ℕ)
    (hDemand : ∀ r ∈ interiors P, 3 * n r ≤ (∑ a, T r a) + 3 * m r)
    (hCap : ∀ r a, T r a ≤ m (flip r a))
    (hSmallCap : ∀ r a, flip r a = q → T r a ≤ 11) : False := by
  classical
  let J := fun r => 2 * n r + m r
  let K := P \ {p, q}
  let I := K.filter fun r => J r = 30
  have hPair : J p + J q ≤ 44 := by dsimp [J]; omega
  have hK : K.card = 6 := by
    dsimp [K]
    rw [card_sdiff_of_subset (insert_subset hp (singleton_subset_iff.mpr hq)), hP, card_pair hpqNe]
  have hKmem {r : Q 4} (hr : r ∈ K) : r ∈ P ∧ r ≠ p ∧ r ≠ q := by
    simpa [K] using hr
  have hOutside (r : Q 4) (hr : r ∈ K) : m r ≤ 6 := by
    obtain ⟨hrP, hrp, hrq⟩ := hKmem hr
    have h := outside_pair_opposite_bound P hP n m hTotal hMixed hExposed hInterior
      hp hq hrP hpqNe hrp hrq (hlocal r)
    change m r + 38 ≤ J p + J q at h
    omega
  have hI {r : Q 4} (hr : r ∈ I) : r ∈ interiors P ∧ J r = 30 := by
    obtain ⟨hrK, hw⟩ := mem_filter.mp hr
    refine ⟨?_, hw⟩
    by_contra hi
    have hc := hExposed r (hKmem hrK).1 hi
    change J r ≤ 29 at hc
    omega
  have hNear {r : Q 4} (hr : r ∈ I) : (hypercube 4).Adj q r := by
    obtain ⟨hri, hw⟩ := hI hr
    have hnbr (a : Fin 4) := (mem_filter.mp hri).2 a
    by_contra hNot
    have hc (a : Fin 4) : T r a ≤ 6 := by
      apply (hCap r a).trans
      have hnq : flip r a ≠ q := fun he => hNot (he ▸ (BalancedCriticalSpectrum.flip_adj r a).symm)
      by_cases hnp : flip r a = p
      · rw [hnp]
        have := hlocal p
        omega
      · exact hOutside _ (mem_sdiff.mpr ⟨hnbr a, by simp [hnp, hnq]⟩)
    have hs := sum_le_const (T r) univ 6 (fun a _ => hc a)
    simp at hs
    have hd := hDemand r hri
    have hv := hlocal r
    change 2 * n r + m r = 30 at hw
    omega
  have hIcard : I.card ≤ 1 := by
    rw [card_le_one]
    intro r hr s hs
    by_contra hrs
    exact no_two_interiors_at_other_endpoint P hP hp (hI hr).1 (hI hs).1 hpq
      (hNear hr) (hNear hs) (hKmem (mem_filter.mp hr).1).2.1.symm
      (hKmem (mem_filter.mp hs).1).2.1.symm hrs
  have hJle (r : Q 4) (hr : r ∈ P) : J r ≤ 30 := by
    by_cases hi : r ∈ interiors P
    · exact hInterior r hi
    · exact (hExposed r hr hi).trans (by decide)
  have hMixCard : (univ \ P).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ P), card_univ, hP]
    decide
  have hMixSum := sum_le_cap J (univ \ P) 21
    fun t ht => hMixed t (mem_sdiff.mp ht).2
  have hAll := (sum_sdiff (f := J) (subset_univ P)).trans hTotal
  have hPairSub : ({p,q} : Finset (Q 4)) ⊆ P :=
    insert_subset hp (singleton_subset_iff.mpr hq)
  have hPairSum := sum_sdiff (f := J) hPairSub
  change (∑ r ∈ K, J r) + (∑ r ∈ ({p,q} : Finset (Q 4)), J r) = ∑ r ∈ P, J r at hPairSum
  rw [sum_insert (by simp [hpqNe]), sum_singleton] at hPairSum
  rw [hMixCard] at hMixSum
  have hlow : 219 ≤ (∑ r ∈ K, J r) + (J p + J q) := by omega
  have hIin : I ⊆ K := filter_subset _ _
  have hsumI := sum_le_cap J I 30 fun r hr => (hI hr).2.le
  have hsumK := sum_le_cap J (K \ I) 29 fun r hr => by
    obtain ⟨hk, hn⟩ := mem_sdiff.mp hr
    have hb := hJle r (hKmem hk).1
    have hne : J r ≠ 30 := fun he => hn (mem_filter.mpr ⟨hk, he⟩)
    omega
  have hsplit := sum_sdiff (f := J) hIin
  have hcard := card_sdiff_add_card_eq_card hIin
  have hone : I.card = 1 := by omega
  obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < I.card)
  obtain ⟨hri, hrJ⟩ := hI hr
  have h29 (s : Q 4) (hs : s ∈ K \ I) : J s = 29 := by
    have hD := sum_erase_add (s := K \ I) J hs
    have hErase := sum_le_cap J ((K \ I).erase s) 29 fun t ht => by
      obtain ⟨htK, htI⟩ := mem_sdiff.mp (mem_of_mem_erase ht)
      have hc := hJle t (hKmem htK).1
      have he : J t ≠ 30 := fun h => htI (mem_filter.mpr ⟨htK, h⟩)
      omega
    rw [card_erase_of_mem hs] at hErase
    have hc := hJle s (hKmem (mem_sdiff.mp hs).1).1
    have hne : J s ≠ 30 := fun he => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1, he⟩)
    omega
  obtain ⟨a, ha⟩ := BalancedCubeGirth.adjacent_exists_flip (hNear hr).symm
  have hrest (l : Fin 4) (hl : l ≠ a) : T r l ≤ 5 := by
    let s := flip r l
    have hsq : s ≠ q := fun he =>
      hl (BalancedCubeComponentBoundary.flip_injective r (he.trans ha))
    have hsp : s ≠ p := fun he => by
      have hpPar := cubeParity_ne_of_adj hpq
      have hrPar := cubeParity_ne_of_adj (hNear hr)
      have hSame : cubeParity p = cubeParity r := by
        rw [Bool.eq_not_of_ne hpPar.symm, Bool.eq_not_of_ne hrPar.symm]
      exact cubeParity_ne_of_adj (BalancedCriticalSpectrum.flip_adj r l)
        ((congrArg cubeParity he).trans hSame |>.symm)
    have hsK : s ∈ K := mem_sdiff.mpr ⟨(mem_filter.mp hri).2 l, by simp [hsp, hsq]⟩
    have hsI : s ∉ I := fun hs =>
      (BalancedCriticalSpectrum.flip_adj r l).ne ((card_le_one.mp hIcard r hr s hs))
    have hw := h29 s (mem_sdiff.mpr ⟨hsK, hsI⟩)
    have hh := hlocal s
    change 2 * n s + m s = 29 at hw
    have hms : m s ≤ 5 := by omega
    exact (hCap r l).trans hms
  have hsumRest : (∑ l ∈ univ.erase a, T r l) ≤ 15 := by
    calc
      _ ≤ ∑ _l ∈ univ.erase a, (5 : ℕ) := sum_le_sum fun l hl =>
        hrest l (mem_erase.mp hl).1
      _ = 15 := by simp
  have hs := sum_erase_add (s := (univ : Finset (Fin 4))) (T r) (mem_univ a)
  have hsmall := hSmallCap r a ha.symm
  have hd := hDemand r hri
  have hlr := hlocal r
  change 2 * n r + m r = 30 at hrJ
  omega

/-- With the opposite chosen bank empty, the saturated endpoint is ruled out by
the joint budget for an interior and by two transverse squares for an exposed fibre. -/
theorem no_empty_side_fourteen (P : Finset (Q 4)) (hP : P.card = 8)
    (n m : Q 4 → ℕ) (hTotal : (∑ r : Q 4, (2 * n r + m r)) = 387)
    (hMixed : ∀ r ∉ P, 2 * n r + m r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → 2 * n r + m r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, 2 * n r + m r ≤ 30)
    (hlocal : ∀ r, n r + m r ≤ 17)
    {p : Q 4} (i : Fin 4) (hp : p ∈ P) (hq : flip p i ∈ P)
    (hn : n p = 14) (hzero : n (flip p i) = 0)
    (hm : m p ≤ 2) (hm16 : m (flip p i) ≤ 16)
    (T R : Fin 4 → ℕ)
    (hDemand : 42 ≤ (∑ a, T a) + 3 * m p)
    (hReceive : 3 * m (flip p i) ≤ ∑ a, R a)
    (hT : ∀ a, T a ≤ m (flip p a)) (hTi : T i ≤ 14) (hRi : R i ≤ 14)
    (hR : ∀ a, R a ≤ m (flip p i))
    (hMixedT : ∀ a, flip p a ∉ P → T a ≤ 9)
    (hMixedR : ∀ a, flip (flip p i) a ∉ P → R a ≤ 6)
    (hSquare : ∀ a, a ≠ i → T a + m (flip p i) + n (flip (flip p i) a) ≤ 32) : False := by
  classical
  let q := flip p i
  let L := (2 * n p + m p) + (2 * n q + m q)
  let A : Finset (Fin 4) := univ.erase i
  change q ∈ P at hq
  change n q = 0 at hzero
  change m q ≤ 16 at hm16
  change 3 * m q ≤ ∑ a, R a at hReceive
  have hpq : p ≠ q := (BalancedCriticalSpectrum.flip_adj p i).ne
  have hA : A.card = 3 := by simp [A]
  have hAne (a : Fin 4) (ha : a ∈ A) : a ≠ i := (mem_erase.mp ha).1
  have hNotq (a : Fin 4) (ha : a ≠ i) : flip p a ≠ q :=
    fun he => ha (BalancedCubeComponentBoundary.flip_injective p he)
  have hqp : flip q i = p := BalancedCriticalSpectrum.flip_flip _ _
  have hNotp (a : Fin 4) (ha : a ≠ i) : flip q a ≠ p :=
    fun he => ha (BalancedCubeComponentBoundary.flip_injective q (he.trans hqp.symm))
  have hL : L ≤ 46 := by dsimp [L]; omega
  have hLlow := pure_pair_joint_lower_bound P hP (fun r => 2 * n r + m r)
    hTotal hMixed hExposed hInterior hp hq hpq
  change 43 ≤ L at hLlow
  have hSplitT := sum_erase_add (s := (univ : Finset (Fin 4))) T (mem_univ i)
  change (∑ a ∈ A, T a) + T i = ∑ a, T a at hSplitT
  by_cases hpi : p ∈ interiors P
  · let K := A.image (flip p)
    have hK : K.card = 3 := by
      rw [show K = A.image (flip p) from rfl, card_image_of_injective _ (BalancedCubeComponentBoundary.flip_injective p), hA]
    have hKP : K ⊆ P := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hpi).2 a
    have hKp : p ∉ K := fun hp => by
      obtain ⟨a, _, h⟩ := mem_image.mp hp
      exact (BalancedCriticalSpectrum.flip_adj p a).ne h.symm
    have hKq : q ∉ K := fun hq => by
      obtain ⟨a, ha, h⟩ := mem_image.mp hq
      exact hNotq a (hAne a ha) h
    obtain ⟨hBudget, _, _⟩ := outside_pair_subset_budget P hP n m hTotal hMixed hExposed
      hInterior hlocal hp hq hpq K hKP hKp hKq
    change (∑ r ∈ K, m r) + 43 ≤ 5 * K.card + L at hBudget
    rw [hK, sum_image (BalancedCubeComponentBoundary.flip_injective p).injOn] at hBudget
    have hSum := sum_le_sum (s := A) fun a _ => hT a
    omega
  have hmp : m p ≤ 1 := by
    have hc := hExposed p hp hpi
    omega
  have hL45 : L ≤ 45 := by dsimp [L]; omega
  have hmq : 14 ≤ m q := by
    change n q = 0 at hzero
    dsimp [L] at hLlow
    omega
  let B := A.filter fun a => flip q a ∈ P
  have hB : 1 < B.card := by
    by_contra! hsmall
    have hSplitR := sum_erase_add (s := (univ : Finset (Fin 4))) R (mem_univ i)
    change (∑ a ∈ A, R a) + R i = ∑ a, R a at hSplitR
    have hBA : B ⊆ A := filter_subset _ _
    have hBsum := sum_le_const R B (m q) (fun a _ => hR a)
    have hMixSum := sum_le_const R (A \ B) 6 fun a ha =>
      hMixedR a fun hp => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, hp⟩)
    have hparts := sum_sdiff (f := R) hBA
    have hcards := card_sdiff_add_card_eq_card hBA
    rw [hA] at hcards
    have hsplit : B.card = 0 ∨ B.card = 1 := by omega
    rcases hsplit with h | h <;> rw [h] at hBsum hcards <;> omega
  obtain ⟨a, ha, c, hc, hac⟩ := one_lt_card.mp hB
  obtain ⟨haA, haP⟩ := mem_filter.mp ha
  obtain ⟨hcA, hcP⟩ := mem_filter.mp hc
  let r := flip q a
  let s := flip q c
  have hrs : r ≠ s := fun h => hac (BalancedCubeComponentBoundary.flip_injective q h)
  have hrq : r ≠ q := (BalancedCriticalSpectrum.flip_adj q a).ne.symm
  have hsq : s ≠ q := (BalancedCriticalSpectrum.flip_adj q c).ne.symm
  have hrp : r ≠ p := hNotp a (hAne a haA)
  have hsp : s ≠ p := hNotp c (hAne c hcA)
  obtain ⟨_, hSumN, _⟩ := outside_pair_subset_budget P hP n m hTotal hMixed hExposed
    hInterior hlocal hp hq hpq ({r,s} : Finset (Q 4))
    (insert_subset haP (singleton_subset_iff.mpr hcP))
    (by simp [hrp.symm, hsp.symm]) (by simp [hrq.symm, hsq.symm])
  change 43 + 12 * ({r,s} : Finset (Q 4)).card ≤ (∑ x ∈ ({r,s} : Finset (Q 4)), n x) + L at hSumN
  rw [card_pair hrs, sum_insert (by simp [hrs]), sum_singleton] at hSumN
  have hSa := hSquare a (hAne a haA)
  have hSc := hSquare c (hAne c hcA)
  change T a + m q + n r ≤ 32 at hSa
  change T c + m q + n s ≤ 32 at hSc
  have hOther (l : Fin 4) (hl : l ∈ (A.erase a).erase c) : T l ≤ 9 := by
    have hlA := mem_of_mem_erase (mem_of_mem_erase hl)
    by_cases hlP : flip p l ∈ P
    · have hOut := outside_pair_opposite_bound P hP n m hTotal hMixed hExposed hInterior
        hp hq hlP hpq (BalancedCriticalSpectrum.flip_adj p l).ne.symm
        (hNotq l (hAne l hlA)) (hlocal _)
      change m (flip p l) + 38 ≤ L at hOut
      have ht := hT l
      omega
    · exact hMixedT l hlP
  have hcErase : c ∈ A.erase a := mem_erase.mpr ⟨hac.symm, hcA⟩
  have hOne : ((A.erase a).erase c).card = 1 := by
    rw [card_erase_of_mem hcErase, card_erase_of_mem haA, hA]
  have hSumOther := sum_le_const T ((A.erase a).erase c) 9 hOther
  rw [hOne] at hSumOther
  have haSplit := sum_erase_add (s := A) T haA
  have hcSplit := sum_erase_add (s := A.erase a) T hcErase
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenIncidence
