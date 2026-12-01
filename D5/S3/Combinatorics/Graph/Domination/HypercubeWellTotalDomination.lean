/- GID: D5/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/HypercubeWellTotalDomination
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/Hypercube]
   utility: none
   digest: Classify well-totally-dominated hypercubes in all positive dimensions. -/

import D5.S3.Combinatorics.Graph.Hypercube
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Powerset

/-!
# Well-totally-dominated hypercubes

Classification for Question 6.1 of Adel P. Kazemi, *Contributions to Mathematics* 13
(2026), 1–10, DOI 10.47443/cm.2025.102. The definition on page 2 requires a neighbor
in the set for every vertex. The definition on page 10 compares all inclusion-minimal
total dominating sets.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination

open Finset
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)

private abbrev CubeVertex (d : ℕ) := Fin d → Bool

/-- Every vertex, including each member of the set, has a neighbor in the set. -/
def TotalDominates {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v, ∃ w ∈ S, G.Adj v w

/-- A total dominating set is minimal under inclusion. -/
def MinimalTotalDominates {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  TotalDominates G S ∧ ∀ T ⊆ S, TotalDominates G T → T = S

/-- All inclusion-minimal total dominating sets have the same cardinality. -/
def WellTotallyDominated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ S T, MinimalTotalDominates G S → MinimalTotalDominates G T → S.card = T.card

private theorem minimal_of_private_neighbors {V : Type*} {G : SimpleGraph V} {S : Finset V}
    (hdom : TotalDominates G S)
    (hprivate : ∀ s ∈ S, ∃ v, ∀ w ∈ S, G.Adj v w → w = s) :
    MinimalTotalDominates G S := by
  refine ⟨hdom, fun T hsub hT => Subset.antisymm hsub ?_⟩
  intro s hs
  obtain ⟨v, hv⟩ := hprivate s hs
  obtain ⟨w, hw, hadj⟩ := hT v
  rwa [hv w (hsub hw) hadj] at hw

private def flip {d : ℕ} (x : CubeVertex d) (i : Fin d) : CubeVertex d :=
  Function.update x i (!x i)

@[simp] private theorem flip_self {d : ℕ} (x : CubeVertex d) (i : Fin d) :
    flip x i i = !x i := by simp [flip]

private theorem flip_other {d : ℕ} (x : CubeVertex d) {i j : Fin d} (h : j ≠ i) :
    flip x i j = x j := Function.update_of_ne h _ _

@[simp] private theorem flip_flip {d : ℕ} (x : CubeVertex d) (i : Fin d) :
    flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · rw [flip_other _ h, flip_other _ h]

private theorem adjacent_iff_flip {d : ℕ} {x y : CubeVertex d} :
    (hypercube d).Adj x y ↔ ∃ i, y = flip x i := by
  change (univ.filter fun i => x i ≠ y i).card = 1 ↔ _
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hd (j : Fin d) : x j ≠ y j ↔ j = i := by
      simpa using (Finset.ext_iff.mp hi j)
    refine ⟨i, funext fun j => ?_⟩
    by_cases h : j = i
    · subst j
      rw [flip_self]
      have hne := (hd i).mpr rfl
      cases hx : x i <;> cases hy : y i <;> simp_all
    · rw [flip_other _ h]
      exact (not_ne_iff.mp (mt (hd j).mp h)).symm
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [flip_other _ h, h]

private theorem flip_adj {d : ℕ} (x : CubeVertex d) (i : Fin d) :
    (hypercube d).Adj x (flip x i) := adjacent_iff_flip.mpr ⟨i, rfl⟩

private def parity {d : ℕ} (x : CubeVertex d) : ℕ :=
  (∑ i, (x i).toNat) % 2

private theorem parity_cons {d : ℕ} (b : Bool) (x : CubeVertex d) :
    parity (Fin.cons b x) = (b.toNat + parity x) % 2 := by
  simp only [parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  omega

private theorem parity_flip {d : ℕ} (x : CubeVertex d) (i : Fin d) :
    parity (flip x i) = 0 ↔ parity x ≠ 0 := by
  let rest := ∑ j ∈ (univ : Finset (Fin d)).erase i, (x j).toNat
  have hrest : (∑ j ∈ (univ : Finset (Fin d)).erase i, (flip x i j).toNat) = rest := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [flip_other _ (Finset.ne_of_mem_erase hj)]
  have hsum := Finset.add_sum_erase univ (fun j => (x j).toNat) (mem_univ i)
  have hsumFlip := Finset.add_sum_erase univ (fun j => (flip x i j).toNat) (mem_univ i)
  rw [flip_self, hrest] at hsumFlip
  unfold parity
  rw [← hsum, ← hsumFlip]
  cases x i <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] <;>
    omega

/-- In dimension `k + 4`, constrain the parity of all coordinates except the last. -/
private def A (k : ℕ) : Finset (CubeVertex (k + 4)) :=
  univ.filter fun x => parity (Fin.init x) = 0

@[simp] private theorem mem_A {k : ℕ} {x : CubeVertex (k + 4)} :
    x ∈ A k ↔ parity (Fin.init x) = 0 := by simp [A]

private theorem init_flip_last {d : ℕ} (x : CubeVertex (d + 1)) :
    Fin.init (flip x (Fin.last d)) = Fin.init x :=
  Fin.init_update_last x _

private theorem init_flip_castSucc {d : ℕ} (x : CubeVertex (d + 1)) (i : Fin d) :
    Fin.init (flip x i.castSucc) = flip (Fin.init x) i :=
  Fin.init_update_castSucc x i _

private theorem A_totalDominates (k : ℕ) : TotalDominates (hypercube (k + 4)) (A k) := by
  intro x
  by_cases hx : x ∈ A k
  · let i := Fin.last (k + 3)
    exact ⟨flip x i, by simpa [i, init_flip_last] using hx, flip_adj x i⟩
  · let i : Fin (k + 3) := 0
    refine ⟨flip x i.castSucc, ?_, flip_adj x i.castSucc⟩
    simpa [init_flip_castSucc, parity_flip] using hx

private theorem A_minimal (k : ℕ) : MinimalTotalDominates (hypercube (k + 4)) (A k) := by
  apply minimal_of_private_neighbors (A_totalDominates k)
  intro a ha
  let last := Fin.last (k + 3)
  let witness := flip a last
  have hwitness : witness ∈ A k := by simpa [witness, last, init_flip_last] using ha
  refine ⟨witness, fun w hw hadj => ?_⟩
  obtain ⟨i, rfl⟩ := adjacent_iff_flip.mp hadj
  induction i using Fin.lastCases with
  | last => exact flip_flip a last
  | cast i =>
    have hne : parity (Fin.init witness) ≠ 0 := by
      simpa [init_flip_castSucc, parity_flip] using hw
    exact (hne (mem_A.mp hwitness)).elim

private theorem parity_bit {d : ℕ} (x : CubeVertex d) :
    (parity x == 1).toNat = parity x := by
  have h : parity x < 2 := Nat.mod_lt _ (by decide)
  have hcases : parity x = 0 ∨ parity x = 1 := by omega
  rcases hcases with h | h <;> simp [h]

private def AEquiv (k : ℕ) : CubeVertex (k + 3) ≃ (A k) where
  toFun x := ⟨Fin.snoc (Fin.cons (parity (Fin.init x) == 1) (Fin.init x)) (x (Fin.last (k + 2))),
    by
      rw [mem_A, Fin.init_snoc, parity_cons, parity_bit]
      omega⟩
  invFun x := Fin.snoc (Fin.tail (Fin.init x.val)) (x.val (Fin.last (k + 3)))
  left_inv x := by simp
  right_inv x := by
    apply Subtype.ext
    simp only [Fin.init_snoc, Fin.snoc_last]
    have hhead : (parity (Fin.tail (Fin.init x.val)) == 1) = Fin.init x.val 0 := by
      have h := mem_A.mp x.property
      rw [← Fin.cons_self_tail (Fin.init x.val), parity_cons] at h
      let tailParity := parity (Fin.tail (Fin.init x.val))
      have hlt : tailParity < 2 := Nat.mod_lt _ (by decide)
      change ((Fin.init x.val 0).toNat + tailParity) % 2 = 0 at h
      change (tailParity == 1) = Fin.init x.val 0
      cases hb : Fin.init x.val 0
      · have hp : tailParity = 0 := by
          rw [hb] at h
          simp only [Bool.toNat_false] at h
          omega
        simp [hp]
      · have hp : tailParity = 1 := by
          rw [hb] at h
          simp only [Bool.toNat_true] at h
          omega
        simp [hp]
    rw [hhead, Fin.cons_self_tail, Fin.snoc_init_self]

private theorem A_card (k : ℕ) : (A k).card = 2 ^ (k + 3) := by
  rw [← Fintype.card_coe]
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    (Fintype.card_congr (AEquiv k)).symm

/-- In dimension `k + 4`, require the first three coordinates to agree. -/
private def B (k : ℕ) : Finset (CubeVertex (k + 4)) :=
  univ.filter fun x => x 0 = x 1 ∧ x 1 = x 2

@[simp] private theorem mem_B {k : ℕ} {x : CubeVertex (k + 4)} :
    x ∈ B k ↔ x 0 = x 1 ∧ x 1 = x 2 := by simp [B]

private theorem B_totalDominates (k : ℕ) : TotalDominates (hypercube (k + 4)) (B k) := by
  intro x
  suffices ∃ i, flip x i ∈ B k by
    obtain ⟨i, hi⟩ := this
    exact ⟨flip x i, hi, flip_adj x i⟩
  have h01 : (0 : Fin (k + 4)) ≠ 1 := by simp
  have h02 : (0 : Fin (k + 4)) ≠ 2 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 4 by omega)]
  have h12 : (1 : Fin (k + 4)) ≠ 2 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 4 by omega)]
  have h03 : (0 : Fin (k + 4)) ≠ 3 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 3 < k + 4 by omega)]
  have h13 : (1 : Fin (k + 4)) ≠ 3 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 3 < k + 4 by omega)]
  have h23 : (2 : Fin (k + 4)) ≠ 3 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 4 by omega),
      Nat.mod_eq_of_lt (show 3 < k + 4 by omega)]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2
  · exact ⟨3, by simp [flip_other, h03, h13, h23, h0, h1, h2]⟩
  · exact ⟨2, by simp [flip_other, h02, h12, h0, h1, h2]⟩
  · exact ⟨1, by simp [flip_other, h01, h12.symm, h0, h1, h2]⟩
  · exact ⟨0, by simp [flip_other, h01.symm, h02.symm, h0, h1, h2]⟩
  · exact ⟨0, by simp [flip_other, h01.symm, h02.symm, h0, h1, h2]⟩
  · exact ⟨1, by simp [flip_other, h01, h12.symm, h0, h1, h2]⟩
  · exact ⟨2, by simp [flip_other, h02, h12, h0, h1, h2]⟩
  · exact ⟨3, by simp [flip_other, h03, h13, h23, h0, h1, h2]⟩

private theorem B_minimal (k : ℕ) : MinimalTotalDominates (hypercube (k + 4)) (B k) := by
  apply minimal_of_private_neighbors (B_totalDominates k)
  intro b hb
  let witness := flip b 0
  refine ⟨witness, fun w hw hadj => ?_⟩
  obtain ⟨i, rfl⟩ := adjacent_iff_flip.mp hadj
  by_cases hi : i = 0
  · subst i
    exact flip_flip b 0
  have h01 : (0 : Fin (k + 4)) ≠ 1 := by simp
  have h02 : (0 : Fin (k + 4)) ≠ 2 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 4 by omega)]
  have h12 : (1 : Fin (k + 4)) ≠ 2 := by
    simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 4 by omega)]
  obtain ⟨hb01, hb12⟩ := mem_B.mp hb
  obtain ⟨hw01, hw12⟩ := mem_B.mp hw
  have hw02 := hw01.trans hw12
  by_cases h : i = 1
  · subst i
    rw [flip_other _ h01, flip_other _ h12.symm] at hw02
    simp [witness, flip_other _ h02.symm, ← hb12, ← hb01] at hw02
  · rw [flip_other _ (Ne.symm hi), flip_other _ (Ne.symm h)] at hw01
    simp [witness, flip_other _ h01.symm, ← hb01] at hw01

private def BEquiv (k : ℕ) : CubeVertex (k + 2) ≃ (B k) where
  toFun x := ⟨Fin.cons (x 0) (Fin.cons (x 0) x), by
    rw [mem_B]
    change x 0 = x 0 ∧ x 0 = x 0
    exact ⟨rfl, rfl⟩⟩
  invFun x := Fin.tail (Fin.tail x.val)
  left_inv x := by simp
  right_inv x := by
    apply Subtype.ext
    obtain ⟨h01, h12⟩ := mem_B.mp x.property
    have htail : Fin.tail (Fin.tail x.val) 0 = Fin.tail x.val 0 := h12.symm
    change Fin.cons (Fin.tail (Fin.tail x.val) 0)
      (Fin.cons (Fin.tail (Fin.tail x.val) 0) (Fin.tail (Fin.tail x.val))) = x.val
    rw [htail, Fin.cons_self_tail]
    have hhead : Fin.tail x.val 0 = x.val 0 := h01.symm
    rw [hhead, Fin.cons_self_tail]

private theorem B_card (k : ℕ) : (B k).card = 2 ^ (k + 2) := by
  rw [← Fintype.card_coe]
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    (Fintype.card_congr (BEquiv k)).symm

/-- The two explicit minimal total dominating sets in every dimension at least four. -/
private theorem explicit_families (k : ℕ) :
    MinimalTotalDominates (hypercube (k + 4)) (A k) ∧
    MinimalTotalDominates (hypercube (k + 4)) (B k) ∧
    (A k).card = 2 ^ (k + 3) ∧ (B k).card = 2 ^ (k + 2) ∧ (A k).card ≠ (B k).card := by
  refine ⟨A_minimal k, B_minimal k, A_card k, B_card k, ?_⟩
  rw [A_card, B_card, show k + 3 = (k + 2) + 1 by omega, pow_succ]
  have h : 0 < (2 : ℕ) ^ (k + 2) := Nat.two_pow_pos _
  omega

private theorem totalDominates_iff_flip {d : ℕ} {S : Finset (CubeVertex d)} :
    TotalDominates (hypercube d) S ↔ ∀ v, ∃ i, flip v i ∈ S := by
  constructor
  · intro h v
    obtain ⟨w, hw, hadj⟩ := h v
    obtain ⟨i, rfl⟩ := adjacent_iff_flip.mp hadj
    exact ⟨i, hw⟩
  · intro h v
    obtain ⟨i, hi⟩ := h v
    exact ⟨flip v i, hi, flip_adj v i⟩

private theorem erase_not_totalDominates {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (h : MinimalTotalDominates G S)
    {s : V} (hs : s ∈ S) : ¬TotalDominates G (S.erase s) := by
  intro hdom
  have heq := h.2 _ (erase_subset s S) hdom
  have hmem : s ∈ S.erase s := by rwa [heq]
  exact notMem_erase s S hmem

-- A certificate checks each subset by testing its neighbors and its single-vertex deletions.
private def SmallCardCertificate (d card : ℕ) : Prop :=
  ∀ S : Finset (CubeVertex d), (∀ v, ∃ i, flip v i ∈ S) →
    (∀ s ∈ S, ¬∀ v, ∃ i, flip v i ∈ S.erase s) → S.card = card

private instance (d card : ℕ) : Decidable (SmallCardCertificate d card) := by
  unfold SmallCardCertificate
  infer_instance

private theorem card_of_smallCertificate {d card : ℕ} (cert : SmallCardCertificate d card)
    {S : Finset (CubeVertex d)} (h : MinimalTotalDominates (hypercube d) S) :
    S.card = card :=
  cert S (totalDominates_iff_flip.mp h.1)
    (fun _ hs hflip => erase_not_totalDominates h hs (totalDominates_iff_flip.mpr hflip))

private theorem smallCertificate_one : SmallCardCertificate 1 2 := by decide +kernel
private theorem smallCertificate_two : SmallCardCertificate 2 2 := by decide +kernel
set_option maxRecDepth 4096 in
private theorem smallCertificate_three : SmallCardCertificate 3 4 := by decide +kernel

/-- For positive dimension, all inclusion-minimal total dominating sets have the
same cardinality exactly in dimensions one, two and three. -/
theorem hypercube_wellTotallyDominated_iff (d : ℕ) (hd : 1 ≤ d) :
    WellTotallyDominated (hypercube d) ↔ 1 ≤ d ∧ d ≤ 3 := by
  constructor
  · intro h
    refine ⟨hd, ?_⟩
    by_contra! hlarge
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 4 := ⟨d - 4, by omega⟩
    obtain ⟨hA, hB, _, _, hne⟩ := explicit_families k
    exact hne (h _ _ hA hB)
  · rintro ⟨_, hsmall⟩ S T hS hT
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (card_of_smallCertificate smallCertificate_one hS).trans
        (card_of_smallCertificate smallCertificate_one hT).symm
    · exact (card_of_smallCertificate smallCertificate_two hS).trans
        (card_of_smallCertificate smallCertificate_two hT).symm
    · exact (card_of_smallCertificate smallCertificate_three hS).trans
        (card_of_smallCertificate smallCertificate_three hT).symm

end D5.S3.Combinatorics.Graph.Domination.HypercubeWellTotalDomination
