/- GID: D5/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower
   generality: I
   mirror-B: D5/B/S3/Quantum/Recovery/ExactResource/QutritStrictKrausLower
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact strictly incoherent trace-preserving qutrit Choi witness of restricted rank twelve. -/

import D5.S3.Quantum.Recovery.ExactResource.QutritKrausSupport
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order

set_option autoImplicit false
open scoped BigOperators Matrix
noncomputable section
namespace D5.S3.Quantum.Recovery.ExactResource.QutritStrictKrausLower
open D5.S3.Quantum.Recovery.ExactResource.QutritKrausSupport
abbrev BCoord := Q × Q

def block : Matrix Q Q ℂ :=
  ![![1/6,1/24,Complex.I/24],
    ![1/24,1/6,1/24],
    ![-Complex.I/24,1/24,1/6]]

def embedded (p : Fin 6) : Matrix Coord Coord ℂ := fun z w =>
  if z.1 = perm p z.2 ∧ w.1 = perm p w.2 then block z.2 w.2 else 0

def actualStrictChoi : Matrix Coord Coord ℂ := ∑ p : Fin 6, embedded p

def pos (p : Fin 6) (c : Q) : Coord := (perm p c,c)

theorem private_entry (p : Fin 6) (c d : Q) (hcd : c ≠ d) :
    actualStrictChoi (pos p c) (pos p d) = block c d := by
  simp only [actualStrictChoi, Matrix.sum_apply]
  rw [Finset.sum_eq_single p]
  · simp [embedded,pos]
  · intro q _ hq
    have hn : ¬ (perm p c = perm q c ∧ perm p d = perm q d) :=
      fun h => hq ((perm_private_pair p q c d hcd h.1 h.2).symm)
    simp [embedded,pos,hn]
  · simp

/-- Two partial two-coordinate permutation assignments cannot coexist in a strict
    IO vector unless their two full extending permutations coincide. -/
theorem compatible_pair_perm :
    ∀ p q : Fin 6, ∀ c d e f : Q, c ≠ d → e ≠ f →
      (∀ x y : Q, (x = c ∨ x = d) → (y = e ∨ y = f) →
        (x = y ↔ perm p x = perm q y)) → p = q := by decide

noncomputable def group {ι : Type*} [Fintype ι] (K : ι → V) (p : Fin 6) : Finset ι :=
  open Classical in Finset.univ.filter
    (fun k => ∃ c d : Q, c ≠ d ∧ K k (pos p c) ≠ 0 ∧ K k (pos p d) ≠ 0)

theorem mem_group {ι : Type*} [Fintype ι] (K : ι → V) (p : Fin 6) (k : ι) :
    k ∈ group K p ↔ ∃ c d : Q, c ≠ d ∧ K k (pos p c) ≠ 0 ∧ K k (pos p d) ≠ 0 := by
  classical
  simp [group]

theorem group_private {ι : Type*} [Fintype ι] (K : ι → V) (hK : ∀ k, SIO (K k))
    (k : ι) (p q : Fin 6) (hp : k ∈ group K p) (hq : k ∈ group K q) : p = q := by
  obtain ⟨c,d,hcd,hc,hd⟩ := (mem_group K p k).mp hp
  obtain ⟨e,f,hef,he,hf⟩ := (mem_group K q k).mp hq
  apply compatible_pair_perm p q c d e f hcd hef
  intro x y hx hy
  have hpx : K k (pos p x) ≠ 0 := hx.elim (fun h => h ▸ hc) (fun h => h ▸ hd)
  have hqy : K k (pos q y) ≠ 0 := hy.elim (fun h => h ▸ he) (fun h => h ▸ hf)
  constructor
  · intro h
    subst y
    exact (hK k).1 x (perm p x) (perm q x) hpx hqy
  · intro h
    exact (hK k).2 (perm p x) x y hpx (by simpa [pos, h] using hqy)

theorem offdiag_zero_of_not_group {ι : Type*} [Fintype ι] (K : ι → V)
    (p : Fin 6) (k : ι) (c d : Q) (hcd : c ≠ d)
    (h : k ∉ group K p) : outer (K k) (pos p c) (pos p d) = 0 := by
  change K k (pos p c) * star (K k (pos p d)) = 0
  by_cases hc : K k (pos p c) = 0
  · simp [hc]
  · have hd : K k (pos p d) = 0 := by
      by_contra hn
      exact h ((mem_group K p k).mpr ⟨c,d,hcd,hc,hn⟩)
    simp [hd]

theorem triple_product (p : Fin 6) :
    actualStrictChoi (pos p 0) (pos p 1) *
    actualStrictChoi (pos p 1) (pos p 2) *
    actualStrictChoi (pos p 2) (pos p 0) = -Complex.I / 13824 := by
  rw [private_entry p 0 1 (by decide),private_entry p 1 2 (by decide),
    private_entry p 2 0 (by decide)]
  norm_num [block]
  ring

theorem one_factor_triple (u : V) (p : Fin 6) :
    (outer u (pos p 0) (pos p 1) * outer u (pos p 1) (pos p 2) *
      outer u (pos p 2) (pos p 0)).im = 0 := by
  change ((u (pos p 0) * (starRingEnd ℂ) (u (pos p 1))) *
    (u (pos p 1) * (starRingEnd ℂ) (u (pos p 2))) *
    (u (pos p 2) * (starRingEnd ℂ) (u (pos p 0)))).im = 0
  have hh : (u (pos p 0) * (starRingEnd ℂ) (u (pos p 1))) *
    (u (pos p 1) * (starRingEnd ℂ) (u (pos p 2))) *
    (u (pos p 2) * (starRingEnd ℂ) (u (pos p 0))) =
    ((u (pos p 0) * (starRingEnd ℂ) (u (pos p 0))) *
     (u (pos p 1) * (starRingEnd ℂ) (u (pos p 1))) *
     (u (pos p 2) * (starRingEnd ℂ) (u (pos p 2)))) := by ring
  rw [hh,Complex.mul_conj,Complex.mul_conj,Complex.mul_conj]
  simp [Complex.mul_im]

theorem group_at_least_two {ι : Type*} [Fintype ι] (K : ι → V)
    (hJ : choi K = actualStrictChoi) (p : Fin 6) :
    2 ≤ (group K p).card := by
  classical
  have he : ∃ k, k ∈ group K p := by
    by_contra h
    have hz : choi K (pos p 0) (pos p 1) = 0 := by
      simp only [choi,Matrix.sum_apply]
      apply Finset.sum_eq_zero
      intro k _
      exact offdiag_zero_of_not_group K p k 0 1 (by decide) (fun hk => h ⟨k,hk⟩)
    rw [hJ,private_entry p 0 1 (by decide)] at hz
    norm_num [block,Complex.ext_iff] at hz
  obtain ⟨k,hk⟩ := he
  by_contra h
  have hle : (group K p).card ≤ 1 := by omega
  have uniq : ∀ j ∈ group K p, j = k := fun j hj => (Finset.card_le_one.mp hle) j hj k hk
  have hp : ∀ c d : Q, c ≠ d →
      actualStrictChoi (pos p c) (pos p d) = outer (K k) (pos p c) (pos p d) := by
    intro c d hcd
    rw [← hJ]
    simp only [choi,Matrix.sum_apply]
    apply Finset.sum_eq_single k
    · intro j _ hj
      exact offdiag_zero_of_not_group K p j c d hcd (fun hmem => hj (uniq j hmem))
    · simp
  have ht := triple_product p
  rw [hp 0 1 (by decide), hp 1 2 (by decide), hp 2 0 (by decide)] at ht
  have hum := one_factor_triple (K k) p
  rw [ht] at hum
  norm_num [Complex.div_im,Complex.I_im,Complex.I_re] at hum

theorem actualStrict_lower {ι : Type*} [Fintype ι] (K : ι → V)
    (hK : ∀ k, SIO (K k)) (hJ : choi K = actualStrictChoi) : 12 ≤ Fintype.card ι := by
  classical
  have hpd : ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint (group K) := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro k hkp hkq
    exact hpq (group_private K hK k p q hkp hkq)
  have hh := Finset.card_biUnion hpd
  have hle : 12 ≤ ∑ p : Fin 6, (group K p).card := by
    calc
      12 = ∑ p : Fin 6, (2 : ℕ) := by decide
      _ ≤ _ := Finset.sum_le_sum (fun p _ => group_at_least_two K hJ p)
  rw [← hh] at hle
  exact hle.trans (Finset.card_le_univ _)

def xMass : ℝ := (4 - Real.sqrt 13)/24
def yMass : ℝ := (4 + Real.sqrt 13)/24

theorem xy_sum : xMass+yMass=1/3 := by unfold xMass yMass; ring
theorem xy_product : xMass*yMass=1/192 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  unfold xMass yMass
  nlinarith
theorem x_positive : 0 < xMass := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 13 by norm_num)
  have h : Real.sqrt 13 < 4 := by
    by_contra hh
    have hh' : 4 ≤ Real.sqrt 13 := le_of_not_gt hh
    nlinarith [Real.sqrt_nonneg (13:ℝ)]
  unfold xMass
  linarith
theorem y_positive : 0 < yMass := by
  unfold yMass
  linarith [Real.sqrt_nonneg (13:ℝ)]

def firstMass (p : Fin 6) : ℝ := if p.val % 2 = 0 then xMass else yMass
def secondMass (p : Fin 6) : ℝ := if p.val % 2 = 0 then yMass else xMass

theorem first_pos (p : Fin 6) : 0 < firstMass p := by
  unfold firstMass
  split <;> first | exact x_positive | exact y_positive
theorem second_pos (p : Fin 6) : 0 < secondMass p := by
  unfold secondMass
  split <;> first | exact x_positive | exact y_positive

theorem mass_sum (p : Fin 6) : firstMass p+secondMass p=1/3 := by
  unfold firstMass secondMass
  split <;> simp [*,xy_sum,add_comm]
theorem mass_product (p : Fin 6) : firstMass p*secondMass p=1/192 := by
  unfold firstMass secondMass
  split <;> simp [*,xy_product,mul_comm]

def localLeft (a : ℝ) : Q → ℂ :=
  let t := Real.sqrt a
  ![⟨t,0⟩,⟨1/(24*t),0⟩,⟨0,-1/(24*t)⟩]

def localRight (a : ℝ) : Q → ℂ :=
  let t := Real.sqrt a
  let k := Real.sqrt (1/288)
  ![0,⟨k/t,0⟩,⟨t/(24*k),1/(576*k*t)⟩]

def localBlock (p : Fin 6) : Matrix Q Q ℂ := fun c d =>
  if c=d then if c=0 then (firstMass p : ℂ) else if c=1 then (secondMass p : ℂ) else 1/6
  else block c d

set_option linter.unusedTactic false in
theorem local_factorization (p : Fin 6) (c d : Q) :
    localLeft (firstMass p) c * star (localLeft (firstMass p) d) +
      localRight (firstMass p) c * star (localRight (firstMass p) d) = localBlock p c d := by
  have ht : Real.sqrt (firstMass p) * Real.sqrt (firstMass p) = firstMass p :=
    Real.mul_self_sqrt (first_pos p).le
  have hk : Real.sqrt (1/288) * Real.sqrt (1/288) = (1/288 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have hn : Real.sqrt (firstMass p) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (first_pos p))
  have hkn : Real.sqrt (1/288) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hprod := mass_product p
  have hsum := mass_sum p
  fin_cases c <;> fin_cases d <;>
    apply Complex.ext <;>
    norm_num [localLeft,localRight,localBlock,block,Complex.mul_re,Complex.mul_im,
      Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.add_re,Complex.add_im] <;>
    try field_simp [hn,hkn] <;> try ring_nf <;> try nlinarith
  all_goals
    have hs288 := Real.sq_sqrt (show (0 : ℝ) ≤ 288 by norm_num)
    have hta := Real.sq_sqrt (first_pos p).le
    have ht4 : Real.sqrt (firstMass p) ^ 4 = firstMass p ^ 2 := by
      rw [show Real.sqrt (firstMass p) ^ 4 = (Real.sqrt (firstMass p) ^ 2) ^ 2 by ring, hta]
    have hquad : firstMass p ^ 2 - firstMass p/3 + 1/192 = 0 := by
      nlinarith [congrArg (fun z : ℝ => firstMass p*z) hsum]
    simp only [hs288, hta, ht4]
    nlinarith

def altered (p : Fin 6) : Matrix Coord Coord ℂ := fun z w =>
  if z.1 = perm p z.2 ∧ w.1 = perm p w.2 then localBlock p z.2 w.2 else 0

theorem altered_sum : (∑ p : Fin 6, altered p) = actualStrictChoi := by
  ext z w
  rcases z with ⟨r,c⟩
  rcases w with ⟨s,d⟩
  simp only [actualStrictChoi, Matrix.sum_apply]
  by_cases hcd : c = d
  · subst d
    by_cases hrs : r = s
    · subst s
      have hsumC : (xMass : ℂ) + (yMass : ℂ) = 1/3 := by
        have h := congrArg Complex.ofReal xy_sum
        push_cast at h
        exact h
      fin_cases r <;> fin_cases c <;>
        norm_num [altered, embedded, localBlock, block, perm, firstMass, secondMass,
          Fin.sum_univ_succ] <;>
        simpa only [add_comm] using hsumC
    · apply Finset.sum_congr rfl
      intro p _
      have hg : ¬(r = perm p c ∧ s = perm p c) := fun h => hrs (h.1.trans h.2.symm)
      simp [altered,embedded,hg]
  · apply Finset.sum_congr rfl
    intro p _
    simp [altered,embedded,localBlock,hcd]

def strictK (k : Fin 6 × Fin 2) : V := fun z =>
  if z.1 = perm k.1 z.2 then
    if k.2=0 then localLeft (firstMass k.1) z.2 else localRight (firstMass k.1) z.2
  else 0

theorem strictK_sio (k : Fin 6 × Fin 2) : SIO (strictK k) := by
  have hs : ∀ r c, strictK k (r,c) ≠ 0 → r = perm k.1 c := by
    intro r c h
    by_contra hn
    exact h (by simp [strictK,hn])
  constructor
  · intro c r s hr hs'
    exact (hs r c hr).trans (hs s c hs').symm
  · intro r c d hc hd
    exact perm_inj k.1 c d ((hs r c hc).symm.trans (hs r d hd))

theorem strictK_choi : choi strictK = actualStrictChoi := by
  rw [← altered_sum, choi, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  ext z w
  simp only [Matrix.sum_apply, Fin.sum_univ_two]
  by_cases hz : z.1 = perm p z.2
  · by_cases hw : w.1 = perm p w.2
    · simpa [outer,Matrix.vecMulVec_apply,strictK,altered,hz,hw] using
        local_factorization p z.2 w.2
    · simp [outer,Matrix.vecMulVec_apply,strictK,altered,hz,hw]
  · simp [outer,Matrix.vecMulVec_apply,strictK,altered,hz]

theorem strict_trace : outputTrace actualStrictChoi = 1 := by
  ext c d
  fin_cases c <;> fin_cases d <;>
    norm_num [outputTrace,actualStrictChoi,Matrix.sum_apply,embedded,block,perm,Fin.sum_univ_succ,
      Matrix.one_apply]

/-- The literal trace-preserving Choi witness has a strictly incoherent decomposition
    into exactly twelve factors. -/
theorem actualStrict_exists :
    ∃ K : Fin 6 × Fin 2 → V, (∀ k, SIO (K k)) ∧ choi K = actualStrictChoi :=
  ⟨strictK, strictK_sio, strictK_choi⟩

open scoped ComplexOrder in
theorem strict_psd : actualStrictChoi.PosSemidef := by
  rw [← strictK_choi, choi]
  apply Matrix.posSemidef_sum
  intro k _
  exact Matrix.posSemidef_vecMulVec_self_star (strictK k)

open scoped ComplexOrder in
theorem io_psd : normalizedChoi.PosSemidef := by
  obtain ⟨K, _, hK⟩ := normalized_exists
  rw [← hK, choi]
  apply Matrix.posSemidef_sum
  intro k _
  exact Matrix.posSemidef_vecMulVec_self_star (K k)

end D5.S3.Quantum.Recovery.ExactResource.QutritStrictKrausLower
