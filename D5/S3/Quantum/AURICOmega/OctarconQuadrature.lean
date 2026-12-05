/- GID: D5/S3/Quantum/AURICOmega/OctarconQuadrature
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/OctarconQuadrature
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/OctarconQuadrature.sharp_single_mode_degree; instance=D5/S3/Quantum/AURICOmega/OctarconQuadrature.target; result=D5/S3/Quantum/AURICOmega/OctarconQuadrature.sharp_single_mode_degree
   digest: A supported rational 64-address table matches the normalized single-mode moments through degree seven and no rational table matches through eight. -/

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace D5.S3.Quantum.AURICOmega.OctarconQuadrature

/-- Moments of the uniform distribution on the centered spectral interval. -/
def target (j : ℕ) : ℚ :=
  if j % 2 = 0 then (7:ℚ) ^ (j / 2) / (j + 1) else 0

/-- Exactness of the equally weighted address average through the chosen degree. -/
def Exact (x : Fin 64 → ℚ) (d : ℕ) : Prop :=
  ∀ j ≤ d, ∑ i, x i ^ j = 64 * target j

private def offsets : List ℤ :=
  [5,13,19,19,21,23,23,29,29,33,33,35,53,53,53,61,
   61,61,69,71,73,77,79,93,97,97,101,101,107,107,109,119]

private def node (i : Fin 64) : ℚ :=
  (if i.val % 2 = 0 then (1:ℚ) else -1) * (offsets[i.val / 2]?.getD 0 : ℤ) / 45

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem exists_exact_seven : ∃ x : Fin 64 → ℚ, Exact x 7 ∧ ∀ i, x i ^ 2 ≤ 7 := by
  refine ⟨node, ?_, ?_⟩
  · intro j hj
    have h : ∀ k : Fin 8, (∑ i, node i ^ (k:ℕ)) = 64 * target k := by decide +kernel
    exact h ⟨j, by omega⟩
  · decide +kernel



private def S (a : Fin 64 → ℤ) (j : ℕ) : ℤ := ∑ i, a i ^ j

private lemma parityPoly (x : ℤ) :
    (4*x^2 + 3*x^4 + 58*x^6) % 64 = x % 2 := by
  let u : ZMod 64 := x
  have h : ∀ r : ZMod 64, 4*r^2+3*r^4+58*r^6 = ((r.val % 2 : ℕ) : ZMod 64) := by decide +kernel
  have ht := h u
  have hv : (u.val : ℤ) = x % 64 := ZMod.val_intCast _
  have hm : ((u.val % 2 : ℕ) : ℤ) = x % 2 := by omega
  have he : ((4*x^2 + 3*x^4 + 58*x^6 : ℤ) : ZMod 64) = (((u.val % 2 : ℕ) : ℤ) : ZMod 64) := by
    push_cast
    exact ht
  have := (ZMod.intCast_eq_intCast_iff' _ _ _).mp he
  omega

private lemma parity_uniform (a : Fin 64 → ℤ) (d : ℤ)
    (h2 : 3*S a 2 = 448*d^2) (h4 : 5*S a 4 = 3136*d^4)
    (h6 : S a 6 = 3136*d^6) :
    (∀ i, a i % 2 = 0) ∨ (∀ i, a i % 2 = 1) := by
  let A := ∑ i, a i % 2
  have hsum : A ≡ 4 * S a 2 + 3 * S a 4 + 58 * S a 6 [ZMOD 64] := by
    have h : ∀ i, a i % 2 ≡ 4*(a i)^2+3*(a i)^4+58*(a i)^6 [ZMOD 64] := by
      intro i
      change (a i % 2) % 64 = _
      rw [parityPoly]
      omega
    dsimp [A,S]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Int.ModEq.sum (fun i _ ↦ h i)
  have hbig : 15*(4*S a 2 + 3*S a 4 + 58*S a 6) = 64*(140*d^2 + 441*d^4 + 42630*d^6) := by linear_combination 20*h2+9*h4+870*h6
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ ↦ Int.emod_nonneg _ (by decide))
  have hB : A ≤ 64 := calc
    _ ≤ ∑ _i : Fin 64, (1:ℤ) := Finset.sum_le_sum (fun i _ ↦ by omega)
    _ = _ := by norm_num
  have hm : A = 0 ∨ A = 64 := by
    change A % 64 = _ at hsum
    omega
  rcases hm with h | h
  · exact Or.inl (fun i ↦ le_antisymm (by
      have := Finset.single_le_sum (f := fun j ↦ a j % 2) (fun j _ ↦ Int.emod_nonneg _ (by decide)) (Finset.mem_univ i)
      change _ ≤ A at this
      omega) (Int.emod_nonneg _ (by decide)))
  · right
    have h' : ∑ i, (1 - a i % 2) = 0 := by rw [Finset.sum_sub_distrib]; change _ - A = 0; rw [h]; norm_num
    intro i
    have := Finset.single_le_sum (f := fun j ↦ 1-a j % 2) (fun j _ ↦ by omega) (Finset.mem_univ i)
    omega

private lemma oddSquare (x : ℤ) (h : x % 2 = 1) : 8 ∣ x^2-1 := by
  obtain ⟨k, hk⟩ : 2 ∣ (x - 1) := by omega
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h
  · refine ⟨(k/2) * (2*(k/2)+1), ?_⟩
    have := (by omega : x = 4*(k/2)+1)
    rw [this]; ring
  · refine ⟨(2*(k/2)+1)*((k/2)+1), ?_⟩
    have := (by omega : x = 4*(k/2)+3)
    rw [this]; ring

private lemma noEvenOdd (a : Fin 64 → ℤ) (d : ℤ)
    (he : ∀ i, a i % 2 = 0) (hd : d % 2 = 1)
    (h4 : 5*S a 4 = 3136*d^4) (h6 : S a 6 = 3136*d^6) : False := by
  have hdiv : 128 ∣ S a 6 - 4 * S a 4 := by
    unfold S; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have hai : a i = 2 * (a i / 2) := by have := he i; omega
    let t := a i / 2
    change 128 ∣ a i ^ 6 - 4 * a i ^ 4
    rw [hai]
    change 128 ∣ (2*t)^6 - 4*(2*t)^4
    obtain ⟨j,hj⟩ : 2 ∣ t^6 - t^4 := by
      have eq : (t:ZMod 2)^6 - (t:ZMod 2)^4 = 0 := (by decide : ∀ u:ZMod 2, u^6-u^4=0) _
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact eq)
    exact ⟨j, by linear_combination 64*hj⟩
  obtain ⟨q,hq⟩ := hdiv
  have h : 10*q = 245*d^6 - 196*d^4 := by linarith only [hq,h4,h6]
  have hz := congrArg (fun x : ℤ ↦ (x:ZMod 2)) h
  have hd' : (d:ZMod 2) = 1 := (ZMod.intCast_eq_intCast_iff' d 1 2).mpr (by simpa using hd)
  push_cast at hz
  norm_num [hd'] at hz
  exact (show ∀ r : ZMod 2, 10*r ≠ 49 by decide) _ hz

private lemma noOddEven (a : Fin 64 → ℤ) (d : ℤ)
    (ha : ∀ i, a i % 2 = 1) (hd : d % 2 = 0)
    (h2 : 3*S a 2 = 448*d^2) (h4 : 5*S a 4 = 3136*d^4)
    (h6 : S a 6 = 3136*d^6) : False := by
  have hdv : 512 ∣ ∑ i, (a i ^ 2 - 1)^3 := by
    apply Finset.dvd_sum
    intro i _
    obtain ⟨u,hu⟩ := oddSquare _ (ha i)
    exact ⟨u^3, by rw [hu]; ring⟩
  obtain ⟨q,hq⟩ := hdv
  have heq : ∑ i, ((a i)^2-1)^3 = S a 6 -3*S a 4 +3*S a 2 -64 := by
    unfold S
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have h : (64:ℤ) = ∑ _i : Fin 64, (1:ℤ) := by norm_num
    rw [h, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  have h : 40*q=245*d^6-147*d^4+35*d^2-5 := by linarith only [hq,heq,h2,h4,h6]
  have hz := congrArg (fun x : ℤ ↦ (x:ZMod 2)) h
  have hd' : (d:ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd d 2).mpr (by omega)
  push_cast at hz
  norm_num [hd'] at hz
  exact (show ∀ r : ZMod 2, 40*r ≠ -5 by decide) _ hz

set_option maxHeartbeats 2000000 in
private lemma noOddOdd (a : Fin 64 → ℤ) (d : ℤ)
    (ha : ∀ i, a i % 2 = 1) (hd : d % 2 = 1)
    (h2 : 3*S a 2 = 448*d^2) (h4 : 5*S a 4 = 3136*d^4)
    (h6 : S a 6 = 3136*d^6) (h8 : 9*S a 8 = 153664*d^8) : False := by
  have hdv : 4096 ∣ ∑ i, (a i ^ 2 - d^2)^4 := by
    apply Finset.dvd_sum
    intro i _
    obtain ⟨u,hu⟩ := oddSquare _ (ha i)
    obtain ⟨v,hv⟩ := oddSquare _ hd
    exact ⟨(u-v)^4, by rw [show a i^2 -d^2 = 8*(u-v) by linarith]; ring⟩
  obtain ⟨q,hq⟩ := hdv
  have heq : ∑ i, ((a i)^2-d^2)^4 =
      S a 8 - (4*d^2)*S a 6 + (6*d^4)*S a 4 - (4*d^6)*S a 2 + 64*d^8 := by
    unfold S
    have h : 64*d^8 = ∑ _i : Fin 64, d^8 := by simp
    rw [h]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _; ring
  have h : 180*q = 341*d^8 := by
    have h : 349184*d^8 = 184320*q := by
      linear_combination 45*hq - 45*heq - 5*h8 + 180*d^2*h6 - 54*d^4*h4 + 60*d^6*h2
    omega
  have hz := congrArg (fun x : ℤ ↦ (x:ZMod 2)) h
  have hd' : (d:ZMod 2) = 1 := (ZMod.intCast_eq_intCast_iff' d 1 2).mpr (by simpa using hd)
  push_cast at hz
  norm_num [hd'] at hz
  exact (show ∀ r : ZMod 2, 180*r ≠ 341 by decide) _ hz

private def Represents (x : Fin 64 → ℚ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ i, ∃ z : ℤ, (z:ℚ) = d * x i

private lemma hasRep (x : Fin 64 → ℚ) : ∃ d, Represents x d := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos (fun i _ ↦ (x i).den_pos), ?_⟩
  intro i
  obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem (fun j ↦ (x j).den) (Finset.mem_univ i)
  refine ⟨(x i).num * (k:ℤ), ?_⟩
  rw [hk]
  push_cast
  have h := Rat.num_div_den (x i)
  have hn : ((x i).den:ℚ) ≠ 0 := by exact_mod_cast (x i).den_nz
  field_simp [hn] at h
  rw [h]
  ring

private theorem no_exact_eight (x : Fin 64 → ℚ) : ¬ Exact x 8 := by
  classical
  intro hx
  let E := hasRep x
  let d := Nat.find E
  obtain ⟨hd,hr⟩ : Represents x d := Nat.find_spec E
  choose a ha using hr
  have hs (j : ℕ) (hj : j ≤ 8) : ((S a j:ℤ):ℚ) = d^j * (64*target j) := by
    unfold S
    push_cast
    simp_rw [ha, mul_pow, ←Finset.mul_sum]
    rw [hx j hj]
  have h2 : 3*S a 2 = 448*(d:ℤ)^2 := by exact_mod_cast (by have h := hs 2 (by decide); norm_num [target] at h; linarith : 3*(S a 2:ℚ)=448*(d:ℚ)^2)
  have h4 : 5*S a 4 = 3136*(d:ℤ)^4 := by exact_mod_cast (by have h := hs 4 (by decide); norm_num [target] at h; linarith : 5*(S a 4:ℚ)=3136*(d:ℚ)^4)
  have h6 : S a 6 = 3136*(d:ℤ)^6 := by exact_mod_cast (by have h := hs 6 (by decide); norm_num [target] at h; linarith : (S a 6:ℚ)=3136*(d:ℚ)^6)
  have h8 : 9*S a 8 = 153664*(d:ℤ)^8 := by exact_mod_cast (by have h := hs 8 (by decide); norm_num [target] at h; linarith : 9*(S a 8:ℚ)=153664*(d:ℚ)^8)
  rcases parity_uniform a d h2 h4 h6 with he|ho
  · by_cases odd : (d:ℤ)%2=1
    · exact noEvenOdd a d he odd h4 h6
    · have hnew : Represents x (d/2) := by
        constructor
        · omega
        · intro i
          refine ⟨a i / 2, ?_⟩
          have haz : a i = 2*(a i / 2) := by have := he i; omega
          have hdz : (d:ℤ) = 2*((d/2:ℕ):ℤ) := by omega
          have haz' : ((a i):ℚ) = 2*((a i / 2:ℤ):ℚ) := by exact_mod_cast haz
          have hdz' : (d:ℚ) = 2*((d/2:ℕ):ℚ) := by exact_mod_cast hdz
          have hi := ha i
          rw [haz',hdz'] at hi
          linarith
      have := Nat.find_min' E hnew
      change d ≤ d/2 at this
      omega
  · by_cases odd : (d:ℤ)%2=1
    · exact noOddOdd a d ho odd h2 h4 h6 h8
    · exact noOddEven a d ho (by omega) h2 h4 h6

/-- Seven moments admit a physically supported rational table. The eighth is incompatible
with every rational 64-address table, even when the support constraint is removed. -/
theorem sharp_single_mode_degree :
    (∃ x : Fin 64 → ℚ, (∀ j ≤ 7, (∑ i, x i ^ j) = 64 * target j) ∧ ∀ i, x i ^ 2 ≤ 7) ∧
    ¬ (∃ x : Fin 64 → ℚ, ∀ j ≤ 8, (∑ i, x i ^ j) = 64 * target j) :=
  ⟨exists_exact_seven, fun ⟨x, hx⟩ ↦ no_exact_eight x hx⟩

end D5.S3.Quantum.AURICOmega.OctarconQuadrature
