/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/DaySignedEnvelope
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/DaySignedEnvelope
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Signed reciprocal envelopes of exact degree for all determinant sizes. -/

import D5.S3.LinearAlgebra.Matrix.Toeplitz.DayLaurent
import D5.S3.LinearAlgebra.Matrix.Toeplitz.LaurentFinitePart
import D5.S3.LinearAlgebra.Matrix.Toeplitz.RootBranches
import D5.S3.LinearAlgebra.Matrix.Toeplitz.SignedSelections

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open Finset
open scoped BigOperators PowerSeries LaurentSeries

namespace EulerianToeplitz.RootBranches

variable {K : Type*} [Field K] [CharZero K]
variable {k : ℕ} {x : K} {q y : Fin (k+2) → K}

local notation "r" => k + 2
local notation "ι" => HahnSeries.ofPowerSeries ℤ K
local notation "aη" => (1 - ι PowerSeries.X)

private theorem disjSum_compl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β) :
    (S.disjSum T)ᶜ = Sᶜ.disjSum Tᶜ := by
  ext i
  cases i <;> simp

omit [CharZero K] in
set_option maxHeartbeats 800000 in
private theorem unsplitWeight_disjSum (B : RootBranches k x q y) (S T : Finset (Fin r)) :
    B.unsplitWeight (S.disjSum T) = B.dayWeight S T := by
  simp only [unsplitWeight, dayWeight, disjSum_compl, prod_disjSum, branch,
    Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, map_sub, map_one]
  simp only [mul_assoc]
  rw [mul_left_comm (∏ i ∈ T, ∏ j ∈ Sᶜ, (ι (B.near i) - ι (B.far j)))]

omit [CharZero K] in
private theorem sum_balanced_selections (f : Finset (Fin r ⊕ Fin r) → LaurentSeries K) :
    ∑ U ∈ (univ : Finset (Fin r ⊕ Fin r)).powersetCard r, f U =
      ∑ S : Finset (Fin r), ∑ T ∈ (univ : Finset (Fin r)).powersetCard (r-S.card),
        f (S.disjSum T) := by
  classical
  rw [sum_sigma' (univ : Finset (Finset (Fin r)))
    (fun S => (univ : Finset (Fin r)).powersetCard (r-S.card)) (fun S T => f (S.disjSum T))]
  refine sum_bij' (fun U _ => (⟨U.toLeft, U.toRight⟩ : Sigma fun _ : Finset (Fin r) => Finset (Fin r)))
    (fun ST _ => ST.1.disjSum ST.2) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    have h := (mem_powersetCard.mp hU).2
    rw [← card_toLeft_add_card_toRight] at h
    simp [mem_powersetCard, show U.toRight.card = r - U.toLeft.card by omega]
  · intro ST hST
    have h := (mem_powersetCard.mp (mem_sigma.mp hST).2).2
    have hs := card_le_univ ST.1
    simp only [Fintype.card_fin] at hs
    simp [mem_powersetCard, h, show ST.1.card + (r-ST.1.card) = r by omega]
  · exact fun U _ => toLeft_disjSum_toRight
  · rintro ⟨S,T⟩ _
    simp
  · intro U _
    rw [toLeft_disjSum_toRight]

private theorem exp_subst_nat_mul (L : K⟦X⟧) (hL : PowerSeries.constantCoeff L = 0) (n : ℕ) :
    ((PowerSeries.exp K).subst L)^n =
      (PowerSeries.exp K).subst (PowerSeries.C (n : K) * L) := by
  let h := PowerSeries.HasSubst.of_constantCoeff_zero' hL
  have hX : PowerSeries.HasSubst ((n : K) • (PowerSeries.X : K⟦X⟧)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [← PowerSeries.subst_pow h, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply hX h]
  congr 1
  rw [PowerSeries.smul_eq_C_mul, ← PowerSeries.coe_substAlgHom h, map_mul,
    PowerSeries.coe_substAlgHom h, PowerSeries.subst_C,
    PowerSeries.subst_X h]
  rfl

noncomputable def selectionPolynomial (B : RootBranches k x q y) (S : Finset (Fin r)) :
    Polynomial K :=
  LaurentLeadingPolynomial.familyFinitePart (S.card*(r-S.card))
    (univ.powersetCard (r-S.card)) (B.dayWeight S) (B.dayLog S)

private def ct : LaurentSeries K →+ K where
  toFun f := f.coeff 0
  map_zero' := rfl
  map_add' _ _ := rfl

set_option maxHeartbeats 800000 in
private theorem originalDet_eq_farSelections (B : RootBranches k x q y) (hk : Even r) (hx : x ≠ 0)
    (hq : Function.Injective q) (hq₀ : ∀ i, q i ≠ 0) (hq₁ : ∀ i, q i ≠ 1)
    (hy : Function.Injective y) (hyroot : ∀ i, (nearInitial k).IsRoot (y i)) (n : ℕ) :
    originalDet (k+1) n x =
      ∑ S : Finset (Fin r), (limitingBase x q S)^n * (B.selectionPolynomial S).eval (n : K) := by
  have hdet := B.dampedDet_day_sum hk hx hq hq₁ hy n
  rw [sum_balanced_selections] at hdet
  have hct := congrArg (ct (K := K)) hdet
  simp only [map_sum] at hct
  have hctdet : ct ((dampedMatrix k n aη (ι (PowerSeries.C x))).det) =
      originalDet (k+1) n x := coeff_zero_dampedDet k n x
  rw [hctdet] at hct
  rw [hct]
  apply sum_congr rfl
  intro S _
  have hPole T (hT : T ∈ (univ : Finset (Fin r)).powersetCard (r-S.card)) :=
    (B.dayWeight_coefficients hk hq hq₁ hy hyroot S T
      (by have hcard := (mem_powersetCard.mp hT).2
          have hs := card_le_univ S
          simp only [Fintype.card_fin] at hs
          omega)).1
  rw [selectionPolynomial, LaurentLeadingPolynomial.eval_familyFinitePart _ _ _ _ (fun T hT => by
    simpa only [(mem_powersetCard.mp hT).2] using hPole T hT)
      (fun T _ => (B.dayLog_spec hq₀ S T).1)]
  rw [show ((∑ T ∈ univ.powersetCard (r-S.card),
      B.dayWeight S T * ι ((PowerSeries.exp K).subst (PowerSeries.C (n : K) * B.dayLog S T))) :
      LaurentSeries K).coeff 0 =
      ∑ T ∈ univ.powersetCard (r-S.card),
        (B.dayWeight S T * ι ((PowerSeries.exp K).subst (PowerSeries.C (n : K) * B.dayLog S T))).coeff 0
    from map_sum (ct (K := K)) _ _]
  rw [mul_sum]
  apply sum_congr rfl
  intro T _
  rw [B.unsplitWeight_disjSum]
  have hBase := congrArg ι (B.limitingBase_mul_normalizedBase hq₀ S T)
  simp only [map_mul, map_pow, map_sub, map_one, map_prod] at hBase
  have hrewrite :
      ι (PowerSeries.C x) * aη^r * ∏ i ∈ S.disjSum T, ι (B.branch i) =
      ι (PowerSeries.C (limitingBase x q S)) * ι (B.normalizedBase S T) := by
    rw [hBase, prod_disjSum, ← mul_assoc]
    rfl
  rw [hrewrite, mul_pow, ← map_pow ι, ← map_pow ι, ← map_pow PowerSeries.C,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_apply, ← (B.dayLog_spec hq₀ S T).2.1,
    exp_subst_nat_mul _ (B.dayLog_spec hq₀ S T).1]
  change (HahnSeries.single (0 : ℤ) ((limitingBase x q S)^n) *
    ι ((PowerSeries.exp K).subst (PowerSeries.C (n : K) * B.dayLog S T)) *
      B.dayWeight S T).coeff 0 = _
  rw [mul_assoc, HahnSeries.coeff_single_mul, sub_zero, mul_comm (ι _) (B.dayWeight S T)]

end EulerianToeplitz.RootBranches

end

section

open Polynomial Finset
open scoped Polynomial PowerSeries

namespace EulerianToeplitz

variable {K : Type*} [Field K]

private theorem reflect_one_sub_X_pow (r : ℕ) :
    reflect r ((1 - X : K[X])^r) = (X - 1)^r := by
  have hd : (1 - X : K[X]).natDegree ≤ 1 := by
    apply natDegree_sub_le_of_le (m := 1) (n := 1) <;> simp
  have hbase : reflect 1 (1 - X : K[X]) = X - 1 := by simp [reflect_sub]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, reflect_mul _ _
      (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left r hd)) hd, ih, hbase]

private theorem distantFactor_reflect (k : ℕ) (x : K) (hk : Even (k+2)) :
    reflect (k+2) (distantFactor k x) = distantFactor k x := by
  have hx : reflect 2 (X : K[X]) = X := by
    simpa using (reflect_monomial 2 1 (R := K))
  have ht : reflect (2+k) (X * eulerian (K := K) k) = X * eulerian k := by
    rw [reflect_mul _ _ (by simp) (natDegree_eulerian_le k), hx, reflect_eulerian]
  have hpow : (X - 1 : K[X])^(k+2) = (1-X)^(k+2) := by
    rw [← hk.neg_pow (1-X : K[X]), neg_sub]
  rw [distantFactor, reflect_add, reflect_C_mul, reflect_one_sub_X_pow, hpow]
  congr 1
  rw [mul_assoc, ← C_ofNat (R := K) (n := 2), reflect_C_mul, add_comm k 2, ht]

private theorem distantFactor_natDegree_le' (k : ℕ) (x : K) :
    (distantFactor k x).natDegree ≤ k+2 := by
  unfold distantFactor
  apply natDegree_add_le_of_degree_le
  · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (by
      have h : (1 - X : K[X]).natDegree ≤ 1 := by
        apply natDegree_sub_le_of_le (m := 1) (n := 1) <;> simp
      simpa using Nat.mul_le_mul_left (k+2) h))
  · have h := natDegree_eulerian_le (K := K) k
    rw [mul_assoc, ← C_ofNat (R := K) (n := 2)]
    exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by simp; omega))

private theorem distantFactor_inv_root {k : ℕ} {x z : K} (hk : Even (k+2)) (hz : z ≠ 0)
    (hr : (distantFactor k x).IsRoot z) : (distantFactor k x).IsRoot z⁻¹ := by
  let := invertibleOfNonzero hz
  have h := (eval₂_reflect_eq_zero_iff (RingHom.id K) z (k+2) _ (distantFactor_natDegree_le' k x)).2
    (by simpa [eval₂_id] using hr.eq_zero)
  simpa only [distantFactor_reflect k x hk, eval₂_id, invOf_eq_inv, IsRoot.def] using h

namespace RootBranches

variable {k : ℕ} {x : K} {q y : Fin (k+2) → K}

private theorem far_isRoot (B : RootBranches k x q y) (hk : Even (k+2))
    (hq : ∀ i, q i ≠ 1) (i : Fin (k+2)) : (distantFactor k x).IsRoot (q i) := by
  have h := congrArg (PowerSeries.constantCoeff (R := K)) (B.far_root i).eq_zero
  rw [← eval_map_apply, map_constantCoeff_formalNumerator, B.far_constant,
    symbolNumerator_one k hk, eval_mul, eval_pow, eval_sub, eval_one, eval_X, map_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (hq i).symm))

private theorem near_isRoot [CharZero K] (B : RootBranches k x q y) (i : Fin (k+2)) :
    (nearInitial k).IsRoot (y i) := by
  obtain ⟨H, hH, hH₀⟩ := formalNumerator_near_factor k x
  have he := congrArg (Polynomial.eval (B.nearCoordinate i)) hH
  rw [eval_comp, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_mul, eval_C,
    (B.near_root i).eq_zero] at he
  have h := (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  have hh := congrArg (PowerSeries.constantCoeff (R := K)) h
  rwa [← eval_map_apply, hH₀, B.nearCoordinate_constant, map_zero] at hh

end RootBranches

private theorem reciprocal_far_labels {k : ℕ} {x : ℝ} {q : Fin (k+2) → ℝ}
    {y : Fin (k+2) → ℂ} (B : RootBranches k (x : ℂ) (fun i => (q i : ℂ)) y)
    (hk : Even (k+2)) (hx : x ≠ 0) (hq : StrictMono q) (hneg : ∀ i, q i < 0)
    (i : Fin (k+2)) : q i.rev = (q i)⁻¹ := by
  let p : ℂ[X] := distantFactor k (x : ℂ)
  have hp : p ≠ 0 := by
    intro he
    exact hx (Complex.ofReal_injective (by
      simpa [p, distantFactor] using congrArg (Polynomial.eval 0) he))
  have hqi : Function.Injective (fun j => (q j : ℂ)) :=
    Complex.ofReal_injective.comp hq.injective
  have hq₁ (j : Fin (k+2)) : (q j : ℂ) ≠ 1 := by
    intro h
    have he : q j = 1 := Complex.ofReal_injective (by simpa using h)
    linarith [hneg j]
  let s := (univ : Finset (Fin (k+2))).val.map (fun j => (q j : ℂ))
  have hle : s ≤ p.roots := by
    apply (Multiset.le_iff_subset (univ.nodup.map hqi)).mpr
    intro z hz
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hz
    exact (mem_roots hp).mpr (B.far_isRoot hk hq₁ j)
  have hroots : p.roots = s := by
    apply (Multiset.eq_of_le_of_card_le hle ?_).symm
    simpa [s] using (card_roots' p).trans (distantFactor_natDegree_le' k (x : ℂ))
  apply ReciprocalSelection.reciprocal_at_reverse hq hneg _ i
  intro j
  have hn : (q j : ℂ) ≠ 0 := by exact_mod_cast (hneg j).ne
  have hr := distantFactor_inv_root hk hn (B.far_isRoot hk hq₁ j)
  have hh := (mem_roots hp).mpr hr
  rw [hroots] at hh
  obtain ⟨l, _, hl⟩ := Multiset.mem_map.mp hh
  exact ⟨l, by exact_mod_cast hl⟩

end EulerianToeplitz

end

section

open Finset
open scoped BigOperators PowerSeries

namespace EulerianToeplitz

open ReciprocalSelection

private abbrev DisjointSelections (m : ℕ) :=
  {p : Finset (Fin m) × Finset (Fin m) // Disjoint p.1 p.2}

private theorem sum_signed_selections {L : Type*} [AddCommMonoid L] {m : ℕ}
    (f : Finset (Fin (m+m)) → L) :
    ∑ S, f S =
      ∑ l : DisjointSelections m, ∑ F ∈ ((l.val.1 ∪ l.val.2)ᶜ).powerset,
        f (selection l.val.1 l.val.2 F) := by
  classical
  rw [sum_sigma' univ (fun l : DisjointSelections m => ((l.val.1 ∪ l.val.2)ᶜ).powerset)
    (fun l F => f (selection l.val.1 l.val.2 F))]
  symm
  refine sum_bij (fun p _ => selection p.1.val.1 p.1.val.2 p.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨⟨⟨A,B⟩, hab⟩, F⟩ h ⟨⟨⟨A',B'⟩, hab'⟩, F'⟩ h' he
    obtain ⟨rfl, rfl, rfl⟩ := selection_unique hab hab'
      (mem_powerset.mp (mem_sigma.mp h).2) (mem_powerset.mp (mem_sigma.mp h').2) he
    rfl
  · intro S _
    obtain ⟨A,B,F,hab,hF,rfl⟩ := decompose_selection S
    exact ⟨⟨⟨(A,B),hab⟩,F⟩, mem_sigma.mpr ⟨mem_univ _, mem_powerset.mpr hF⟩, rfl⟩
  · intros
    rfl

private theorem map_univ_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) : (univ : Finset α).map e.toEmbedding = univ := by
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp

private theorem map_complement {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (S : Finset α) :
    Sᶜ.map e.toEmbedding = (S.map e.toEmbedding)ᶜ := by
  ext j
  obtain ⟨i, rfl⟩ := e.surjective j
  simp

set_option maxHeartbeats 1000000 in
private theorem signedEnvelope_of_branches {m k : ℕ} (hr : m+m = k+2)
    {x : ℝ} (hx : x ≠ 0) {q : Fin (k+2) → ℝ} (hq : StrictMono q)
    (hneg : ∀ i, q i < 0) {y : Fin (k+2) → ℂ} (hy : Function.Injective y)
    (B : RootBranches k (x : ℂ) (fun i => (q i : ℂ)) y) :
    let e := finCongr hr
    let q' := q ∘ e
    ∃ Q : DisjointSelections m → Polynomial ℂ,
      (∀ l, (Q l).natDegree = maxDegree m (l.val.1.card+l.val.2.card) ∧ Q l ≠ 0) ∧
      ∀ n : ℕ, originalDet (k+1) n (x : ℂ) =
        ∑ l : DisjointSelections m,
          ((x : ℂ) * ∏ i ∈ selection l.val.1 l.val.2 ∅, (q' i : ℂ))^n *
            (Q l).eval (n : ℂ) := by
  classical
  dsimp only
  let e := finCongr hr
  let q' := q ∘ e
  have hk : Even (k+2) := ⟨m, hr.symm⟩
  have hr' : 2*m = k+2 := by omega
  have hq' : StrictMono q' := hq.comp (fun _ _ h => h)
  have hneg' (i) : q' i < 0 := hneg (e i)
  have hq₀ (i) : (q i : ℂ) ≠ 0 := by exact_mod_cast (hneg i).ne
  have hq₁ (i) : (q i : ℂ) ≠ 1 := by
    intro h
    have he : q i = 1 := by exact_mod_cast h
    linarith [hneg i]
  have hqi : Function.Injective (fun i => (q i : ℂ)) :=
    Complex.ofReal_injective.comp hq.injective
  have hpair (i : Fin m) : (q' (lower i) : ℂ) * (q' (upper i) : ℂ) = 1 := by
    have hp := reciprocal_far_labels B hk hx hq hneg (e (lower i))
    have he : e (upper i) = (e (lower i)).rev := by
      rw [upper_eq_rev]
      exact Fin.cast_rev _ hr
    change (q (e (lower i)) : ℂ) * (q (e (upper i)) : ℂ) = 1
    rw [he, hp, Complex.ofReal_inv, mul_inv_cancel₀ (hq₀ _)]
  let E (S : Finset (Fin (m+m))) : Fin (S.card+(2*m-S.card)) ≃ Fin (k+2) :=
    finCongr (by have hs := card_le_univ S; simp only [Fintype.card_fin] at hs; omega)
  let far (S : Finset (Fin (m+m))) := S.map e.toEmbedding
  let near (S : Finset (Fin (m+m))) (T : Finset (Fin (S.card+(2*m-S.card)))) :=
    T.map (E S).toEmbedding
  let P (S : Finset (Fin (m+m))) := B.selectionPolynomial (far S)
  let Y (S : Finset (Fin (m+m))) := y ∘ E S
  let W (S : Finset (Fin (m+m))) T := B.dayWeight (far S) (near S T)
  let L (S : Finset (Fin (m+m))) T := B.dayLog (far S) (near S T)
  let g (S : Finset (Fin (m+m))) := B.drift (far S)
  have hcard S : (far S).card = S.card := card_map _
  have hST S T (hT : T ∈ univ.powersetCard (2*m-S.card)) :
      (far S).card+(near S T).card = k+2 := by
    have hs := card_le_univ S
    simp only [Fintype.card_fin] at hs
    simp only [hcard, near, card_map, (mem_powersetCard.mp hT).2]
    omega
  have hweight S T (hT : T ∈ univ.powersetCard (2*m-S.card)) :=
    B.dayWeight_coefficients hk hqi hq₁ hy B.near_isRoot (far S) (near S T) (hST S T hT)
  have hPole S T (hT : T ∈ univ.powersetCard (2*m-S.card)) (j : ℤ)
      (hj : j < -((S.card*(2*m-S.card) : ℕ) : ℤ)) : (W S T).coeff j = 0 := by
    apply (hweight S T hT).1
    simpa only [hcard, near, card_map, (mem_powersetCard.mp hT).2] using hj
  have hWeight S T (hT : T ∈ univ.powersetCard (2*m-S.card)) :
      (W S T).coeff (-((S.card*(2*m-S.card) : ℕ) : ℤ)) =
        Complex.ofRealHom (farWeight q' S) / (∏ i ∈ T, ∏ j ∈ Tᶜ, (Y S i-Y S j)) := by
    have h := (hweight S T hT).2
    rw [hcard, show (near S T).card = 2*m-S.card by simp [near, (mem_powersetCard.mp hT).2]] at h
    have hf : RootBranches.farConstantWeight (fun i => (q i : ℂ)) (far S) =
        Complex.ofRealHom (farWeight q (far S)) :=
      (RootBranches.map_farConstantWeight Complex.ofRealHom q (far S)).symm
    rw [h, hf]
    simp only [ReciprocalSelection.farWeight, ReciprocalSelection.crossProduct, far, near,
      ← map_complement, prod_map, card_map, ← hr, Equiv.coe_toEmbedding, q', Y, Function.comp_apply]
  have hLin S T (_ : T ∈ univ.powersetCard (2*m-S.card)) :
      PowerSeries.coeff 1 (L S T) = g S + ∑ i ∈ T, Y S i := by
    rw [(B.dayLog_spec hq₀ (far S) (near S T)).2.2]
    simp [near, Y, g, sum_map]
  have hP S : P S =
      LaurentLeadingPolynomial.familyFinitePart (S.card*(2*m-S.card))
        (univ.powersetCard (2*m-S.card)) (W S) (L S) := by
    unfold P RootBranches.selectionPolynomial LaurentLeadingPolynomial.familyFinitePart
    simp only [hcard, ← hr']
    rw [← map_univ_equiv (E S), powersetCard_map, sum_map]
    rfl
  let Q (l : DisjointSelections m) := ∑ F ∈ ((l.val.1 ∪ l.val.2)ᶜ).powerset,
    P (selection l.val.1 l.val.2 F)
  refine ⟨Q, ?_, ?_⟩
  · intro l
    have hdeg := signedMode_laurent_degree Complex.ofRealHom l.property hq' hneg' Y
      (fun S => hy.comp (E S).injective) g W L hPole hWeight
      (fun S T _ => (B.dayLog_spec hq₀ (far S) (near S T)).1) hLin
    dsimp only at hdeg
    have hcoeff := hdeg.1
    have hW := (mul_ne_zero_iff.mp hdeg.2.1.ne').2
    refine ⟨?_, ?_⟩
    · simpa only [Q, hP] using hdeg.2.2
    · intro hzero
      have hQcoeff : (Q l).coeff (maxDegree m (l.val.1.card+l.val.2.card)) ≠ 0 := by
        simp only [Q, hP, hcoeff]
        exact fun he => hW (Complex.ofRealHom.injective (he.trans Complex.ofRealHom.map_zero.symm))
      exact hQcoeff (by simp [hzero])
  · intro n
    have h := B.originalDet_eq_farSelections hk (by exact_mod_cast hx) hqi hq₀ hq₁ hy B.near_isRoot n
    rw [h]
    trans ∑ S : Finset (Fin (m+m)),
      ((x : ℂ) * ∏ i ∈ S, (q' i : ℂ))^n * (P S).eval (n : ℂ)
    · apply Fintype.sum_equiv (Equiv.finsetCongr e).symm
      intro S
      have he : far ((Equiv.finsetCongr e).symm S) = S :=
        (Equiv.finsetCongr e).apply_symm_apply S
      simp only [P, he, RootBranches.limitingBase, q', Function.comp_apply]
      have hp : (∏ i ∈ (Equiv.finsetCongr e).symm S, (q (e i) : ℂ)) =
          ∏ i ∈ S, (q i : ℂ) := by
        have hprod := prod_map ((Equiv.finsetCongr e).symm S) e.toEmbedding (fun i => (q i : ℂ))
        change (∏ i ∈ far ((Equiv.finsetCongr e).symm S), (q i : ℂ)) =
          ∏ i ∈ (Equiv.finsetCongr e).symm S, (q (e i) : ℂ) at hprod
        rw [he] at hprod
        exact hprod.symm
      rw [hp]
    · rw [sum_signed_selections]
      apply sum_congr rfl
      intro l _
      dsimp only [Q]
      rw [Polynomial.eval_finsetSum, mul_sum]
      apply sum_congr rfl
      intro F hF
      rw [selection_prod (fun i => (q' i : ℂ)) hpair (mem_powerset.mp hF)]

private def signedLabelEquiv (m : ℕ) : ReciprocalSelection.SignedLabel m ≃ DisjointSelections m where
  toFun e := ⟨(ReciprocalSelection.lowerOnly e, ReciprocalSelection.upperOnly e),
    ReciprocalSelection.disjoint_only e⟩
  invFun l i := if i ∈ l.val.1 then some false else if i ∈ l.val.2 then some true else none
  left_inv e := by
    funext i
    cases he : e i with
    | none => simp [ReciprocalSelection.lowerOnly, ReciprocalSelection.upperOnly, he]
    | some b => cases b <;> simp [ReciprocalSelection.lowerOnly, ReciprocalSelection.upperOnly, he]
  right_inv l := by
    apply Subtype.ext
    apply Prod.ext
    · ext i
      by_cases h₁ : i ∈ l.val.1
      · simp [ReciprocalSelection.lowerOnly, h₁]
      · by_cases h₂ : i ∈ l.val.2 <;> simp_all [ReciprocalSelection.lowerOnly]
    · ext i
      by_cases h₁ : i ∈ l.val.1 <;> by_cases h₂ : i ∈ l.val.2
      · exact (Finset.disjoint_left.mp l.property h₁ h₂).elim
      all_goals simp [ReciprocalSelection.upperOnly, h₁, h₂]

set_option maxHeartbeats 800000 in
/-- For every positive m, the literal undamped determinant has the signed-envelope
expansion for all sizes on a common small positive interval in x. Each
envelope is nonzero, including when its degree is zero. -/
theorem exists_small_pos_signedEnvelope (m : ℕ) (hm : 0 < m) :
    ∃ ε > (0 : ℝ), ∀ x ∈ Set.Ioo 0 ε,
      ∃ q : Fin (m+m) → ℝ, StrictMono q ∧ (∀ i, q i < 0) ∧
        (∀ i, q i.rev = (q i)⁻¹) ∧
        (∀ i, (distantFactor (2*m-2) (x : ℂ)).IsRoot (q i : ℂ)) ∧
        ∃ Q : SignedLabel m → Polynomial ℂ,
          (∀ l, (Q l).natDegree = maxDegree m ((lowerOnly l).card + (upperOnly l).card) ∧ Q l ≠ 0) ∧
          (∀ l, signedNumericBase (x : ℂ) (fun i => (q i : ℂ)) l ≠ 0) ∧
          ∀ n : ℕ, originalDet (2*m-1) n (x : ℂ) =
            ∑ l : SignedLabel m, (signedNumericBase (x : ℂ) (fun i => (q i : ℂ)) l)^n * (Q l).eval (n : ℂ) := by
  let k := 2*m-2
  have hr : m+m = k+2 := by omega
  have hpow : k+1 = 2*m-1 := by omega
  have hk : Even (k+2) := ⟨m, hr.symm⟩
  obtain ⟨ε,hε,h⟩ := exists_small_pos_rootBranches k hk
  refine ⟨ε,hε,fun x hx => ?_⟩
  obtain ⟨q,y,hq,hneg,hy,_,⟨B⟩⟩ := h x hx
  let e := finCongr hr
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have h1 (i) : (q i : ℂ) ≠ 1 := by
    intro he
    have he' : q i = 1 := by exact_mod_cast he
    linarith [hneg i]
  have hrev (i : Fin (m+m)) : (q ∘ e) i.rev = ((q ∘ e) i)⁻¹ := by
    change q (Fin.cast hr i.rev) = _
    rw [Fin.cast_rev]
    exact reciprocal_far_labels B hk hx0 hq hneg (e i)
  obtain ⟨Q, hQ, hseq⟩ := signedEnvelope_of_branches hr hx0 hq hneg hy B
  let label := signedLabelEquiv m
  refine ⟨q ∘ e, hq.comp (fun _ _ h => h), fun i => hneg (e i), hrev,
    fun i => B.far_isRoot hk h1 (e i), Q ∘ label, fun l => hQ (label l), ?_, ?_⟩
  · intro l
    have hn (i : Fin (m+m)) : ((q ∘ e) i : ℂ) ≠ 0 := by
      exact_mod_cast (hneg (e i)).ne
    exact mul_ne_zero (by exact_mod_cast hx0) (prod_ne_zero_iff.mpr fun i _ => hn i)
  · intro n
    rw [← hpow, hseq n]
    symm
    apply Fintype.sum_equiv label
    intro l
    change _ = (signedNumericBase (x : ℂ) (fun i => ((q ∘ e) i : ℂ)) l)^n *
      (Q (label l)).eval (n : ℂ)
    rfl

end EulerianToeplitz

end
