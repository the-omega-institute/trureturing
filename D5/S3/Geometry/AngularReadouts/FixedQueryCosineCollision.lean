/- GID: D5/S3/Geometry/AngularReadouts/FixedQueryCosineCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FixedQueryCosineCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equal-length projective triples colliding on every query in a prescribed finite integer sample. -/

import D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates
import D5.S3.QuadraticForms.LegendreThreeSquares
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

namespace D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision

open ProjectiveCosineGates (gate linearIndependent_gate)
open SignedCosineRigidity (squaredCosine)
open D5.S3.QuadraticForms.LegendreThreeSquares (rational_ternary_iff)
open Filter Set
open scoped RealInnerProductSpace LinearAlgebra.Projectivization BigOperators Topology

noncomputable section

private abbrev V (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

private noncomputable def ratQuery {ι : Type*} [Fintype ι] (f : ι → ℚ) : V ι :=
  WithLp.toLp 2 (fun i => (f i : ℝ))

private noncomputable def intQuery {ι : Type*} [Fintype ι] (f : ι → ℤ) : V ι :=
  WithLp.toLp 2 (fun i => (f i : ℝ))

private theorem ratQuery_dense {ι : Type*} [Fintype ι] : DenseRange (@ratQuery ι _) :=
  (PiLp.homeomorph 2 (fun _ : ι => ℝ)).symm.surjective.denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) (PiLp.homeomorph 2 _).symm.continuous

private theorem clearDenominators {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ (s : ℝ) (_ : s ≠ 0) (z : ι → ℤ), intQuery z = s • ratQuery f := by
  classical
  let s := ∏ i, ((f i).den : ℝ)
  refine ⟨s, Finset.prod_ne_zero_iff.mpr (fun i _ => by exact_mod_cast (f i).den_nz),
    fun i => (∏ j ∈ Finset.univ.erase i, ((f j).den : ℤ)) * (f i).num, ?_⟩
  ext i
  change (↑((∏ j ∈ Finset.univ.erase i, ((f j).den : ℤ)) * (f i).num) : ℝ) =
    s * (f i : ℝ)
  push_cast
  rw [show s = (∏ j ∈ Finset.univ.erase i, ((f j).den : ℝ)) * (f i).den from
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm]
  have denRatio : ((f i : ℚ) : ℝ) = ((f i).num : ℝ) / ((f i).den : ℝ) := by
    calc
      ((f i : ℚ) : ℝ) = ((Rat.divInt (f i).num ((f i).den : ℤ) : ℚ) : ℝ) :=
        congrArg (fun q : ℚ => (q : ℝ)) (Rat.num_divInt_den (f i)).symm
      _ = _ := by rw [Rat.cast_divInt, Int.cast_natCast]
  rw [denRatio]
  have hd : ((f i).den : ℝ) ≠ 0 := by exact_mod_cast (f i).den_nz
  field_simp

private noncomputable def unscaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (k : ℙ ℝ E) (q : E) : ℝ :=
  max 0 (⟪q,k.rep⟫^2 / ‖k.rep‖^2 - t * ‖q‖^2)

private theorem unscaled_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (k : ℙ ℝ E) : Continuous (unscaled t k) :=
  continuous_const.max ((((continuous_id.inner continuous_const).pow 2).div_const _).sub
    (continuous_const.mul (continuous_norm.pow 2)))

private theorem unscaled_gate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (k : ℙ ℝ E) (q : {x : E // x ≠ 0}) :
    unscaled t k q = ‖(q : E)‖^2 * gate t k q := by
  have hn := pow_pos (norm_pos_iff.mpr q.2) 2
  rw [gate, squaredCosine, unscaled, mul_max_of_nonneg _ _ hn.le, mul_zero]
  congr 1
  rw [mul_sub, div_mul_eq_div_div_swap, mul_comm _ ((_ / _) / _), div_mul_cancel₀ _ hn.ne',
    mul_comm t]

private theorem unscaled_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (k : ℙ ℝ E) (q : E) (s : ℝ) :
    unscaled t k (s • q) = s^2 * unscaled t k q := by
  rw [unscaled, unscaled, mul_max_of_nonneg _ _ (sq_nonneg s), mul_zero]
  congr 1
  rw [real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
  ring

private theorem dense_integer_queries {ι J : Type*} [Fintype ι] [Fintype J]
    (dim : 3 ≤ Module.rank ℝ (V ι)) (t : ℝ) (ht : 0 < t) (ht₁ : t < 1)
    (k : J → ℙ ℝ (V ι)) (hk : Function.Injective k) (c : J → ℝ)
    (h : ∀ (z : ι → ℤ) (hz : intQuery z ≠ 0), ∑ j, c j * gate t (k j) ⟨intQuery z, hz⟩ = 0) :
    ∀ j, c j = 0 := by
  let f (x : V ι) := ∑ j, c j * unscaled t (k j) x
  have hcont : Continuous f :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (unscaled_continuous t (k j)))
  have integer (z : ι → ℤ) : f (intQuery z) = 0 := by
    by_cases hz : intQuery z = 0
    · simp [f, hz, unscaled]
    have step (j : J) : c j * unscaled t (k j) (intQuery z) =
        ‖intQuery z‖^2 * (c j * gate t (k j) ⟨intQuery z, hz⟩) := by
      rw [unscaled_gate t (k j) ⟨intQuery z, hz⟩]
      ring
    simp only [f, step, ← Finset.mul_sum, h z hz, mul_zero]
  have rational (r : ι → ℚ) : f (ratQuery r) = 0 := by
    obtain ⟨s, hs, z, hz⟩ := clearDenominators r
    have he := integer z
    rw [hz] at he
    have step (j : J) : c j * unscaled t (k j) (s • ratQuery r) =
        s^2 * (c j * unscaled t (k j) (ratQuery r)) := by
      rw [unscaled_smul]
      ring
    simp only [f, step, ← Finset.mul_sum] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hs)
  have all : f = fun _ => 0 :=
    hcont.ext_on ratQuery_dense continuous_const (by rintro _ ⟨x, rfl⟩; exact rational x)
  apply Fintype.linearIndependent_iff.mp ((linearIndependent_gate dim t ht ht₁).comp k hk) c
  ext q
  have hz := congrFun all (q : V ι)
  have hn : ‖(q : V ι)‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr q.2)
  have step (j : J) : c j * unscaled t (k j) q =
      ‖(q : V ι)‖^2 * (c j * gate t (k j) q) := by
    rw [unscaled_gate]
    ring
  simp only [f, step, ← Finset.mul_sum] at hz
  simpa [Function.comp_def] using (mul_eq_zero.mp hz).resolve_left hn

private theorem gate_formula {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (k : E) (hk : k ≠ 0) (q : {x : E // x ≠ 0}) :
    gate t (Projectivization.mk ℝ k hk) q = max 0 (squaredCosine (q : E) k - t) := by
  obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep ℝ k hk
  have e : squaredCosine (q : E) ((s : ℝ) • k) = squaredCosine (q : E) k := by
    rw [squaredCosine, squaredCosine, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs]
    rw [show ‖(q : E)‖ ^ 2 * ((s : ℝ) ^ 2 * ‖k‖ ^ 2) =
      (s : ℝ) ^ 2 * (‖(q : E)‖ ^ 2 * ‖k‖ ^ 2) by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero _ s.ne_zero)
  rw [gate, ← hs]
  exact congrArg (fun a => max (0 : ℝ) (a - t)) e


/-- Nonzero integer vectors in four dimensions, used both as keys and as queries. -/
abbrev LatticePoint := {q : Fin 4 → ℤ // q ≠ 0}

/-- The embedded integer vector in four-dimensional Euclidean space. -/
def embed (q : LatticePoint) : EuclideanSpace ℝ (Fin 4) := intQuery q.val

private theorem embed_ne_zero (q : LatticePoint) : embed q ≠ 0 := by
  intro h
  apply q.property
  funext i
  have hi := congrArg (fun v : V (Fin 4) => v i) h
  change ((q.val i : ℤ) : ℝ) = 0 at hi
  exact_mod_cast hi

/-- The projective direction of an integer key. -/
def ray (q : LatticePoint) : ℙ ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Projectivization.mk ℝ (embed q) (embed_ne_zero q)

/-- Evaluate one of the two triples of keys at threshold one eighth. -/
def total (K : Bool × Fin 3 → LatticePoint) (b : Bool) (q : LatticePoint) : ℝ :=
  ∑ j, gate (1/8) (ray (K (b,j))) ⟨embed q, embed_ne_zero q⟩

/-- The two observed gate totals agree at the given query. -/
def Agrees (K : Bool × Fin 3 → LatticePoint) (q : LatticePoint) : Prop :=
  total K false q = total K true q

private def tails (p : Bool × Fin 3) : Fin 3 → ℤ :=
  let v : Fin 3 → Fin 3 → ℤ := ![![1,-1,0], ![0,1,-1], ![-1,0,1]]
  if p.1 then -v p.2 else v p.2

private theorem tails_injective : Function.Injective tails := by decide

private def keys (N : ℕ) (hN : 0 < N) (p : Bool × Fin 3) : LatticePoint :=
  ⟨![(N : ℤ), tails p 0, tails p 1, tails p 2], by
    intro h
    have he : (N : ℤ) = 0 := congrFun h 0
    omega⟩

private theorem ray_injective (N : ℕ) (hN : 0 < N) :
    Function.Injective (ray ∘ keys N hN) := by
  intro p p' he
  obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 he
  have h0 := congrArg (fun v : V (Fin 4) => v 0) hs
  change s * (N : ℝ) = (N : ℝ) at h0
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := mul_right_cancel₀ hN' (h0.trans (one_mul _).symm)
  subst s
  rw [one_smul] at hs
  apply tails_injective
  funext j
  have hj := congrArg (fun v : V (Fin 4) => v j.succ) hs
  fin_cases j <;> simpa [embed, intQuery, keys] using hj.symm

private def weight (q : LatticePoint) : ℝ :=
  (q.val 0 : ℝ)^2 + (q.val 1 : ℝ)^2 + (q.val 2 : ℝ)^2 + (q.val 3 : ℝ)^2

private theorem norm_weight (q : LatticePoint) : ‖embed q‖ ^ 2 = weight q := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [weight, embed, intQuery, Fin.sum_univ_succ]
  ring

private theorem weight_pos (q : LatticePoint) : 0 < weight q := by
  rw [← norm_weight q]
  exact pow_pos (norm_pos_iff.mpr (embed_ne_zero q)) _

private theorem key_weight (N : ℕ) (hN : 0 < N) (p : Bool × Fin 3) :
    weight (keys N hN p) = (N : ℝ)^2 + 2 := by
  obtain ⟨b, j⟩ := p
  cases b <;> fin_cases j <;> norm_num [weight, keys, tails] <;> ring

private def sign (b : Bool) : ℝ := if b then -1 else 1

private def shift (q : LatticePoint) (j : Fin 3) : ℝ :=
  ![(q.val 1 : ℝ) - q.val 2, (q.val 2 : ℝ) - q.val 3, (q.val 3 : ℝ) - q.val 1] j

private theorem inner_keys (q : LatticePoint) (N : ℕ) (hN : 0 < N)
    (p : Bool × Fin 3) :
    ⟪embed q, embed (keys N hN p)⟫ = (N : ℝ) * q.val 0 + sign p.1 * shift q p.2 := by
  obtain ⟨b, j⟩ := p
  rw [PiLp.inner_apply]
  cases b <;> fin_cases j <;>
    norm_num [embed, intQuery, keys, tails, sign, shift, Fin.sum_univ_succ] <;> ring

private def leading (q : LatticePoint) : ℝ := 8 * (q.val 0 : ℝ)^2 - weight q

private theorem leading_ne_zero (q : LatticePoint) : leading q ≠ 0 := by
  intro h
  have hR : 7 * (q.val 0 : ℝ)^2 =
      (q.val 1 : ℝ)^2 + (q.val 2 : ℝ)^2 + (q.val 3 : ℝ)^2 := by
    unfold leading weight at h
    linarith
  have hQ : 7 * (q.val 0 : ℚ)^2 =
      (q.val 1 : ℚ)^2 + (q.val 2 : ℚ)^2 + (q.val 3 : ℚ)^2 := by
    exact_mod_cast hR
  by_cases hzero : q.val 0 = 0
  · rw [hzero] at hR
    norm_num at hR
    have h1 : q.val 1 = 0 := by
      have hh : (q.val 1 : ℝ) = 0 := by nlinarith [sq_nonneg (q.val 2 : ℝ), sq_nonneg (q.val 3 : ℝ)]
      exact_mod_cast hh
    have h2 : q.val 2 = 0 := by
      have hh : (q.val 2 : ℝ) = 0 := by nlinarith [sq_nonneg (q.val 1 : ℝ), sq_nonneg (q.val 3 : ℝ)]
      exact_mod_cast hh
    have h3 : q.val 3 = 0 := by
      have hh : (q.val 3 : ℝ) = 0 := by nlinarith [sq_nonneg (q.val 1 : ℝ), sq_nonneg (q.val 2 : ℝ)]
      exact_mod_cast hh
    apply q.property
    funext i
    fin_cases i <;> assumption
  · have h0 : (q.val 0 : ℚ) ≠ 0 := by exact_mod_cast hzero
    have he : (q.val 1 / (q.val 0 : ℚ))^2 + (q.val 2 / (q.val 0 : ℚ))^2 +
        (q.val 3 / (q.val 0 : ℚ))^2 = (7 : ℚ) := by
      simp only [div_pow]
      field_simp
      linarith
    exact ((rational_ternary_iff 7).1 ⟨_, _, _, by simpa using he⟩) ⟨0, 0, by decide⟩

private def profile (q : LatticePoint) (p : Bool × Fin 3) (c : ℝ) : ℝ :=
  8 * ((q.val 0 : ℝ) + c * (sign p.1 * shift q p.2)) ^ 2 - weight q * (1 + 2*c^2)

private theorem profile_limit (q : LatticePoint) (p : Bool × Fin 3) :
    Tendsto (fun N : ℕ => profile q p (N : ℝ)⁻¹) atTop (𝓝 (leading q)) := by
  have hc : Continuous (profile q p) := by unfold profile; fun_prop
  have hzero : profile q p 0 = leading q := by simp [profile, leading]
  rw [← hzero]
  exact (hc.tendsto 0).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private def raw (q : LatticePoint) (N : ℕ) (p : Bool × Fin 3) : ℝ :=
  8 * ((N : ℝ) * q.val 0 + sign p.1 * shift q p.2)^2 -
    weight q * ((N : ℝ)^2 + 2)

private theorem raw_profile (q : LatticePoint) (N : ℕ) (hN : 0 < N) (p : Bool × Fin 3) :
    raw q N p = (N : ℝ)^2 * profile q p (N : ℝ)⁻¹ := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold raw profile
  field_simp

private theorem gate_raw (q : LatticePoint) (N : ℕ) (hN : 0 < N) (p : Bool × Fin 3) :
    gate (1/8) (ray (keys N hN p)) ⟨embed q, embed_ne_zero q⟩ =
      max 0 (raw q N p) / (8 * (weight q * ((N : ℝ)^2 + 2))) := by
  rw [ray, gate_formula, squaredCosine, norm_weight, norm_weight, key_weight, inner_keys]
  have hD : 0 < weight q * ((N : ℝ)^2 + 2) := mul_pos (weight_pos q) (by positivity)
  rw [← max_div_div_right (by positivity : 0 ≤ 8 * (weight q * ((N : ℝ)^2 + 2))), zero_div]
  congr 1
  unfold raw
  field_simp [(weight_pos q).ne', hD.ne']

private theorem sum_raw (q : LatticePoint) (N : ℕ) :
    ∑ j, raw q N (false,j) = ∑ j, raw q N (true,j) := by
  simp [raw, sign, shift, Fin.sum_univ_succ]
  ring

private theorem same_branch (q : LatticePoint) (N : ℕ) (hN : 0 < N)
    (h : (∀ p, raw q N p ≤ 0) ∨ (∀ p, 0 ≤ raw q N p)) : Agrees (keys N hN) q := by
  unfold Agrees total
  simp only [gate_raw]
  rcases h with h | h
  · simp [fun p => max_eq_left (h p)]
  · simp only [fun p => max_eq_right (h p), ← Finset.sum_div, sum_raw]

private theorem eventual_branch (q : LatticePoint) :
    ∀ᶠ N : ℕ in atTop, ∀ hN : 0 < N, Agrees (keys N hN) q := by
  rcases lt_or_gt_of_ne (leading_ne_zero q) with hn | hp
  · have h : ∀ᶠ N : ℕ in atTop, ∀ p : Bool × Fin 3, profile q p (N : ℝ)⁻¹ < 0 := by
      apply eventually_all.mpr
      intro p
      exact (profile_limit q p).eventually_lt tendsto_const_nhds hn
    filter_upwards [h] with N h hN
    apply same_branch q N hN (Or.inl ?_)
    intro p
    rw [raw_profile q N hN p]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h p).le
  · have h : ∀ᶠ N : ℕ in atTop, ∀ p : Bool × Fin 3, 0 < profile q p (N : ℝ)⁻¹ := by
      apply eventually_all.mpr
      intro p
      exact tendsto_const_nhds.eventually_lt (profile_limit q p) hp
    filter_upwards [h] with N h hN
    apply same_branch q N hN (Or.inr ?_)
    intro p
    rw [raw_profile q N hN p]
    exact mul_nonneg (sq_nonneg _) (h p).le

private theorem dimension : 3 ≤ Module.rank ℝ (V (Fin 4)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

private theorem integer_separates (K : Bool × Fin 3 → LatticePoint)
    (hk : Function.Injective (ray ∘ K)) : ∃ q, ¬ Agrees K q := by
  by_contra! h
  let c : Bool × Fin 3 → ℝ := fun p => sign p.1
  have hc : ∀ p, c p = 0 := dense_integer_queries dimension (1/8) (by norm_num) (by norm_num)
    (ray ∘ K) hk c (by
      intro z hz
      have hn : z ≠ 0 := by rintro rfl; exact hz (by ext i; simp [intQuery])
      let q : LatticePoint := ⟨z, hn⟩
      have he := h q
      unfold Agrees total at he
      rw [Fintype.sum_prod_type]
      simpa [c, sign, Finset.sum_neg_distrib, embed, sub_eq_add_neg, add_comm] using sub_eq_zero.mpr he)
  have hfail := hc (false, 0)
  norm_num [c, sign] at hfail

/-- Fixed finite integer queries at threshold one eighth cannot distinguish all triples,
even among pairs of triples with six distinct directions and arbitrarily large common length. -/
theorem fixed_queries_collide (S : Finset LatticePoint) (H : ℕ) :
    ∃ K : Bool × Fin 3 → LatticePoint,
      Function.Injective (ray ∘ K) ∧
      (∃ L : ℝ, (H : ℝ) < L ∧ ∀ p, ‖embed (K p)‖ ^ 2 = L) ∧
      (∀ q ∈ S, Agrees K q) ∧ ∃ q, ¬ Agrees K q := by
  classical
  have he : ∀ᶠ N : ℕ in atTop, ∀ q ∈ S, ∀ hN : 0 < N, Agrees (keys N hN) q :=
    (eventually_all_finset S).2 (fun q _ => eventual_branch q)
  obtain ⟨N, hN, hs⟩ := ((eventually_gt_atTop H).and he).exists
  have hp : 0 < N := Nat.zero_le H |>.trans_lt hN
  have hk := ray_injective N hp
  refine ⟨keys N hp, hk, ⟨(N : ℝ)^2 + 2, ?_, fun p => ?_⟩,
    fun q hq => hs q hq hp, integer_separates _ hk⟩
  · have hn : (H : ℝ) < N := by exact_mod_cast hN
    have hp' : (1 : ℝ) ≤ N := by exact_mod_cast hp
    have := mul_nonneg (show 0 ≤ (N : ℝ) - 1 by linarith) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    nlinarith
  · rw [norm_weight, key_weight]

end

end D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision
