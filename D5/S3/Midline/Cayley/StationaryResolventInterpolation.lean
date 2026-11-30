/- GID: D5/S3/Midline/Cayley/StationaryResolventInterpolation
   generality: G
   mirror-B: D5/B/S3/Midline/Cayley/StationaryResolventInterpolation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bracket perturbations give positive spectral twins with exact resolvent matches. -/

module

public import D5.S3.Midline.Cayley.ResolventTraceZeroCount
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Tactic.Positivity

/-!
# Stationary interpolation for resolvent sampling

A finite set in an open half-line determines a unique monic polynomial of
that degree whose ratio with a derivative-positive denominator is stationary
exactly at those points.
-/

@[expose] public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

noncomputable section

namespace D5.S3.Midline.Cayley.StationaryResolventInterpolation

open ResolventTraceZeroCount

private theorem derivative_taylor (P : ℝ[X]) (b : ℝ) :
    (taylor b P).derivative = taylor b P.derivative := by
  simp [taylor_apply, derivative_comp]

private theorem iterate_derivative_taylor (P : ℝ[X]) (b : ℝ) (k : ℕ) :
    (Polynomial.derivative^[k]) (taylor b P) =
      taylor b ((Polynomial.derivative^[k]) P) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, derivative_taylor,
      Function.iterate_succ_apply']

private theorem stationary_card_le_on (H P : ℝ[X]) (b : ℝ) (s : Finset ℝ)
    (hH : H ≠ 0)
    (hP : ∀ k ≤ H.natDegree + 1, ∀ x : ℝ, b < x →
      0 < ((Polynomial.derivative^[k]) P).eval x)
    (hs : ∀ x ∈ s, b < x)
    (hz : ∀ x ∈ s, (H.derivative * P - H * P.derivative).eval x = 0) :
    s.card ≤ H.natDegree := by
  classical
  let shift : ℝ ↪ ℝ := ⟨fun x => x - b, by
    intro x y h
    change x - b = y - b at h
    linarith⟩
  have hpositive : ∀ k ≤ (taylor b H).natDegree + 1, ∀ x : ℝ, 0 < x →
      0 < ((Polynomial.derivative^[k]) (taylor b P)).eval x := by
    intro k hk x hx
    rw [iterate_derivative_taylor, taylor_eval]
    exact hP k (by simpa using hk) (x + b) (by linarith)
  have hs' : ∀ x ∈ s.map shift, 0 < x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change 0 < y - b
    linarith [hs y hy]
  have hz' : ∀ x ∈ s.map shift,
      ((taylor b H).derivative * taylor b P -
        taylor b H * (taylor b P).derivative).eval x = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change ((taylor b H).derivative * taylor b P -
      taylor b H * (taylor b P).derivative).eval (y - b) = 0
    simpa only [derivative_taylor, ← taylor_mul, ← map_sub, taylor_eval,
      sub_add_cancel] using hz y hy
  simpa using stationary_card_le (taylor b H) (taylor b P) (s.map shift)
    (by simpa using hH) hpositive hs' hz'

private def samplingMap (P : ℝ[X]) (s : Finset ℝ) (m : ℕ) :
    degreeLT ℝ m →ₗ[ℝ] (s → ℝ) where
  toFun H x := ((H : ℝ[X]).derivative * P - (H : ℝ[X]) * P.derivative).eval x
  map_add' H K := by
    funext x
    simp only [Submodule.coe_add, derivative_add, add_mul, eval_sub, eval_add, eval_mul,
      Pi.add_apply]
    ring
  map_smul' c H := by
    funext x
    simp only [Submodule.coe_smul, derivative_smul, smul_mul_assoc, eval_sub,
      eval_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem sampling_injective (P : ℝ[X]) (b : ℝ) (s : Finset ℝ)
    (hP : ∀ k ≤ s.card, ∀ x : ℝ, b < x →
      0 < ((Polynomial.derivative^[k]) P).eval x)
    (hs : ∀ x ∈ s, b < x) :
    Function.Injective (samplingMap P s s.card) := by
  classical
  intro u v huv
  apply Subtype.ext
  by_contra hne
  have hq : (u : ℝ[X]) - (v : ℝ[X]) ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : ((u : ℝ[X]) - (v : ℝ[X])).natDegree < s.card := by
    apply (natDegree_lt_iff_degree_lt hq).mpr
    exact mem_degreeLT.mp (show (u : ℝ[X]) - (v : ℝ[X]) ∈ degreeLT ℝ s.card from
      (degreeLT ℝ s.card).sub_mem u.property v.property)
  have hzero : ∀ x ∈ s,
      (((u : ℝ[X]) - (v : ℝ[X])).derivative * P -
        ((u : ℝ[X]) - (v : ℝ[X])) * P.derivative).eval x = 0 := by
    intro x hx
    have hh := congrFun huv ⟨x, hx⟩
    change ((u : ℝ[X]).derivative * P - (u : ℝ[X]) * P.derivative).eval x =
      ((v : ℝ[X]).derivative * P - (v : ℝ[X]) * P.derivative).eval x at hh
    simp only [derivative_sub, sub_mul, eval_sub, eval_mul] at *
    linarith
  have hc := stationary_card_le_on _ P b s hq
    (fun k hk x hx => hP k (by omega) x hx) hs hzero
  omega

/-- Prescribed nodes in an open half-line determine a unique monic polynomial
of their cardinality whose stationary-ratio zero set on that half-line is
exactly the prescribed set. The empty node set gives the constant polynomial
one. Choosing a negative left endpoint includes the inverse-trace parameter
zero in the conclusion. -/
theorem exists_unique_monic_stationary_interpolant (P : ℝ[X]) (b : ℝ) (s : Finset ℝ)
    (hP : ∀ k ≤ s.card + 1, ∀ x : ℝ, b < x →
      0 < ((Polynomial.derivative^[k]) P).eval x)
    (hs : ∀ x ∈ s, b < x) :
    ∃! H : ℝ[X], H.Monic ∧ H.natDegree = s.card ∧
      ∀ x : ℝ, b < x →
        ((H.derivative * P - H * P.derivative).eval x = 0 ↔ x ∈ s) := by
  classical
  have hdim : Module.finrank ℝ (degreeLT ℝ s.card) = Module.finrank ℝ (s → ℝ) := by
    rw [Module.finrank_eq_card_basis (degreeLT.basis ℝ s.card),
      Module.finrank_fintype_fun_eq_card]
    simp
  have hsurj : Function.Surjective (samplingMap P s s.card) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (sampling_injective P b s (fun k hk x hx => hP k (by omega) x hx) hs)
  obtain ⟨q, hq⟩ := hsurj (fun x =>
    -(((X : ℝ[X]) ^ s.card).derivative * P - X ^ s.card * P.derivative).eval x)
  let H : ℝ[X] := X ^ s.card + (q : ℝ[X])
  have hmonic : H.Monic := monic_X_pow_add (mem_degreeLT.mp q.property)
  have hdegree : H.natDegree = s.card := by
    dsimp [H]
    rw [natDegree_add_eq_left_of_degree_lt]
    · simp
    · simpa using mem_degreeLT.mp q.property
  have hzero : ∀ x ∈ s, (H.derivative * P - H * P.derivative).eval x = 0 := by
    intro x hx
    have hh := congrFun hq ⟨x, hx⟩
    change ((q : ℝ[X]).derivative * P - (q : ℝ[X]) * P.derivative).eval x = _ at hh
    dsimp [H]
    simp only [derivative_add, add_mul, eval_sub, eval_add, eval_mul] at *
    linarith
  have hexact : ∀ x : ℝ, b < x →
      ((H.derivative * P - H * P.derivative).eval x = 0 ↔ x ∈ s) := by
    intro x hx
    refine ⟨fun hz => ?_, hzero x⟩
    by_contra hnot
    have hc := stationary_card_le_on H P b (insert x s) hmonic.ne_zero
      (by simpa [hdegree] using hP)
      (by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · exact hs y hy)
      (by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hz
        · exact hzero y hy)
    rw [Finset.card_insert_of_notMem hnot, hdegree] at hc
    omega
  refine ⟨H, ⟨hmonic, hdegree, hexact⟩, ?_⟩
  intro K hK
  by_contra hne
  have hdiff : K - H ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (K - H).natDegree < s.card := by
    apply (natDegree_lt_iff_degree_lt hdiff).mpr
    have hd : K.degree = H.degree := by
      rw [degree_eq_natDegree hK.1.ne_zero, degree_eq_natDegree hmonic.ne_zero,
        hK.2.1, hdegree]
    have hlt := K.degree_sub_lt_left hd hK.1.ne_zero
      (hK.1.leadingCoeff.trans hmonic.leadingCoeff.symm)
    simpa [degree_eq_natDegree hK.1.ne_zero, hK.2.1] using hlt
  have hz : ∀ x ∈ s, ((K - H).derivative * P - (K - H) * P.derivative).eval x = 0 := by
    intro x hx
    have hk := (hK.2.2 x (hs x hx)).mpr hx
    have hh := hzero x hx
    simp only [derivative_sub, sub_mul, eval_sub, eval_mul] at *
    linarith
  have hc := stationary_card_le_on (K - H) P b s hdiff
    (fun k hk x hx => hP k (by omega) x hx) hs hz
  omega


private theorem positive_derivatives_of_brackets (P : ℝ[X]) (n : ℕ)
    (u v : Fin n → ℝ) (hmonic : P.Monic) (hdegree : P.natDegree = n)
    (hn : 0 < n) (huv : ∀ j, u j < v j) (hv : ∀ j, v j ≤ 0)
    (hsep : ∀ i j, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j)))
    (hsign : ∀ j, P.eval (u j) * P.eval (v j) < 0) :
    ∃ b : ℝ, b < 0 ∧ ∀ k ≤ n, ∀ x : ℝ, b < x →
      0 < ((Polynomial.derivative^[k]) P).eval x := by
  classical
  have hroot (j : Fin n) : ∃ r : ℝ, r ∈ Set.Ioo (u j) (v j) ∧ P.eval r = 0 := by
    rcases mul_neg_iff.mp (hsign j) with hh | hh
    · exact intermediate_value_Ioo' (huv j).le P.continuous.continuousOn ⟨hh.2, hh.1⟩
    · exact intermediate_value_Ioo (huv j).le P.continuous.continuousOn hh
  choose r hr hrzero using hroot
  have hrinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hsep i j hne) (hr i) (by simpa [hij] using hr j)
  let S : Finset ℝ := Finset.univ.image r
  have hScard : S.card = n := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hrinj]
    simp
  have hSne : S.Nonempty := ⟨r ⟨0, hn⟩, Finset.mem_image.mpr
    ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩
  have hroots : P.roots = S.val := roots_eq_of_natDegree_le_card_of_ne_zero
    (by intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hrzero j)
    (by simp only [hdegree, hScard, le_refl]) hmonic.ne_zero
  have hfactor : P = ∏ a ∈ S, (X - C a) := by
    have hh := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic
      (by rw [hroots]; simp [hScard, hdegree])
    rw [hroots, Finset.prod_map_val] at hh
    exact hh.symm
  have hb : S.max' hSne < 0 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
    rw [← hj]
    exact (hr j).2.trans_le (hv j)
  refine ⟨S.max' hSne, hb, ?_⟩
  intro k hk x hx
  rw [hfactor, iterate_derivative_prod_X_sub_C (by simpa [hScard] using hk)]
  simp only [eval_mul, eval_natCast, eval_finsetSum, eval_prod]
  apply mul_pos
  · exact_mod_cast Nat.factorial_pos k
  · apply Finset.sum_pos
    · intro T hT
      apply Finset.prod_pos
      intro a ha
      have haS : a ∈ S := (Finset.mem_powersetCard.mp hT).1 ha
      simp only [eval_sub, eval_X, eval_C]
      exact sub_pos.mpr ((Finset.le_max' S a haS).trans_lt hx)
    · exact Finset.powersetCard_nonempty.mpr (Nat.sub_le _ _)

/-- Negative disjoint sign-changing brackets certify a positive simple
spectral twin with the same trace coefficient and exactly the prescribed
nonnegative logarithmic-derivative readings. -/
theorem exists_positive_spectral_twin (P : ℝ[X]) (n : ℕ) (s : Finset ℝ)
    (u v : Fin n → ℝ) (hmonic : P.Monic) (hdegree : P.natDegree = n)
    (hcard : s.card + 2 ≤ n)
    (hs : ∀ x ∈ s, 0 < x) (huv : ∀ j, u j < v j) (hv : ∀ j, v j ≤ 0)
    (hsep : ∀ i j, i ≠ j → Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j)))
    (hsign : ∀ j, P.eval (u j) * P.eval (v j) < 0) :
    ∃ (Q : ℝ[X]) (mu : Fin n → ℝ),
      Q.Monic ∧ Q.natDegree = n ∧ Q ≠ P ∧
      Q.coeff (n - 1) = P.coeff (n - 1) ∧
      (∀ j, 0 < mu j ∧ -v j < mu j ∧ mu j < -u j) ∧
      Function.Injective mu ∧ Q = ∏ j, (X + C (mu j)) ∧
      ∀ x : ℝ, 0 ≤ x →
        (Q.derivative.eval x / Q.eval x = P.derivative.eval x / P.eval x ↔ x ∈ s) := by
  classical
  obtain ⟨b, hb, hPfull⟩ := positive_derivatives_of_brackets P n u v hmonic hdegree
    (by omega) huv hv hsep hsign
  have hP : ∀ k ≤ s.card + 1, ∀ x : ℝ, b < x →
      0 < ((Polynomial.derivative^[k]) P).eval x :=
    fun k hk x hx => hPfull k (by omega) x hx
  obtain ⟨H, hH, _⟩ := exists_unique_monic_stationary_interpolant P b s hP
    (fun x hx => hb.trans (hs x hx))
  let B : Finset ℝ := Finset.univ.image u ∪ Finset.univ.image v
  have hBu (j : Fin n) : u j ∈ B :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hBv (j : Fin n) : v j ∈ B :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hB : B.Nonempty := ⟨u ⟨0, by omega⟩, hBu _⟩
  have hBne : ∀ x ∈ B, P.eval x ≠ 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (mul_ne_zero_iff.mp (ne_of_lt (hsign j))).1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (mul_ne_zero_iff.mp (ne_of_lt (hsign j))).2
  let radius (x : ℝ) := |P.eval x| / (1 + |H.eval x|)
  let delta := B.inf' hB radius
  have hdelta : 0 < delta := by
    apply (Finset.lt_inf'_iff hB).mpr
    intro x hx
    exact div_pos (abs_pos.mpr (hBne x hx)) (by positivity)
  let e := delta / 2
  have he : 0 < e := by dsimp [e]; linarith
  have hedelta : e < delta := by dsimp [e]; linarith
  have hestimate : ∀ x ∈ B, |e * H.eval x| < |P.eval x| := by
    intro x hx
    have her : e < radius x := hedelta.trans_le (Finset.inf'_le (f := radius) hx)
    have hden : 0 < 1 + |H.eval x| := by positivity
    have hm := (lt_div_iff₀ hden).mp her
    rw [abs_mul, abs_of_pos he]
    nlinarith
  let Q : ℝ[X] := P + C e * H
  have hsmall : (C e * H).degree < P.degree := by
    rw [degree_C_mul (ne_of_gt he), degree_eq_natDegree hH.1.ne_zero,
      degree_eq_natDegree hmonic.ne_zero, hH.2.1, hdegree]
    exact_mod_cast (show s.card < n by omega)
  have hQmonic : Q.Monic := hmonic.add_of_left hsmall
  have hQdegree : Q.natDegree = n := by
    dsimp [Q]
    rw [natDegree_add_eq_left_of_degree_lt hsmall, hdegree]
  have htrace : Q.coeff (n - 1) = P.coeff (n - 1) := by
    have hz : H.coeff (n - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hH.2.1]; omega)
    simp [Q, coeff_add, coeff_C_mul, hz]
  have hpos (x : ℝ) (hx : x ∈ B) (hp : 0 < P.eval x) : 0 < Q.eval x := by
    have hh := (abs_lt.mp (hestimate x hx)).1
    rw [abs_of_pos hp] at hh
    simp only [Q, eval_add, eval_mul, eval_C]
    linarith
  have hneg (x : ℝ) (hx : x ∈ B) (hp : P.eval x < 0) : Q.eval x < 0 := by
    have hh := (abs_lt.mp (hestimate x hx)).2
    rw [abs_of_neg hp] at hh
    simp only [Q, eval_add, eval_mul, eval_C]
    linarith
  have hroot (j : Fin n) : ∃ r : ℝ, r ∈ Set.Ioo (u j) (v j) ∧ Q.eval r = 0 := by
    rcases mul_neg_iff.mp (hsign j) with hh | hh
    · exact intermediate_value_Ioo' (huv j).le Q.continuous.continuousOn
        ⟨hneg _ (hBv j) hh.2, hpos _ (hBu j) hh.1⟩
    · exact intermediate_value_Ioo (huv j).le Q.continuous.continuousOn
        ⟨hneg _ (hBu j) hh.1, hpos _ (hBv j) hh.2⟩
  choose r hr hrzero using hroot
  have hrinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.mp (hsep i j hne) (hr i) (by simpa [hij] using hr j)
  let S : Finset ℝ := Finset.univ.image r
  have hScard : S.card = n := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hrinj]
    simp
  have hroots : Q.roots = S.val := roots_eq_of_natDegree_le_card_of_ne_zero
    (by intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hrzero j)
    (by simp only [hQdegree, hScard, le_refl]) hQmonic.ne_zero
  have hprod : (∏ j : Fin n, (X - C (r j))) = Q := by
    have hh := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQmonic
      (by rw [hroots]; simp [hScard, hQdegree])
    rw [hroots] at hh
    rw [Finset.prod_map_val] at hh
    simpa only [S, Finset.prod_image hrinj.injOn] using hh
  let mu : Fin n → ℝ := fun j => -r j
  have hmu : ∀ j, 0 < mu j ∧ -v j < mu j ∧ mu j < -u j := by
    intro j
    have hh := hr j
    have hh' := hv j
    dsimp [mu]
    exact ⟨by linarith [hh.2], by linarith [hh.2], by linarith [hh.1]⟩
  have hmuinj : Function.Injective mu := by
    intro i j hij
    exact hrinj (neg_injective hij)
  have hfactor : Q = ∏ j, (X + C (mu j)) := by
    simpa [mu, sub_eq_add_neg] using hprod.symm
  have hQpos (x : ℝ) (hx : 0 ≤ x) : 0 < Q.eval x := by
    rw [hfactor, eval_prod]
    apply Finset.prod_pos
    intro j _
    simp only [eval_add, eval_X, eval_C]
    linarith [(hmu j).1]
  have hmatch : ∀ x : ℝ, 0 ≤ x →
      (Q.derivative.eval x / Q.eval x = P.derivative.eval x / P.eval x ↔ x ∈ s) := by
    intro x hx
    have hpx : 0 < P.eval x := by
      simpa using hP 0 (by omega) x (by linarith)
    have hw := hH.2.2 x (by linarith : b < x)
    have hid : Q.derivative.eval x * P.eval x - P.derivative.eval x * Q.eval x =
        e * (H.derivative * P - H * P.derivative).eval x := by
      simp only [Q, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, eval_sub]
      ring
    constructor
    · intro hread
      have hc := (div_eq_div_iff (ne_of_gt (hQpos x hx)) (ne_of_gt hpx)).mp hread
      have hz : e * (H.derivative * P - H * P.derivative).eval x = 0 := by
        rw [← hid, hc, sub_self]
      exact hw.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt he))
    · intro hxs
      apply (div_eq_div_iff (ne_of_gt (hQpos x hx)) (ne_of_gt hpx)).mpr
      have hz := hw.mpr hxs
      rw [hz, mul_zero] at hid
      exact sub_eq_zero.mp hid
  have hne : Q ≠ P := by
    intro heq
    have hmem : (0 : ℝ) ∈ s := (hmatch 0 le_rfl).mp (by rw [heq])
    exact (lt_irrefl (0 : ℝ)) (hs 0 hmem)
  exact ⟨Q, mu, hQmonic, hQdegree, hne, htrace, hmu, hmuinj, hfactor, hmatch⟩

end D5.S3.Midline.Cayley.StationaryResolventInterpolation
