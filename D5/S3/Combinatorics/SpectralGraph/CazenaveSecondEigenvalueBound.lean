/- GID: D5/S3/Combinatorics/SpectralGraph/CazenaveSecondEigenvalueBound
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CazenaveSecondEigenvalueBound
   mirror-E: none(waiver:noncomputational)
   anchors: []
   utility: none
   digest: The square of the second Laplacian eigenvalue bounds four times the second adjacency eigenvalue plus one. -/

import D5.S3.Combinatorics.SpectralGraph.CazenaveRandicSpectralBound
import D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio

namespace D5.S3.Combinatorics.SpectralGraph.CazenaveSecondEigenvalueBound

open Matrix Finset
open scoped InnerProductSpace
open CazenaveRandicSpectralBound (adjEig)
open LinWangCaiBroomSpectralRatio (lapEig rayleigh_ge_of_support)

noncomputable section
set_option maxHeartbeats 1000000

private theorem second_ge_of_plane {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hA : A.IsHermitian)
    (f : (ℝ × ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ)) (hf : Function.Injective f) (c : ℝ)
    (hq : ∀ p, c * (f p ⬝ᵥ f p) ≤ f p ⬝ᵥ (A *ᵥ f p)) :
    c ≤ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (n + 2)).symm 1) := by
  let B := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  let g : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p => B.repr (WithLp.toLp 2 (f p)) 0
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  let u : ℝ × ℝ := (1, 0)
  let v : ℝ × ℝ := (0, 1)
  obtain ⟨p, hp, hz⟩ : ∃ p : ℝ × ℝ, p ≠ 0 ∧ g p = 0 := by
    by_cases hv : g v = 0
    · exact ⟨v, by simp [v], hv⟩
    · refine ⟨g v • u - g u • v, ?_, ?_⟩
      · intro h
        apply hv
        simpa [u, v] using congrArg Prod.fst h
      · simp only [map_sub, map_smul, smul_eq_mul]; ring
  have hfp : f p ≠ 0 := fun h => hp (hf (h.trans f.map_zero.symm))
  by_contra! hc
  let y := WithLp.toLp 2 (f p)
  have hy : y ≠ 0 := (WithLp.toLp_eq_zero 2).ne.mpr hfp
  have htop : B.repr y 0 = 0 := hz
  obtain ⟨j, hj⟩ : ∃ j, B.repr y j ≠ 0 := by
    by_contra! h
    apply hy
    apply B.repr.injective
    ext i
    simpa using h i
  let k := Fin.cast (Fintype.card_fin (n + 2)).symm (1 : Fin (n + 2))
  have hgap (i) (hi : i ≠ 0) : 0 < c - hA.eigenvalues₀ i := by
    have hki : k ≤ i := by
      change 1 ≤ i.val
      have := Fin.val_ne_zero_iff.mpr hi
      omega
    exact sub_pos.mpr ((hA.eigenvalues₀_antitone hki).trans_lt hc)
  -- In the eigenbasis, the shifted quadratic form is strictly positive on this vector.
  have hpositive : 0 < ∑ i, (c - hA.eigenvalues₀ i) * (B.repr y i)^2 := by
    apply sum_pos'
    · intro i _
      by_cases hi : i = 0
      · simp [hi, htop]
      · exact mul_nonneg (hgap i hi).le (sq_nonneg _)
    · exact ⟨j, mem_univ j, mul_pos (hgap j (fun he => hj (he ▸ htop)))
        (sq_pos_of_ne_zero hj)⟩
  have hform : inner ℝ (c • y - A.toEuclideanLin y) y =
      ∑ i, (c - hA.eigenvalues₀ i) * (B.repr y i)^2 := by
    rw [← B.repr.inner_map_map, PiLp.inner_apply]
    apply sum_congr rfl
    intro i _
    rw [map_sub, map_smul, RCLike.inner_apply]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RCLike.conj_to_real, B,
      Matrix.IsHermitian.eigenvalues₀, LinearMap.IsSymmetric.eigenvectorBasis_apply_self_apply,
      RCLike.ofReal_real_eq_id, id_eq]
    ring
  rw [← hform, inner_sub_left, real_inner_smul_left] at hpositive
  exact (not_lt_of_ge (hq p)) (by
    simpa only [y, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, star_trivial, dotProduct_comm] using (sub_pos.mp hpositive))

private theorem second_le_of_functional {n : ℕ}
    {A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ} (hA : A.IsHermitian)
    (f : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ) (c : ℝ)
    (hq : ∀ x, f x = 0 → x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x)) :
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (n + 2)).symm 1) ≤ c := by
  let B := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  let i₁ : Fin (Fintype.card (Fin (n + 2))) := Fin.cast (Fintype.card_fin _).symm 1
  let d₀ := f (WithLp.ofLp (B 0))
  let d₁ := f (WithLp.ofLp (B i₁))
  have hi : (0 : Fin (Fintype.card (Fin (n + 2)))) < i₁ := by
    simp [Fin.lt_def, i₁]
  obtain ⟨a, b, hab, hd⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a*d₀ + b*d₁ = 0 := by
    by_cases h : d₁ = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp [h]⟩
    · exact ⟨d₁, -d₀, Or.inl h, by ring⟩
  let y := a • B 0 + b • B i₁
  let x := WithLp.ofLp y
  have hy (i) : B.repr y i = a * (if 0 = i then 1 else 0) + b * (if i₁ = i then 1 else 0) := by
    simp [y, eq_comm]
  have hx : x ≠ 0 := by
    intro hx
    have he := (WithLp.ofLp_eq_zero 2).mp hx
    have h0 := hy 0
    have h1 := hy i₁
    rw [he] at h0 h1
    simp [ne_of_lt hi, ne_of_gt hi] at h0 h1
    exact hab.elim (fun ha => ha h0.symm) (fun hb => hb h1.symm)
  have hsupport (i) (hlt : i₁ < i) : B.repr (WithLp.toLp 2 x) i = 0 := by
    simp [x, hy, ne_of_lt hlt, ne_of_lt (hi.trans hlt)]
  have hfx : f x = 0 := by
    simpa [x, y, d₀, d₁] using hd
  have hp : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hx
  exact (mul_le_mul_iff_left₀ hp).mp
    ((rayleigh_ge_of_support hA i₁ x hsupport).trans (hq x hfx))

private def swapEmbedding {V : Type*} : (V × V) ↪ (V × V) :=
  (Equiv.prodComm V V).toEmbedding

private def edgeSq {V : Type*} (x : V → ℝ) (e : V × V) : ℝ := (x e.1 - x e.2)^2

private theorem edgeSq_swap {V : Type*} (x : V → ℝ) (e : V × V) :
    edgeSq x (swapEmbedding e) = edgeSq x e := by
  change (x e.2 - x e.1)^2 = (x e.1 - x e.2)^2
  ring

private theorem edge_energy_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (V × V))
    (hS : ∀ e ∈ S, G.Adj e.1 e.2) (hdis : Disjoint S (S.map swapEmbedding))
    (x : V → ℝ) :
    ∑ e ∈ S, edgeSq x e ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  let F (e : V × V) : ℝ := if G.Adj e.1 e.2 then edgeSq x e else 0
  have hsym (e) : F (swapEmbedding e) = F e := by
    change (if G.Adj e.2 e.1 then _ else _) = (if G.Adj e.1 e.2 then _ else _)
    simp only [G.adj_comm e.2 e.1, edgeSq_swap]
  have hsum : ∑ e ∈ S ∪ S.map swapEmbedding, F e = 2 * ∑ e ∈ S, edgeSq x e := by
    rw [sum_union hdis, sum_map]
    simp_rw [hsym]
    have h : ∑ e ∈ S, F e = ∑ e ∈ S, edgeSq x e :=
      sum_congr rfl fun e he => by simp [F, hS e he]
    rw [h]
    ring
  have hle := sum_le_sum_of_subset_of_nonneg
    (show S ∪ S.map swapEmbedding ⊆ univ from subset_univ _)
    (fun e _ _ => show 0 ≤ F e by dsimp [F, edgeSq]; split <;> positivity)
  rw [hsum] at hle
  rw [← Matrix.toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ]
  rw [← Fintype.sum_prod_type' (fun i j => if G.Adj i j then (x i - x j)^2 else 0)]
  change _ ≤ (∑ e, F e) / 2
  linarith

private theorem crossing {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (S : Set V) (x y : V) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  by_contra! h
  have propagate {u v : V} (w : G.Walk u v) (hu : u ∈ S) : v ∈ S := by
    induction w with
    | nil => exact hu
    | @cons u v _ huv _ ih =>
      exact ih (by by_contra hv; exact h u hu v hv huv)
  obtain ⟨w⟩ := hG.preconnected x y
  exact hy (propagate w hx)

private theorem eigen_zero_propagates {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (x : V → ℝ) (t : ℝ) (he : G.adjMatrix ℝ *ᵥ x = t • x)
    (hn : ∀ v, 0 ≤ x v) (hx : x ≠ 0) : ∀ v, 0 < x v := by
  intro v
  by_contra! hv
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
  obtain ⟨i, hi, j, hj, hij⟩ := crossing G hG {i | x i = 0} v w
    (le_antisymm hv (hn v)) hw
  have hei := congrFun he i
  rw [SimpleGraph.adjMatrix_mulVec_apply] at hei
  change x i = 0 at hi
  change x j ≠ 0 at hj
  change ∑ j ∈ G.neighborFinset i, x j = t * x i at hei
  rw [hi, mul_zero, sum_eq_zero_iff_of_nonneg (fun k _ => hn k)] at hei
  exact hj (hei j ((G.mem_neighborFinset i j).mpr hij))

private theorem signed_eigenvector {n : ℕ}
    (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ x : Fin (n + 2) → ℝ, ∃ t : ℝ, adjEig G 1 ≤ t ∧
      G.adjMatrix ℝ *ᵥ x = t • x ∧ (∃ u, 0 < x u) ∧ (∃ v, x v < 0) := by
  let hA := G.isHermitian_adjMatrix ℝ
  let B := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  let i : Fin (Fintype.card (Fin (n + 2))) := Fin.cast (Fintype.card_fin _).symm 1
  let x : Fin (Fintype.card (Fin (n + 2))) → Fin (n + 2) → ℝ := fun k => WithLp.ofLp (B k)
  have eh (k) : G.adjMatrix ℝ *ᵥ x k = hA.eigenvalues₀ k • x k := by
    simpa only [x, B, Matrix.IsHermitian.eigenvalues₀, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, RCLike.ofReal_real_eq_id, id_eq] using congrArg (WithLp.ofLp) (
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace k)
  by_cases hpos : ∃ u, 0 < x i u
  · by_cases hneg : ∃ v, x i v < 0
    · exact ⟨x i, adjEig G 1, le_rfl, eh i, hpos, hneg⟩
    · have hn : ∀ v, 0 ≤ x i v := by simpa using hneg
      have hx : x i ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i)
      have hp := eigen_zero_propagates G hG (x i) _ (eh i) hn hx
      have h0 : x 0 ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero 0)
      have hi : (0 : Fin (Fintype.card (Fin (n + 2)))) ≠ i := by
        intro h
        have := congrArg Fin.val h
        contradiction
      have ho : ∑ v, x i v * x 0 v = 0 := by
        simpa [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
          (B.orthonormal.inner_eq_zero hi : inner ℝ (B 0) (B i) = 0)
      have hboth (y : Fin (n + 2) → ℝ) (hy : y ≠ 0)
          (hh : ∑ v, x i v * y v = 0) : ∃ v, y v < 0 := by
        by_contra! h
        apply hy
        funext v
        have hv := (sum_eq_zero_iff_of_nonneg (fun v _ => mul_nonneg (hp v).le (h v))).mp hh
          v (mem_univ v)
        exact (mul_eq_zero.mp hv).resolve_left (hp v).ne'
      have hn' := hboth (x 0) h0 ho
      have hp' := hboth (-x 0) (neg_ne_zero.mpr h0) (by
        simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, ho, neg_zero])
      exact ⟨x 0, hA.eigenvalues₀ 0, hA.eigenvalues₀_antitone (Fin.zero_le i), eh 0,
        by simpa using hp', hn'⟩
  · have hnp : ∀ v, x i v ≤ 0 := by simpa using hpos
    let y := -x i
    have hy : y ≠ 0 := neg_ne_zero.mpr
      ((WithLp.ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero i))
    have hey : G.adjMatrix ℝ *ᵥ y = adjEig G 1 • y := by
      change G.adjMatrix ℝ *ᵥ (-x i) = hA.eigenvalues₀ i • (-x i)
      rw [mulVec_neg, eh, smul_neg]
    have hp := eigen_zero_propagates G hG y _ hey (fun v => neg_nonneg.mpr (hnp v)) hy
    have h0 : x 0 ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (B.orthonormal.ne_zero 0)
    have hi : (0 : Fin (Fintype.card (Fin (n + 2)))) ≠ i := by
      intro h
      have := congrArg Fin.val h
      contradiction
    have ho : ∑ v, y v * x 0 v = 0 := by
      have hz : ∑ v, x i v * x 0 v = 0 := by
        simpa [x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
          (B.orthonormal.inner_eq_zero hi : inner ℝ (B 0) (B i) = 0)
      simp [y, neg_mul, sum_neg_distrib, hz]
    have hboth (z : Fin (n + 2) → ℝ) (hz : z ≠ 0)
        (hh : ∑ v, y v * z v = 0) : ∃ v, z v < 0 := by
      by_contra! h
      apply hz
      funext v
      have hv := (sum_eq_zero_iff_of_nonneg (fun v _ => mul_nonneg (hp v).le (h v))).mp hh
        v (mem_univ v)
      exact (mul_eq_zero.mp hv).resolve_left (hp v).ne'
    have hn' := hboth (x 0) h0 ho
    have hp' := hboth (-x 0) (neg_ne_zero.mpr h0) (by
      simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, ho, neg_zero])
    exact ⟨x 0, hA.eigenvalues₀ 0, hA.eigenvalues₀_antitone (Fin.zero_le i), eh 0,
      by simpa using hp', hn'⟩

private def posNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (u : V) : Finset V :=
  (G.neighborFinset u).filter (fun j => 0 < x j)

private theorem eigen_le_card_posNeighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (t : ℝ)
    (he : G.adjMatrix ℝ *ᵥ x = t • x) (u : V) (hu : 0 < x u)
    (hmax : ∀ v, x v ≤ x u) : t ≤ (posNeighbors G x u).card := by
  have h := congrFun he u
  rw [SimpleGraph.adjMatrix_mulVec_apply] at h
  change ∑ j ∈ G.neighborFinset u, x j = t * x u at h
  apply (mul_le_mul_iff_left₀ hu).mp
  calc
    t * x u = ∑ j ∈ G.neighborFinset u, x j := h.symm
    _ ≤ ∑ j ∈ G.neighborFinset u, if 0 < x j then x u else 0 := by
      apply sum_le_sum
      intro j _
      split_ifs with hj
      · exact hmax j
      · exact le_of_not_gt hj
    _ = _ := by rw [← sum_filter]; simp [posNeighbors]

private def starVector {V : Type*} [DecidableEq V] (u : V) (P : Finset V) (i : V) : ℝ :=
  if i = u then P.card else if i ∈ P then -1 else 0

private def fromCenter {V : Type*} (u : V) : V ↪ V × V :=
  ⟨fun j => (u, j), fun _ _ h => congrArg Prod.snd h⟩

private theorem starNorm {V : Type*} [Fintype V] [DecidableEq V]
    (u : V) (P : Finset V) (hu : u ∉ P) :
    ∑ i, (starVector u P i) ^ 2 = (P.card : ℝ)^2 + P.card := by
  have h (i : V) : (starVector u P i)^2 =
      (if i = u then (P.card : ℝ)^2 else 0) + (if i ∈ P then 1 else 0) := by
    by_cases hi : i = u
    · subst i
      simp [starVector, hu]
    · by_cases hj : i ∈ P <;> norm_num [starVector, hi, hj]
  simp_rw [h, sum_add_distrib]
  simp

private theorem two_stars {n : ℕ} (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (u v : Fin (n + 2)) (P N : Finset (Fin (n + 2)))
    (hadjP : ∀ i ∈ P, G.Adj u i) (hadjN : ∀ i ∈ N, G.Adj v i)
    (hdis : Disjoint (insert u P) (insert v N))
    (hP : 0 < P.card) (hN : 0 < N.card) (c : ℝ)
    (hcP : c ≤ (P.card : ℝ) + 1) (hcN : c ≤ (N.card : ℝ) + 1) :
    c ≤ lapEig G 1 := by
  have hu : u ∉ P := fun h => G.irrefl (hadjP u h)
  have hv : v ∉ N := fun h => G.irrefl (hadjN v h)
  have hsep {i} (hi : i ∈ insert u P) : i ∉ insert v N :=
    fun hj => (Finset.disjoint_left.mp hdis hi hj)
  have huv : u ≠ v := fun h => hsep (mem_insert_self u P) (h ▸ mem_insert_self v N)
  let f := starVector u P
  let g := starVector v N
  have fzero (i) (hi : i ∉ insert u P) : f i = 0 := by
    have h := not_or.mp (fun h => hi (mem_insert.mpr h))
    simp [f, starVector, h.1, h.2]
  have gzero (i) (hi : i ∉ insert v N) : g i = 0 := by
    have h := not_or.mp (fun h => hi (mem_insert.mpr h))
    simp [g, starVector, h.1, h.2]
  let F : (ℝ × ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    { toFun := fun p i => p.1 * f i + p.2 * g i
      map_add' := by intros; ext; simp; ring
      map_smul' := by intros; ext; simp; ring }
  have Fu (p) : F p u = p.1 * P.card := by
    change p.1 * f u + p.2 * g u = _
    rw [gzero u (hsep (mem_insert_self u P))]
    simp [f, starVector]
  have Fv (p) : F p v = p.2 * N.card := by
    change p.1 * f v + p.2 * g v = _
    rw [fzero v (fun h => hsep h (mem_insert_self v N))]
    simp [g, starVector]
  have FP (p) (i) (hi : i ∈ P) : F p i = -p.1 := by
    change p.1 * f i + p.2 * g i = _
    rw [gzero i (hsep (mem_insert_of_mem hi))]
    have hne : i ≠ u := fun he => hu (he ▸ hi)
    simp [f, starVector, hne, hi]
  have FN (p) (i) (hi : i ∈ N) : F p i = -p.2 := by
    change p.1 * f i + p.2 * g i = _
    rw [fzero i (fun h => hsep h (mem_insert_of_mem hi))]
    have hne : i ≠ v := fun he => hv (he ▸ hi)
    simp [g, starVector, hne, hi]
  have hinj : Function.Injective F := by
    intro a b h
    apply Prod.ext
    · apply mul_right_cancel₀ (show (P.card : ℝ) ≠ 0 by exact_mod_cast hP.ne')
      simpa only [Fu] using congrFun h u
    · apply mul_right_cancel₀ (show (N.card : ℝ) ≠ 0 by exact_mod_cast hN.ne')
      simpa only [Fv] using congrFun h v
  let SP := P.map (fromCenter u)
  let SN := N.map (fromCenter v)
  have hmemP (a b) : (a,b) ∈ SP ↔ a = u ∧ b ∈ P := by
    change (a,b) ∈ P.map (fromCenter u) ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨j, hj, he⟩
      have hja : j = b := congrArg Prod.snd he
      exact ⟨(congrArg Prod.fst he).symm, hja ▸ hj⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨b, hb, rfl⟩
  have hmemN (a b) : (a,b) ∈ SN ↔ a = v ∧ b ∈ N := by
    change (a,b) ∈ N.map (fromCenter v) ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨j, hj, he⟩
      have hja : j = b := congrArg Prod.snd he
      exact ⟨(congrArg Prod.fst he).symm, hja ▸ hj⟩
    · rintro ⟨rfl, hb⟩
      exact ⟨b, hb, rfl⟩
  have hd : Disjoint SP SN := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ ha hb
    exact huv (((hmemP a b).mp ha).1.symm.trans ((hmemN a b).mp hb).1)
  have hrev : Disjoint (SP ∪ SN) ((SP ∪ SN).map swapEmbedding) := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ hab hba
    have hs : (b,a) ∈ SP ∪ SN := by
      simpa [swapEmbedding, Equiv.prodComm, eq_comm] using hba
    simp only [mem_union, hmemP, hmemN] at hab hs
    rcases hab with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      rcases hs with ⟨hb',ha'⟩ | ⟨hb',ha'⟩
    · exact hu (hb' ▸ hb)
    · exact hsep (mem_insert_of_mem hb) (mem_insert.mpr (Or.inl hb'))
    · exact hsep (mem_insert.mpr (Or.inl hb')) (mem_insert_of_mem hb)
    · exact hv (hb' ▸ hb)
  apply second_ge_of_plane (G.isHermitian_lapMatrix ℝ) F hinj
  intro p
  have hl := edge_energy_le G (SP ∪ SN) (by
    rintro ⟨a,b⟩ he
    simp only [mem_union, hmemP, hmemN] at he
    rcases he with ⟨rfl,hb⟩ | ⟨rfl,hb⟩
    · exact hadjP b hb
    · exact hadjN b hb) hrev (F p)
  rw [sum_union hd, sum_map, sum_map] at hl
  have hsumP : ∑ i ∈ P, edgeSq (F p) (fromCenter u i) =
      (P.card : ℝ) * (p.1 * ((P.card : ℝ) + 1))^2 := by
    calc
      _ = ∑ _ ∈ P, (p.1 * ((P.card : ℝ) + 1))^2 := by
        apply sum_congr rfl
        intro i hi
        change (F p u - F p i)^2 = _
        rw [Fu, FP p i hi]
        ring
      _ = _ := by simp
  have hsumN : ∑ i ∈ N, edgeSq (F p) (fromCenter v i) =
      (N.card : ℝ) * (p.2 * ((N.card : ℝ) + 1))^2 := by
    calc
      _ = ∑ _ ∈ N, (p.2 * ((N.card : ℝ) + 1))^2 := by
        apply sum_congr rfl
        intro i hi
        change (F p v - F p i)^2 = _
        rw [Fv, FN p i hi]
        ring
      _ = _ := by simp
  rw [hsumP, hsumN] at hl
  have hnorm : F p ⬝ᵥ F p = p.1^2 * ((P.card : ℝ)^2 + P.card) +
      p.2^2 * ((N.card : ℝ)^2 + N.card) := by
    have hterm (i) : F p i * F p i = p.1^2 * f i^2 + p.2^2 * g i^2 := by
      change (p.1 * f i + p.2 * g i) * (p.1 * f i + p.2 * g i) = _
      by_cases hi : i ∈ insert u P
      · rw [gzero i (hsep hi)]
        ring
      · rw [fzero i hi]
        ring
    simp only [dotProduct, hterm, sum_add_distrib, ← mul_sum, f, g, starNorm u P hu, starNorm v N hv]
  rw [hnorm]
  have hp := mul_nonneg (sub_nonneg.mpr hcP)
    (show 0 ≤ p.1^2 * ((P.card : ℝ)^2 + P.card) by positivity)
  have hn := mul_nonneg (sub_nonneg.mpr hcN)
    (show 0 ≤ p.2^2 * ((N.card : ℝ)^2 + N.card) by positivity)
  linarith only [hl, hp, hn]

private theorem positive_second {n : ℕ} (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (hG : G.Connected) (hpos : 0 < adjEig G 1) :
    ∃ d : ℕ, adjEig G 1 ≤ d ∧ (d : ℝ) + 1 ≤ lapEig G 1 ∧ 2 * (d + 1) ≤ n + 2 := by
  obtain ⟨x,t,ht,he,⟨i,hi⟩,⟨j,hj⟩⟩ := signed_eigenvector G hG
  obtain ⟨u,_,hu⟩ := exists_max_image univ x (by simp)
  obtain ⟨v,_,hv⟩ := exists_max_image univ (-x) (by simp)
  have hpu : 0 < x u := hi.trans_le (hu i (mem_univ i))
  have hpv : 0 < (-x) v := (neg_pos.mpr hj).trans_le (hv j (mem_univ j))
  let P := posNeighbors G x u
  let N := posNeighbors G (-x) v
  have hP : t ≤ P.card := eigen_le_card_posNeighbors G x t he u hpu
    (fun k => hu k (mem_univ k))
  have hneg : G.adjMatrix ℝ *ᵥ (-x) = t • (-x) := by rw [mulVec_neg, he, smul_neg]
  have hN : t ≤ N.card := eigen_le_card_posNeighbors G (-x) t hneg v hpv
    (fun k => hv k (mem_univ k))
  have hmemP (k) (hk : k ∈ P) := (mem_filter.mp hk).1
  have hmemN (k) (hk : k ∈ N) := (mem_filter.mp hk).1
  have hdis : Disjoint (insert u P) (insert v N) := by
    rw [Finset.disjoint_left]
    intro k hku hkv
    have hk₁ : 0 < x k := by
      rcases mem_insert.mp hku with rfl | hk
      · exact hpu
      · exact (mem_filter.mp hk).2
    have hk₂ : 0 < (-x) k := by
      rcases mem_insert.mp hkv with rfl | hk
      · exact hpv
      · exact (mem_filter.mp hk).2
    exact (not_lt_of_ge (neg_nonpos.mpr hk₁.le)) hk₂
  have hp : 0 < P.card := by exact_mod_cast hpos.trans_le (ht.trans hP)
  have hn : 0 < N.card := by exact_mod_cast hpos.trans_le (ht.trans hN)
  have huP : u ∉ P := fun h => G.irrefl ((G.mem_neighborFinset u u).mp (hmemP u h))
  have hvN : v ∉ N := fun h => G.irrefl ((G.mem_neighborFinset v v).mp (hmemN v h))
  have hh : P.card + 1 + (N.card + 1) ≤ n + 2 := by
    simpa only [card_union_of_disjoint hdis, card_insert_of_notMem huP,
      card_insert_of_notMem hvN, card_univ, Fintype.card_fin] using
      (card_le_card (subset_univ ((insert u P) ∪ (insert v N))))
  let d := min P.card N.card
  have hdP : d ≤ P.card := min_le_left _ _
  have hdN : d ≤ N.card := min_le_right _ _
  refine ⟨d, ?_, ?_, by omega⟩
  · rw [show (d : ℝ) = min (P.card : ℝ) N.card by simp [d, Nat.cast_min]]
    exact le_min (ht.trans hP) (ht.trans hN)
  · exact two_stars G u v P N
      (fun k hk => (G.mem_neighborFinset u k).mp (hmemP k hk))
      (fun k hk => (G.mem_neighborFinset v k).mp (hmemN k hk))
      hdis hp hn _ (by exact_mod_cast Nat.add_le_add_right hdP 1)
      (by exact_mod_cast Nat.add_le_add_right hdN 1)

private theorem finite_plane {n k : ℕ} (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (e : Fin k ↪ Fin (n + 2)) (S : Finset (Fin k × Fin k))
    (hadj : ∀ q ∈ S, G.Adj (e q.1) (e q.2)) (hdis : Disjoint S (S.map swapEmbedding))
    (f : (ℝ × ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hf : Function.Injective f) (c : ℝ)
    (hq : ∀ p, c * (f p ⬝ᵥ f p) ≤ ∑ q ∈ S, edgeSq (f p) q) :
    c ≤ lapEig G 1 := by
  classical
  let F : (ℝ × ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    { toFun := fun p => Function.extend e (f p) 0
      map_add' := by
        intro p q
        ext i
        by_cases hi : ∃ j, e j = i
        · obtain ⟨j, rfl⟩ := hi
          simp [e.injective.extend_apply]
        · simp [Function.extend_apply', hi]
      map_smul' := by
        intro a p
        ext i
        by_cases hi : ∃ j, e j = i
        · obtain ⟨j, rfl⟩ := hi
          simp [e.injective.extend_apply]
        · simp [Function.extend_apply', hi] }
  have Fe (p) (i) : F p (e i) = f p i := e.injective.extend_apply _ _ _
  have Fzero (p) (i) (hi : ¬∃ j, e j = i) : F p i = 0 :=
    Function.extend_apply' _ _ _ hi
  have hinj : Function.Injective F := by
    intro p q h
    apply hf
    funext i
    rw [← Fe p, ← Fe q, h]
  let E := e.prodMap e
  let T := S.map E
  have hT : Disjoint T (T.map swapEmbedding) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hq
    obtain ⟨b, hb, he⟩ := mem_map.mp hq'
    obtain ⟨d, hd, rfl⟩ := mem_map.mp hb
    have h : swapEmbedding d = a := E.injective he
    exact Finset.disjoint_left.mp hdis ha (mem_map.mpr ⟨d,hd,h⟩)
  apply second_ge_of_plane (G.isHermitian_lapMatrix ℝ) F hinj
  intro p
  have hen := edge_energy_le G T (by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hq
    exact hadj a ha) hT (F p)
  have hs : (∑ q ∈ T, edgeSq (F p) q) = ∑ q ∈ S, edgeSq (f p) q := by
    rw [sum_map]
    apply sum_congr rfl
    intro q _
    change (F p (e q.1) - F p (e q.2))^2 = _
    rw [Fe, Fe]
    rfl
  have hn : F p ⬝ᵥ F p = f p ⬝ᵥ f p := by
    let U := (univ : Finset (Fin k)).map e
    change ∑ i, F p i * F p i = ∑ i, f p i * f p i
    rw [← sum_subset (subset_univ U) (fun i _ hi => by
      have hh : ¬∃ j, e j = i := by simpa [U, mem_map] using hi
      rw [Fzero p i hh, mul_zero])]
    rw [sum_map]
    simp only [Fe]
  rw [hs] at hen
  rw [hn]
  exact (hq p).trans hen

private def vectorPlane {k : ℕ} (u v : Fin k → ℝ) : (ℝ × ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  { toFun := fun p i => p.1 * u i + p.2 * v i
    map_add' := by intro p q; ext i; simp; ring
    map_smul' := by intro a p; ext i; simp; ring }

private theorem vectorPlane_inj {k : ℕ} (u v : Fin k → ℝ) (i j : Fin k)
    (hui : u i ≠ 0) (hvi : v i = 0) (huj : u j = 0) (hvj : v j ≠ 0) :
    Function.Injective (vectorPlane u v) := by
  intro a b hab
  apply Prod.ext
  · apply mul_right_cancel₀ hui
    simpa [vectorPlane, hvi] using congrFun hab i
  · apply mul_right_cancel₀ hvj
    simpa [vectorPlane, huj] using congrFun hab j

private theorem path3_bound {n : ℕ} (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (e : Fin 3 ↪ Fin (n + 2)) (h01 : G.Adj (e 0) (e 1)) (h12 : G.Adj (e 1) (e 2)) :
    1 ≤ lapEig G 1 := by
  let S : Finset (Fin 3 × Fin 3) := {(0,1),(1,2)}
  let u : Fin 3 → ℝ := ![1,0,0]
  let v : Fin 3 → ℝ := ![0,0,1]
  refine finite_plane G e S ?_ (by decide +kernel) (vectorPlane u v)
    (vectorPlane_inj u v 0 2 (by norm_num [u]) (by simp [v]) (by simp [u]) (by norm_num [v])) _ ?_
  · intro q hq
    simp [S] at hq
    rcases hq with rfl | rfl
    · exact h01
    · exact h12
  · intro p
    norm_num [S, u, v, vectorPlane, edgeSq, dotProduct, Fin.sum_univ_succ, pow_two, sum_insert]

private theorem path4_bound {n : ℕ} (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (e : Fin 4 ↪ Fin (n + 2)) (h01 : G.Adj (e 0) (e 1)) (h12 : G.Adj (e 1) (e 2))
    (h23 : G.Adj (e 2) (e 3)) :
    2 ≤ lapEig G 1 := by
  let S : Finset (Fin 4 × Fin 4) := {(0,1),(1,2),(2,3)}
  let u : Fin 4 → ℝ := ![1,-1,0,0]
  let v : Fin 4 → ℝ := ![0,0,1,-1]
  refine finite_plane G e S ?_ (by decide +kernel) (vectorPlane u v)
    (vectorPlane_inj u v 0 2 (by norm_num [u]) (by simp [v]) (by simp [u]) (by norm_num [v])) _ ?_
  · intro q hq
    simp [S] at hq
    rcases hq with rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
  · intro p
    norm_num [S, u, v, vectorPlane, edgeSq, dotProduct, Fin.sum_univ_succ, sum_insert]
    linarith only [sq_nonneg (-p.1 - p.2)]

private theorem paw_bound {n : ℕ} (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (e : Fin 4 ↪ Fin (n + 2)) (h01 : G.Adj (e 0) (e 1)) (h12 : G.Adj (e 1) (e 2))
    (h23 : G.Adj (e 2) (e 3)) (h02 : G.Adj (e 0) (e 2)) :
    3 ≤ lapEig G 1 := by
  let S : Finset (Fin 4 × Fin 4) := {(0,1),(1,2),(2,3),(0,2)}
  let u : Fin 4 → ℝ := ![1,-1,0,0]
  let v : Fin 4 → ℝ := ![0,0,1,-1]
  refine finite_plane G e S ?_ (by decide +kernel) (vectorPlane u v)
    (vectorPlane_inj u v 0 2 (by norm_num [u]) (by simp [v]) (by simp [u]) (by norm_num [v])) _ ?_
  · intro q hq
    simp [S] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
    · exact h02
  · intro p
    norm_num [S, u, v, vectorPlane, edgeSq, dotProduct, Fin.sum_univ_succ, sum_insert]
    ring_nf
    rfl

private theorem path5_bound {n : ℕ} (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (e : Fin 5 ↪ Fin (n + 2)) (h01 : G.Adj (e 0) (e 1)) (h12 : G.Adj (e 1) (e 2))
    (h23 : G.Adj (e 2) (e 3)) (h34 : G.Adj (e 3) (e 4)) :
    (9 / 4 : ℝ) ≤ lapEig G 1 := by
  let S : Finset (Fin 5 × Fin 5) := {(0,1),(1,2),(2,3),(3,4)}
  let u : Fin 5 → ℝ := ![1,-1,0,0,0]
  let v : Fin 5 → ℝ := ![0,0,0,1,-1]
  refine finite_plane G e S ?_ (by decide +kernel) (vectorPlane u v)
    (vectorPlane_inj u v 0 3 (by norm_num [u]) (by simp [v]) (by simp [u]) (by norm_num [v])) _ ?_
  · intro q hq
    simp [S] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h23
    · exact h34
  · intro p
    norm_num [S, u, v, vectorPlane, edgeSq, dotProduct, Fin.sum_univ_succ, sum_insert]
    linarith only [sq_nonneg p.1, sq_nonneg p.2]

private theorem fork_bound {n : ℕ} (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (e : Fin 5 ↪ Fin (n + 2)) (h01 : G.Adj (e 0) (e 1)) (h12 : G.Adj (e 1) (e 2))
    (h13 : G.Adj (e 1) (e 3)) (h34 : G.Adj (e 3) (e 4)) :
    (9 / 4 : ℝ) ≤ lapEig G 1 := by
  let S : Finset (Fin 5 × Fin 5) := {(0,1),(1,2),(1,3),(3,4)}
  let u : Fin 5 → ℝ := ![-1,2,-1,0,0]
  let v : Fin 5 → ℝ := ![0,0,0,1,-1]
  refine finite_plane G e S ?_ (by decide +kernel) (vectorPlane u v)
    (vectorPlane_inj u v 0 3 (by norm_num [u]) (by simp [v]) (by simp [u]) (by norm_num [v])) _ ?_
  · intro q hq
    simp [S] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact h01
    · exact h12
    · exact h13
    · exact h34
  · intro p
    norm_num [S, u, v, vectorPlane, edgeSq, dotProduct, Fin.sum_univ_succ, sum_insert]
    linarith only [sq_nonneg (4*p.1-p.2), sq_nonneg p.1]

private def appendVertex {k : ℕ} {V : Type*} (e : Fin k ↪ V) (v : V)
    (hv : v ∉ Set.range e) : Fin (k + 1) ↪ V :=
  ⟨Fin.snoc e v, Fin.snoc_injective_of_injective e.injective hv⟩

private theorem appendVertex_old {k : ℕ} {V : Type*} (e : Fin k ↪ V) (v : V)
    (hv : v ∉ Set.range e) (i : Fin k) : appendVertex e v hv i.castSucc = e i :=
  @Fin.snoc_castSucc k (fun _ => V) v e i

private theorem appendVertex_new {k : ℕ} {V : Type*} (e : Fin k ↪ V) (v : V)
    (hv : v ∉ Set.range e) : appendVertex e v hv (Fin.last k) = v :=
  @Fin.snoc_last k (fun _ => V) v e

private def reorder {k : ℕ} {V : Type*} (e : Fin k ↪ V) (f : Fin k → Fin k)
    (hf : Function.Injective f) : Fin k ↪ V := (⟨f, hf⟩ : Fin k ↪ Fin k).trans e

private theorem outside {k m : ℕ} (e : Fin k ↪ Fin m) (h : k < m) :
    ∃ v, v ∉ Set.range e := by
  by_contra! hn
  have hc := Fintype.card_le_of_surjective e (fun i => hn i)
  simp only [Fintype.card_fin] at hc
  omega

private theorem extend_edge {k m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Connected)
    (e : Fin (k + 1) ↪ Fin m) (h : k + 1 < m) :
    ∃ (i : Fin (k + 1)) (v : Fin m), v ∉ Set.range e ∧ G.Adj (e i) v := by
  obtain ⟨y, hy⟩ := outside e h
  obtain ⟨u, ⟨i, rfl⟩, v, hv, hadj⟩ :=
    crossing G hG (Set.range e) (e 0) y (Set.mem_range_self 0) hy
  exact ⟨i, v, hv, hadj⟩

private def HasPath3 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e : Fin 3 ↪ V, G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 2)

private def HasPath4 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e : Fin 4 ↪ V, G.Adj (e 0) (e 1) ∧ G.Adj (e 1) (e 2) ∧ G.Adj (e 2) (e 3)

private theorem connected_path3 {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Connected)
    (hm : 3 ≤ m) : HasPath3 G := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let a : Fin m := ⟨0, by omega⟩
  obtain ⟨b, hab⟩ := hG.preconnected.exists_adj_of_nontrivial a
  let f : Fin 2 ↪ Fin m := ⟨![a,b], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hab.ne.symm]⟩
  obtain ⟨i, c, hc, h⟩ := extend_edge G hG f (by omega)
  let e := appendVertex f c hc
  have ha : e 0 = a := appendVertex_old f c hc 0
  have hb : e 1 = b := appendVertex_old f c hc 1
  have hlast : e 2 = c := appendVertex_new f c hc
  fin_cases i
  · let e' := reorder e (![1,0,2] : Fin 3 → Fin 3) (by decide +kernel)
    refine ⟨e', ?_, ?_⟩
    · change G.Adj (e 1) (e 0)
      simpa [ha, hb] using hab.symm
    · change G.Adj (e 0) (e 2)
      rw [ha, hlast]
      exact h
  · refine ⟨e, ?_, ?_⟩
    · simpa [ha, hb] using hab
    · rw [hb, hlast]
      exact h

private theorem path4_or_star {m : ℕ} (G : SimpleGraph (Fin m)) (hG : G.Connected)
    (hm : 4 ≤ m) :
    HasPath4 G ∨ ∃ b, ∀ u v, G.Adj u v ↔
      (u = b ∧ v ≠ b) ∨ (v = b ∧ u ≠ b) := by
  classical
  by_cases hp : HasPath4 G
  · exact Or.inl hp
  right
  obtain ⟨e, h01, h12⟩ := connected_path3 G hG (by omega)
  have noTriangle (f : Fin 3 ↪ Fin m) (h01 : G.Adj (f 0) (f 1))
      (h12 : G.Adj (f 1) (f 2)) (h20 : G.Adj (f 2) (f 0)) : False := by
    obtain ⟨i, d, hd, had⟩ := extend_edge G hG f (by omega)
    let F := appendVertex f d hd
    have h0 : F 0 = f 0 := appendVertex_old f d hd 0
    have h1 : F 1 = f 1 := appendVertex_old f d hd 1
    have h2 : F 2 = f 2 := appendVertex_old f d hd 2
    have h3 : F 3 = d := appendVertex_new f d hd
    apply hp
    fin_cases i
    · let r := reorder F (![1,2,0,3] : Fin 4 → Fin 4) (by decide +kernel)
      refine ⟨r, ?_, ?_, ?_⟩
      · change G.Adj (F 1) (F 2)
        simpa [h1,h2] using h12
      · change G.Adj (F 2) (F 0)
        simpa [h2,h0] using h20
      · change G.Adj (F 0) (F 3)
        exact h0.symm ▸ h3.symm ▸ had
    · let r := reorder F (![2,0,1,3] : Fin 4 → Fin 4) (by decide +kernel)
      refine ⟨r, ?_, ?_, ?_⟩
      · change G.Adj (F 2) (F 0)
        simpa [h2,h0] using h20
      · change G.Adj (F 0) (F 1)
        simpa [h0,h1] using h01
      · change G.Adj (F 1) (F 3)
        exact h1.symm ▸ h3.symm ▸ had
    · exact ⟨F, by simpa [h0,h1] using h01, by simpa [h1,h2] using h12,
        h2.symm ▸ h3.symm ▸ had⟩
  let b := e 1
  have allNeighbors (v) (hv : v ≠ b) : G.Adj b v := by
    by_contra hn
    let S : Set (Fin m) := {u | u = b ∨ G.Adj b u}
    obtain ⟨u, hu, w, hw, huw⟩ := crossing G hG S b v (Or.inl rfl)
      (show v ∉ S from fun h => h.elim hv hn)
    change u = b ∨ G.Adj b u at hu
    rcases hu with rfl | hu
    · exact hw (Or.inr huw)
    have hw0 : w ≠ e 0 := fun h => hw (Or.inr (h ▸ h01.symm))
    have hw2 : w ≠ e 2 := fun h => hw (Or.inr (h ▸ h12))
    have hwb : w ≠ b := fun h => hw (Or.inl h)
    have hub : u ≠ b := hu.ne.symm
    have create (a) (ha : a ≠ b) (hau : a ≠ u) (haw : a ≠ w) (hab : G.Adj a b) : False := by
      apply hp
      let r : Fin 4 ↪ Fin m := ⟨![a,b,u,w], by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [Ne.symm, huw.ne]⟩
      exact ⟨r, hab, hu, huw⟩
    by_cases he : e 0 = u
    · exact create (e 2) (e.injective.ne (by decide)) (by
        rw [← he]
        exact e.injective.ne (by decide)) hw2.symm h12.symm
    · exact create (e 0) (e.injective.ne (by decide)) he hw0.symm h01
  refine ⟨b, fun u v => ⟨?_, ?_⟩⟩
  · intro hadj
    by_cases hu : u = b
    · exact Or.inl ⟨hu, fun hv => hadj.ne (hu.trans hv.symm)⟩
    by_cases hv : v = b
    · exact Or.inr ⟨hv, hu⟩
    exfalso
    let r : Fin 3 ↪ Fin m := ⟨![b,u,v], by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [Ne.symm, hadj.ne]⟩
    exact noTriangle r (allNeighbors u hu) hadj (allNeighbors v hv).symm
  · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
    · exact allNeighbors v hv
    · exact (allNeighbors u hu).symm

private theorem large_graph_path4_bound {n : ℕ}
    (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (hG : G.Connected) (horder : 5 ≤ n + 2) (hp : HasPath4 G) :
    (9 / 4 : ℝ) ≤ lapEig G 1 := by
  obtain ⟨e, h01, h12, h23⟩ := hp
  obtain ⟨i, v, hv, had⟩ := extend_edge G hG e (by omega)
  let F := appendVertex e v hv
  have h0 : F 0 = e 0 := appendVertex_old e v hv 0
  have h1 : F 1 = e 1 := appendVertex_old e v hv 1
  have h2 : F 2 = e 2 := appendVertex_old e v hv 2
  have h3 : F 3 = e 3 := appendVertex_old e v hv 3
  have h4 : F 4 = v := appendVertex_new e v hv
  have H01 : G.Adj (F 0) (F 1) := by simpa [h0,h1] using h01
  have H12 : G.Adj (F 1) (F 2) := by simpa [h1,h2] using h12
  have H23 : G.Adj (F 2) (F 3) := by simpa [h2,h3] using h23
  fin_cases i
  · let r := reorder F (![3,2,1,0,4] : Fin 5 → Fin 5) (by decide +kernel)
    exact path5_bound G r H23.symm H12.symm H01.symm (h0.symm ▸ h4.symm ▸ had)
  · let r := reorder F (![0,1,4,2,3] : Fin 5 → Fin 5) (by decide +kernel)
    exact fork_bound G r H01 (h1.symm ▸ h4.symm ▸ had) H12 H23
  · let r := reorder F (![3,2,4,1,0] : Fin 5 → Fin 5) (by decide +kernel)
    exact fork_bound G r H23.symm (h2.symm ▸ h4.symm ▸ had) H12.symm H01.symm
  · exact path5_bound G F H01 H12 H23 (h3.symm ▸ h4.symm ▸ had)


private def coord {V : Type*} (v : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj v

private theorem star_adj_nonpos {n : ℕ} (G : SimpleGraph (Fin (n+2)))
    [DecidableRel G.Adj] (b : Fin (n+2))
    (hstar : ∀ u v, G.Adj u v → u = b ∨ v = b) : adjEig G 1 ≤ 0 := by
  apply second_le_of_functional (G.isHermitian_adjMatrix ℝ) (coord b)
  intro x hx
  change x b = 0 at hx
  rw [G.dotProduct_mulVec_adjMatrix, zero_mul]
  apply sum_nonpos
  intro i _
  apply sum_nonpos
  intro j _
  split_ifs with h
  · rcases hstar i j h with rfl | rfl <;> simp [hx]
  · rfl

private theorem four_path_or_cycle_adj (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (e : Fin 4 ↪ Fin 4)
    (h01 : G.Adj (e 0) (e 1)) (h12 : G.Adj (e 1) (e 2)) (h23 : G.Adj (e 2) (e 3))
    (h02 : ¬ G.Adj (e 0) (e 2)) (h13 : ¬ G.Adj (e 1) (e 3)) :
    adjEig G 1 ≤ (3 / 4 : ℝ) := by
  let E : Fin 4 ≃ Fin 4 := Equiv.ofBijective e ⟨e.injective, Finite.surjective_of_injective e.injective⟩
  have hnorm (x : Fin 4 → ℝ) : x ⬝ᵥ x =
      x (e 0)^2 + x (e 1)^2 + x (e 2)^2 + x (e 3)^2 := by
    have h := (Equiv.sum_comp E (fun i => x i * x i)).symm
    change x ⬝ᵥ x = ∑ i : Fin 4, x (e i) * x (e i) at h
    rw [h, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change x (e 0) * x (e 0) + (x (e 1) * x (e 1) +
      (x (e 2) * x (e 2) + x (e 3) * x (e 3))) = _
    ring
  have hquad (x : Fin 4 → ℝ) : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      2 * (x (e 0) * x (e 1) + x (e 1) * x (e 2) + x (e 2) * x (e 3) +
        if G.Adj (e 0) (e 3) then x (e 0) * x (e 3) else 0) := by
    rw [G.dotProduct_mulVec_adjMatrix]
    have h : (∑ i, ∑ j, if G.Adj i j then x i * x j else 0) =
        ∑ i : Fin 4, ∑ j : Fin 4, if G.Adj (e i) (e j) then x (e i) * x (e j) else 0 := by
      rw [← Equiv.sum_comp E (fun i => ∑ j, if G.Adj i j then x i * x j else 0)]
      apply sum_congr rfl
      intro i _
      exact (Equiv.sum_comp E (fun j => if G.Adj (e i) j then x (e i) * x j else 0)).symm
    rw [h]
    have h10 := h01.symm
    have h21 := h12.symm
    have h32 := h23.symm
    have h20 : ¬ G.Adj (e 2) (e 0) := fun h => h02 h.symm
    have h31 : ¬ G.Adj (e 3) (e 1) := fun h => h13 h.symm
    by_cases h03 : G.Adj (e 0) (e 3)
    · have h30 := h03.symm
      simp [Fin.sum_univ_succ, h01, h12, h23, h10, h21, h32, h02, h13, h20, h31, h03, h30]
      ring
    · have h30 : ¬ G.Adj (e 3) (e 0) := fun h => h03 h.symm
      simp [Fin.sum_univ_succ, h01, h12, h23, h10, h21, h32, h02, h13, h20, h31, h03, h30]
      ring
  by_cases h03 : G.Adj (e 0) (e 3)
  · change (G.isHermitian_adjMatrix ℝ).eigenvalues₀
      (Fin.cast (Fintype.card_fin (2+2)).symm 1) ≤ _
    apply second_le_of_functional (G.isHermitian_adjMatrix ℝ) (coord (e 0) + coord (e 2))
    intro x hx
    change x (e 0) + x (e 2) = 0 at hx
    rw [hquad, hnorm]
    simp only [h03, ite_true]
    have hzero : x (e 2) = -x (e 0) := by linarith
    rw [hzero]
    nlinarith only [sq_nonneg (x (e 0)), sq_nonneg (x (e 1)), sq_nonneg (x (e 3))]
  · change (G.isHermitian_adjMatrix ℝ).eigenvalues₀
      (Fin.cast (Fintype.card_fin (2+2)).symm 1) ≤ _
    apply second_le_of_functional (G.isHermitian_adjMatrix ℝ) (coord (e 1) + coord (e 2))
    intro x hx
    change x (e 1) + x (e 2) = 0 at hx
    rw [hquad, hnorm]
    simp only [h03, ite_false, add_zero]
    have hzero : x (e 2) = -x (e 1) := by linarith
    rw [hzero]
    nlinarith only [sq_nonneg (3 * x (e 0) - 4 * x (e 1)),
      sq_nonneg (3 * x (e 3) + 4 * x (e 1)), sq_nonneg (x (e 1))]

private theorem k2_adj (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] (hG : G.Connected) :
    adjEig G 1 = -1 := by
  have h01 : G.Adj 0 1 := by
    obtain ⟨v, hv⟩ := hG.preconnected.exists_adj_of_nontrivial (0 : Fin 2)
    fin_cases v
    · exact (G.irrefl hv).elim
    · exact hv
  have h10 := h01.symm
  have hq (x : Fin 2 → ℝ) : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 2 * x 0 * x 1 := by
    rw [G.dotProduct_mulVec_adjMatrix]
    simp [Fin.sum_univ_two, h01, h10]
    ring
  have hnorm (x : Fin 2 → ℝ) : x ⬝ᵥ x = (x 0)^2 + (x 1)^2 := by
    simp [dotProduct, Fin.sum_univ_two, pow_two]
  apply le_antisymm
  · change (G.isHermitian_adjMatrix ℝ).eigenvalues₀
      (Fin.cast (Fintype.card_fin (0+2)).symm 1) ≤ _
    apply second_le_of_functional (G.isHermitian_adjMatrix ℝ) (coord 0 + coord 1)
    intro x hx
    change x 0 + x 1 = 0 at hx
    rw [hq, hnorm]
    nlinarith only [show x 1 = -x 0 by linarith]
  · let f := vectorPlane (![1, 0] : Fin 2 → ℝ) ![0, 1]
    have hf : Function.Injective f :=
      vectorPlane_inj _ _ 0 1 (by norm_num) (by simp) (by simp) (by norm_num)
    change _ ≤ (G.isHermitian_adjMatrix ℝ).eigenvalues₀
      (Fin.cast (Fintype.card_fin (0+2)).symm 1)
    apply second_ge_of_plane (G.isHermitian_adjMatrix ℝ) f hf
    intro p
    rw [hq, hnorm]
    nlinarith only [sq_nonneg (f p 0 + f p 1)]

/-- The inequality in Cazenave's Conjecture 6(ii), with the ordinary decreasing
adjacency and Laplacian spectra counted with multiplicity. -/
theorem result (n : ℕ) (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj]
    (hG : G.Connected) : 4 * adjEig G 1 + 1 ≤ (lapEig G 1)^2 := by
  by_cases hlarge : 1 < adjEig G 1
  · obtain ⟨d, hd, hm, _⟩ := positive_second G hG (by linarith)
    by_cases ht : adjEig G 1 ≤ 2
    · have hdn : 2 ≤ d := by
        by_contra! h
        have h' : (d : ℝ) ≤ 1 := by exact_mod_cast (show d ≤ 1 by omega)
        linarith
      have hdm : (2 : ℝ) ≤ d := by exact_mod_cast hdn
      have h3 : 3 ≤ lapEig G 1 := by linarith
      nlinarith only [ht, mul_nonneg (sub_nonneg.mpr h3) (show 0 ≤ lapEig G 1 + 3 by linarith)]
    · have ht' : 2 ≤ adjEig G 1 := le_of_lt (lt_of_not_ge ht)
      have hm' : adjEig G 1 + 1 ≤ lapEig G 1 := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm')
          (show 0 ≤ lapEig G 1 + (adjEig G 1 + 1) by linarith),
        mul_nonneg (show 0 ≤ adjEig G 1 by linarith) (sub_nonneg.mpr ht')]
  have hlow := le_of_not_gt hlarge
  by_cases htwo : n = 0
  · subst n
    rw [k2_adj G hG]
    exact (by norm_num : (4 : ℝ) * (-1) + 1 ≤ 0).trans (sq_nonneg _)
  have h1 : 1 ≤ lapEig G 1 := by
    obtain ⟨e, ha, hb⟩ := connected_path3 G hG (by omega)
    exact path3_bound G e ha hb
  have nonpos_case (h : adjEig G 1 ≤ 0) : 4 * adjEig G 1 + 1 ≤ (lapEig G 1)^2 := by
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ lapEig G 1 + 1 by linarith)]
  by_cases hnonpos : adjEig G 1 ≤ 0
  · exact nonpos_case hnonpos
  have horder : 4 ≤ n + 2 := by
    obtain ⟨d, hd, _, hc⟩ := positive_second G hG (lt_of_not_ge hnonpos)
    have hdpos : 0 < d := by exact_mod_cast (lt_of_not_ge hnonpos).trans_le hd
    omega
  rcases path4_or_star G hG horder with hp | ⟨b, hb⟩
  · have h9 (h : (9 / 4 : ℝ) ≤ lapEig G 1) : 4 * adjEig G 1 + 1 ≤ (lapEig G 1)^2 := by
      nlinarith only [hlow, mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ lapEig G 1 + 9/4 by linarith)]
    by_cases h5 : 5 ≤ n + 2
    · exact h9 (large_graph_path4_bound G hG h5 hp)
    have hn : n = 2 := by omega
    subst n
    obtain ⟨e, h01, h12, h23⟩ := hp
    by_cases h02 : G.Adj (e 0) (e 2)
    · exact h9 ((by norm_num : (9 / 4 : ℝ) ≤ 3).trans (paw_bound G e h01 h12 h23 h02))
    by_cases h13 : G.Adj (e 1) (e 3)
    · let r := reorder e (![3,2,1,0] : Fin 4 → Fin 4) (by decide +kernel)
      exact h9 ((by norm_num : (9 / 4 : ℝ) ≤ 3).trans
        (paw_bound G r h23.symm h12.symm h01.symm h13.symm))
    have ha := four_path_or_cycle_adj G e h01 h12 h23 h02 h13
    have hl := path4_bound G e h01 h12 h23
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ lapEig G 1 + 2 by linarith)]
  · exact nonpos_case (star_adj_nonpos G b fun u v ha => ((hb u v).mp ha).elim
       (fun h => Or.inl h.1) (fun h => Or.inr h.1))

end

end D5.S3.Combinatorics.SpectralGraph.CazenaveSecondEigenvalueBound
