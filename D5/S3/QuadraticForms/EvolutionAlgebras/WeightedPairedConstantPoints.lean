/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: Idempotent partitions describe weighted paired automorphisms over rings. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedDigraphRingPoints

/-!
# Constant points of a weighted paired digraph algebra

A group covers the graph permutations and all scalar roots. When the scalar
polynomial splits into distinct roots over the base field, a point over a
commutative algebra is an idempotent-weighted sum of the group actions.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedConstantPoints

open scoped BigOperators
open Function Polynomial DiagonalRingMonomial WeightedPairedDigraphEvolutionAlgebra
  WeightedPairedDigraphRingPoints
open PairedDigraphEvolutionAlgebra (Coordinates GraphAut pairedPerm)
open PairedDigraphRingPoints (Aut rowPerm)

variable {K S V H I : Type*} [Field K] [CommRing S] [Fintype V]
variable [Group H] [Fintype H] [Fintype I]
variable {E : V → V → Prop} {w : V → V → K} {m : ℕ}

/-- The point-ring group action obtained by transporting the vertex phases. -/
def pointAction (φ : K →+* S) (G : GroupAction H E w m) :
    GroupAction H E (fun v u => φ (w v u)) m where
  perm := G.perm
  phase g v := (mapParameters φ (G.parameters g)).phase v
  weight_mul_phase g := (mapParameters φ (G.parameters g)).weight_mul_phase
  phase_mul g h v := by
    apply rootsOfUnity.coe_injective
    change φ (G.phase (g * h) v).val =
      φ (G.phase g ((G.perm h).val v)).val * φ (G.phase h v).val
    rw [G.phase_mul, ← map_mul]
    rfl

omit [Fintype V] [Fintype H] in
private theorem shift_action (φ : K →+* S) (G : GroupAction H E w m)
    (d g : H) (hd : G.perm d = 1) (r : K) (hr : ∀ v, (G.phase d v).val.val = r)
    (x : Coordinates S V) (i : V ⊕ V) :
    actionLinear (mapParameters φ (G.parameters (d * g))) x i =
      φ r * actionLinear (mapParameters φ (G.parameters g)) x i := by
  have hp : G.perm (d * g) = G.perm g := by rw [map_mul, hd, one_mul]
  obtain ⟨i, rfl⟩ := (pairedPerm (G.perm g).val).surjective i
  change actionLinear (mapParameters φ (G.parameters (d * g))) x
      (pairedPerm (G.perm g).val i) =
    φ r * actionLinear (mapParameters φ (G.parameters g)) x (pairedPerm (G.perm g).val i)
  conv_lhs => rw [← hp]
  change actionLinear (mapParameters φ (G.parameters (d * g))) x
      (pairedPerm (mapParameters φ (G.parameters (d * g))).perm.val i) =
    φ r * actionLinear (mapParameters φ (G.parameters g)) x
      (pairedPerm (mapParameters φ (G.parameters g)).perm.val i)
  rw [actionLinear_apply, actionLinear_apply, mapParameters_tagPhase, mapParameters_tagPhase]
  cases i <;> simp only [tagPhase, Sum.elim_inl, Sum.elim_inr, GroupAction.parameters,
    G.phase_mul, Subgroup.coe_mul,
    Units.val_mul, hr, map_mul, mul_assoc]

omit [Group H] in
private theorem sum_pushforward {D : Type*} [CommRing D] [DecidableEq H] (q : I → D)
    (f : I → H) (v : H → D) :
    (∑ g, (∑ i, if f i = g then q i else 0) * v g) = ∑ i, q i * v (f i) := by
  classical
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

omit [Group H] in
private theorem partition_pushforward {C : Type*} [CommRing C] {q : I → C}
    (hq : CompleteOrthogonalIdempotents q) (f : I → H) :
    letI := Classical.decEq H
    CompleteOrthogonalIdempotents (fun g => ∑ i, if f i = g then q i else 0) := by
  classical
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  constructor
  · intro g h hne
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : f i = g
    · by_cases hj : f j = h
      · have hij : i ≠ j := fun he => hne (hi.symm.trans (he ▸ hj))
        simp [hi, hj, hq.ortho hij]
      · simp [hj]
    · simp [hi]
  · have hsum : (∑ g, ∑ i, if f i = g then q i else 0) = ∑ i, q i := by
      simpa only [mul_one] using sum_pushforward q f (fun _ => 1)
    exact hsum.trans hq.complete

/-- Every actual automorphism is an idempotent-weighted sum of group actions
when the group lifts the graph permutations and the listed scalar roots. -/
theorem exists_partition (φ : K →+* S) (G : GroupAction H E w m)
    (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v) (hw : UnitWeights E w)
    (v₀ : V) (hc : ∀ v, Relation.ReflTransGen E v₀ v)
    (hlift : Surjective G.perm)
    (r : I → K) (hr : Injective r)
    (hsplit : X ^ (m - 1) - 1 = ∏ t, (X - C (r t)))
    (d : I → H) (hd : ∀ t, G.perm (d t) = 1)
    (hphase : ∀ t v, (G.phase (d t) v).val.val = r t)
    (a : Aut (product (fun v u => φ (w v u)) m)) :
    ∃ q : H → S, CompleteOrthogonalIdempotents q ∧ ∀ x i,
      a.val x i = ∑ g, q g * actionLinear (mapParameters φ (G.parameters g)) x i := by
  classical
  let h := monomial hm a
  let e p := permutationIdempotent (automorphismMatrix a) (automorphismMatrix a⁻¹) p
  let D (p : Equiv.Perm (V ⊕ V)) := (h.partition.idem p).Corner
  let proj (p : Equiv.Perm (V ⊕ V)) : S →+* D p := cornerProjection h.partition p
  let T (g : H) := actionLinear (mapParameters φ (G.parameters g))
  have localPartition (p : Equiv.Perm (V ⊕ V)) :
      ∃ q : H → D p, CompleteOrthogonalIdempotents q ∧ ∀ x i,
        proj p (a.val x i) = ∑ g, q g * proj p (T g x i) := by
    by_cases hp : e p = 0
    · have : Subsingleton (D p) := subsingleton_of_zero_eq_one (Subtype.ext hp.symm)
      exact ⟨0, CompleteOrthogonalIdempotents.of_subsingleton, fun _ _ => Subsingleton.elim _ _⟩
    · obtain ⟨t, ht, _⟩ := classify_corner hm hE (UnitWeights.map hw φ) a p hp
      obtain ⟨g, hg⟩ := hlift t.perm
      obtain ⟨z, hz, _⟩ := recover_corner φ G hm hE hw v₀ hc a p hp g (hg ▸ ht)
      have hpow : ((z.val : D p) ^ (m - 1)) = 1 := (mem_rootsOfUnity' _ _).mp z.property
      obtain ⟨q, hq, hqz⟩ := split_root_partition ((proj p).comp φ) r hr _ hsplit z.val
        (by simp [hpow])
      let f (t : I) := d t * g
      refine ⟨fun k => ∑ t, if f t = k then q t else 0, partition_pushforward hq f, ?_⟩
      intro x i
      rw [sum_pushforward]
      change proj p (a.val x i) = ∑ t, q t * proj p (T (d t * g) x i)
      have hl (t : I) :
          q t * proj p (T (d t * g) x i) =
            q t * ((z.val : D p) * proj p (T g x i)) := by
        rw [show T (d t * g) x i = φ (r t) * T g x i from
          shift_action φ G (d t) g (hd t) (r t) (hphase t) x i, map_mul,
          ← mul_assoc, ← RingHom.comp_apply, ← hqz t, mul_assoc]
      simp_rw [hl]
      rw [← Finset.sum_mul, hq.complete, one_mul]
      exact hz x i
  choose q hq hact using localPartition
  let eqv := h.partition.ringEquivOfComm
  let Q (g : H) : S := eqv.symm (fun p => q p g)
  have hQ (p : Equiv.Perm (V ⊕ V)) (g : H) : proj p (Q g) = q p g :=
    congrFun (eqv.apply_symm_apply (fun p => q p g)) p
  refine ⟨Q, CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩, ?_⟩
  · intro g k hgk
    apply eqv.injective
    funext p
    change proj p (Q g * Q k) = proj p 0
    rw [map_mul, map_zero, hQ, hQ]
    exact (hq p).ortho hgk
  · apply eqv.injective
    funext p
    change proj p (∑ g, Q g) = proj p 1
    simp only [map_sum, map_one, hQ, (hq p).complete]
  · intro x i
    apply eqv.injective
    funext p
    change proj p (a.val x i) = proj p (∑ g, Q g * T g x i)
    simp only [map_sum, map_mul, hQ]
    exact hact p x i

section Uniqueness

variable {J : Type*}

omit [Group H] in
private theorem restrict_sum {q : H → S} (hq : CompleteOrthogonalIdempotents q)
    (g : H) (v : H → S) :
    q g * (∑ k, q k * v k) = q g * v g := by
  classical
  rw [Finset.mul_sum, Finset.sum_eq_single g]
  · rw [← mul_assoc, (hq.idem g).eq]
  · intro k _ hne
    rw [← mul_assoc, hq.ortho hne.symm, zero_mul]
  · simp

omit [Group H] in
private theorem partition_unique (φ : K →+* S) (M : H → J → K) (hM : Injective M)
    {q r : H → S} (hq : CompleteOrthogonalIdempotents q) (hr : CompleteOrthogonalIdempotents r)
    (he : ∀ j, (∑ g, q g * φ (M g j)) = ∑ g, r g * φ (M g j)) : q = r := by
  classical
  have hzero (g k : H) (hne : g ≠ k) : q g * r k = 0 := by
    have hx : ∃ j, M g j ≠ M k j := by
      by_contra! hn
      exact hne (hM (funext hn))
    obtain ⟨j, hj⟩ := hx
    have heq := congrArg (fun z => q g * (r k * z)) (he j)
    rw [mul_left_comm (q g), restrict_sum hq, ← mul_left_comm (q g), restrict_sum hr] at heq
    have hdiff : IsUnit (φ (M g j - M k j)) := (sub_ne_zero.mpr hj).isUnit.map φ
    apply hdiff.mul_right_cancel
    rw [zero_mul, map_sub, mul_sub, mul_assoc, mul_assoc, heq, sub_self]
  funext g
  calc
    q g = ∑ k, q g * r k := by rw [← Finset.mul_sum, hr.complete, mul_one]
    _ = q g * r g := Finset.sum_eq_single g (fun k _ hne => hzero g k hne.symm) (by simp)
    _ = ∑ k, q k * r g :=
      (Finset.sum_eq_single g (fun k _ hne => hzero k g hne) (by simp)).symm
    _ = r g := by rw [← Finset.sum_mul, hq.complete, one_mul]

omit [Fintype V] in
variable [Finite V] in
/-- Faithfulness over the base field forces uniqueness of the idempotent
partition over every point ring, including the zero ring. -/
theorem partition_eq (φ : K →+* S) (G : GroupAction H E w m) (hm : 0 < m)
    (hfaithful : Injective G.parameters) {q r : H → S}
    (hq : CompleteOrthogonalIdempotents q) (hr : CompleteOrthogonalIdempotents r)
    (he : ∀ x i, (∑ g, q g * actionLinear (mapParameters φ (G.parameters g)) x i) =
      ∑ g, r g * actionLinear (mapParameters φ (G.parameters g)) x i) :
    q = r := by
  let _ := Fintype.ofFinite V
  let M (g : H) (j : Coordinates K V × (V ⊕ V)) := actionLinear (G.parameters g) j.1 j.2
  refine partition_unique φ M ?_ hq hr ?_
  · intro g k hgk
    apply hfaithful
    apply actionAut_injective hm
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    funext i
    exact congrFun hgk (x, i)
  · intro ⟨x, i⟩
    simp only [M, actionLinear_map]
    exact he (φ ∘ x) i

end Uniqueness

section Assembly

omit [Group H] [Fintype V] in
private theorem sum_restrict {q : H → S} (hq : CompleteOrthogonalIdempotents q)
    (T : H → Coordinates S V →ₗ[S] Coordinates S V) (g : H) (x : Coordinates S V) :
    q g • ((∑ k, q k • T k) x) = q g • T g x := by
  funext i
  change q g * ((∑ k, q k • T k) x i) = q g * T g x i
  simpa only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul] using restrict_sum hq g (fun k => T k x i)

omit [Group H] [Fintype V] in
private theorem eq_of_restrict {q : H → S} (hq : CompleteOrthogonalIdempotents q)
    {x y : Coordinates S V} (he : ∀ g, q g • x = q g • y) : x = y := by
  have hs : (∑ g, q g • x) = ∑ g, q g • y := Finset.sum_congr rfl (fun g _ => he g)
  simpa only [← Finset.sum_smul, hq.complete, one_smul] using hs

/-- Each complete idempotent partition assembles an actual automorphism of the weighted product. -/
def assemble (φ : K →+* S) (G : GroupAction H E w m) (hm : 0 < m)
    (q : H → S) (hq : CompleteOrthogonalIdempotents q) :
    Aut (product (fun v u => φ (w v u)) m) := by
  let μ := product (fun v u => φ (w v u)) m
  let T (g : H) := ((pointAction φ G).actionHom hm g).val
  let F : Coordinates S V →ₗ[S] Coordinates S V := ∑ g, q g • (T g).toLinearMap
  let B : Coordinates S V →ₗ[S] Coordinates S V := ∑ g, q g • (T g).symm.toLinearMap
  have hF (g : H) (x : Coordinates S V) : q g • F x = q g • T g x :=
    sum_restrict hq (fun k => (T k).toLinearMap) g x
  have hB (g : H) (x : Coordinates S V) : q g • B x = q g • (T g).symm x :=
    sum_restrict hq (fun k => (T k).symm.toLinearMap) g x
  let L : Coordinates S V ≃ₗ[S] Coordinates S V :=
    { F with
      invFun := B
      left_inv x := eq_of_restrict hq (fun g => by
        change q g • B (F x) = q g • x
        rw [hB, ← map_smul, hF, map_smul, LinearEquiv.symm_apply_apply])
      right_inv x := eq_of_restrict hq (fun g => by
        change q g • F (B x) = q g • x
        rw [hF, ← map_smul, hB, map_smul, LinearEquiv.apply_symm_apply]) }
  refine ⟨L, fun x => eq_of_restrict hq (fun g => ?_)⟩
  change q g • F (μ x) = q g • μ (F ∘ x)
  have hs (y : Fin m → Coordinates S V) :
      μ (fun k => q g • y k) = q g • μ y := by
    rw [μ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      (hq.idem g).pow_eq hm.ne']
  have ht : T g (μ x) = μ (T g ∘ x) := ((pointAction φ G).actionHom hm g).property x
  rw [hF, ht, ← hs (T g ∘ x), ← hs (F ∘ x)]
  exact congrArg μ (funext (fun k => (hF g (x k)).symm))

/-- The assembled automorphism acts by the idempotent-weighted sum of the group actions. -/
theorem assemble_apply (φ : K →+* S) (G : GroupAction H E w m) (hm : 0 < m)
    (q : H → S) (hq : CompleteOrthogonalIdempotents q) (x : Coordinates S V) (i : V ⊕ V) :
    (assemble φ G hm q hq).val x i =
      ∑ g, q g * actionLinear (mapParameters φ (G.parameters g)) x i := by
  change ((∑ g, q g • (actionLinear (mapParameters φ (G.parameters g))).toLinearMap) x) i = _
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, LinearEquiv.coe_coe]

variable [DecidableEq V] in
/-- The automorphism matrix is the idempotent-weighted sum of the group matrices. -/
theorem assemble_matrix (φ : K →+* S) (G : GroupAction H E w m) (hm : 0 < m)
    (q : H → S) (hq : CompleteOrthogonalIdempotents q) :
    automorphismMatrix (assemble φ G hm q hq) =
      ∑ g, q g • automorphismMatrix ((pointAction φ G).actionHom hm g) := by
  let T (g : H) := ((pointAction φ G).actionHom hm g).val
  change LinearMap.toMatrix' (∑ g, q g • (T g).toLinearMap) =
    ∑ g, q g • LinearMap.toMatrix' (T g).toLinearMap
  simp only [map_sum, map_smul]

end Assembly

section Classification

/-- Complete orthogonal idempotents indexed by elements of the finite group. -/
abbrev Partition (H S : Type*) [Fintype H] [CommRing S] :=
  {q : H → S // CompleteOrthogonalIdempotents q}

/-- The idempotent partitions and actual weighted automorphisms are in bijection
over every algebra of points. The forward map is the weighted sum of the actions. -/
def pointsEquiv (φ : K →+* S) (G : GroupAction H E w m)
    (hm : 2 ≤ m) (hE : ∀ v, ¬ E v v) (hw : UnitWeights E w)
    (v₀ : V) (hc : ∀ v, Relation.ReflTransGen E v₀ v)
    (hlift : Surjective G.perm) (hfaithful : Injective G.parameters)
    (r : I → K) (hr : Injective r)
    (hsplit : X ^ (m - 1) - 1 = ∏ t, (X - C (r t)))
    (d : I → H) (hd : ∀ t, G.perm (d t) = 1)
    (hphase : ∀ t v, (G.phase (d t) v).val.val = r t) :
    Partition H S ≃ Aut (product (fun v u => φ (w v u)) m) := by
  have hm₀ : 0 < m := by omega
  refine Equiv.ofBijective (fun q : Partition H S => assemble φ G hm₀ q.val q.property)
    ⟨?_, ?_⟩
  · intro q q' he
    change assemble φ G hm₀ q.val q.property = assemble φ G hm₀ q'.val q'.property at he
    apply Subtype.ext
    apply partition_eq φ G hm₀ hfaithful q.property q'.property
    intro x i
    rw [← assemble_apply φ G hm₀ q.val q.property, he, assemble_apply]
  · intro a
    obtain ⟨q, hq, ha⟩ := exists_partition φ G hm hE hw v₀ hc hlift r hr hsplit d hd hphase a
    refine ⟨⟨q, hq⟩, Subtype.ext (LinearEquiv.ext (fun x => funext (fun i => ?_)))⟩
    exact (assemble_apply φ G hm₀ q hq x i).trans (ha x i).symm

omit [Group H] in
private theorem product_partition (q r : Partition H S) :
    CompleteOrthogonalIdempotents (fun p : H × H => q.val p.1 * r.val p.2) := by
  apply CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
  constructor
  · rintro ⟨g, h⟩ ⟨g', h'⟩ hne
    have he : (q.val g * r.val h) * (q.val g' * r.val h') =
        (q.val g * q.val g') * (r.val h * r.val h') := by ac_rfl
    change (q.val g * r.val h) * (q.val g' * r.val h') = 0
    rw [he]
    by_cases hg : g = g'
    · have hh : h ≠ h' := fun h' => hne (Prod.ext hg h')
      rw [r.property.ortho hh, mul_zero]
    · rw [q.property.ortho hg, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, r.property.complete, mul_one, q.property.complete]

/-- Convolve by summing the products of idempotents over pairs with a given group product. -/
def convolution (q r : Partition H S) : Partition H S := by
  classical
  exact ⟨fun k => ∑ p : H × H, if p.1 * p.2 = k then q.val p.1 * r.val p.2 else 0,
    partition_pushforward (product_partition q r) (fun p => p.1 * p.2)⟩

private theorem convolution_apply (q r : Partition H S) (k : H) :
    (convolution q r).val k = ∑ g, q.val g * r.val (g⁻¹ * k) := by
  classical
  change (∑ p : H × H, if p.1 * p.2 = k then q.val p.1 * r.val p.2 else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_eq_single (g⁻¹ * k)]
  · simp
  · intro h _ hh
    exact ite_eq_right (fun hgh => hh (eq_inv_mul_iff_mul_eq.mpr hgh))
  · simp

private def identityPartition : Partition H S := by
  classical
  refine ⟨Pi.single 1 1, CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, ?_⟩⟩
  · intro g h hgh
    by_cases hg : g = 1
    · subst g
      simp [Pi.single_eq_of_ne hgh.symm]
    · simp [Pi.single_eq_of_ne hg]
  · simp [Pi.single_apply]

private def inversePartition (q : Partition H S) : Partition H S :=
  ⟨fun g => q.val g⁻¹,
    ⟨⟨fun g => q.property.idem g⁻¹,
      fun _ _ h => q.property.ortho (fun he => h (inv_injective he))⟩,
      (Equiv.sum_comp (Equiv.inv H) q.val).trans q.property.complete⟩⟩

/-- Points of the finite constant group. Multiplication is convolution, the identity is
supported at the group identity, and inversion reindexes coefficients by group inverse. -/
instance partitionGroup : Group (Partition H S) where
  mul := convolution
  one := identityPartition
  inv := inversePartition
  mul_assoc q r s := by
    apply Subtype.ext
    funext k
    change (convolution (convolution q r) s).val k = (convolution q (convolution r s)).val k
    simp_rw [convolution_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Equiv.sum_comp (Equiv.mulLeft b)
      (fun a => q.val b * r.val (b⁻¹ * a) * s.val (a⁻¹ * k))]
    simp [mul_inv_rev, mul_assoc]
  one_mul q := by
    classical
    apply Subtype.ext
    funext k
    change (convolution identityPartition q).val k = q.val k
    rw [convolution_apply, Finset.sum_eq_single 1]
    · simp [identityPartition]
    · intro g _ hg
      simp [identityPartition, Pi.single_eq_of_ne hg]
    · simp
  mul_one q := by
    classical
    apply Subtype.ext
    funext k
    change (convolution q identityPartition).val k = q.val k
    rw [convolution_apply, Finset.sum_eq_single k]
    · simp [identityPartition]
    · intro g _ hg
      have h : g⁻¹ * k ≠ 1 := by simpa [inv_mul_eq_one] using hg
      simp [identityPartition, Pi.single_eq_of_ne h]
    · simp
  inv_mul_cancel q := by
    classical
    apply Subtype.ext
    funext k
    change (convolution (inversePartition q) q).val k = identityPartition.val k
    rw [convolution_apply]
    by_cases hk : k = 1
    · subst k
      simp only [inversePartition, mul_one, identityPartition, Pi.single_eq_same]
      simp_rw [fun g => (q.property.idem (g⁻¹)).eq]
      exact (Equiv.sum_comp (Equiv.inv H) q.val).trans q.property.complete
    · rw [show identityPartition.val k = (0 : S) by simp [identityPartition, Pi.single_eq_of_ne hk]]
      apply Finset.sum_eq_zero
      intro g _
      apply q.property.ortho
      intro he
      exact hk (mul_left_cancel (he.symm.trans (mul_one _).symm))

/-- Composition of actual automorphisms is convolution of their partitions. -/
theorem assemble_mul (φ : K →+* S) (G : GroupAction H E w m) (hm : 0 < m)
    (q r : Partition H S) :
    assemble φ G hm (convolution q r).val (convolution q r).property =
      assemble φ G hm q.val q.property * assemble φ G hm r.val r.property := by
  classical
  let T := (pointAction φ G).actionHom hm
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  funext i
  change (assemble φ G hm (convolution q r).val (convolution q r).property).val x i =
    (assemble φ G hm q.val q.property).val ((assemble φ G hm r.val r.property).val x) i
  rw [assemble_apply, assemble_apply]
  have hx : (assemble φ G hm r.val r.property).val x = ∑ h, r.val h • (T h).val x := by
    funext j
    rw [assemble_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  change (∑ k, (convolution q r).val k * (T k).val x i) =
    ∑ g, q.val g * (T g).val ((assemble φ G hm r.val r.property).val x) i
  change (∑ k, (∑ p : H × H, if p.1 * p.2 = k then q.val p.1 * r.val p.2 else 0) *
    (T k).val x i) = _
  rw [sum_pushforward (fun p : H × H => q.val p.1 * r.val p.2) (fun p => p.1 * p.2)]
  simp only [hx, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  apply Finset.sum_congr rfl
  intro h _
  rw [map_mul, mul_assoc]
  rfl

/-- Apply a ring homomorphism to a complete orthogonal idempotent partition. -/
def mapPartition {T : Type*} [CommRing T] (f : S →+* T) (q : Partition H S) : Partition H T :=
  ⟨f ∘ q.val, q.property.map f⟩

/-- Base change of points of the finite constant group is a group homomorphism. -/
def mapPartitionHom {T : Type*} [CommRing T] (f : S →+* T) : Partition H S →* Partition H T where
  toFun := mapPartition f
  map_one' := by
    classical
    apply Subtype.ext
    funext g
    change f (identityPartition.val g) = identityPartition.val g
    by_cases hg : g = 1
    · subst g
      simp [identityPartition]
    · simp [identityPartition, Pi.single_eq_of_ne hg]
  map_mul' q r := by
    apply Subtype.ext
    funext g
    change f ((convolution q r).val g) = (convolution (mapPartition f q) (mapPartition f r)).val g
    simp [convolution_apply, mapPartition, map_sum]

/-- The assembled action commutes with base change of the coefficients and input coordinates. -/
theorem assemble_map {T : Type*} [CommRing T] (f : S →+* T) (φ : K →+* S)
    (G : GroupAction H E w m) (hm : 0 < m) (q : Partition H S)
    (x : Coordinates S V) (i : V ⊕ V) :
    f ((assemble φ G hm q.val q.property).val x i) =
      (assemble (f.comp φ) G hm (mapPartition f q).val (mapPartition f q).property).val
        (f ∘ x) i := by
  rw [assemble_apply, assemble_apply, map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [map_mul, actionLinear_map]
  rfl

end Classification

end D5.S3.QuadraticForms.EvolutionAlgebras.WeightedPairedConstantPoints
