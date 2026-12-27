/- GID: D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates
   mirror-E: none(waiver:no external mirror)
   anchors: []
   utility: none
   digest: Nested towers of tiles are conjugate to a skew product over the full shift of bodies. -/

import D5.S1.Dynamics.Symbolic.SkewProductOrbits
import D5.S1.Dynamics.Symbolic.SubshiftConjugacy

/-!
# Towers of tiles and their coordinates

A tile is a square table `w : I → I → A`, `i₀ : I` is a distinguished index and
`q : (I → A) → A` is an arbitrary readout. In a two-sided tower `(w_k)_{k ∈ ℤ}` the window row
`w_{k+1}(i₀, ·)` of each layer lists the readouts `q(w_k(j, ·))` of the rows of the layer below.
The other rows of a tile form its body, and a body `b` acts on one hidden letter by
`g_b(a) = q(u)` with `u(i₀) = a` and `u(j) = q(b(j, ·))` for `j ≠ i₀`.

* `invOn_assemble`: a tower is the same as its bodies together with an orbit `y_{k+1} =
  g_{b_k}(y_k)` of the hidden letter; the towers over given bodies are counted by these orbits.
* `tower_coordinates`: in the topology of the layer shift this correspondence is a conjugacy, with
  an explicit inverse cell formula.
* `card_body`: there are `|A|^{m(m-1)}` bodies for `m = |I|`.
* `injOn_body_iff`, `exists_injOn_body_and_nonconstant`, `exists_homeomorph_of_injOn_body`: the
  bodies determine the tower iff all composites of `|A| - 1` maps `g_b` are constant, the length
  `|A| - 1` is optimal, and then the body map is a conjugacy onto the full shift of bodies.
-/

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates

open Set SymbolicDynamics SymbolicDynamics.FullShift
open D5.S1.Dynamics.Symbolic.SkewProductOrbits D5.S1.Dynamics.Symbolic.SubshiftConjugacy

section Tower

variable {A I : Type*}

/-- The tower law: the window row of layer `k + 1` is the coarse word of layer `k`. -/
def IsTower (i₀ : I) (q : (I → A) → A) (w : ℤ → I → I → A) : Prop :=
  ∀ k j, w (k + 1) i₀ j = q (w k j)

/-- Bodies: the rows of a tile outside the window row. -/
abbrev Body (A : Type*) {I : Type*} (i₀ : I) := {i : I // i ≠ i₀} → I → A

/-- The body of a tile. -/
def body (i₀ : I) (t : I → I → A) : Body A i₀ := fun i => t i

/-- The towers with a prescribed sequence of bodies. -/
def bodyFibre (i₀ : I) (q : (I → A) → A) (b : ℤ → Body A i₀) : Set (ℤ → I → I → A) :=
  {w | IsTower i₀ q w ∧ ∀ k, body i₀ (w k) = b k}

private theorem eq_off_corner {i₀ : I} {q : (I → A) → A} {w w' : ℤ → I → I → A}
    (hw : IsTower i₀ q w) (hw' : IsTower i₀ q w') {k : ℤ} (h : body i₀ (w k) = body i₀ (w' k))
    (h' : body i₀ (w (k - 1)) = body i₀ (w' (k - 1))) {i j : I} (hij : i ≠ i₀ ∨ j ≠ i₀) :
    w k i j = w' k i j := by
  by_cases hi : i = i₀
  · subst hi
    have hj : j ≠ i := by simpa using hij
    have h₁ := hw (k - 1) j
    have h₂ := hw' (k - 1) j
    rw [sub_add_cancel] at h₁ h₂
    rw [h₁, h₂]
    exact congrArg q (congrFun h' ⟨j, hj⟩)
  · exact congrFun (congrFun h ⟨i, hi⟩) j

/-- The number of bodies is `|A|^{m(m-1)}` with `m = |I|`. -/
theorem card_body [Finite I] (i₀ : I) :
    Nat.card (Body A i₀) = Nat.card A ^ (Nat.card I * (Nat.card I - 1)) := by
  classical
  have := Fintype.ofFinite I
  have h : Nat.card {i : I // i ≠ i₀} = Nat.card I - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  change Nat.card ({i : I // i ≠ i₀} → I → A) = _
  rw [Nat.card_fun, Nat.card_fun, h, ← pow_mul]

variable [DecidableEq I]

/-- The map `g_b` of a body `b`: read the word with the letter `a` at `i₀` and the row readouts of
`b` elsewhere. -/
def feed (i₀ : I) (q : (I → A) → A) (b : Body A i₀) (a : A) : A :=
  q fun j => if h : j = i₀ then a else q (b ⟨j, h⟩)

/-- The tower assembled from a body sequence and an orbit of the hidden letter. -/
def assemble (i₀ : I) (q : (I → A) → A) (b : ℤ → Body A i₀) (y : ℤ → A) : ℤ → I → I → A :=
  fun k i j =>
    if hi : i = i₀ then if hj : j = i₀ then y (k - 1) else q (b (k - 1) ⟨j, hj⟩) else b k ⟨i, hi⟩ j

@[simp] private theorem body_assemble (i₀ : I) (q : (I → A) → A) (b : ℤ → Body A i₀)
    (y : ℤ → A) (k : ℤ) : body i₀ (assemble i₀ q b y k) = b k := by
  funext i j
  simp [assemble, body, i.2]

private theorem window_assemble {i₀ : I} {q : (I → A) → A} {b : ℤ → Body A i₀} {y : ℤ → A}
    (hy : y ∈ orbits (feed i₀ q) b) (k : ℤ) : q (assemble i₀ q b y k i₀) = y k := by
  have := hy (k - 1)
  rw [sub_add_cancel] at this
  rw [this, feed]
  congr 1
  funext j
  simp [assemble]

private theorem isTower_assemble {i₀ : I} {q : (I → A) → A} {b : ℤ → Body A i₀} {y : ℤ → A}
    (hy : y ∈ orbits (feed i₀ q) b) : IsTower i₀ q (assemble i₀ q b y) := by
  intro k j
  by_cases hj : j = i₀
  · subst hj
    rw [window_assemble hy]
    simp [assemble]
  · simp only [assemble, hj, dite_true, dite_false, add_sub_cancel_right]
    congr 1
    funext v
    simp [assemble, hj]

private theorem orbit_of_isTower {i₀ : I} {q : (I → A) → A} {w : ℤ → I → I → A}
    (hw : IsTower i₀ q w) :
    (fun k => q (w k i₀)) ∈ orbits (feed i₀ q) fun k => body i₀ (w k) := by
  intro k
  simp only [feed]
  congr 1
  funext j
  rw [hw k j]
  by_cases hj : j = i₀
  · subst hj; simp
  · simp [hj, body]

private theorem assemble_eq {i₀ : I} {q : (I → A) → A} {w : ℤ → I → I → A}
    (hw : IsTower i₀ q w) :
    assemble i₀ q (fun k => body i₀ (w k)) (fun k => q (w k i₀)) = w := by
  funext k i j
  have h := hw (k - 1) j
  rw [sub_add_cancel] at h
  by_cases hi : i = i₀
  · subst hi
    by_cases hj : j = i
    · subst hj; simp [assemble, h]
    · simp [assemble, hj, h, body]
  · simp [assemble, hi, body]

private theorem assemble_injective (i₀ : I) (q : (I → A) → A) (b : ℤ → Body A i₀) :
    Function.Injective (assemble i₀ q b) := by
  intro y y' h
  funext k
  have := congrFun (congrFun (congrFun h (k + 1)) i₀) i₀
  simpa [assemble] using this

private theorem bodyFibre_eq_image (i₀ : I) (q : (I → A) → A) (b : ℤ → Body A i₀) :
    bodyFibre i₀ q b = assemble i₀ q b '' orbits (feed i₀ q) b := by
  apply Subset.antisymm
  · rintro w ⟨hw, hb⟩
    obtain rfl : (fun k => body i₀ (w k)) = b := funext hb
    exact ⟨_, orbit_of_isTower hw, assemble_eq hw⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨isTower_assemble hy, body_assemble i₀ q b y⟩

/-- **Coordinates.** Sending a tower to its bodies and to the letters `y_k = q(w_k(i₀, ·))` is a
bijection onto the pairs `(b, y)` with `y_{k+1} = g_{b_k}(y_k)`, and `assemble` is its inverse. The
towers over a body sequence `b` are the assembled towers of the orbits over `b`, and they are
equal in number to these orbits. -/
theorem invOn_assemble (i₀ : I) (q : (I → A) → A) :
    BijOn (fun w : ℤ → I → I → A => ((fun k => body i₀ (w k)), fun k => q (w k i₀)))
        {w | IsTower i₀ q w} {p | p.2 ∈ orbits (feed i₀ q) p.1} ∧
      InvOn (fun p : (ℤ → Body A i₀) × (ℤ → A) => assemble i₀ q p.1 p.2)
        (fun w : ℤ → I → I → A => ((fun k => body i₀ (w k)), fun k => q (w k i₀)))
        {w | IsTower i₀ q w} {p | p.2 ∈ orbits (feed i₀ q) p.1} ∧
      ∀ b : ℤ → Body A i₀, bodyFibre i₀ q b = assemble i₀ q b '' orbits (feed i₀ q) b ∧
        (bodyFibre i₀ q b).ncard = (orbits (feed i₀ q) b).ncard := by
  have h : InvOn (fun p : (ℤ → Body A i₀) × (ℤ → A) => assemble i₀ q p.1 p.2)
      (fun w : ℤ → I → I → A => ((fun k => body i₀ (w k)), fun k => q (w k i₀)))
      {w | IsTower i₀ q w} {p | p.2 ∈ orbits (feed i₀ q) p.1} := by
    refine ⟨fun w hw => assemble_eq hw, fun p hp => ?_⟩
    exact Prod.ext (funext fun k => body_assemble i₀ q p.1 p.2 k)
      (funext fun k => window_assemble hp k)
  refine ⟨h.bijOn (fun w hw => orbit_of_isTower hw) fun p hp => isTower_assemble hp, h,
    fun b => ⟨bodyFibre_eq_image i₀ q b, ?_⟩⟩
  rw [bodyFibre_eq_image, ncard_image_of_injective _ (assemble_injective i₀ q b)]

omit [DecidableEq I] in
private theorem surjOn_body [Finite A] [Nonempty A] (i₀ : I) (q : (I → A) → A) :
    SurjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} univ := by
  classical
  intro b _
  have hne : (orbits (feed i₀ q) b).Nonempty := by
    obtain ⟨-, -, -, hr, hle, -⟩ := ncard_orbits (feed i₀ q) b
    exact nonempty_of_ncard_ne_zero (by have := hr.2 ‹_›; omega)
  obtain ⟨y, hy⟩ := hne
  exact ⟨_, isTower_assemble hy, funext (body_assemble i₀ q b y)⟩

/-! ### Injectivity of the body map -/

private theorem injOn_body_iff_orbits (i₀ : I) (q : (I → A) → A) :
    InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} ↔
      ∀ b : ℤ → Body A i₀, (orbits (feed i₀ q) b).Subsingleton := by
  constructor
  · intro h b y hy y' hy'
    apply assemble_injective i₀ q b
    apply h (isTower_assemble hy) (isTower_assemble hy')
    funext k
    change body i₀ (assemble i₀ q b y k) = body i₀ (assemble i₀ q b y' k)
    rw [body_assemble, body_assemble]
  · intro h w hw w' hw' hb
    have hb' : (fun k => body i₀ (w k)) = fun k => body i₀ (w' k) := hb
    rw [← assemble_eq hw, ← assemble_eq hw', hb']
    congr 1
    exact h _ (hb' ▸ orbit_of_isTower hw) (orbit_of_isTower hw')

omit [DecidableEq I] in
private theorem eq_of_body_eq_of_injOn [Finite A] {i₀ : I} {q : (I → A) → A}
    (h : InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w})
    {w w' : ℤ → I → I → A} (hw : IsTower i₀ q w) (hw' : IsTower i₀ q w') {k : ℤ}
    (hb : ∀ j ∈ Icc (k - Nat.card A) k, body i₀ (w j) = body i₀ (w' j)) : w k = w' k := by
  classical
  rw [injOn_body_iff_orbits] at h
  have : Nonempty A := ⟨w 0 i₀ i₀⟩
  have hA : 0 < Nat.card A := Nat.card_pos
  funext i j
  by_cases hij : i ≠ i₀ ∨ j ≠ i₀
  · exact eq_off_corner hw hw' (hb k (by simp)) (hb (k - 1) (mem_Icc.2 ⟨by omega, by omega⟩)) hij
  · obtain ⟨hi, hj⟩ : i = i₀ ∧ j = i₀ := by simpa [not_or] using hij
    have h₁ := hw (k - 1) i₀
    have h₂ := hw' (k - 1) i₀
    rw [sub_add_cancel] at h₁ h₂
    rw [hi, hj, h₁, h₂]
    exact (forall_subsingleton_orbits_iff (feed i₀ q) le_rfl).2.1 h _ _ _ _
      (orbit_of_isTower hw) (orbit_of_isTower hw') _ fun j hj hj' =>
        hb j (mem_Icc.2 ⟨by omega, by omega⟩)

/-- **Forgetting the past.** The bodies determine the tower exactly when every composite of `n` maps
`g_b` is constant, for any test length `n ≥ |A| - 1`. They do so exactly when each layer `w_k` of a
tower is a function of the bodies of the layers `k - |A|, …, k`. -/
theorem injOn_body_iff [Finite A] (i₀ : I) (q : (I → A) → A) {n : ℕ} (hn : Nat.card A - 1 ≤ n) :
    (InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} ↔
      ∀ u : List (Body A i₀), u.length = n →
        ∀ a a', wordMap (feed i₀ q) u a = wordMap (feed i₀ q) u a') ∧
    (InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} ↔
      ∀ w w' : ℤ → I → I → A, IsTower i₀ q w → IsTower i₀ q w' → ∀ k : ℤ,
        (∀ j ∈ Icc (k - Nat.card A) k, body i₀ (w j) = body i₀ (w' j)) → w k = w' k) := by
  refine ⟨by rw [injOn_body_iff_orbits, (forall_subsingleton_orbits_iff _ hn).1],
    fun h w w' hw hw' k hb => eq_of_body_eq_of_injOn h hw hw' hb,
    fun h w hw w' hw' hb => funext fun k => h w w' hw hw' k fun j _ => congrFun hb j⟩

/-- **The length `|A| - 1` is optimal**, for every alphabet with at least two letters and every
index set: some readout has an injective body map and a nonconstant composite of `|A| - 2` maps. -/
theorem exists_injOn_body_and_nonconstant (hA : 2 ≤ Nat.card A) (i₀ : I) :
    ∃ q : (I → A) → A,
      InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w} ∧
      ∃ u : List (Body A i₀), u.length = Nat.card A - 2 ∧
        ∃ a a', wordMap (feed i₀ q) u a ≠ wordMap (feed i₀ q) u a' := by
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  let e := Finite.equivFin A
  let p : Fin (Nat.card A) → Fin (Nat.card A) := fun x => ⟨x - 1, by omega⟩
  let q : (I → A) → A := fun u => e.symm (p (e (u i₀)))
  have hq : ∀ (u : List (Body A i₀)) (a : A),
      (e (wordMap (feed i₀ q) u a) : ℕ) = e a - u.length := by
    intro u
    induction u with
    | nil => intro a; simp [wordMap]
    | cons c u ih =>
      intro a
      have : wordMap (feed i₀ q) (c :: u) a = wordMap (feed i₀ q) u (feed i₀ q c a) := rfl
      rw [this, ih]
      simp [feed, q, p]
      omega
  have h2 : Nat.card A - 2 < Nat.card A := by omega
  let a₀ : A := e.symm ⟨0, by omega⟩
  let a₁ : A := e.symm ⟨Nat.card A - 1, by omega⟩
  refine ⟨q, ((injOn_body_iff i₀ q le_rfl).1).2 fun u hu a a' => ?_,
    List.replicate (Nat.card A - 2) fun _ _ => a₀, by simp, a₀, a₁, fun h => ?_⟩
  · apply e.injective
    apply Fin.ext
    rw [hq, hq, hu]
    omega
  · have := congrArg (fun x => (e x : ℕ)) h
    simp only [hq, List.length_replicate, a₀, a₁, Equiv.apply_symm_apply] at this
    omega

end Tower

/-! ### The layer shift -/

section Topology

/-- The subshift of pairs of a letter sequence and an orbit over it. -/
def orbitShift {A B : Type*} [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B]
    [DiscreteTopology B] (g : B → A → A) : Subshift (B × A) ℤ where
  carrier := {p | (fun k => (p k).2) ∈ orbits g fun k => (p k).1}
  isClosed := by
    have : {p : ℤ → B × A | (fun k => (p k).2) ∈ orbits g fun k => (p k).1} =
        ⋂ k : ℤ, {p | (p (k + 1)).2 = g (p k).1 (p k).2} := by ext p; simp [orbits]
    rw [this]
    refine isClosed_iInter fun k => isClosed_eq ?_ ?_
    · exact continuous_snd.comp (continuous_apply _)
    · exact (continuous_of_discreteTopology (f := fun c : B × A => g c.1 c.2)).comp
        (continuous_apply _)
  mapsTo := by
    intro n p hp k
    simpa [shift_apply, add_assoc] using hp (n + k)

variable {A I : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite I]

/-- The space of towers as a two-sided subshift over the alphabet of tiles; the shift moves the
layers. -/
def towerShift (i₀ : I) (q : (I → A) → A) : Subshift (I → I → A) ℤ where
  carrier := {w | IsTower i₀ q w}
  isClosed := by
    have : {w : ℤ → I → I → A | IsTower i₀ q w} =
        ⋂ k : ℤ, ⋂ j : I, {w | w (k + 1) i₀ j = q (w k j)} := by ext w; simp [IsTower]
    rw [this]
    refine isClosed_iInter fun k => isClosed_iInter fun j => isClosed_eq ?_ ?_
    · exact (continuous_apply j).comp ((continuous_apply i₀).comp (continuous_apply (k + 1)))
    · exact (continuous_of_discreteTopology (f := q)).comp
        ((continuous_apply j).comp (continuous_apply k))
  mapsTo := by
    intro n w hw k j
    simpa [shift_apply, add_assoc] using hw (n + k) j

variable [DecidableEq I]

/-- **Coordinates, topological form.** The towers are conjugate to the pairs `(b, y)` with
`y_{k+1} = g_{b_k}(y_k)`. The conjugacy sends a tower to its bodies and to `y_k = q(w_k(i₀, ·))`;
its inverse is the displayed cell formula, so `b_k` and `b_{k-1}` determine every cell of `w_k`
except the corner `w_k(i₀, i₀) = y_{k-1}`. -/
theorem tower_coordinates (i₀ : I) (q : (I → A) → A) :
    ∃ e : (towerShift i₀ q).carrier ≃ₜ (orbitShift (feed i₀ q)).carrier,
      (∀ w k, (e w : ℤ → Body A i₀ × A) k =
        (body i₀ ((w : ℤ → I → I → A) k), q ((w : ℤ → I → I → A) k i₀))) ∧
      (∀ p k i j, (e.symm p : ℤ → I → I → A) k i j =
        if hi : i = i₀ then
          if hj : j = i₀ then ((p : ℤ → Body A i₀ × A) (k - 1)).2
          else q (((p : ℤ → Body A i₀ × A) (k - 1)).1 ⟨j, hj⟩)
        else ((p : ℤ → Body A i₀ × A) k).1 ⟨i, hi⟩ j) ∧
      ∀ w : (towerShift i₀ q).carrier,
        (e ⟨shift 1 (w : ℤ → I → I → A), (towerShift i₀ q).mapsTo 1 w.2⟩ : ℤ → Body A i₀ × A) =
          shift 1 (e w : ℤ → Body A i₀ × A) := by
  have hcont : ∀ k, Continuous fun p : (orbitShift (feed i₀ q)).carrier =>
      (p : ℤ → Body A i₀ × A) k := fun k => (continuous_apply k).comp continuous_subtype_val
  refine ⟨
    { toFun := fun w => ⟨fun k => (body i₀ ((w : ℤ → I → I → A) k),
        q ((w : ℤ → I → I → A) k i₀)), orbit_of_isTower w.2⟩
      invFun := fun p => ⟨assemble i₀ q (fun k => ((p : ℤ → Body A i₀ × A) k).1)
        fun k => ((p : ℤ → Body A i₀ × A) k).2, isTower_assemble p.2⟩
      left_inv := fun w => Subtype.ext (assemble_eq w.2)
      right_inv := fun p => Subtype.ext ?_
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun k =>
        (continuous_of_discreteTopology (f := fun t : I → I → A => (body i₀ t, q (t i₀)))).comp
          ((continuous_apply k).comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun k => ?_) _ },
    fun w k => rfl, fun p k i j => rfl, fun w => rfl⟩
  · have h := (invOn_assemble i₀ q).2.1.2
      (show (((fun k => ((p : ℤ → Body A i₀ × A) k).1), fun k => ((p : ℤ → Body A i₀ × A) k).2) :
        (ℤ → Body A i₀) × (ℤ → A)) ∈ {p | p.2 ∈ orbits (feed i₀ q) p.1} from p.2)
    exact funext fun k => Prod.ext (congrFun (congrArg Prod.fst h) k)
      (congrFun (congrArg Prod.snd h) k)
  · exact (continuous_of_discreteTopology (f := fun c : (Body A i₀ × A) × (Body A i₀ × A) =>
      fun i j => if hi : i = i₀ then if hj : j = i₀ then c.1.2 else q (c.1.1 ⟨j, hj⟩)
        else c.2.1 ⟨i, hi⟩ j)).comp ((hcont (k - 1)).prodMk (hcont k))

variable [Finite A]

omit [DecidableEq I] in
/-- **The injective case, topological form.** If the bodies determine the tower, the body map is a
conjugacy onto the full shift over the set of bodies. -/
theorem exists_homeomorph_of_injOn_body [Nonempty A] {i₀ : I} {q : (I → A) → A}
    (h : InjOn (fun (w : ℤ → I → I → A) k => body i₀ (w k)) {w | IsTower i₀ q w}) :
    ∃ e : (towerShift i₀ q).carrier ≃ₜ (fullShift (Body A i₀) ℤ).carrier,
      (∀ w k, (e w : ℤ → Body A i₀) k = body i₀ ((w : ℤ → I → I → A) k)) ∧
      ∀ w : (towerShift i₀ q).carrier,
        (e ⟨shift 1 (w : ℤ → I → I → A), (towerShift i₀ q).mapsTo 1 w.2⟩ : ℤ → Body A i₀) =
          shift 1 (e w : ℤ → Body A i₀) := by
  classical
  exact exists_homeomorph_of_letter (S := towerShift i₀ q) (T := fullShift (Body A i₀) ℤ)
    (φ := body i₀) continuous_of_discreteTopology ⟨fun _ _ => mem_univ _, h, surjOn_body i₀ q⟩

end Topology

end D5.S3.ConceptDynamics.Coding.NestedTowers.TowerCoordinates
