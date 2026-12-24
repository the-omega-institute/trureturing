/- GID: D5/S3/Geometry/Convex/MonochromaticEmptyTriangles/SimplexChains
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Hull]
   utility: none
   digest: Barycentric coordinates produce long chains under containment along a common edge. -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Data.Nat.Sqrt
import all D5.S3.Geometry.Convex.MonochromaticEmptyTriangles.SlopeGeometry

/-! Barycentric coordinates produce long chains under containment along a common edge. -/

namespace OrderTriangle

private structure InteriorWeights where
  weight : Fin 3 → ℝ
  pos : ∀ j, 0 < weight j
  total : ∑ j, weight j = 1

private def relation (edge : Fin 3) (p q : InteriorWeights) : Prop :=
  ∀ j, p.weight edge / p.weight j ≤ q.weight edge / q.weight j

private theorem relation_refl (edge : Fin 3) (p : InteriorWeights) : relation edge p p :=
  fun _ => le_rfl

private theorem relation_trans {edge : Fin 3} {p q r : InteriorWeights}
    (hpq : relation edge p q) (hqr : relation edge q r) : relation edge p r :=
  fun j => (hpq j).trans (hqr j)

private theorem weights_eq_of_proportional {p q : InteriorWeights} {c : ℝ}
    (h : ∀ j, p.weight j = c * q.weight j) : p = q := by
  have hs : (∑ j, p.weight j) = c * (∑ j, q.weight j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => h j)
  rw [p.total, q.total, mul_one] at hs
  have hw : p.weight = q.weight := by
    funext j
    simp [h j, ← hs]
  cases p
  cases q
  simp_all

private theorem relation_iff_min {edge : Fin 3} {p q : InteriorWeights} :
    relation edge p q ↔ ∀ j, p.weight edge / q.weight edge ≤ p.weight j / q.weight j := by
  unfold relation
  constructor
  · intro h j
    rw [div_le_div_iff₀ (q.pos edge) (q.pos j)]
    simpa only [mul_comm (q.weight edge) (p.weight j)] using (div_le_div_iff₀ (p.pos j) (q.pos j)).mp (h j)
  · intro h j
    rw [div_le_div_iff₀ (p.pos j) (q.pos j)]
    simpa only [mul_comm (q.weight edge) (p.weight j)] using (div_le_div_iff₀ (q.pos edge) (q.pos j)).mp (h j)

private theorem relation_iff_max {edge : Fin 3} {p q : InteriorWeights} :
    relation edge q p ↔ ∀ j, p.weight j / q.weight j ≤ p.weight edge / q.weight edge := by
  unfold relation
  constructor
  · intro h j
    rw [div_le_div_iff₀ (q.pos j) (q.pos edge)]
    simpa only [mul_comm (q.weight edge) (p.weight j)] using (div_le_div_iff₀ (q.pos j) (p.pos j)).mp (h j)
  · intro h j
    rw [div_le_div_iff₀ (q.pos j) (p.pos j)]
    simpa only [mul_comm (q.weight edge) (p.weight j)] using (div_le_div_iff₀ (q.pos j) (q.pos edge)).mp (h j)

private theorem relation_antisymm {edge : Fin 3} {p q : InteriorWeights}
    (hpq : relation edge p q) (hqp : relation edge q p) : p = q := by
  have hl := relation_iff_min.mp hpq
  have hh := relation_iff_max.mp hqp
  apply weights_eq_of_proportional (c := p.weight edge / q.weight edge)
  intro j
  exact (div_eq_iff (q.pos j).ne').mp (le_antisymm (hh j) (hl j))

private def Comparable (edge : Fin 3) (p q : InteriorWeights) : Prop :=
  relation edge p q ∨ relation edge q p

private theorem two_comparable_edges {p q : InteriorWeights} (hne : p ≠ q) :
    ∃ i j : Fin 3, i ≠ j ∧ Comparable i p q ∧ Comparable j p q := by
  let r (j : Fin 3) := p.weight j / q.weight j
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
  have hmin : relation i p q := relation_iff_min.mpr fun k => hi k (Finset.mem_univ k)
  have hmax : relation j q p := relation_iff_max.mpr fun k => hj k (Finset.mem_univ k)
  refine ⟨i, j, ?_, Or.inl hmin, Or.inr hmax⟩
  rintro rfl
  exact hne (relation_antisymm hmin hmax)

private theorem comparable_of_incomparable {p q : InteriorWeights} (hne : p ≠ q)
    {edge other : Fin 3} (hnot : ¬ Comparable edge p q) (hother : other ≠ edge) :
    Comparable other p q := by
  obtain ⟨i, j, hij, hi, hj⟩ := two_comparable_edges hne
  have hei : edge ≠ i := fun h => hnot (h.symm ▸ hi)
  have hej : edge ≠ j := fun h => hnot (h.symm ▸ hj)
  have hcases : other = i ∨ other = j := by
    by_contra! h
    have h₁ : (other : ℕ) ≠ edge := fun he => hother (Fin.ext he)
    have h₂ : (other : ℕ) ≠ i := fun he => h.1 (Fin.ext he)
    have h₃ : (other : ℕ) ≠ j := fun he => h.2 (Fin.ext he)
    have h₄ : (edge : ℕ) ≠ i := fun he => hei (Fin.ext he)
    have h₅ : (edge : ℕ) ≠ j := fun he => hej (Fin.ext he)
    have h₆ : (i : ℕ) ≠ j := fun he => hij (Fin.ext he)
    omega
  rcases hcases with rfl | rfl
  · exact hi
  · exact hj

private theorem edge_coefficients {edge : Fin 3} {p q : InteriorWeights} (h : relation edge p q) :
    ∃ t : ℝ, ∃ r : Fin 3 → ℝ, 0 ≤ t ∧ (∀ j, 0 ≤ r j) ∧ r edge = 0 ∧
      t + (∑ j, r j) = 1 ∧ ∀ j, p.weight j = t * q.weight j + r j := by
  let t := p.weight edge / q.weight edge
  let r (j : Fin 3) := p.weight j - t * q.weight j
  have hmin := relation_iff_min.mp h
  refine ⟨t, r, (div_pos (p.pos edge) (q.pos edge)).le,
    fun j => sub_nonneg.mpr ((le_div_iff₀ (q.pos j)).mp (hmin j)), ?_, ?_, ?_⟩
  · dsimp [r, t]
    rw [div_mul_cancel₀ _ (q.pos edge).ne', sub_self]
  · simp [r, Finset.sum_sub_distrib, ← Finset.mul_sum, p.total, q.total]
  · intro j
    dsimp [r]
    ring

private def oppositeEdge (vertices : Fin 3 → ℝ × ℝ) (edge : Fin 3) : Set (ℝ × ℝ) :=
  vertices '' {j | j ≠ edge}

private def location (vertices : Fin 3 → ℝ × ℝ) (p : InteriorWeights) : ℝ × ℝ :=
  ∑ j, p.weight j • vertices j

private theorem location_mem_edge_triangle (vertices : Fin 3 → ℝ × ℝ) {edge : Fin 3}
    {p q : InteriorWeights} (h : relation edge p q) :
    location vertices p ∈ convexHull ℝ (insert (location vertices q) (oppositeEdge vertices edge)) := by
  classical
  obtain ⟨t, r, ht, hr, hzero, hsum, hp⟩ := edge_coefficients h
  let w : Option (Fin 3) → ℝ := Option.elim' t r
  let z : Option (Fin 3) → ℝ × ℝ :=
    Option.elim' (location vertices q) (fun j => if j = edge then location vertices q else vertices j)
  apply mem_convexHull_of_exists_fintype w z
  · intro i
    cases i with
    | none => exact ht
    | some j => exact hr j
  · rw [Fintype.sum_option]
    exact hsum
  · intro i
    cases i with
    | none => exact Set.mem_insert _ _
    | some j =>
      by_cases hj : j = edge
      · simp [z, hj]
      · have hm : vertices j ∈ oppositeEdge vertices edge := ⟨j, hj, rfl⟩
        exact Set.mem_insert_of_mem _ (by simpa [z, hj] using hm)
  · rw [Fintype.sum_option]
    change t • location vertices q +
      (∑ j, r j • (if j = edge then location vertices q else vertices j)) = location vertices p
    have hres : (∑ j, r j • (if j = edge then location vertices q else vertices j)) =
        ∑ j, r j • vertices j := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = edge
      · subst j
        simp [hzero]
      · simp [hj]
    rw [hres]
    unfold location
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp j, add_smul, mul_smul]

end OrderTriangle

namespace OrderTriangle

private noncomputable def endChains (S : Finset InteriorWeights) (edge : Fin 3) (p : InteriorWeights) :
    Finset (Finset InteriorWeights) := by
  classical
  exact S.powerset.filter (fun C => p ∈ C ∧ (∀ q ∈ C, relation edge q p) ∧
    IsChain (relation edge) (C : Set InteriorWeights))

@[simp] private theorem mem_endChains {S : Finset InteriorWeights} {edge : Fin 3}
    {p : InteriorWeights} {C : Finset InteriorWeights} :
    C ∈ endChains S edge p ↔ C ⊆ S ∧ p ∈ C ∧ (∀ q ∈ C, relation edge q p) ∧
      IsChain (relation edge) (C : Set InteriorWeights) := by
  classical
  simp [endChains]

private noncomputable def rank (S : Finset InteriorWeights) (edge : Fin 3) (p : InteriorWeights) : ℕ :=
  (endChains S edge p).sup Finset.card

private theorem singleton_endChain {S : Finset InteriorWeights} {edge : Fin 3}
    {p : InteriorWeights} (hp : p ∈ S) :
    {p} ∈ endChains S edge p := by
  classical
  refine mem_endChains.mpr ⟨Finset.singleton_subset_iff.mpr hp, by simp, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact relation_refl edge p
  · simp

private theorem rank_pos {S : Finset InteriorWeights} {edge : Fin 3} {p : InteriorWeights}
    (hp : p ∈ S) : 0 < rank S edge p := by
  classical
  have h : ({p} : Finset InteriorWeights).card ≤ rank S edge p :=
    Finset.le_sup (f := Finset.card) (singleton_endChain hp)
  rw [Finset.card_singleton] at h
  exact h

private theorem exists_rank_chain {S : Finset InteriorWeights} {edge : Fin 3} {p : InteriorWeights}
    (hp : p ∈ S) : ∃ C ∈ endChains S edge p, C.card = rank S edge p := by
  classical
  obtain ⟨C, hC, h⟩ :=
    (endChains S edge p).exists_mem_eq_sup ⟨{p}, singleton_endChain hp⟩ Finset.card
  exact ⟨C, hC, h.symm⟩

private theorem rank_strict {S : Finset InteriorWeights} {edge : Fin 3} {p q : InteriorWeights}
    (hp : p ∈ S) (hq : q ∈ S) (hne : p ≠ q) (hpq : relation edge p q) :
    rank S edge p < rank S edge q := by
  classical
  obtain ⟨C, hC, hcard⟩ := exists_rank_chain (edge := edge) hp
  obtain ⟨hCS, _, hrel, hchain⟩ := mem_endChains.mp hC
  have hnot : q ∉ C := fun h => hne (relation_antisymm hpq (hrel q h))
  have hrel' : ∀ z ∈ insert q C, relation edge z q := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he | hz
    · subst z
      exact relation_refl edge q
    · exact relation_trans (hrel z hz) hpq
  have hC' : insert q C ∈ endChains S edge q := by
    refine mem_endChains.mpr ⟨Finset.insert_subset_iff.mpr ⟨hq, hCS⟩,
      Finset.mem_insert_self _ _, hrel', ?_⟩
    rw [Finset.coe_insert]
    exact hchain.insert (fun z hz _ => Or.inr (relation_trans (hrel z hz) hpq))
  have hbound : (insert q C).card ≤ rank S edge q := Finset.le_sup (f := Finset.card) hC'
  rw [Finset.card_insert_of_notMem hnot, hcard] at hbound
  exact hbound

private theorem exists_long_edge_chain (S : Finset InteriorWeights) (k : ℕ) (hk : 0 < k)
    (hsize : (k - 1)^2 < S.card) :
    ∃ edge : Fin 3, ∃ C : Finset InteriorWeights,
      C ⊆ S ∧ k ≤ C.card ∧ IsChain (relation edge) (C : Set InteriorWeights) := by
  classical
  by_cases hsome : ∃ C : Finset InteriorWeights,
      C ⊆ S ∧ k ≤ C.card ∧ IsChain (relation (0 : Fin 3)) (C : Set InteriorWeights)
  · exact ⟨0, hsome⟩
  have hmaps : ∀ p ∈ S, rank S (0 : Fin 3) p ∈ Finset.Icc 1 (k - 1) := by
    intro p hp
    rw [Finset.mem_Icc]
    refine ⟨rank_pos hp, ?_⟩
    by_contra! hb
    obtain ⟨C, hC, hcard⟩ := exists_rank_chain (edge := (0 : Fin 3)) hp
    obtain ⟨hCS, _, _, hchain⟩ := mem_endChains.mp hC
    exact hsome ⟨C, hCS, by omega, hchain⟩
  have hcount : (Finset.Icc 1 (k - 1)).card * (k - 1) < S.card := by
    rw [Nat.card_Icc]
    have he : k - 1 + 1 - 1 = k - 1 := by omega
    simpa only [he, pow_two] using hsize
  obtain ⟨n, _, hn⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcount
  let C := S.filter fun p => rank S (0 : Fin 3) p = n
  refine ⟨1, C, Finset.filter_subset _ _, by change k - 1 < C.card at hn; omega, ?_⟩
  intro p hp q hq hne
  have hp' := Finset.mem_filter.mp hp
  have hq' := Finset.mem_filter.mp hq
  have hnot : ¬ Comparable (0 : Fin 3) p q := by
    rintro (hpq | hqp)
    · have hh := rank_strict hp'.1 hq'.1 hne hpq
      rw [hp'.2, hq'.2] at hh
      exact (lt_irrefl _) hh
    · have hh := rank_strict hq'.1 hp'.1 hne.symm hqp
      rw [hp'.2, hq'.2] at hh
      exact (lt_irrefl _) hh
  exact comparable_of_incomparable hne hnot (by decide : (1 : Fin 3) ≠ 0)

private theorem square_root_chain (S : Finset InteriorWeights) (hS : S.Nonempty) :
    ∃ edge : Fin 3, ∃ C : Finset InteriorWeights, C ⊆ S ∧ S.card ≤ C.card ^ 2 ∧
      IsChain (relation edge) (C : Set InteriorWeights) := by
  let k := (S.card - 1).sqrt + 1
  have hk : 0 < k := Nat.zero_lt_succ _
  have hS₀ := Finset.card_pos.mpr hS
  have hs := Nat.sqrt_le' (S.card - 1)
  have hsize : (k - 1)^2 < S.card := by
    change (((S.card - 1).sqrt + 1) - 1)^2 < S.card
    rw [Nat.add_sub_cancel]
    exact hs.trans_lt (by omega)
  obtain ⟨edge, C, hCS, hcard, hchain⟩ := exists_long_edge_chain S k hk hsize
  have h₁ : S.card - 1 < k ^ 2 := Nat.lt_succ_sqrt' _
  have h₂ : S.card ≤ k ^ 2 := by omega
  exact ⟨edge, C, hCS, h₂.trans (Nat.pow_le_pow_left hcard _), hchain⟩

end OrderTriangle

namespace OrderTriangle

private abbrev Pt := ℝ × ℝ
private abbrev Weights := Fin 3 → ℝ

private def evaluate (v : Fin 3 → Pt) (w : Weights) : Pt :=
  ∑ j, w j • v j

private theorem evaluate_eq_affineCombination (v : Fin 3 → Pt) (w : Weights)
    (hw : (∑ j, w j) = 1) :
    evaluate v w = Finset.univ.affineCombination ℝ v w := by
  simpa [evaluate, vsub_eq_sub] using
    Finset.univ.sum_smul_vsub_const_eq_affineCombination_vsub w v (0 : Pt) hw

private theorem evaluate_injective_on_normalized {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    {a b : Weights} (ha : (∑ j, a j) = 1) (hb : (∑ j, b j) = 1)
    (h : evaluate v a = evaluate v b) : a = b :=
  (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).1 hv a b ha hb
    ((evaluate_eq_affineCombination v a ha).symm.trans (h.trans (evaluate_eq_affineCombination v b hb)))

private theorem weights_of_hull {v : Fin 3 → Pt} (hv : Function.Injective v) {x : Pt}
    (hx : x ∈ convexHull ℝ (Set.range v)) :
    ∃ w : Weights, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ evaluate v w = x := by
  classical
  let V : Finset Pt := Finset.univ.image v
  have hV : (V : Set Pt) = Set.range v := by simp [V]
  rw [← hV, Finset.mem_convexHull'] at hx
  obtain ⟨w, h₀, h₁, hx⟩ := hx
  refine ⟨fun j => w (v j), fun j => h₀ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)), ?_, ?_⟩
  · rw [← Finset.sum_image (f := w) (s := Finset.univ) hv.injOn]
    exact h₁
  · unfold evaluate
    rw [← Finset.sum_image (f := fun y => w y • y) (s := Finset.univ) hv.injOn]
    exact hx

private theorem evaluate_mem_hull (v : Fin 3 → Pt) {w : Weights}
    (h₀ : ∀ j, 0 ≤ w j) (h₁ : (∑ j, w j) = 1) : evaluate v w ∈ convexHull ℝ (Set.range v) :=
  mem_convexHull_of_exists_fintype w v h₀ h₁ Set.mem_range_self rfl

private def child (v : Fin 3 → Pt) (q : InteriorWeights) (i : Fin 3) : Fin 3 → Pt :=
  fun j => if j = i then location v q else v j

private def residual (i : Fin 3) (w : Weights) (j : Fin 3) : ℝ :=
  if j = i then 0 else w j

private def lifted (q : InteriorWeights) (i : Fin 3) (w : Weights) (j : Fin 3) : ℝ :=
  w i * q.weight j + residual i w j

private theorem residual_sum (i : Fin 3) (w : Weights) : (∑ j, residual i w j) + w i = ∑ j, w j := by
  have h₀ : (∑ j, residual i w j) = ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, w j := by
    rw [← Finset.sum_erase_add Finset.univ (residual i w) (Finset.mem_univ i)]
    simp only [residual, ite_true, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  rw [h₀, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

private theorem lifted_sum (q : InteriorWeights) (i : Fin 3) (w : Weights) :
    (∑ j, lifted q i w j) = ∑ j, w j := by
  unfold lifted
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, q.total, mul_one, add_comm, residual_sum]

private theorem lifted_injective (q : InteriorWeights) (i : Fin 3) : Function.Injective (lifted q i) := by
  intro a b he
  have hi := congrFun he i
  simp only [lifted, residual, ite_true, add_zero] at hi
  have hai : a i = b i := (mul_left_inj' (q.pos i).ne').mp hi
  funext j
  by_cases hj : j = i
  · simpa [hj] using hai
  · have hj' := congrFun he j
    simpa [lifted, residual, hj, hai] using hj'

private theorem evaluate_lifted (v : Fin 3 → Pt) (q : InteriorWeights) (i : Fin 3) (w : Weights) :
    evaluate v (lifted q i w) = evaluate (child v q i) w := by
  have hres : (∑ j, (residual i w j) • v j) = ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, w j • v j := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => residual i w j • v j) (Finset.mem_univ i)]
    simp only [residual, ite_true, zero_smul, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  unfold evaluate
  simp only [lifted, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hres, ← Finset.sum_erase_add Finset.univ (fun j => w j • child v q i j) (Finset.mem_univ i)]
  have hc : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, w j • child v q i j) =
      ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase i, w j • v j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [child, (Finset.mem_erase.mp hj).1]
  rw [hc]
  simp only [child, ite_true, location]
  exact add_comm _ _

private theorem child_independent {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i : Fin 3) : AffineIndependent ℝ (child v q i) := by
  apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ (child v q i)).2
  intro a b ha hb he
  apply lifted_injective q i
  apply evaluate_injective_on_normalized hv ((lifted_sum q i a).trans ha) ((lifted_sum q i b).trans hb)
  rw [evaluate_lifted, evaluate_lifted, evaluate_eq_affineCombination _ _ ha,
    evaluate_eq_affineCombination _ _ hb, he]

private theorem weights_from_min (q : InteriorWeights) (i : Fin 3) (a : Weights)
    (ha : ∀ j, 0 ≤ a j)
    (hi : ∀ j, a i / q.weight i ≤ a j / q.weight j) :
    ∃ w : Weights, (∀ j, 0 ≤ w j) ∧ lifted q i w = a := by
  let t := a i / q.weight i
  let w (j : Fin 3) := if j = i then t else a j - t * q.weight j
  refine ⟨w, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simp only [w, hj, ite_true]
      exact div_nonneg (ha _) (q.pos _).le
    · simp only [w, hj, ite_false]
      exact sub_nonneg.mpr ((le_div_iff₀ (q.pos j)).mp (hi j))
  · funext j
    by_cases hj : j = i
    · subst j
      simp [lifted, w, residual, t, div_mul_cancel₀ _ (q.pos i).ne']
    · simp [lifted, w, residual, hj]

private theorem lifted_min (q : InteriorWeights) (i : Fin 3) {w : Weights}
    (h₀ : ∀ j, 0 ≤ w j) :
    ∀ j, lifted q i w i / q.weight i ≤ lifted q i w j / q.weight j := by
  intro j
  have hb : 0 ≤ residual i w j := by
    by_cases hji : j = i
    · simp [residual, hji]
    · simpa [residual, hji] using h₀ j
  have h_at : lifted q i w i / q.weight i = w i := by
    simp [lifted, residual, mul_div_cancel_right₀ _ (q.pos i).ne']
  rw [h_at]
  exact (le_div_iff₀ (q.pos j)).mpr (le_add_of_nonneg_right hb)

private theorem mem_child_iff {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i : Fin 3) {a : Weights} (ha₀ : ∀ j, 0 ≤ a j) (ha₁ : (∑ j, a j) = 1) :
    evaluate v a ∈ convexHull ℝ (Set.range (child v q i)) ↔
      ∀ j, a i / q.weight i ≤ a j / q.weight j := by
  constructor
  · intro h
    obtain ⟨w, h₀, h₁, hw⟩ := weights_of_hull (child_independent hv q i).injective h
    have he := evaluate_injective_on_normalized hv ((lifted_sum q i w).trans h₁) ha₁
      ((evaluate_lifted v q i w).trans hw)
    rw [← he]
    exact lifted_min q i h₀
  · intro hi
    obtain ⟨w, h₀, hwa⟩ := weights_from_min q i a ha₀ hi
    have h₁ : (∑ j, w j) = 1 := by rwa [← lifted_sum q i w, hwa]
    rw [← hwa, evaluate_lifted]
    exact evaluate_mem_hull (child v q i) h₀ h₁

private theorem child_hulls_cover {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) :
    convexHull ℝ (Set.range v) = ⋃ i : Fin 3, convexHull ℝ (Set.range (child v q i)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha₀, ha₁, rfl⟩ := weights_of_hull hv.injective hx
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun j => a j / q.weight j) Finset.univ_nonempty
    exact Set.mem_iUnion.mpr ⟨i, (mem_child_iff hv q i ha₀ ha₁).2
      (fun j => hi j (Finset.mem_univ j))⟩
  · apply Set.iUnion_subset
    intro i
    apply convexHull_min _ (convex_convexHull _ _)
    rintro y ⟨j, rfl⟩
    by_cases hj : j = i
    · simp only [child, hj, ite_true]
      exact evaluate_mem_hull v (fun j => (q.pos j).le) q.total
    · exact subset_convexHull ℝ _ ⟨j, by simp [child, hj]⟩

private theorem child_hull_subset {v : Fin 3 → Pt} (q : InteriorWeights) (i : Fin 3) :
    convexHull ℝ (Set.range (child v q i)) ⊆ convexHull ℝ (Set.range v) := by
  apply convexHull_min _ (convex_convexHull _ _)
  rintro x ⟨j, rfl⟩
  by_cases hj : j = i
  · simp only [child, hj, ite_true]
    exact evaluate_mem_hull v (fun j => (q.pos j).le) q.total
  · exact subset_convexHull ℝ _ ⟨j, by simp [child, hj]⟩

private theorem third_index (i j : Fin 3) (hij : i ≠ j) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;>
    first
    | contradiction
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

private theorem fin3_other_eq {i j k l : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) : l = k := by
  apply Fin.ext
  have h1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have h2 : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
  have h3 : (k : ℕ) ≠ j := fun h => hkj (Fin.ext h)
  have h4 : (l : ℕ) ≠ i := fun h => hli (Fin.ext h)
  have h5 : (l : ℕ) ≠ j := fun h => hlj (Fin.ext h)
  omega

private theorem child_intersection_segment {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {x : Pt} (hi : x ∈ convexHull ℝ (Set.range (child v q i)))
    (hj : x ∈ convexHull ℝ (Set.range (child v q j))) :
    x ∈ segment ℝ (location v q) (v k) := by
  obtain ⟨a, ha₀, ha₁, rfl⟩ := weights_of_hull hv.injective (child_hull_subset q i hi)
  have hi' := (mem_child_iff hv q i ha₀ ha₁).mp hi
  have hj' := (mem_child_iff hv q j ha₀ ha₁).mp hj
  let t := a i / q.weight i
  let w (l : Fin 3) := a l - t * q.weight l
  have ht : 0 ≤ t := div_nonneg (ha₀ _) (q.pos _).le
  have hw (l : Fin 3) : 0 ≤ w l :=
    sub_nonneg.mpr ((le_div_iff₀ (q.pos l)).mp (hi' l))
  have hi₀ : w i = 0 := by
    dsimp [w, t]
    rw [div_mul_cancel₀ _ (q.pos i).ne', sub_self]
  have hj₀ : w j = 0 := by
    have hratio := le_antisymm (hj' i) (hi' j)
    exact sub_eq_zero.mpr ((div_eq_iff (q.pos j).ne').mp hratio)
  have hzero (l : Fin 3) (hl : l ≠ k) : w l = 0 := by
    by_cases hli : l = i
    · simpa [hli] using hi₀
    · by_cases hlj : l = j
      · simpa [hlj] using hj₀
      · exact False.elim (hl (fin3_other_eq hij hki hkj hli hlj))
  have hsum : t + ∑ l, w l = 1 := by
    simp [w, Finset.sum_sub_distrib, ← Finset.mul_sum, ha₁, q.total]
  have hsum₁ : (∑ l, w l) = w k := Finset.sum_eq_single k (fun l _ hl => hzero l hl) (by simp)
  have hsum₂ : (∑ l, w l • v l) = w k • v k :=
    Finset.sum_eq_single k (fun l _ hl => by rw [hzero l hl, zero_smul]) (by simp)
  rw [hsum₁] at hsum
  have hpoint : evaluate v a = t • location v q + w k • v k := by
    rw [← hsum₂]
    unfold evaluate location
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← mul_smul, ← add_smul]
    congr 1
    dsimp [w]
    ring
  rw [segment_eq_image]
  refine ⟨w k, ⟨hw k, by linarith⟩, ?_⟩
  change (1 - w k) • location v q + w k • v k = evaluate v a
  rw [show 1 - w k = t by linarith, hpoint]

private def cornerWeights (i : Fin 3) : Weights := fun j => if j = i then 1 else 0

private theorem corner_sum (i : Fin 3) : (∑ j, cornerWeights i j) = 1 := by
  simp [cornerWeights]

private theorem corner_evaluate (v : Fin 3 → Pt) (i : Fin 3) :
    evaluate v (cornerWeights i) = v i := by
  simp [evaluate, cornerWeights, ite_smul]

private theorem vertex_mem_child_iff {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i j : Fin 3) :
    v j ∈ convexHull ℝ (Set.range (child v q i)) ↔ j ≠ i := by
  constructor
  · intro h he
    subst j
    rw [← corner_evaluate v i] at h
    have hm := (mem_child_iff hv q i (a := cornerWeights i)
      (fun j => by unfold cornerWeights; split <;> norm_num) (corner_sum i)).mp h
    obtain ⟨j, hj, _⟩ := third_index i (i + 1) (by fin_cases i <;> decide)
    have hc := hm j
    simp only [cornerWeights, ite_true, hj, ite_false, zero_div] at hc
    exact (one_div_pos.mpr (q.pos i)).not_ge hc
  · intro h
    exact subset_convexHull ℝ _ ⟨j, by simp [child, h]⟩

private theorem center_not_vertex {v : Fin 3 → Pt} (hv : AffineIndependent ℝ v)
    (q : InteriorWeights) (i : Fin 3) : location v q ≠ v i := by
  intro h
  have hm : location v q ∈ convexHull ℝ (Set.range (child v q i)) :=
    subset_convexHull ℝ _ ⟨i, by simp [child]⟩
  rw [h] at hm
  exact ((vertex_mem_child_iff hv q i i).mp hm) rfl

private theorem interior_weights_in_child (v : Fin 3 → Pt) {p q : InteriorWeights} {i : Fin 3}
    (h : ∀ j, j ≠ i → p.weight i / q.weight i < p.weight j / q.weight j) :
    ∃ w : InteriorWeights, location (child v q i) w = location v p := by
  have hl (j : Fin 3) : p.weight i / q.weight i ≤ p.weight j / q.weight j := by
    by_cases hj : j = i
    · simp [hj]
    · exact (h j hj).le
  obtain ⟨w, _, hw⟩ := weights_from_min q i p.weight (fun j => (p.pos j).le) hl
  have hieq := congrFun hw i
  simp only [lifted, residual, ite_true, add_zero] at hieq
  have hi : w i = p.weight i / q.weight i := (eq_div_iff (q.pos i).ne').2 hieq
  have hwpos (j : Fin 3) : 0 < w j := by
    by_cases hj : j = i
    · rw [hj, hi]
      exact div_pos (p.pos _) (q.pos _)
    · have hlt := (lt_div_iff₀ (q.pos j)).mp (h j hj)
      rw [← hi] at hlt
      have he := congrFun hw j
      simp only [lifted, residual, hj, ite_false] at he
      linarith
  have hsum : (∑ j, w j) = 1 := by rw [← lifted_sum q i w, hw, p.total]
  refine ⟨⟨w, hwpos, hsum⟩, ?_⟩
  change evaluate (child v q i) w = evaluate v p.weight
  rw [← evaluate_lifted, hw]

end OrderTriangle
