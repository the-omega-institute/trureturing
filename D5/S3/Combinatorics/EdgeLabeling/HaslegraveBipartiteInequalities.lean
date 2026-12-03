/- GID: D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities
   generality: G
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Bipartite sign change and an odd-center fold bound the two graph indices. -/

/-
admission_basis: escape-witness (diffIndex_le_sumIndex_sub_one)
escape_witness: diffIndex_le_sumIndex_sub_one
proof_shape: content. Sign change and the primitive odd-shift fold construct global injections.
Direct frozen dependencies: none.
-/

module

public import D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
The inequalities for finite bipartite graphs in Haslegrave's sum and difference indices.
Both indices use the separate minima over injective integer labels from HaslegraveIndexCore.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore

open Finset

public noncomputable section

/-- The nonnegative integer gcd of the shifts from the chosen sum. -/
private def shiftGcd (S : Finset ℤ) (s₀ : ℤ) : ℤ := S.gcd (· - s₀)

/-- The normalized shift of a sum. -/
private def normalizedShift (S : Finset ℤ) (s₀ s : ℤ) : ℤ := (s - s₀) / shiftGcd S s₀

private theorem shiftGcd_pos {S : Finset ℤ} {s₀ : ℤ} (hS : 2 ≤ S.card) :
    0 < shiftGcd S s₀ := by
  have hn : ∃ s ∈ S, s - s₀ ≠ 0 := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
    by_cases h : a = s₀
    · exact ⟨b, hb, sub_ne_zero.mpr (fun e => hab (h.trans e.symm))⟩
    · exact ⟨a, ha, sub_ne_zero.mpr h⟩
  exact lt_of_le_of_ne Finset.Int.finsetGcd_nonneg (Finset.gcd_ne_zero_iff.mpr hn).symm

private theorem shiftGcd_mul_normalizedShift {S : Finset ℤ} (s₀ : ℤ) {s : ℤ} (hs : s ∈ S) :
    shiftGcd S s₀ * normalizedShift S s₀ s = s - s₀ := by
  rw [mul_comm]
  exact Int.ediv_mul_cancel (S.gcd_dvd (f := (· - s₀)) hs)

private theorem normalizedSums_spec {S : Finset ℤ} {s₀ : ℤ} (hs₀ : s₀ ∈ S) (hS : 2 ≤ S.card) :
    let T := S.image (normalizedShift S s₀)
    0 ∈ T ∧ T.card = S.card ∧ T.gcd id = 1 := by
  dsimp only
  refine ⟨mem_image.mpr ⟨s₀, hs₀, by simp [normalizedShift]⟩,
    card_image_of_injOn ?_, ?_⟩
  · intro a ha b hb hab
    have he := congrArg (shiftGcd S s₀ * ·) hab
    rw [shiftGcd_mul_normalizedShift s₀ ha, shiftGcd_mul_normalizedShift s₀ hb] at he
    exact sub_left_injective he
  · rw [gcd_image]
    apply Finset.extract_gcd' (· - s₀)
    · exact Finset.gcd_ne_zero_iff.mp (shiftGcd_pos (s₀ := s₀) hS).ne'
    · intro s hs
      exact (shiftGcd_mul_normalizedShift s₀ hs).symm

private theorem exists_odd_mem_of_gcd_eq_one {T : Finset ℤ} (hT : T.gcd id = 1) :
    ∃ t ∈ T, Odd t := by
  by_contra! hn
  have hd : (2 : ℤ) ∣ T.gcd id := T.dvd_gcd fun t ht =>
    Int.dvd_iff_emod_eq_zero.mpr (Int.even_iff.mp (Int.not_odd_iff_even.mp (hn t ht)))
  rw [hT] at hd
  omega

private theorem card_folded_sums_le {T : Finset ℤ} {t : ℤ} (h₀ : 0 ∈ T) (ht : t ∈ T)
    (hne : t ≠ 0) :
    (T.image (fun z => (2 * z - t).natAbs)).card ≤ T.card - 1 := by
  let fold : ℤ → ℕ := fun z => (2 * z - t).natAbs
  have hfold : fold t = fold 0 := by
    change (2 * t - t).natAbs = (2 * 0 - t).natAbs
    rw [show 2 * t - t = t by omega, show 2 * (0 : ℤ) - t = -t by omega, Int.natAbs_neg]
  have he : T.image fold = (T.erase t).image fold := by
    apply Subset.antisymm
    · intro d hd
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
      by_cases h : z = t
      · subst z
        exact mem_image.mpr ⟨0, mem_erase.mpr ⟨Ne.symm hne, h₀⟩, hfold.symm⟩
      · exact mem_image.mpr ⟨z, mem_erase.mpr ⟨h, hz⟩, rfl⟩
    · exact image_mono fold (erase_subset _ _)
  change (T.image fold).card ≤ T.card - 1
  rw [he, ← card_erase_of_mem ht]
  exact card_image_le

variable {V : Type*} {G : SimpleGraph V}

/-- Divisibility of label increments along edges propagates throughout each component. -/
private theorem dvd_sub_of_connectedComponent_eq {w : V → ℤ} {h : ℤ}
    (hd : ∀ ⦃u v⦄, G.Adj u v → h ∣ w v - w u) {u v : V}
    (hc : G.connectedComponentMk u = G.connectedComponentMk v) : h ∣ w v - w u := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hc
  clear hc
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    rw [show w c - w a = (w b - w a) + (w c - w b) by omega]
    exact dvd_add (hd e) ih

/-- Reflect the second color about the chosen sum. -/
private def reflectedLabel (C : G.Coloring (Fin 2)) (f : V → ℤ) (s₀ : ℤ) (v : V) : ℤ :=
  if C v = 0 then f v else s₀ - f v

private theorem colors_of_adj (C : G.Coloring (Fin 2)) {u v : V} (e : G.Adj u v) :
    (C u = 0 ∧ C v ≠ 0) ∨ (C v = 0 ∧ C u ≠ 0) := by
  have h := C.valid e
  by_cases hu : C u = 0
  · exact Or.inl ⟨hu, fun hv => h (hu.trans hv.symm)⟩
  · right
    refine ⟨?_, hu⟩
    by_contra hv
    exact h (Fin.ext (by
      have hxu : (C u).val ≠ 0 := fun e => hu (Fin.ext e)
      have hxv : (C v).val ≠ 0 := fun e => hv (Fin.ext e)
      have hbu := (C u).isLt
      have hbv := (C v).isLt
      omega))

/-- A common modulus of edge-sum shifts gives a common residue of reflected labels
in each connected component. -/
private theorem dvd_reflectedLabel_sub_of_connectedComponent_eq (C : G.Coloring (Fin 2))
    (f : V → ℤ) {s₀ h : ℤ} (hd : ∀ ⦃u v⦄, G.Adj u v → h ∣ f u + f v - s₀)
    {u v : V} (hc : G.connectedComponentMk u = G.connectedComponentMk v) :
    h ∣ reflectedLabel C f s₀ v - reflectedLabel C f s₀ u := by
  apply dvd_sub_of_connectedComponent_eq (G := G) (h := h) (w := reflectedLabel C f s₀) ?_ hc
  intro a b e
  obtain ⟨ha, hb⟩ | ⟨hb, ha⟩ := colors_of_adj C e
  · simpa only [reflectedLabel, ite_eq_left ha, ite_eq_right hb,
      show s₀ - f b - f a = -(f a + f b - s₀) by omega, Int.dvd_neg] using hd e
  · simpa only [reflectedLabel, ite_eq_right ha, ite_eq_left hb,
      show f b - (s₀ - f a) = f a + f b - s₀ by omega] using hd e

variable [Fintype V]

private theorem label_bounds (f : V → ℤ) :
    ∃ M : ℤ, 0 ≤ M ∧ ∀ v, -M ≤ f v ∧ f v ≤ M := by
  classical
  let M := univ.sup (fun v : V => (f v).natAbs)
  refine ⟨(M : ℤ), Int.natCast_nonneg _, fun v => ?_⟩
  have hm : ((f v).natAbs : ℤ) ≤ (M : ℤ) :=
    Int.ofNat_le.mpr (le_sup (f := fun v : V => (f v).natAbs) (mem_univ v))
  obtain hv | hv := Int.natAbs_eq (f v) <;> omega

/-- Translate component labelings into disjoint intervals. This includes singleton components
and preserves every signed edge difference. -/
private theorem exists_injective_component_translation (w : V → ℤ)
    (hw : ∀ ⦃u v⦄, G.connectedComponentMk u = G.connectedComponentMk v → w u = w v → u = v) :
    ∃ c : G.ConnectedComponent → ℤ,
      Function.Injective (fun v => w v + c (G.connectedComponentMk v)) ∧
      ∀ ⦃u v⦄, G.Adj u v →
        (w v + c (G.connectedComponentMk v)) - (w u + c (G.connectedComponentMk u)) =
          w v - w u := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  let e := Fintype.equivFin G.ConnectedComponent
  obtain ⟨M, hM, hb⟩ := label_bounds w
  let stride : ℤ := 2 * M + 1
  let index : V → ℤ := fun v => (e (G.connectedComponentMk v)).val
  refine ⟨fun c => ((e c).val : ℤ) * stride, ?_, ?_⟩
  swap
  · intro u v huv
    rw [SimpleGraph.ConnectedComponent.sound huv.reachable]
    omega
  intro u v huv
  change w u + index u * stride = w v + index v * stride at huv
  have ordered (a b : V) (hab : index a < index b) :
      w a + index a * stride < w b + index b * stride := by
    have hmul := mul_le_mul_of_nonneg_right (show index a + 1 ≤ index b by omega)
      (show 0 ≤ stride by dsimp [stride]; omega)
    rw [add_mul, one_mul] at hmul
    obtain ⟨_, ha⟩ := hb a
    obtain ⟨hb', _⟩ := hb b
    dsimp [stride] at hmul ⊢
    omega
  by_cases he : index u = index v
  · have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
      e.injective (Fin.ext (Int.ofNat_inj.mp he))
    apply hw hc
    rw [he] at huv
    omega
  · obtain hlt | hgt := lt_or_gt_of_ne he
    · exact ((ordered u v hlt).ne huv).elim
    · exact ((ordered v u hgt).ne huv.symm).elim

/-- From any injective labeling, an injective bipartite sign change bounds the
new sum set by the two signed images of the original difference set. -/
private theorem exists_edgeSums_card_le_twice_edgeDiffs (hG : G.IsBipartite) {f : V → ℤ}
    (hf : Function.Injective f) :
    ∃ g : V → ℤ, Function.Injective g ∧
      (edgeSums G g).card ≤ 2 * (edgeDiffs G f).card := by
  obtain ⟨C⟩ := hG
  obtain ⟨M, _, hb⟩ := label_bounds f
  let p : V → ℤ := fun v => f v + (M + 1)
  have hp (v : V) : 0 < p v := by
    have := (hb v).1
    dsimp [p]
    omega
  let g : V → ℤ := fun v => if C v = 0 then p v else -p v
  refine ⟨g, ?_, ?_⟩
  · intro u v huv
    apply hf
    have hu := hp u
    have hv := hp v
    dsimp only [g] at huv
    split_ifs at huv <;> dsimp [p] at huv hu hv <;> omega
  · let D := edgeDiffs G f
    let pos : ℕ → ℤ := Int.ofNat
    let neg : ℕ → ℤ := fun d => -(d : ℤ)
    have hs : edgeSums G g ⊆ D.image pos ∪ D.image neg := by
      intro x hx
      obtain ⟨u, v, e, rfl⟩ := (mem_edgeSums G g x).mp hx
      have hdiff (a b : V) (e' : G.Adj a b) :
          f b - f a ∈ D.image pos ∪ D.image neg := by
        have hd : (f b - f a).natAbs ∈ D :=
          (mem_edgeDiffs G f _).mpr ⟨a, b, e', rfl⟩
        obtain he | he := Int.natAbs_eq (f b - f a)
        · exact mem_union_left _ (mem_image.mpr ⟨_, hd, he.symm⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨_, hd, he.symm⟩)
      obtain ⟨hu, hv⟩ | ⟨hv, hu⟩ := colors_of_adj C e
      · simpa only [g, ite_eq_left hu, ite_eq_right hv, p,
          show f u + (M + 1) + -(f v + (M + 1)) = f u - f v by omega]
          using hdiff v u e.symm
      · simpa only [g, ite_eq_right hu, ite_eq_left hv, p,
          show -(f u + (M + 1)) + (f v + (M + 1)) = f v - f u by omega]
          using hdiff u v e
    calc
      _ ≤ (D.image pos ∪ D.image neg).card := card_le_card hs
      _ ≤ (D.image pos).card + (D.image neg).card := card_union_le _ _
      _ ≤ 2 * D.card := by
        rw [two_mul]
        exact Nat.add_le_add card_image_le card_image_le

theorem sumIndex_le_twice_diffIndex (hG : G.IsBipartite) : sumIndex G ≤ 2 * diffIndex G := by
  obtain ⟨f, hf, hmin⟩ := diffIndex_attained G
  obtain ⟨g, hg, hcard⟩ := exists_edgeSums_card_le_twice_edgeDiffs hG hf
  rw [← hmin]
  exact (sumIndex_le_card G hg).trans hcard

/-- Any odd folding center gives an injective labeling with exactly the folded difference set.
The component quotients all use the same gcd, and component translations preserve edge differences. -/
private theorem exists_edgeDiffs_eq_folded_sums (C : G.Coloring (Fin 2)) {f : V → ℤ}
    (hf : Function.Injective f) {s₀ t : ℤ} (hne : shiftGcd (edgeSums G f) s₀ ≠ 0)
    (hodd : Odd t) :
    ∃ g : V → ℤ, Function.Injective g ∧
      edgeDiffs G g =
        ((edgeSums G f).image (normalizedShift (edgeSums G f) s₀)).image
          (fun z => (2 * z - t).natAbs) := by
  let S := edgeSums G f
  let h := shiftGcd S s₀
  let w := reflectedLabel C f s₀
  let c := G.connectedComponentMk
  have hrep (k : G.ConnectedComponent) : ∃ v, c v = k :=
    k.ind fun v => ⟨v, rfl⟩
  choose rep hr using hrep
  let q : V → ℤ := fun v => (w v - w (rep (c v))) / h
  have hq (v : V) : h * q v = w v - w (rep (c v)) := by
    rw [mul_comm]
    apply Int.ediv_mul_cancel
    apply dvd_reflectedLabel_sub_of_connectedComponent_eq C f ?_ (hr (c v))
    intro a b e
    exact S.gcd_dvd (f := (· - s₀)) ((mem_edgeSums G f _).mpr ⟨a, b, e, rfl⟩)
  let localLabel : V → ℤ := fun v => 2 * q v + if C v = 0 then 0 else t
  have hinj : ∀ ⦃u v⦄, c u = c v → localLabel u = localLabel v → u = v := by
    intro u v hc he
    have ht := Int.odd_iff.mp hodd
    dsimp only [localLabel] at he
    have hqu : q u = q v := by split_ifs at he <;> omega
    have hw : w u = w v := by
      have hu := hq u
      have hv := hq v
      rw [hqu, hc] at hu
      omega
    apply hf
    dsimp only [w, reflectedLabel] at hw
    split_ifs at he hw <;> omega
  obtain ⟨offset, hg, hpreserve⟩ := exists_injective_component_translation localLabel hinj
  let g : V → ℤ := fun v => localLabel v + offset (c v)
  have forward {u v : V} (e : G.Adj u v) (hu : C u = 0) (hv : C v ≠ 0) :
      g u - g v = 2 * normalizedShift S s₀ (f u + f v) - t := by
    have hs : f u + f v ∈ S := (mem_edgeSums G f _).mpr ⟨u, v, e, rfl⟩
    have hs' := shiftGcd_mul_normalizedShift s₀ hs
    change h * normalizedShift S s₀ (f u + f v) = f u + f v - s₀ at hs'
    have hqu := hq u
    have hqv := hq v
    have hc : c u = c v := SimpleGraph.ConnectedComponent.sound e.reachable
    rw [hc] at hqu
    have hdiff : q u - q v = normalizedShift S s₀ (f u + f v) := by
      apply Int.eq_of_mul_eq_mul_left hne
      rw [mul_sub, hqu, hqv, hs']
      simp only [w, reflectedLabel, ite_eq_left hu, ite_eq_right hv]
      omega
    have hpres := hpreserve e.symm
    change g u - g v = localLabel u - localLabel v at hpres
    rw [hpres]
    simp only [localLabel, ite_eq_left hu, ite_eq_right hv]
    omega
  have edge_fold {u v : V} (e : G.Adj u v) :
      (g v - g u).natAbs = (2 * normalizedShift S s₀ (f u + f v) - t).natAbs := by
    obtain ⟨hu, hv⟩ | ⟨hv, hu⟩ := colors_of_adj C e
    · rw [show g v - g u = -(g u - g v) by omega, Int.natAbs_neg, forward e hu hv]
    · rw [forward e.symm hv hu, add_comm (f v) (f u)]
  refine ⟨g, hg, ?_⟩
  ext d
  constructor
  · intro hd
    obtain ⟨u, v, e, rfl⟩ := (mem_edgeDiffs G g d).mp hd
    have hs : f u + f v ∈ S := (mem_edgeSums G f _).mpr ⟨u, v, e, rfl⟩
    exact mem_image.mpr ⟨_, mem_image.mpr ⟨_, hs, rfl⟩, (edge_fold e).symm⟩
  · intro hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    obtain ⟨u, v, e, rfl⟩ := (mem_edgeSums G f s).mp hs
    exact (mem_edgeDiffs G g _).mpr ⟨u, v, e, edge_fold e⟩

/-- Folding the normalized sums of any injective labeling with at least two sums saves one value. -/
private theorem exists_edgeDiffs_card_le_edgeSums_sub_one (hG : G.IsBipartite) {f : V → ℤ}
    (hf : Function.Injective f) (hS : 2 ≤ (edgeSums G f).card) :
    ∃ g : V → ℤ, Function.Injective g ∧
      (edgeDiffs G g).card ≤ (edgeSums G f).card - 1 := by
  obtain ⟨C⟩ := hG
  obtain ⟨s₀, hs₀⟩ := card_pos.mp (by omega : 0 < (edgeSums G f).card)
  obtain ⟨h₀, hcard, hgcd⟩ := normalizedSums_spec hs₀ hS
  obtain ⟨t, ht, hodd⟩ := exists_odd_mem_of_gcd_eq_one hgcd
  obtain ⟨g, hg, he⟩ := exists_edgeDiffs_eq_folded_sums C hf (shiftGcd_pos (s₀ := s₀) hS).ne' hodd
  have htne : t ≠ 0 := by
    have := Int.odd_iff.mp hodd
    omega
  refine ⟨g, hg, ?_⟩
  rw [he, ← hcard]
  exact card_folded_sums_le h₀ ht htne

theorem diffIndex_le_sumIndex_sub_one (hG : G.IsBipartite) (hs : 2 ≤ sumIndex G) :
    diffIndex G ≤ sumIndex G - 1 := by
  obtain ⟨f, hf, hmin⟩ := sumIndex_attained G
  rw [← hmin] at hs ⊢
  obtain ⟨g, hg, hd⟩ := exists_edgeDiffs_card_le_edgeSums_sub_one hG hf hs
  exact (diffIndex_le_card G hg).trans hd

/-- At most one sum under an injection forces at most one neighbor per vertex. -/
private theorem neighbors_unique_of_card_edgeSums_le_one {f : V → ℤ} (hf : Function.Injective f)
    (hS : (edgeSums G f).card ≤ 1) {v a b : V} (ha : G.Adj v a) (hb : G.Adj v b) :
    a = b := by
  have hsa := (mem_edgeSums G f _).mpr ⟨v, a, ha, rfl⟩
  have hsb := (mem_edgeSums G f _).mpr ⟨v, b, hb, rfl⟩
  exact hf (add_left_cancel (card_le_one.mp hS _ hsa _ hsb))

omit [Fintype V] in
private theorem eq_or_adj_of_component_eq
    (hmatch : ∀ ⦃v a b⦄, G.Adj v a → G.Adj v b → a = b) {u v : V}
    (hc : G.connectedComponentMk u = G.connectedComponentMk v) : u = v ∨ G.Adj u v := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hc
  clear hc
  induction p with
  | nil => exact Or.inl rfl
  | @cons a b c e p ih =>
    obtain rfl | hbc := ih
    · exact Or.inr e
    · exact Or.inl (hmatch e.symm hbc)

/-- A graph consisting of isolated edges and isolated vertices has an injective labeling
in which every edge has absolute difference one. -/
private theorem exists_unit_difference_labeling
    (hmatch : ∀ ⦃v a b⦄, G.Adj v a → G.Adj v b → a = b) :
    ∃ g : V → ℤ, Function.Injective g ∧
      ∀ ⦃u v⦄, G.Adj u v → (g v - g u).natAbs = 1 := by
  classical
  obtain ⟨f, hf, _⟩ := sumIndex_attained G
  let w : V → ℤ := fun v => if ∃ u, G.Adj v u ∧ f u < f v then 1 else 0
  have hunit {u v : V} (e : G.Adj u v) (h : f u < f v) : w u = 0 ∧ w v = 1 := by
    have hu : ¬∃ a, G.Adj u a ∧ f a < f u := by
      rintro ⟨a, ha, hlt⟩
      rw [hmatch ha e] at hlt
      exact (not_lt_of_ge h.le) hlt
    have hv : ∃ a, G.Adj v a ∧ f a < f v := ⟨u, e.symm, h⟩
    exact ⟨ite_eq_right hu, ite_eq_left hv⟩
  have hedge {u v : V} (e : G.Adj u v) : (w v - w u).natAbs = 1 := by
    obtain h | h := lt_or_gt_of_ne (fun h => e.ne (hf h))
    · obtain ⟨hu, hv⟩ := hunit e h
      rw [hu, hv]
      decide
    · obtain ⟨hv, hu⟩ := hunit e.symm h
      rw [hu, hv]
      decide
  obtain ⟨offset, hg, hp⟩ := exists_injective_component_translation (G := G) w (by
    intro u v hc he
    obtain h | e := eq_or_adj_of_component_eq hmatch hc
    · exact h
    · have hd := hedge e
      rw [he, sub_self] at hd
      contradiction)
  refine ⟨_, hg, ?_⟩
  intro u v e
  rw [hp e, hedge e]

private theorem sumIndex_eq_one_implies_matching (hs : sumIndex G = 1) :
    (∃ u v, G.Adj u v) ∧ ∀ ⦃v a b⦄, G.Adj v a → G.Adj v b → a = b := by
  obtain ⟨f, hf, hmin⟩ := sumIndex_attained G
  have hcard : (edgeSums G f).card = 1 := hmin.trans hs
  obtain ⟨s, hmem⟩ := card_pos.mp (by omega : 0 < (edgeSums G f).card)
  obtain ⟨u, v, e, _⟩ := (mem_edgeSums G f s).mp hmem
  refine ⟨⟨u, v, e⟩, ?_⟩
  intro w a b ha hb
  exact neighbors_unique_of_card_edgeSums_le_one hf hcard.le ha hb

theorem diffIndex_eq_one_of_sumIndex_eq_one (hs : sumIndex G = 1) : diffIndex G = 1 := by
  obtain ⟨⟨u, v, e⟩, hm⟩ := sumIndex_eq_one_implies_matching hs
  obtain ⟨g, hg, hunit⟩ := exists_unit_difference_labeling hm
  have hd : edgeDiffs G g ⊆ {1} := by
    intro d hd
    obtain ⟨a, b, e', rfl⟩ := (mem_edgeDiffs G g d).mp hd
    simpa only [mem_singleton] using hunit e'
  have hle : diffIndex G ≤ 1 :=
    (diffIndex_le_card G hg).trans (by simpa using card_le_card hd)
  obtain ⟨f, _, hmin⟩ := diffIndex_attained G
  have hpos := card_pos.mpr
    ⟨_, (mem_edgeDiffs G f _).mpr ⟨u, v, e, rfl⟩⟩
  omega

end

end D5.S3.Combinatorics.EdgeLabeling.HaslegraveIndexCore
