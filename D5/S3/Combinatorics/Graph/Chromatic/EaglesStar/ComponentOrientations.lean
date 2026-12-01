/- GID: D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/ComponentOrientations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chromatic/EaglesStar/ComponentOrientations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps, lit/eagles2022hchromatic]
   utility: none
   digest: Component flips organize the hook sums into marked subsets of the larger sides. -/

import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.HookCoefficients
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Component flips organize the hook sums into marked subsets of the larger sides. -/

set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {V : Type*} (G : SimpleGraph V)

abbrev Bicoloring := G →g (⊤ : SimpleGraph Bool)

private theorem differs_constant_on_walk (f g : Bicoloring G) {u v : V}
    (p : G.Walk u v) : decide (f u ≠ g u) = decide (f v ≠ g v) := by
  induction p with
  | nil => rfl
  | @cons u v w h p ih =>
    have hf : f u ≠ f v := f.map_rel' h
    have hg : g u ≠ g v := g.map_rel' h
    have he : decide (f u ≠ g u) = decide (f v ≠ g v) := by
      cases hfu : f u <;> cases hfv : f v <;> cases hgu : g u <;> cases hgv : g v <;> simp_all
    exact he.trans ih

def vertexFlip (f g : Bicoloring G) : G.ConnectedComponent → Bool :=
  Quot.lift (fun v => decide (f v ≠ g v)) (fun _ _ h => by
    obtain ⟨p⟩ := h
    exact differs_constant_on_walk G f g p)

def flipColoring (f : Bicoloring G) (flips : G.ConnectedComponent → Bool) : Bicoloring G :=
  ⟨fun v => if flips (G.connectedComponentMk v) then !(f v) else f v, by
    intro u v h
    change (if flips (G.connectedComponentMk u) then !(f u) else f u) ≠
      (if flips (G.connectedComponentMk v) then !(f v) else f v)
    rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h]
    have hf : f u ≠ f v := f.map_rel' h
    cases hb : flips (G.connectedComponentMk v) <;> cases hu : f u <;> cases hv : f v <;> simp_all⟩

/-- Relative to one bipartition, the only choices are whether to swap the
sides on each connected component. This includes singleton components. -/
def componentOrientationEquiv (f : Bicoloring G) : Bicoloring G ≃ (G.ConnectedComponent → Bool) where
  toFun g := vertexFlip G f g
  invFun := flipColoring G f
  left_inv g := by
    apply RelHom.ext
    intro v
    change (if decide (f v ≠ g v) then !(f v) else f v) = g v
    cases hf : f v <;> cases hg : g v <;> simp
  right_inv flips := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | @h v =>
      change decide (f v ≠ if flips (G.connectedComponentMk v) then !(f v) else f v) =
        flips (G.connectedComponentMk v)
      cases h : flips (G.connectedComponentMk v) <;> cases hf : f v <;> simp

variable [Fintype V]

def componentCenterCount (f : Bicoloring G) (c : G.ConnectedComponent) (color : Bool) : ℕ :=
  (Finset.univ.filter (fun v => G.connectedComponentMk v = c ∧ f v = color)).card

theorem centerSize_component_sum (f : Bicoloring G) :
    letI := Fintype.ofFinite G.ConnectedComponent
    centerSize G f = ∑ c, componentCenterCount G f c true := by
  let := Fintype.ofFinite G.ConnectedComponent
  unfold centerSize componentCenterCount
  have he := Finset.sum_fiberwise_of_maps_to (g := G.connectedComponentMk)
    (s := Finset.univ.filter fun v => f v = true) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_id] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  ext v
  simp [and_comm]

theorem flipped_component_count (f : Bicoloring G) (flips : G.ConnectedComponent → Bool)
    (c : G.ConnectedComponent) :
    componentCenterCount G (flipColoring G f flips) c true =
      if flips c then componentCenterCount G f c false else componentCenterCount G f c true := by
  unfold componentCenterCount
  cases hf : flips c <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro h
    change ((if flips (G.connectedComponentMk v) then !(f v) else f v) = true) ↔ _
    rw [h,hf]
    cases hv : f v <;> simp

theorem centerSize_flip_sum (f : Bicoloring G) (flips : G.ConnectedComponent → Bool) :
    letI := Fintype.ofFinite G.ConnectedComponent
    centerSize G (flipColoring G f flips) =
      ∑ c, if flips c then componentCenterCount G f c false else componentCenterCount G f c true := by
  let := Fintype.ofFinite G.ConnectedComponent
  rw [centerSize_component_sum]
  exact Finset.sum_congr rfl fun c _ => flipped_component_count G f flips c

/-- Orient each reference coloring so that the true side of every
connected component has minimal cardinality. -/
def smallerCenterColoring (f : Bicoloring G) : Bicoloring G :=
  flipColoring G f (fun c => decide (componentCenterCount G f c false < componentCenterCount G f c true))

theorem flipped_component_count_false (f : Bicoloring G) (flips : G.ConnectedComponent → Bool)
    (c : G.ConnectedComponent) :
    componentCenterCount G (flipColoring G f flips) c false =
      if flips c then componentCenterCount G f c true else componentCenterCount G f c false := by
  unfold componentCenterCount
  cases hf : flips c <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro h
    change ((if flips (G.connectedComponentMk v) then !(f v) else f v) = false) ↔ _
    rw [h,hf]
    cases hv : f v <;> simp

theorem smallerCenterColoring_order (f : Bicoloring G) (c : G.ConnectedComponent) :
    componentCenterCount G (smallerCenterColoring G f) c true ≤
      componentCenterCount G (smallerCenterColoring G f) c false := by
  unfold smallerCenterColoring
  rw [flipped_component_count, flipped_component_count_false]
  split_ifs with h
  · exact (of_decide_eq_true h).le
  · exact Nat.le_of_not_gt (fun hp => h (decide_eq_true hp))

/-- The true-side size is the sum of the smaller side sizes plus the
differences on the components whose orientations are flipped. -/
theorem oriented_centerSize_shift (f : Bicoloring G)
    (hle : ∀ c, componentCenterCount G f c true ≤ componentCenterCount G f c false)
    (flips : G.ConnectedComponent → Bool) :
    letI := Fintype.ofFinite G.ConnectedComponent
    centerSize G (flipColoring G f flips) =
      centerSize G f + ∑ c, if flips c then
        componentCenterCount G f c false - componentCenterCount G f c true else 0 := by
  let := Fintype.ofFinite G.ConnectedComponent
  rw [centerSize_flip_sum, centerSize_component_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  cases h : flips c <;> simp
  exact (Nat.add_sub_of_le (hle c)).symm



end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

/-- The actual hook coefficient from one weighted star, in the binomial
form used by the graph component argument. -/
theorem weightedHookCoefficient_eq_choose {n : ℕ} (a b L : ℕ)
    (hn : a + b = n) (p : n.Partition) (hp : 0 < p.parts.card) :
    let t := p.parts.card - 1
    weightedHookCoefficient a b L p =
      if t + 1 ≤ L ∧ (n - t) ::ₘ Multiset.replicate t 1 = p.parts then
        (b.choose t : ℚ) * hookSum (b - t) (L - (t + 1)) else 0 := by
  let t := p.parts.card - 1
  let u : Finset (Fin b) := univ
  let term : ℚ := if t + 1 ≤ L ∧ (n - t) ::ₘ Multiset.replicate t 1 = p.parts then
    hookSum (b - t) (L - (t + 1)) else 0
  change weightedHookCoefficient a b L p =
    if t + 1 ≤ L ∧ (n - t) ::ₘ Multiset.replicate t 1 = p.parts then
      (b.choose t : ℚ) * hookSum (b - t) (L - (t + 1)) else 0
  have hcount :
      (∑ E ∈ u.powersetCard t, term) =
        if t + 1 ≤ L ∧ (n - t) ::ₘ Multiset.replicate t 1 = p.parts then
          (b.choose t : ℚ) * hookSum (b - t) (L - (t + 1)) else 0 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    have hu : u.card = b := by simp [u]
    rw [hu]
    unfold term
    split_ifs <;> simp
  rw [← hcount, weightedHookCoefficient_eq_subset_sum]
  have hu : u.powersetCard t = (Finset.univ : Finset (Finset (Fin b))).filter (fun E => E.card = t) := by
    ext E
    simp [u, Finset.mem_powersetCard]
  rw [hu, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro E _
  by_cases hE : E.card = t
  · have ht : t ≤ b := by rw [← hE]; simpa using Finset.card_le_univ E
    have hw : a + (b - t) = n - t := by omega
    simp [hE, term, hw]
  · have hne : (a + (b - E.card)) ::ₘ Multiset.replicate E.card 1 ≠ p.parts := by
      intro h
      have hc := congrArg Multiset.card h
      simp only [Multiset.card_cons, Multiset.card_replicate] at hc
      exact hE (by dsimp [t]; omega)
    simp [hE,hne]

/-- The original graph hook coefficient, expressed through the actual finite
set of graph bicolorings and their center sizes. -/
theorem graphHookCoefficient_eq_choose {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ∃ v w, G.Adj v w) (l : ℕ) (p : (Fintype.card V).Partition) :
    letI := Fintype.ofFinite (Bicoloring G)
    let t := p.parts.card - 1
    graphHookCoefficient G l p =
      (l.factorial : ℚ) *
        if t + 1 ≤ l + 1 ∧ (Fintype.card V - t) ::ₘ Multiset.replicate t 1 = p.parts then
          ∑ f : Bicoloring G,
            ((Fintype.card V - centerSize G f).choose t : ℚ) *
              hookSum (Fintype.card V - centerSize G f - t) (l + 1 - (t + 1))
        else 0 := by
  let := Fintype.ofFinite (Bicoloring G)
  have hn : 0 < Fintype.card V := by
    obtain ⟨v,_,_⟩ := hG
    exact @Fintype.card_pos _ _ ⟨v⟩
  have hp : 0 < p.parts.card := by
    by_contra! h
    have hz := Multiset.card_eq_zero.mp (by omega : p.parts.card = 0)
    have hs := p.parts_sum
    simp [hz] at hs
    omega
  unfold graphHookCoefficient
  congr 1
  simp_rw [weightedHookCoefficient_eq_choose _ _ _ (Nat.add_sub_of_le (centerSize_bounds G hG _).2) p hp]
  rw [Finset.sum_ite_irrel]
  simp


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I α : Type*} [Fintype I] [DecidableEq α]

def markedUnion (D : I → Finset α) (S : Finset I) : Finset α := S.biUnion D

omit [Fintype I] in
theorem markedUnion_card (D : I → Finset α) (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (S : Finset I) : (markedUnion D S).card = ∑ i ∈ S, (D i).card := by
  unfold markedUnion
  rw [Finset.card_biUnion]
  exact fun i _ j _ h => hd i j h

omit [Fintype I] in
private theorem union_below (D : I → Finset α) (S : Finset I) (V : Finset α) :
    markedUnion D S ⊆ V ↔ ∀ i ∈ S, D i ⊆ V := by
  constructor
  · intro h i hi x hx
    exact h (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)
  · intro h x hx
    obtain ⟨i,hi,hd⟩ := Finset.mem_biUnion.mp hx
    exact h i hi hd

omit [Fintype I] in
private theorem markedUnion_injective (D : I → Finset α) (hn : ∀ i, (D i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) : Function.Injective (markedUnion D) := by
  intro S T h
  have incl (S T : Finset I) (h : markedUnion D S = markedUnion D T) : S ⊆ T := by
    intro i hi
    obtain ⟨x,hx⟩ := hn i
    have hxS : x ∈ markedUnion D S := Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp (h ▸ hxS)
    by_cases hij : i = j
    · rwa [hij]
    · exact (Finset.disjoint_left.mp (hd i j hij) hx hxj).elim
  exact Finset.Subset.antisymm (incl S T h) (incl T S h.symm)

private theorem hookSum_of_le {v K : ℕ} (h : v ≤ K) : hookSum v K = (-1 : ℚ) ^ v := by
  have he := congrArg (fun z : ℤ => (z : ℚ)) (D5.S3.Combinatorics.Partitions.AlternatingStirling.T_of_le h)
  simpa only [hookSum, D5.S3.Combinatorics.Partitions.AlternatingStirling.T, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] using he

private theorem neg_one_pow_sign (k : ℕ) : (-1 : ℚ) ^ k = 1 ∨ (-1 : ℚ) ^ k = -1 := by
  induction k with
  | zero => simp
  | succ k ih => rcases ih with h | h <;> simp [pow_succ,h]

/-- For the allowed marked unions, the complementary-subset sum has cutoff
sign when truncated and full-set sign once the cutoff reaches its size. -/
theorem markedComplements_hook_sign (D : I → Finset α) (hn : ∀ i, (D i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (V : Finset α) (K : ℕ) :
    let A := (Finset.univ : Finset I).filter (fun i => D i ⊆ V)
    0 ≤ (-1 : ℚ) ^ min K V.card *
      ∑ S ∈ A.powerset, hookSum (V \ markedUnion D S).card K := by
  let A := (Finset.univ : Finset I).filter (fun i => D i ⊆ V)
  change 0 ≤ (-1 : ℚ) ^ min K V.card * ∑ S ∈ A.powerset, hookSum (V \ markedUnion D S).card K
  have hsub (S : Finset I) (hS : S ∈ A.powerset) : markedUnion D S ⊆ V :=
    (union_below D S V).mpr fun i hi => (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hi)).2
  by_cases hK : K < V.card
  · rw [min_eq_left hK.le]
    let F := A.powerset.image (fun S => V \ markedUnion D S)
    have hf : ∀ u ∈ F, u ⊆ V := by
      intro u hu
      obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.sdiff_subset
    have hv : V ∈ F := by
      have he : markedUnion D ∅ = ∅ := by simp [markedUnion]
      exact Finset.mem_image.mpr ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),by simp [he]⟩
    have hi : Set.InjOn (fun S => V \ markedUnion D S) (↑A.powerset : Set (Finset I)) := by
      intro S hs T ht he
      apply markedUnion_injective D hn hd
      have hx := congrArg (fun s : Finset α => V \ s) he
      simpa only [Finset.sdiff_sdiff_eq_self (hsub S hs), Finset.sdiff_sdiff_eq_self (hsub T ht)] using hx
    have hsum : ∑ u ∈ F, hookSum u.card K = ∑ S ∈ A.powerset, hookSum (V \ markedUnion D S).card K :=
      Finset.sum_image hi
    rw [← hsum]
    exact hook_nonneg_of_subset_family V F hf hv K hK
  · have hKV : V.card ≤ K := by omega
    rw [min_eq_right hKV]
    have hsum : ∑ S ∈ A.powerset, hookSum (V \ markedUnion D S).card K =
        ∑ S ∈ A.powerset, (-1 : ℚ) ^ (V \ markedUnion D S).card := by
      exact Finset.sum_congr rfl fun _ _ =>
        hookSum_of_le ((Finset.card_le_card Finset.sdiff_subset).trans hKV)
    rw [hsum, Finset.mul_sum]
    have hterm (S : Finset I) (hS : S ∈ A.powerset) :
        (-1 : ℚ) ^ V.card * (-1 : ℚ) ^ (V \ markedUnion D S).card =
          ∏ i ∈ S, (-1 : ℚ) ^ (D i).card := by
      have he := Finset.card_sdiff_add_card_eq_card (hsub S hS)
      conv_lhs => enter [1, 2]; rw [← he]
      rw [pow_add, mul_comm ((-1 : ℚ) ^ (V \ markedUnion D S).card)
        ((-1 : ℚ) ^ (markedUnion D S).card), mul_assoc, ← mul_pow]
      simp [markedUnion_card D hd S, Finset.prod_pow_eq_pow_sum]
    rw [Finset.sum_congr rfl hterm]
    have he : (∑ S ∈ A.powerset, ∏ i ∈ S, (-1 : ℚ) ^ (D i).card) =
        ∏ i ∈ A, (1 + (-1 : ℚ) ^ (D i).card) := by
      calc
        _ = ∏ i ∈ A, ((-1 : ℚ) ^ (D i).card + 1) := by rw [Finset.prod_add]; simp
        _ = _ := Finset.prod_congr rfl (fun _ _ => add_comm _ _)
    rw [he]
    apply Finset.prod_nonneg
    intro i _
    rcases neg_one_pow_sign (D i).card with h|h <;> simp [h]

/-- Sum over the outside singleton leaves first. Each inner sum has the
same corrected sign, including at the transition to the untruncated case. -/
theorem markedBinomialHook_sign (D : I → Finset α) (hn : ∀ i, (D i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (U : Finset α)
    (hU : ∀ i, D i ⊆ U) (t K : ℕ) :
    0 ≤ (-1 : ℚ) ^ min K (U.card - t) *
      ∑ S : Finset I, (((U \ markedUnion D S).card).choose t : ℚ) *
        hookSum ((U \ markedUnion D S).card - t) K := by
  let T := U.powersetCard t
  let term (S : Finset I) (E : Finset α) : ℚ :=
    if Disjoint E (markedUnion D S) then hookSum ((U \ E) \ markedUnion D S).card K else 0
  have he (S : Finset I) :
      (((U \ markedUnion D S).card).choose t : ℚ) *
        hookSum ((U \ markedUnion D S).card - t) K = ∑ E ∈ T, term S E := by
    let W := U \ markedUnion D S
    have hW : W.powersetCard t = T.filter (fun E => Disjoint E (markedUnion D S)) := by
      ext E
      simp only [Finset.mem_powersetCard, Finset.mem_filter, T, W]
      constructor
      · rintro ⟨hsub, hc⟩
        exact ⟨⟨fun i hi => (Finset.mem_sdiff.mp (hsub hi)).1, hc⟩,
          Finset.disjoint_left.mpr (fun _ hi hd => (Finset.mem_sdiff.mp (hsub hi)).2 hd)⟩
      · rintro ⟨⟨hsub,hc⟩,hdis⟩
        exact ⟨fun i hi => Finset.mem_sdiff.mpr ⟨hsub hi, fun hd => Finset.disjoint_left.mp hdis hi hd⟩, hc⟩
    have hc (E : Finset α) (hE : E ∈ W.powersetCard t) :
        ((U \ E) \ markedUnion D S).card = W.card - t := by
      have hset : (U \ E) \ markedUnion D S = W \ E := by
        ext i
        simp only [W, Finset.mem_sdiff]
        tauto
      rw [hset, Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hE).1,
        (Finset.mem_powersetCard.mp hE).2]
    calc
      _ = ∑ E ∈ W.powersetCard t, hookSum (W.card - t) K := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
      _ = ∑ E ∈ W.powersetCard t, hookSum ((U \ E) \ markedUnion D S).card K := by
        exact Finset.sum_congr rfl (fun E hE => by rw [hc E hE])
      _ = _ := by rw [hW, Finset.sum_filter]
  simp_rw [he]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_nonneg
  intro E hE
  let V := U \ E
  let A := (Finset.univ : Finset I).filter (fun i => D i ⊆ V)
  have hc : V.card = U.card - t := by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hE).1,
      (Finset.mem_powersetCard.mp hE).2]
  have hset : (Finset.univ : Finset (Finset I)).filter (fun S => Disjoint E (markedUnion D S)) =
      A.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · intro h i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro v hv
      exact Finset.mem_sdiff.mpr ⟨hU i hv, fun hE => Finset.disjoint_left.mp h hE
        (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩)⟩
    · intro h
      have hs : markedUnion D S ⊆ V :=
        (union_below D S V).mpr (fun i hi => (Finset.mem_filter.mp (h hi)).2)
      exact Finset.disjoint_left.mpr (fun _ hE hD => (Finset.mem_sdiff.mp (hs hD)).2 hE)
  unfold term
  rw [← Finset.sum_filter, hset, ← hc]
  exact markedComplements_hook_sign D hn hd V K



end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

namespace D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open Finset
open scoped BigOperators Classical

noncomputable section

private def splitFlags {C : Type*} [Fintype C] (P : C → Prop) :
    (C → Bool) ≃ Finset {c // P c} × ({c // ¬ P c} → Bool) where
  toFun f := ⟨Finset.univ.filter (fun c => f c.val = true), fun c => f c.val⟩
  invFun g c := if h : P c then decide (⟨c,h⟩ ∈ g.1) else g.2 ⟨c,h⟩
  left_inv f := by
    funext c
    by_cases h : P c <;> cases hf : f c <;> simp [h,hf]
  right_inv f := by
    apply Prod.ext
    · ext c
      simp [c.2]
    · funext c
      simp [c.2]

private theorem sum_flip_differences {C : Type*} [Fintype C] (d : C → ℕ) (f : C → Bool) :
    (∑ c, if f c then d c else 0) =
      ∑ i ∈ (splitFlags (fun c => 0 < d c) f).1, d i.val := by
  let p : C → Prop := fun c => 0 < d c
  have ha : (∑ c : {c // p c}, if f c.val then d c.val else 0) =
      ∑ i ∈ (splitFlags p f).1, d i.val := by
    dsimp [splitFlags]
    rw [Finset.sum_filter]
    exact congrArg (fun F : Fintype {c // p c} =>
      (@Finset.univ _ F).sum (fun i => if f i.val then d i.val else 0)) (Subsingleton.elim _ _)
  rw [← ha, ← Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun c => by simp)
    (fun c => if f c then d c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : p c
  · rw [ite_eq_left h]
  · have hz : d c = 0 := Nat.eq_zero_of_not_pos h
    rw [ite_eq_right h]
    simp [hz]

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def leafVertices (f : Bicoloring G) : Finset V :=
  Finset.univ.filter (fun v => f v = false)

theorem leafVertices_card (f : Bicoloring G) :
    (leafVertices G f).card = Fintype.card V - centerSize G f := by
  unfold leafVertices centerSize
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset V)) (fun v => f v = true)
  have he : (Finset.univ.filter (fun v => ¬ f v = true)) =
      (Finset.univ.filter (fun v => f v = false)) := by
    ext v
    cases hv : f v <;> simp [hv]
  rw [he, Finset.card_univ] at h
  omega

def componentDifference (f : Bicoloring G) (c : G.ConnectedComponent) : ℕ :=
  componentCenterCount G f c false - componentCenterCount G f c true

abbrev ActiveComponent (f : Bicoloring G) := {c : G.ConnectedComponent // 0 < componentDifference G f c}

private def largerSide (f : Bicoloring G) (c : G.ConnectedComponent) : Finset V :=
  Finset.univ.filter (fun v => G.connectedComponentMk v = c ∧ f v = false)

private theorem exists_marked (f : Bicoloring G) (c : ActiveComponent G f) :
    ∃ D : Finset V, D ⊆ largerSide G f c.val ∧ D.card = componentDifference G f c.val :=
  Finset.exists_subset_card_eq (Nat.sub_le _ _)

def markedLeaves (f : Bicoloring G) (c : ActiveComponent G f) : Finset V :=
  (exists_marked G f c).choose

theorem markedLeaves_card (f : Bicoloring G) (c : ActiveComponent G f) :
    (markedLeaves G f c).card = componentDifference G f c.val :=
  (exists_marked G f c).choose_spec.2

private theorem markedLeaves_subset (f : Bicoloring G) (c : ActiveComponent G f) :
    markedLeaves G f c ⊆ leafVertices G f := by
  intro v hv
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp ((exists_marked G f c).choose_spec.1 hv)).2.2⟩

private theorem markedLeaves_disjoint (f : Bicoloring G) (i j : ActiveComponent G f)
    (h : i ≠ j) : Disjoint (markedLeaves G f i) (markedLeaves G f j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  have he := (Finset.mem_filter.mp ((exists_marked G f i).choose_spec.1 hi)).2.1
  have he' := (Finset.mem_filter.mp ((exists_marked G f j).choose_spec.1 hj)).2.1
  exact h (Subtype.ext (he.symm.trans he'))

/-- The two-range sign of the graph hook binomial sum. The reference true side
is the smaller side in every connected component. -/
theorem graphHookBinomial_sign (f : Bicoloring G)
    (hsmall : ∀ c, componentCenterCount G f c true ≤ componentCenterCount G f c false)
    (t K : ℕ) :
    letI := Fintype.ofFinite (Bicoloring G)
    0 ≤ (-1 : ℚ) ^ min K (Fintype.card V - centerSize G f - t) *
      ∑ g : Bicoloring G,
        ((Fintype.card V - centerSize G g).choose t : ℚ) *
          hookSum (Fintype.card V - centerSize G g - t) K := by
  let := Fintype.ofFinite (Bicoloring G)
  let := Fintype.ofFinite G.ConnectedComponent
  let A := ActiveComponent G f
  let P : G.ConnectedComponent → Prop := fun c => 0 < componentDifference G f c
  let e := splitFlags P
  let weighted (b : ℕ) : ℚ := (b.choose t : ℚ) * hookSum (b - t) K
  have hb (g : G.ConnectedComponent → Bool) :
      Fintype.card V - centerSize G (flipColoring G f g) =
        ((leafVertices G f) \ markedUnion (markedLeaves G f) (e g).1).card := by
    have hu : markedUnion (markedLeaves G f) (e g).1 ⊆ leafVertices G f := by
      intro x hx
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact markedLeaves_subset G f i hi
    rw [Finset.card_sdiff_of_subset hu, markedUnion_card _ (markedLeaves_disjoint G f),
      leafVertices_card, oriented_centerSize_shift G f hsmall]
    have he := sum_flip_differences (componentDifference G f) g
    change (∑ c, if g c then componentDifference G f c else 0) =
      ∑ i ∈ (e g).1, componentDifference G f i.val at he
    simp_rw [markedLeaves_card]
    change _ - (centerSize G f + ∑ c, if g c then componentDifference G f c else 0) = _
    rw [he]
    exact (Nat.sub_sub _ _ _).symm
  have he : (∑ g : Bicoloring G, weighted (Fintype.card V - centerSize G g)) =
      ∑ q : Finset A × ({c // ¬ P c} → Bool),
        weighted ((leafVertices G f) \ markedUnion (markedLeaves G f) q.1).card := by
    apply Fintype.sum_equiv ((componentOrientationEquiv G f).trans e)
    intro g
    have h := hb (componentOrientationEquiv G f g)
    change _ = _ at h
    have hv := (componentOrientationEquiv G f).symm_apply_apply g
    change flipColoring G f (componentOrientationEquiv G f g) = g at hv
    rw [hv] at h
    exact congrArg weighted h
  change 0 ≤ (-1 : ℚ) ^ min K (Fintype.card V - centerSize G f - t) *
    ∑ g : Bicoloring G, weighted (Fintype.card V - centerSize G g)
  rw [he, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← mul_left_comm]
  apply mul_nonneg (by positivity)
  rw [← leafVertices_card G f]
  exact markedBinomialHook_sign (markedLeaves G f)
    (fun i => Finset.card_pos.mp (by rw [markedLeaves_card]; exact i.2))
    (markedLeaves_disjoint G f) (leafVertices G f) (markedLeaves_subset G f) t K


end

end D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
