/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandRealization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/PeriodicBandRealization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Light initial periodic bands on finite rolling clique histories. -/

import D5.S3.Combinatorics.Graph.Chordal.ChordalBanachSharpFour
import D5.S3.Combinatorics.Graph.Chordal.EliminationForest
import D5.S3.Combinatorics.Graph.Chordal.CliqueTreeBanachPotential
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.PeriodicBandSum
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp

/-! # The finite rolling realization of light initial bands -/

namespace SimpleGraph.FiniteHeightBanach

open private rolling_chordal RollingHistory RollingVertex RollingG age age_le_stage birth_le_age
  age_stable retainedVertices mem_retainedVertices retained_subset child_load_bound
  retentionError retentionError_load_bound ageCochain localized_band_with from
  D5.S3.Combinatorics.Graph.Chordal.ChordalBanachSharpFour
open private bandForward band_reverse residue from D5.S3.Combinatorics.Graph.Chordal.PeriodicBandCochains
open Omega.GraphChains Omega.RollingCliques Omega.PeriodicBandCochains
open scoped BigOperators

noncomputable section

private def signedOrder (a b : ℕ) : ℝ := if a < b then -1 else if b < a then 1 else 0

private theorem signedOrder_skew (a b : ℕ) : signedOrder b a = -signedOrder a b := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [signedOrder, h, h.not_gt]
  · simp [signedOrder]
  · simp [signedOrder, h, h.not_gt]

private theorem signedOrder_curl (a b c : ℕ) :
    |signedOrder a b + signedOrder b c - signedOrder a c| ≤ 1 := by
  unfold signedOrder
  split_ifs <;> first | omega | norm_num

private def charge {w : ℕ} (r : Fin w) (a : ℕ) : ℝ := if a = r.val then 1 else 0

private theorem shortBand_gauge {w : ℕ} (r : Fin w) {a b : ℕ}
    (ha : a ≤ r.val) (hb : b ≤ r.val) :
    (w : ℝ) * (band r a b - (charge r b - charge r a)) = signedOrder a b := by
  have hw : (w : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt))
  have ascending {i j : ℕ} (hij : i < j) (hj : j ≤ r.val) :
      band r i j = charge r j - 1 / (w : ℝ) := by
    have hjw := hj.trans_lt r.isLt
    simp only [band, if_pos hij, bandForward, residue, if_neg (show j - i ≠ w by omega),
      add_zero, Nat.mod_eq_of_lt hjw, charge]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [ascending h hb]
    simp only [charge, if_neg (show a ≠ r.val by omega), signedOrder, if_pos h]
    field_simp [hw] <;> ring
  · simp [band, signedOrder]
  · rw [band_reverse r b a, ascending h ha]
    simp only [charge, if_neg (show b ≠ r.val by omega), signedOrder, if_neg h.not_gt, if_pos h]
    field_simp [hw] <;> ring

private theorem pairing_gradient {V : Type*} [Fintype V] (p : V → ℝ) (z : Chains V) :
    pairing (fun e => p e.2 - p e.1) z = ∑ v, p v * boundary z v := by
  simp only [pairing, boundary, Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_sub]
  rw [Finset.sum_comm (f := fun u v => p v * z (u,v))]

section InitialRows

variable {w n M k : ℕ} {hw : 1 ≤ w} {hM : 1 ≤ M}

private def markedAge (c : RollingHistory hw hM n k) (x v : RollingVertex hw hM n k) : ℕ :=
  if v = x then 0 else age c v

private theorem markedAge_le (c : RollingHistory hw hM n k) (x v : RollingVertex hw hM n k) :
    markedAge c x v ≤ c.stage.val := by
  unfold markedAge
  split
  · exact Nat.zero_le _
  · exact age_le_stage c v

private def initialCochain (r : Fin w) (c : RollingHistory hw hM n k)
    (x : RollingVertex hw hM n k) : Chains (RollingVertex hw hM n k) :=
  fun e => band r (markedAge c x e.1) (markedAge c x e.2)

private theorem initial_residual {R L : ℝ} (r : Fin w) {b c : RollingHistory hw hM n k}
    (P : Localized (concreteRetention w n M hw hM) k R L)
    (x y : RollingVertex hw hM n k) (hx : x.1 = b) (hy : y.1 = c)
    (hbc : b.IsPrefix c) (hc : c.stage.val = r.val)
    (hxy : (RollingG hw hM n k).Adj x y) :
    band r 0 r.val + pairing (initialCochain r c x) (P.chain x) -
      pairing (initialCochain r c x) (P.chain y) ≤ R / (w : ℝ) := by
  classical
  let F := initialCochain r c x
  let f := pullCochain (spineMap c) F
  let A (v : RollingVertex hw hM n k) := markedAge c x (spineMap c v)
  let p (v : RollingVertex hw hM n k) := charge r (A v)
  let s : Chains (RollingVertex hw hM n k) := fun e => signedOrder (A e.1) (A e.2)
  let z := orientedEdge x y + P.chain x - P.chain y
  have hA (v : RollingVertex hw hM n k) : A v ≤ r.val := hc ▸ markedAge_le _ _ _
  have hskew (u v : RollingVertex hw hM n k) : s (v,u) = -s (u,v) :=
    signedOrder_skew _ _
  have hadm : Admissible (triangleChain (G := RollingG hw hM n k)) s := by
    refine ⟨fun e => ?_, fun ⟨⟨u,v,t⟩, _⟩ => ?_⟩
    · change |signedOrder (A e.1) (A e.2)| ≤ 3
      unfold signedOrder
      split_ifs <;> norm_num
    · change |pairing s (orientedEdge u v + orientedEdge v t - orientedEdge u t)| ≤ 1
      rw [pairing_triangle s hskew]
      exact signedOrder_curl _ _ _
  have hz : boundary z = 0 := by
    dsimp [z]
    rw [show orientedEdge x y + P.chain x - P.chain y =
      orientedEdge x y - (P.chain y - P.chain x) by abel,
      boundary_sub, boundary_sub, boundary_orientedEdge, P.boundary_eq, P.boundary_eq]
    abel
  have hrelation : pairing s z = (w : ℝ) * pairing f z := by
    have he (e : RollingVertex hw hM n k × RollingVertex hw hM n k) :
        s e = (w : ℝ) * (f e - (p e.2 - p e.1)) :=
      (shortBand_gauge r (hA _) (hA _)).symm
    calc
      pairing s z = (w : ℝ) *
          (pairing f z - pairing (fun e => p e.2 - p e.1) z) := by
        simp only [pairing, he, sub_mul, mul_sub, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by rw [pairing_gradient, hz]; simp
  have hfit := (abs_pairing_le_dualNorm hadm z).trans (P.residual x y hxy)
  have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hfit' : pairing f z ≤ R / (w : ℝ) := by
    apply (le_div_iff₀ hwpos).2
    rw [mul_comm, ← hrelation]
    exact (le_abs_self _).trans hfit
  have hread (a : RollingVertex hw hM n k) (ha : a.1.IsPrefix c) :
      pairing f (P.chain a) = pairing F (P.chain a) := by
    unfold pairing
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : histPre e.1 a ∧ histPre e.2 a
    · simp [f, pullCochain, spineMap_fixed ((historyData _).trans he.1 ha),
        spineMap_fixed ((historyData _).trans he.2 ha)]
    · simp [P.support a e.1 e.2 (fun h => he ⟨h.1,h.2.1⟩)]
  have hx' : x.1.IsPrefix c := hx.symm ▸ hbc
  have hy' : y.1.IsPrefix c := hy.symm ▸ ⟨le_rfl, fun _ _ => rfl⟩
  have hyage : age c y = r.val := by
    apply le_antisymm (hc ▸ age_le_stage _ _)
    rw [← hc]
    simpa only [hy] using birth_le_age hy'
  have he : f (x,y) = band r 0 r.val := by
    simp [f, F, pullCochain, initialCochain, markedAge, spineMap_fixed hx', spineMap_fixed hy',
      hxy.ne.symm, hyage]
  have hrev (u v : RollingVertex hw hM n k) : f (v,u) = -f (u,v) := by
    change band r (A v) (A u) = -band r (A u) (A v)
    exact band_reverse r (A u) (A v)
  change pairing f (orientedEdge x y + P.chain x - P.chain y) ≤ _ at hfit'
  rwa [pairing_chain_sub, pairing_chain_add, pairing_orientedEdge _ _ _ hrev,
    hread _ hx', hread _ hy', he] at hfit'

private theorem initial_parent_error {R L : ℝ} (r : Fin w) {b c : RollingHistory hw hM n k}
    (P : Localized (concreteRetention w n M hw hM) k R L)
    (x : RollingVertex hw hM n k) (hx : x.1 = b)
    (hbc : b.IsPrefix c) (hd : b.stage < c.stage) (hb : b.stage.val = 0)
    (hkeep : x ∈ retainedVertices c b) :
    |pairing (initialCochain r c x) (P.chain x) - pairing (ageCochain r b) (P.chain x)| ≤
      8 * L / M := by
  classical
  let t : Fin (n + 1) := ⟨b.stage.val + 1, (Nat.succ_le_of_lt hd).trans_lt c.stage.isLt⟩
  have htc : t ≤ c.stage := Nat.succ_le_of_lt hd
  let d := c.prefix t htc
  have hbd : b.IsPrefix d := ⟨(show b.stage ≤ t from Nat.le_succ _), fun j hj => by
      change b.step j = if j ≤ t then c.step j else _
      rw [if_pos (hj.trans (show b.stage ≤ t from Nat.le_succ _))]
      exact hbc.2 j hj⟩
  have hdc := c.prefix_spec t htc
  have hxkeep : x ∈ retainedVertices d b := retained_subset hdc hkeep
  let S := retentionError b d x
  have hconst (a : RollingVertex hw hM n k) (ha : a.1.IsPrefix b) (hn : a ∉ S) :
      markedAge c x a = age b a := by
    by_cases he : a = x
    · simp [markedAge, he, Nat.eq_zero_of_le_zero (hb ▸ age_le_stage b x)]
    · have hno : a.2 ∉ (c.step t).1 a.1.stage := by
        intro hm
        apply hn
        apply Finset.mem_biUnion.mpr
        refine ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Finset.mem_erase.mpr
          ⟨he, mem_retainedVertices.mpr ⟨rfl, ?_⟩⟩⟩
        simpa [d, History.prefix] using hm
      simp [markedAge, he, age_stable hbc t rfl htc hno]
  have hbound := abs_pairing_change_le (initialCochain r c x) (ageCochain r b)
    (P.chain x) S 4 (by norm_num)
    (fun e => (abs_sub _ _).trans ((add_le_add (band_abs_le _ _ _) (band_abs_le _ _ _)).trans (by norm_num)))
    (fun a d ha hd hne => by
      have hs := not_not.mp (fun hn => hne (P.support x a d hn))
      simp [initialCochain, ageCochain, hconst a (hx ▸ hs.1) ha, hconst d (hx ▸ hs.2.1) hd])
  exact hbound.trans ((mul_le_mul_of_nonneg_left (retentionError_load_bound P x hx hbd rfl hxkeep)
    (by norm_num)).trans_eq (by ring))

private theorem initial_child_error {R L : ℝ} (r : Fin w) {b c : RollingHistory hw hM n k}
    (P : Localized (concreteRetention w n M hw hM) k R L)
    (x y : RollingVertex hw hM n k) (hy : y.1 = c) (hbc : b.IsPrefix c)
    (hd : b.stage < c.stage) (hs : c.stage.val ≤ b.stage.val + w) (hkeep : x ∈ retainedVertices c b) :
    |pairing (initialCochain r c x) (P.chain y) - pairing (ageCochain r c) (P.chain y)| ≤
      8 * L / M := by
  classical
  have hbound := abs_pairing_change_le (initialCochain r c x) (ageCochain r c)
    (P.chain y) {x} 4 (by norm_num)
    (fun e => (abs_sub _ _).trans ((add_le_add (band_abs_le _ _ _) (band_abs_le _ _ _)).trans (by norm_num)))
    (fun a d ha hd _ => by
      have ha' : a ≠ x := by simpa using ha
      have hd' : d ≠ x := by simpa using hd
      simp [initialCochain, ageCochain, markedAge, ha', hd'])
  simp only [Finset.sum_singleton] at hbound
  exact hbound.trans ((mul_le_mul_of_nonneg_left (child_load_bound P x y hy hbc hd hs hkeep)
    (by norm_num)).trans_eq (by ring))

private theorem initial_transfer {R L : ℝ} (r : Fin w) {b c : RollingHistory hw hM n k}
    (P : Localized (concreteRetention w n M hw hM) k R L)
    (x y : RollingVertex hw hM n k) (hx : x.1 = b) (hy : y.1 = c)
    (hbc : b.IsPrefix c) (hd : b.stage < c.stage) (hs : c.stage.val ≤ b.stage.val + w)
    (hkeep : x ∈ retainedVertices c b) (hb : b.stage.val = 0) (hc : c.stage.val = r.val) :
    band r 0 r.val + pairing (ageCochain r b) (P.chain x) -
      pairing (ageCochain r c) (P.chain y) ≤ R / (w : ℝ) + 16 * L / M := by
  have hEdge : (RollingG hw hM n k).Adj x y := by
    refine ⟨fun e => hd.ne (congrArg History.stage (hx.symm.trans ((congrArg Prod.fst e).trans hy))),
      Or.inr (Or.inl ⟨?_, ?_⟩)⟩
    · change x.1.IsPrefix y.1
      rwa [hx, hy]
    · change x.2 ∈ (y.1.step y.1.stage).1 x.1.stage
      rw [hx, hy]
      exact (mem_retainedVertices.mp hkeep).2
  have fit := initial_residual r P x y hx hy hbc hc hEdge
  have h₁ := (abs_le.mp (initial_parent_error r P x hx hbc hd hb hkeep)).1
  have h₂ := (abs_le.mp (initial_child_error r P x y hy hbc hd hs hkeep)).2
  rw [show (16 : ℝ) * L / M = 8 * L / M + 8 * L / M by ring]
  linarith only [h₁, h₂, fit]

/-- The periodic lane potentials satisfy both the ordinary and light-initial transfer inequalities. -/
theorem localized_weighted_periodic_rows {R L : ℝ}
    (P : Localized (concreteRetention w n M hw hM) k R L) :
    ∃ H : Fin w → ℕ → ℝ, (∀ t, ∑ r, H r t = 0) ∧
      (∀ r u v, u < v → v ≤ u + w → v ≤ n →
        2 + band r u v + H r u - H r v ≤ R + 24 * L / M + 3 / (M ^ (w+2) : ℝ)) ∧
      (∀ (r : Fin w), 0 < r.val → r.val ≤ n →
        band r 0 r.val + H r 0 - H r r.val ≤ R / (w : ℝ) + 16 * L / M) := by
  let Extra (r : Fin w) (u v : ℕ) (a b : ℝ) : Prop :=
    u = 0 → v = r.val → band r 0 r.val + a - b ≤ R / (w : ℝ) + 16 * L / M
  obtain ⟨H, hH, ht⟩ := localized_band_with (Extra := Extra) P
    (fun r {b c} x y hx hy hbc hd hs hm hb hc => initial_transfer r P x y hx hy hbc hd hs hm hb hc)
  exact ⟨H, hH, fun r u v huv hwv hn => (ht r u v huv hwv hn).1,
    fun r hr hn => (ht r 0 r.val hr (by omega) hn).2 rfl rfl⟩

end InitialRows


section Height

variable {n q k : ℕ} (P : Retention n q)

private def historyParent (b : History P k) : Option (History P k) :=
  if hb : 0 < b.stage.val then
    some (b.prefix ⟨b.stage.val - 1, by omega⟩ (show b.stage.val - 1 ≤ b.stage.val by omega))
  else none

private theorem historyParent_eq_none (b : History P k) :
    historyParent P b = none ↔ b = History.initial P := by
  unfold historyParent
  split
  · rename_i hb
    have h : b ≠ History.initial P := by
      intro he
      have he' : b.stage.val = 0 := congrArg (fun c : History P k => c.stage.val) he
      omega
    simp [h]
  · rename_i hb
    have hb' : b.stage = 0 := Fin.ext (by
      change b.stage.val = 0
      omega)
    have hp : (History.initial P : History P k).IsPrefix b := by
      refine ⟨Fin.zero_le _, fun i hi => ?_⟩
      have hi' : i = 0 := le_antisymm hi (Fin.zero_le _)
      simp [hi', History.initial, b.root_step]
    have he : b = History.initial P := (hp.eq_of_stage_eq hb'.symm).symm
    simp [he]

private theorem historyParent_stage {b c : History P k} (h : historyParent P b = some c) :
    b.stage.val = c.stage.val + 1 := by
  unfold historyParent at h
  split at h
  · rename_i hb
    obtain rfl := Option.some.inj h
    change b.stage.val = (b.stage.val - 1) + 1
    omega
  · simp at h

private def historyRank (b : History P k) : ℕ :=
  b.stage.val * Fintype.card (History P k) + (Fintype.equivFin (History P k) b).val

private theorem historyRank_lt {b c : History P k} (h : b.stage.val < c.stage.val) :
    historyRank P b < historyRank P c := by
  have hcard := (Fintype.equivFin (History P k) b).isLt
  have hstep := Nat.mul_le_mul_right (Fintype.card (History P k)) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hstep
  unfold historyRank
  omega

private theorem historyRank_injective : Function.Injective (historyRank (k := k) P) := by
  intro b c h
  rcases lt_trichotomy b.stage.val c.stage.val with hlt | he | hgt
  · exact ((historyRank_lt P hlt).ne h).elim
  · apply (Fintype.equivFin (History P k)).injective
    apply Fin.ext
    unfold historyRank at h
    rw [he] at h
    omega
  · exact ((historyRank_lt P hgt).ne h.symm).elim

private def historyBag (b : History P k) : Finset (HV P k) := by
  classical
  exact Finset.univ.filter fun x => x.1.IsPrefix b ∧ (x.1 = b ∨ x.2 ∈ (b.step b.stage).1 x.1.stage)

private theorem mem_historyBag {b : History P k} {x : HV P k} :
    x ∈ historyBag P b ↔ x.1.IsPrefix b ∧ (x.1 = b ∨ x.2 ∈ (b.step b.stage).1 x.1.stage) := by
  simp [historyBag]

private theorem historyBag_clique (b : History P k) :
    (histGraph P k).IsClique (historyBag P b : Set (HV P k)) := by
  intro x hx y hy hne
  obtain ⟨hxb, hx⟩ := (mem_historyBag P).mp hx
  obtain ⟨hyb, hy⟩ := (mem_historyBag P).mp hy
  refine ⟨hne, ?_⟩
  by_cases he : x.1 = y.1
  · exact Or.inl he
  rcases (historyData P).comparable hxb hyb with h | h
  · have hxb' : x.1 ≠ b := by
      intro hsame
      exact ((historyData P).depth_lt h he).not_ge (hsame ▸ hyb.1)
    exact Or.inr (Or.inl ⟨h, (historyData P).nested hyb (hx.resolve_left hxb')⟩)
  · have hyb' : y.1 ≠ b := by
      intro hsame
      exact ((historyData P).depth_lt h (fun he' => he he'.symm)).not_ge (hsame ▸ hxb.1)
    exact Or.inr (Or.inr ⟨h, (historyData P).nested hxb (hy.resolve_left hyb')⟩)

private theorem historyBag_parent {b : History P k} {x : HV P k}
    (hx : x ∈ historyBag P b) (hne : b ≠ x.1) :
    ∃ j, historyParent P b = some j ∧ x ∈ historyBag P j := by
  obtain ⟨hp, hq⟩ := (mem_historyBag P).mp hx
  have hlt : x.1.stage < b.stage := (historyData P).depth_lt hp hne.symm
  have hpos : 0 < b.stage.val := by
    change x.1.stage.val < b.stage.val at hlt
    omega
  let t : Fin (n + 1) := ⟨b.stage.val - 1, by omega⟩
  have ht : t ≤ b.stage := by change b.stage.val - 1 ≤ b.stage.val; omega
  let j := b.prefix t ht
  have hj : j.IsPrefix b := b.prefix_spec t ht
  have hle : x.1.stage ≤ j.stage := by
    change x.1.stage.val ≤ b.stage.val - 1
    change x.1.stage.val < b.stage.val at hlt
    omega
  have hxj : x.1.IsPrefix j := ⟨hle, fun i hi =>
    (hp.2 i hi).trans (hj.2 i (hi.trans hle)).symm⟩
  exact ⟨j, dite_eq_left hpos, (mem_historyBag P).mpr
    ⟨hxj, Or.inr ((historyData P).nested hj (hq.resolve_left hne.symm))⟩⟩

/-- The history prefixes give a clique tree for the rolling graph. -/
private def historyCliqueTree : CliqueTree (histGraph P k) (History P k) where
  bag := historyBag P
  parent := historyParent P
  rank := historyRank P
  top := Prod.fst
  rank_injective := historyRank_injective P
  rank_parent_lt := fun h => historyRank_lt P (by have := historyParent_stage P h; omega)
  bag_isClique := historyBag_clique P
  mem_bag_top := fun x => (mem_historyBag P).mpr ⟨(historyData P).refl x.1, Or.inl rfl⟩
  exists_bag_of_adj := by
    intro x y h
    rcases h.2 with he | hx | hy
    · exact ⟨y.1, (mem_historyBag P).mpr ⟨he ▸ (historyData P).refl y.1, Or.inl he⟩,
        (mem_historyBag P).mpr ⟨(historyData P).refl y.1, Or.inl rfl⟩⟩
    · exact ⟨y.1, (mem_historyBag P).mpr ⟨hx.1, Or.inr hx.2⟩,
        (mem_historyBag P).mpr ⟨(historyData P).refl y.1, Or.inl rfl⟩⟩
    · exact ⟨x.1, (mem_historyBag P).mpr ⟨(historyData P).refl x.1, Or.inl rfl⟩,
        (mem_historyBag P).mpr ⟨hy.1, Or.inr hy.2⟩⟩
  mem_bag_parent := historyBag_parent P


private def historyTree : SimpleGraph (History P k) where
  Adj b c := historyParent P b = some c ∨ historyParent P c = some b
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun b h => by
    have hstage := historyParent_stage P ((or_self _).mp h)
    omega⟩

private theorem historyRootWalk (b : History P k) :
    ∃ p : (historyTree P).Walk (History.initial P) b, p.length ≤ b.stage.val := by
  generalize hstage : b.stage.val = m
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    cases hp : historyParent P b with
    | none =>
      have hb := (historyParent_eq_none P b).mp hp
      subst b
      exact ⟨.nil, by simp⟩
    | some a =>
      have ha := historyParent_stage P hp
      obtain ⟨p, hp'⟩ := ih a.stage.val (by omega) a rfl
      have hpa : (historyTree P).Adj a b := Or.inr hp
      refine ⟨p.concat hpa, ?_⟩
      rw [Walk.length_concat]
      omega

private theorem historyTree_isTree : (historyTree (k := k) P).IsTree := by
  classical
  refine ⟨?_, ?_⟩
  · letI : Nonempty (History P k) := ⟨History.initial P⟩
    have reach (x : History P k) : (historyTree P).Reachable (History.initial P) x := by
      obtain ⟨p, _⟩ := historyRootWalk P x
      exact p.reachable
    exact ⟨fun x y => (reach x).symm.trans (reach y)⟩
  · intro b c hc
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image c.support.toFinset
      (fun x => x.stage.val) ⟨b, by simp⟩
    have hmem : v ∈ c.support := by simpa using hv
    let d := c.rotate v hmem
    have hd : d.IsCycle := hc.rotate hmem
    have lower (x : History P k) (hx : x ∈ d.support) : x.stage.val ≤ v.stage.val := by
      apply hmax
      rw [← Walk.cons_tail_support] at hx
      rcases List.mem_cons.mp hx with he | ht
      · simpa only [he] using hv
      · simpa using List.mem_of_mem_tail ((c.support_rotate v hmem).mem_iff.mp ht)
    have uniqueParent (x : History P k) (ha : (historyTree P).Adj v x) (hs : x ∈ d.support) :
        historyParent P v = some x := by
      rcases ha with ha | ha
      · exact ha
      · have := historyParent_stage P ha
        have := lower x hs
        omega
    have hfirst := uniqueParent d.snd (d.adj_snd hd.not_nil) (d.getVert_mem_support 1)
    have hlast := uniqueParent d.penultimate (d.adj_penultimate hd.not_nil).symm
      (d.getVert_mem_support (d.length - 1))
    exact hd.snd_ne_penultimate (Option.some.inj (hfirst.symm.trans hlast))

private theorem historyWalkWith (x : HV P k) (b : History P k) (hx : x ∈ historyBag P b) :
    ∃ p : (historyTree P).Walk x.1 b, ∀ a ∈ p.support, x ∈ historyBag P a := by
  generalize hstage : b.stage.val = m
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    by_cases he : b = x.1
    · subst b
      exact ⟨.nil, fun a ha => by simpa only [Walk.support_nil, List.mem_singleton.mp ha] using hx⟩
    · obtain ⟨a, ha, hxa⟩ := historyBag_parent P hx he
      have h₁ := historyParent_stage P ha
      obtain ⟨p, hp⟩ := ih a.stage.val (by omega) a hxa rfl
      let e : (historyTree P).Walk a b := .cons (Or.inr ha) .nil
      refine ⟨p.append e, fun c hc => ?_⟩
      rcases (p.mem_support_append_iff e).mp hc with hc | hc
      · exact hp c hc
      · change c ∈ [a, b] at hc
        have he' : c = a ∨ c = b := by simpa using hc
        exact he'.elim (fun h => h.symm ▸ hxa) (fun h => h.symm ▸ hx)

private theorem historyTree_isCliqueTree :
    IsCliqueTree (historyTree (k := k) P) (histGraph P k) (fun b => ↑(historyBag P b)) := by
  classical
  let T := historyCliqueTree (k := k) P
  have ht := historyTree_isTree (k := k) P
  refine ⟨ht, historyBag_clique P, (fun x => ⟨x.1, T.mem_bag_top x⟩),
    (fun _ _ h => T.exists_bag_of_adj h), ?_⟩
  intro a b p hp x hxa hxb c hc
  obtain ⟨pa, ha⟩ := historyWalkWith P x a hxa
  obtain ⟨pb, hb⟩ := historyWalkWith P x b hxb
  let q := pa.reverse.append pb
  have hpeq : p = (q.toPath : (historyTree P).Walk a b) :=
    (ht.existsUnique_path a b).unique hp q.toPath.property
  have hc' := q.support_toPath_subset_support (hpeq ▸ hc)
  rcases (pa.reverse.mem_support_append_iff pb).mp hc' with hc' | hc'
  · exact ha c (by simpa only [Walk.support_reverse, List.mem_reverse] using hc')
  · exact hb c hc'

private theorem historyTree_height (b : History P k) :
    (historyTree P).dist (History.initial P) b ≤ n := by
  obtain ⟨p, hp⟩ := historyRootWalk P b
  exact ((historyTree P).dist_le p).trans (hp.trans (Nat.lt_succ_iff.mp b.stage.isLt))

end Height


/-- Every number below the weighted periodic trace occurs as a strict finite-height obstruction. -/
theorem exists_height_weighted_periodic_band {w q h : ℕ} (hw : 1 ≤ w) (hq : 1 ≤ q)
    (hh : w * (q + 1) ≤ h) {θ : ℝ}
    (hθ : θ < ((4 * (w : ℝ) - 2) * q + 3 * w - 1) /
      ((w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / w)) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.IsChordal ∧ G.Connected ∧
      (∃ (I : Type) (_ : Fintype I) (T : SimpleGraph I) (K : I → Set V) (root : I),
        IsCliqueTree T G K ∧ ∀ i, T.dist root i ≤ h) ∧
      ∃ (E : Type) (N : NormedAddCommGroup E) (S : @NormedSpace ℝ E _ N.toSeminormedAddCommGroup),
        letI := N
        letI := S
        ∃ (_ : CompleteSpace E) (_ : FiniteDimensional ℝ E) (g : V → V → E),
          (∀ u v, g v u = -g u v) ∧
          (∀ u v z, G.Adj u v → G.Adj v z → G.Adj u z → ‖g u v + g v z - g u z‖ ≤ 1) ∧
          ∀ φ : V → E, ∃ u v, G.Adj u v ∧ θ < ‖g u v - (φ v - φ u)‖ := by
  classical
  let n := w * (q + 1)
  let L : ℝ := 13 * (n + 1)
  let T : ℝ := (w : ℝ) * ((q : ℝ) + 1) + 1 - 1 / w
  let N : ℝ := (4 * (w : ℝ) - 2) * q + 3 * w - 1
  let D := N / T
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hwpos : (0 : ℝ) < w := by linarith
  have hwdiv : (1 : ℝ) / w ≤ 1 := (div_le_one hwpos).2 hw'
  have hT : 0 < T := by
    dsimp [T]
    have hprod : (0 : ℝ) < (w : ℝ) * ((q : ℝ) + 1) := by positivity
    linarith
  have hD : D ≤ 4 := by
    apply (div_le_iff₀ hT).2
    dsimp [N, T]
    nlinarith
  let R := (θ + D) / 2
  let ε := D - R
  have hRD : R < D := by dsimp [R]; change θ < D at hθ; linarith
  have hθR : θ < R := by dsimp [R]; change θ < D at hθ; linarith
  have hε : 0 < ε := sub_pos.mpr hRD
  have hL : 0 < L := by positivity
  let E₀ : ℝ := (24 + 16 * (w : ℝ)) * L + 3
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (4 * E₀ / ε))
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * (12 * L) / ε)
  have hM₁ : (1 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM' : 1 ≤ M := by exact_mod_cast hM₁.le
  have hMpos : (0 : ℝ) < M := by linarith
  have hM₂ : 4 * E₀ < (M : ℝ) * ε :=
    (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hM)
  have hk' : 4 * (12 * L) < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  have hMerr : E₀ / (M : ℝ) < ε / 4 := by
    apply (div_lt_iff₀ hMpos).2
    nlinarith
  have hkerr : 12 * L / ((k : ℝ) + 1) < ε / 4 := by
    apply (div_lt_iff₀ (show (0 : ℝ) < (k : ℝ) + 1 by positivity)).2
    nlinarith
  have hpow : (M : ℝ) ≤ (M : ℝ) ^ (w + 2) := by
    simpa using pow_le_pow_right₀ hM₁.le (show 1 ≤ w + 2 by omega)
  have hqerr : (3 : ℝ) / (M : ℝ) ^ (w + 2) ≤ 3 / (M : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hMpos hpow
  have hE₀ :
      E₀ / (M : ℝ) = 24 * L / M + (16 * L / M) * (w : ℝ) + 3 / M := by
    dsimp [E₀]
    ring
  have herr_nonneg : 0 ≤ (16 * L / M) * (w : ℝ) := by positivity
  have hm_nonneg : 0 ≤ 24 * L / (M : ℝ) := by positivity
  let P := concreteRetention w n M hw hM'
  let G : SimpleGraph (HV P k) := histGraph P k
  let x₀ : Fin (M ^ (w + 2)) := ⟨0, pow_pos (by omega) _⟩
  let o : HV P k := (History.initial P, x₀)
  have hconn := rolling_connected (historyData (k := k) P) x₀
  refine ⟨HV P k, inferInstance, G, rolling_chordal _, hconn, ?_, ?_⟩
  · exact ⟨History P k, inferInstance, historyTree P, fun i => ↑(historyBag P i), History.initial P,
      historyTree_isCliqueTree P, fun i => (historyTree_height P i).trans hh⟩
  · obtain ⟨E, nE, sE, cE, fE, g, hg, hgtri, hres⟩ :=
      gain_of_rooted_chain_obstruction G hconn o R (by
        intro p hp hb
        by_contra! hfail
        obtain ⟨p'⟩ := obtain_localized (P := P) x₀.isLt R (hRD.le.trans hD) o p hp hb
          (fun u v huv => (hfail u v huv).le)
        obtain ⟨H, hH, hband, hshort⟩ := localized_weighted_periodic_rows p'
        let B := R + ε / 2
        have hregular (r : Fin w) (u v : ℕ) (huv : u < v) (hspan : v ≤ u + w) (hv : v ≤ n) :
            2 + band r u v + H r u - H r v ≤ B := by
          have hrow := hband r u v huv hspan hv
          change _ ≤ R + 12 * L / ((k : ℝ) + 1) + 24 * L / M +
            3 / (M : ℝ) ^ (w + 2) at hrow
          rw [hE₀] at hMerr
          dsimp only [B]
          linarith
        have hwheight : w ≤ n := by
          simpa using Nat.mul_le_mul_left w (show 1 ≤ q + 1 by omega)
        have hinitial (r : Fin w) (hr : 0 < r.val) :
            band r 0 r.val + H r 0 - H r r.val ≤ B / (w : ℝ) := by
          have hrow := hshort r hr (r.isLt.le.trans hwheight)
          change _ ≤ (R + 12 * L / ((k : ℝ) + 1)) / (w : ℝ) + 16 * L / M at hrow
          refine hrow.trans ((le_div_iff₀ hwpos).2 ?_)
          rw [add_mul, div_mul_cancel₀ _ hwpos.ne']
          rw [hE₀] at hMerr
          dsimp only [B]
          have h3 : (0 : ℝ) ≤ 3 / M := by positivity
          linarith
        have hsum : N ≤ T * B := weighted_periodic_band_sum (q := q) (by omega) H hH B hregular hinitial
        have hDB : D ≤ B := (div_le_iff₀ hT).2 (by rwa [mul_comm])
        dsimp [B, ε] at hDB
        linarith)
    refine ⟨E, nE, sE, cE, fE, g, hg, hgtri, fun φ => ?_⟩
    obtain ⟨u, v, huv, hfit⟩ := hres φ
    exact ⟨u, v, huv, hθR.trans_le hfit⟩

end

end SimpleGraph.FiniteHeightBanach
