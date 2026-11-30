import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenParitySymmetry
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedSplitParity

/-! A transverse four-leaf orbit cannot carry an edge out of its centre
in a connected balanced cubic component. -/
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureStarExclusion

open Finset
open BalancedCriticalSpectrum (Q IsBalanced IsSwitching flip_adj)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9ChosenBankTransport (lift transverse chosenSupport mem_chosenSupport_iff_bankVector)
open Q9IsotropicHuang (flipSign parity)
open Q9ModThreeRowCovariance (huangRow)
open Q9ModThreeTransverseCompression (freeTwist twistBanks freeTwist_involutive)
open Q9ChosenParitySymmetry (missing_direction_of_large_orbit)
open Q9TransverseEdgeProfile (bank mem_bank)
open private cubeParity from D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private lift_of_project lift_transverse flip_lift_free flip_lift_transverse from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
open private lift_parity cubeParity_flip bankMod from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ModThreeTransverseCompression
open private column_fixed raw_sites raw_sites_nonempty from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThreeMixedSplitParity
open private sites mem_sites from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9MixedParityPlane
open private translate translate_translate translate_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.Translation.HuangTranslationObstruction
open private permute permute_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private adjacent_exists_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth

local notation "flip" => BalancedCriticalSpectrum.flip
local notation "𝔽₃" => ZMod 3

private def star (p : Q 4) : Finset (Q 4) := insert p (univ.image (flip p))

private theorem leaf_other_neighbour :
    ∀ (p : Q 4) (i j : Fin 4), j ≠ i → flip (flip p i) j ∉ star p := by
  decide +kernel

private theorem leaf_ne_centre : ∀ (p : Q 4) (i : Fin 4), flip p i ≠ p := by
  decide +kernel

open Classical in
private theorem same_leaf_sites {C : Finset (Q 9)} {σ : Q 9 → ℝ} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hs : IsSwitching C σ) {p : Q 4} (hshape : chosenSupport C b ⊆ star p)
    (i j : Fin 4) :
    sites (bankMod C σ b (flip p i)) = sites (bankMod C σ b (flip p j)) := by
  let f := bankMod C σ b
  let v := if cubeParity p then twistBanks f p else freeTwist (twistBanks f p)
  have hrow (k : Fin 4) : twistBanks f (flip p k) =
      (flipSign k (flip p k) : 𝔽₃) • twistBanks f p := by
    funext u
    obtain ⟨hz, he⟩ := column_fixed (b := b) hr hs u
    have hw := he (flip p k)
    change (∑ l : Fin 4, (flipSign l (flip p k) : 𝔽₃) *
      twistBanks f (flip (flip p k) l) u) = twistBanks f (flip p k) u at hw
    rw [sum_eq_single k] at hw
    · simpa only [BalancedCriticalSpectrum.flip_flip, Pi.smul_apply, smul_eq_mul] using hw.symm
    · intro l _ hne
      rw [hz _ (fun hm => leaf_other_neighbour p k l hne (hshape hm)), mul_zero]
    · intro hn
      exact (hn (mem_univ k)).elim
  have hraw (k : Fin 4) : f (flip p k) = (flipSign k (flip p k) : 𝔽₃) • v := by
    have h := hrow k
    cases hp : cubeParity p
    · simp only [twistBanks, cubeParity_flip, hp, Bool.not_false, ite_true, ite_false,
        Bool.false_eq_true] at h
      have ht := congrArg (fun z : Q 5 → 𝔽₃ => freeTwist z) h
      rw [freeTwist_involutive, map_smul] at ht
      simpa [v, twistBanks, hp] using ht
    · simpa [v, twistBanks, cubeParity_flip, hp] using h
  have hn (k : Fin 4) : (flipSign k (flip p k) : 𝔽₃) ≠ 0 := by
    exact (show ∀ (q : Q 4) (i : Fin 4), (flipSign i q : 𝔽₃) ≠ 0 by decide +kernel) _ _
  ext u
  change u ∈ sites (f (flip p i)) ↔ u ∈ sites (f (flip p j))
  simp only [mem_sites, hraw, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  exact ⟨fun h => ⟨hn j, h.2⟩, fun h => ⟨hn i, h.2⟩⟩

private def around (p : Q 4) (π : Equiv.Perm (Fin 4)) (s : Q 4) : Q 4 :=
  translate p (permute π (translate p s))

private theorem around_fix (p : Q 4) (π : Equiv.Perm (Fin 4)) : around p π p = p := by
  funext i
  change Bool.xor (p i) (Bool.xor (p (π.symm i)) (p (π.symm i))) = p i
  cases p (π.symm i) <;> cases p i <;> rfl

private theorem around_flip (p s : Q 4) (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    around p π (flip s i) = flip (around p π s) (π i) := by
  simp only [around, translate_flip, permute_flip]

private theorem around_injective (p : Q 4) (π : Equiv.Perm (Fin 4)) :
    Function.Injective (around p π) := by
  have ht : Function.Injective (translate p) := fun a b h =>
    (translate_translate p a).symm.trans ((congrArg (translate p) h).trans (translate_translate p b))
  exact ht.comp ((permute π).injective.comp ht)

private theorem around_parity (p s : Q 4) (π : Equiv.Perm (Fin 4)) :
    cubeParity (around p π s) = cubeParity s := by
  have ht (v x : Q 4) : cubeParity (translate v x) = cubeParity v + cubeParity x := by
    change (∑ i : Fin 4, (v i + x i)) = (∑ i : Fin 4, v i) + (∑ i : Fin 4, x i)
    exact sum_add_distrib
  have hp (x : Q 4) : cubeParity (permute π x) = cubeParity x := by
    change (∑ i, x (π.symm i)) = ∑ i, x i
    exact Equiv.sum_comp π.symm x
  rw [around, ht, hp, ht]
  cases cubeParity s <;> cases cubeParity p <;> rfl

private def axisAction (π : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 9) :=
  (finSumFinEquiv (m := 5) (n := 4)).symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin 5)) π).trans finSumFinEquiv)

private theorem axisAction_free (π : Equiv.Perm (Fin 4)) (i : Fin 5) :
    axisAction π (i.castAdd 4) = i.castAdd 4 := by
  rw [← finSumFinEquiv_apply_left]
  simp [axisAction]

private theorem axisAction_transverse (π : Equiv.Perm (Fin 4)) (i : Fin 4) :
    axisAction π (transverse i) = transverse (π i) := by
  change axisAction π (Fin.natAdd 5 i) = Fin.natAdd 5 (π i)
  rw [← finSumFinEquiv_apply_right]
  simp [axisAction]
  rfl

private def act (p : Q 4) (π : Equiv.Perm (Fin 4)) (x : Q 9) : Q 9 :=
  lift (x ∘ (fun i : Fin 5 => i.castAdd 4)) (around p π (x ∘ transverse))

private theorem act_lift (p s : Q 4) (π : Equiv.Perm (Fin 4)) (u : Q 5) :
    act p π (lift u s) = lift u (around p π s) := by
  have hf : lift u s ∘ (fun i : Fin 5 => i.castAdd 4) = u :=
    funext (Fin.append_left u s)
  rw [act, lift_transverse, hf]

private theorem act_flip (p : Q 4) (π : Equiv.Perm (Fin 4)) (x : Q 9) (i : Fin 9) :
    act p π (flip x i) = flip (act p π x) (axisAction π i) := by
  obtain ⟨u, s, rfl⟩ : ∃ u s, lift u s = x := ⟨_, _, lift_of_project x⟩
  refine Fin.addCases (m := 5) (n := 4) (motive := fun i =>
    act p π (flip (lift u s) i) = flip (act p π (lift u s)) (axisAction π i)) ?_ ?_ i
  · intro j
    rw [axisAction_free, flip_lift_free, act_lift, act_lift, flip_lift_free]
  · intro j
    change act p π (flip (lift u s) (transverse j)) =
      flip (act p π (lift u s)) (axisAction π (transverse j))
    rw [axisAction_transverse, flip_lift_transverse, act_lift, around_flip, act_lift,
      flip_lift_transverse]

open Classical in
private theorem chosen_membership_action {C : Finset (Q 9)} {b : Bool}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) {p : Q 4} (hshape : chosenSupport C b ⊆ star p)
    (π : Equiv.Perm (Fin 4)) (x : Q 9) (hx : cubeParity x = b) :
    act p π x ∈ C ↔ x ∈ C := by
  obtain ⟨u, s, rfl⟩ : ∃ u s, lift u s = x := ⟨_, _, lift_of_project x⟩
  rw [act_lift]
  have hpar : parity (lift u (around p π s)) = b := by
    rw [lift_parity, around_parity, ← lift_parity]
    exact hx
  obtain ⟨σ, hs⟩ := hb
  have hmem (t : Q 4) (ht : parity (lift u t) = b) :
      u ∈ sites (bankMod C σ b t) ↔ lift u t ∈ C := by
    rw [raw_sites hs t u, mem_bank]
    simp [lift_transverse, ht]
  by_cases hC : s = p
  · subst s
    rw [around_fix]
  by_cases hs' : ∃ i : Fin 4, flip p i = s
  · obtain ⟨i, rfl⟩ := hs'
    rw [around_flip, around_fix] at hpar ⊢
    rw [← hmem _ hpar, ← hmem _ hx, same_leaf_sites hr hs hshape (π i) i]
  have hnot (t : Q 4) (ht : parity (lift u t) = b) (hns : t ∉ star p) : lift u t ∉ C := by
    intro hm
    have hb' : lift u t ∈ bank C transverse b t := mem_bank.mpr
      ⟨hm, ht, lift_transverse _ _⟩
    exact hns (hshape (mem_filter.mpr ⟨mem_univ _, ⟨_, hb'⟩⟩))
  have hins : s ∉ star p := by
    simpa [star, hC] using hs'
  have hims : around p π s ∉ star p := by
    intro hm
    rw [star, mem_insert, mem_image] at hm
    rcases hm with h | ⟨i, _, hi⟩
    · exact hC (around_injective p π (h.trans (around_fix p π).symm))
    · obtain ⟨j, hj⟩ := π.surjective i
      have hj' : around p π (flip p j) = around p π s := by
        rw [around_flip, around_fix, hj, hi]
      exact hs' ⟨j, around_injective p π hj'⟩
  exact iff_of_false (hnot _ hpar hims) (hnot _ hx hins)

open Classical in
/-- A connected balanced cubic component cannot have chosen support equal to
a transverse centre and its four leaves. The centred permutations preserve
the chosen field's support, so the four directions at the centre form an
orbit that cubicity forces to be absent. -/
theorem no_chosen_star {C : Finset (Q 9)} {b : Bool} {p : Q 4}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C)
    (hc : ((hypercube 9).induce (C : Set (Q 9))).Connected)
    (hshape : chosenSupport C b = star p) : False := by
  let G := (hypercube 9).induce (C : Set (Q 9))
  have halt (x : Q 9) (hx : x ∈ C) (hp : x ∘ transverse = p) (i : Fin 4) :
      flip x (transverse i) ∉ C := by
    apply missing_direction_of_large_orbit b hr hb hx (transverse i) (univ.map transverse)
    · simp
    · intro k hk
      obtain ⟨j, _, rfl⟩ := mem_map.mp hk
      let π := Equiv.swap i j
      refine ⟨act p π, axisAction π, ?_, ?_, act_flip p π,
        chosen_membership_action hr hb (le_of_eq hshape) π⟩
      · rw [act, hp, around_fix, ← hp, lift_of_project]
      · rw [axisAction_transverse]
        simp [π]
  have step {x y : (C : Set (Q 9))} (hxy : G.Adj x y) (hp : x.val ∘ transverse = p) :
      y.val ∘ transverse = p := by
    obtain ⟨i, hi⟩ := adjacent_exists_flip (show (hypercube 9).Adj x.val y.val from hxy)
    have hx : ∃ u s, lift u s = x.val := ⟨_, _, lift_of_project _⟩
    obtain ⟨u, s, hu⟩ := hx
    have hsp : s = p := (lift_transverse u s).symm.trans (by rw [hu, hp])
    subst s
    refine Fin.addCases (m := 5) (n := 4) (motive := fun i => y.val = flip x.val i → _)
      ?_ ?_ i hi
    · intro j h
      rw [h, ← hu, flip_lift_free, lift_transverse]
    · intro j h
      exact (halt x.val x.property hp j (h ▸ y.property)).elim
  have walk {x y : (C : Set (Q 9))} (w : G.Walk x y) :
      x.val ∘ transverse = p → y.val ∘ transverse = p := by
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hp => ih (step hadj hp)
  have hcentre : p ∈ chosenSupport C b := hshape ▸ mem_insert_self _ _
  have hleaf : flip p (0 : Fin 4) ∈ chosenSupport C b :=
    hshape ▸ mem_insert_of_mem (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
  obtain ⟨σ, hs⟩ := hb
  obtain ⟨u, hu⟩ := raw_sites_nonempty hs hcentre
  obtain ⟨v, hv⟩ := raw_sites_nonempty hs hleaf
  let x : (C : Set (Q 9)) := ⟨lift u p, (mem_bank.mp ((raw_sites hs p u).mp hu)).1⟩
  let y : (C : Set (Q 9)) :=
    ⟨lift v (flip p 0), (mem_bank.mp ((raw_sites hs _ v).mp hv)).1⟩
  obtain ⟨w⟩ := hc.preconnected x y
  have hh := walk w (lift_transverse u p)
  exact leaf_ne_centre p 0 ((lift_transverse v (flip p 0)).symm.trans hh)

#print axioms no_chosen_star

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureStarExclusion
