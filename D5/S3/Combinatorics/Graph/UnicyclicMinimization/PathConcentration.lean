/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/PathConcentration
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Concentrates the off-cycle cut length in a single attachment at any minimum. -/

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.MultiPathCount

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

section Pair
variable {V : Type*} [DecidableEq V]

/-- Replace the values at the indicated two sites. -/
def replacePair (w : V → ℕ) (i j : V) (a b : ℕ) : V → ℕ :=
  fun v => if v = i then a else if v = j then b else w v

@[simp] theorem replacePair_left (w : V → ℕ) (i j : V) (a b : ℕ) :
    replacePair w i j a b i = a := by simp [replacePair]

@[simp] theorem replacePair_right (w : V → ℕ) {i j : V} (hij : i ≠ j) (a b : ℕ) :
    replacePair w i j a b j = b := by simp [replacePair, hij.symm]

theorem replacePair_self (w : V → ℕ) (i j : V) :
    replacePair w i j (w i) (w j) = w := by
  funext v
  by_cases hi : v = i
  · simp [replacePair, hi]
  · by_cases hj : v = j
    · subst v
      simp [replacePair, hi]
    · simp [replacePair, hi, hj]

private theorem prod_peel (I : Finset V) (f : V → ℕ) (i : V) :
    ∏ v ∈ I, f v = (∏ v ∈ I.erase i, f v) * (if i ∈ I then f i else 1) := by
  by_cases hi : i ∈ I
  · simpa only [hi, ite_true] using (prod_erase_mul I f hi).symm
  · simp [hi]

private theorem prod_replacePair (I : Finset V) (w : V → ℕ) {i j : V} (hij : i ≠ j)
    (a b : ℕ) :
    (∏ v ∈ I, replacePair w i j a b v) =
      (∏ v ∈ (I.erase i).erase j, w v) *
        (if j ∈ I then b else 1) * (if i ∈ I then a else 1) := by
  rw [prod_peel I _ i, prod_peel (I.erase i) _ j, replacePair_left,
    replacePair_right _ hij]
  have hj : j ∈ I.erase i ↔ j ∈ I := by simp [hij.symm]
  rw [if_congr hj rfl rfl]
  congr 2
  apply prod_congr rfl
  intro v hv
  simp [replacePair, (mem_erase.mp hv).1, (mem_erase.mp (mem_erase.mp hv).2).1]

private theorem sum_split_pair (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (f : V → ℕ) :
    ∑ v ∈ R, f v = (∑ v ∈ (R.erase i).erase j, f v) + f i + f j := by
  rw [← sum_erase_add R f hi, ← sum_erase_add (R.erase i) f (mem_erase.mpr ⟨hij.symm, hj⟩)]
  ac_rfl

private theorem sum_replacePair (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (w : V → ℕ) (f : V → ℕ → ℕ) (a b : ℕ) :
    ∑ v ∈ R, f v (replacePair w i j a b v) =
      (∑ v ∈ (R.erase i).erase j, f v (w v)) + f i a + f j b := by
  rw [sum_split_pair R hij hi hj, replacePair_left, replacePair_right _ hij]
  congr 2
  apply sum_congr rfl
  intro v hv
  simp [replacePair, (mem_erase.mp hv).1, (mem_erase.mp (mem_erase.mp hv).2).1]

end Pair

section Cycle
variable {m : ℕ}
local notation "V" => Fin (m + 3)

private theorem coreWeight_replacePair (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (x p q : V → ℕ) (a b : ℕ) :
    AttachmentStage.coreWeight (replacePair x i j a b) p q R =
      replacePair (AttachmentStage.coreWeight x p q R) i j
        (rootFactor a (p i) (q i)) (rootFactor b (p j) (q j)) := by
  funext v
  by_cases hv : v = i
  · subst v
    simp [AttachmentStage.coreWeight, hi]
  by_cases hw : v = j
  · subst v
    simp [AttachmentStage.coreWeight, hj, hij]
  simp [AttachmentStage.coreWeight, replacePair, hv, hw]

/-- The coefficient of the product of the two varying path lengths. -/
noncomputable def jointCoefficient (w : V → ℕ) (p : V → ℕ) (i j : V) : ℕ :=
  ∑ I ∈ (connectedSupports m).filter (fun I => i ∈ I ∧ j ∈ I),
    (∏ v ∈ (I.erase i).erase j, w v) * 2 ^ p i * 2 ^ p j

private theorem cycle_core_interpolation (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (x p q : V → ℕ) (a b : ℕ) :
    let C := fun a b =>
      ∑ I ∈ connectedSupports m, ∏ v ∈ I,
        AttachmentStage.coreWeight (replacePair x i j a b) p q R v
    let D := jointCoefficient (AttachmentStage.coreWeight x p q R) p i j
    (a + b) * C a b =
      b * C 0 (a + b) + a * C (a + b) 0 + (a + b) * (a * b * D) := by
  dsimp only
  simp only [coreWeight_replacePair R hij hi hj, prod_replacePair _ _ hij]
  unfold jointCoefficient
  rw [sum_filter]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro I _
  by_cases hI : i ∈ I <;> by_cases hJ : j ∈ I <;>
    simp only [hI, hJ, true_and, false_and, ite_true, ite_false, and_false, mul_one, mul_zero,
      rootFactor, zero_add] <;> ring

private theorem choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_succ_succ b, Nat.choose_one_right,
      Nat.choose_one_right, ih]
    ring

private theorem offCycle_interpolation (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (x p q : V → ℕ) (a b : ℕ) :
    let S := fun a b =>
      ∑ v ∈ R, offCycle (replacePair x i j a b v) (p v) (q v)
    (a + b) * (S a b + a * b) = b * S 0 (a + b) + a * S (a + b) 0 := by
  dsimp only
  simp only [sum_replacePair R hij hi hj x (fun v n => offCycle n (p v) (q v))]
  simp only [offCycle, choose_two_add, Nat.choose_eq_zero_of_lt (by decide : 0 < 2),
    zero_mul, add_zero]
  ring

theorem score_pair_interpolation (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (x p q : V → ℕ) (a b : ℕ) :
    let S := fun a b => multiScore R (replacePair x i j a b) p q
    let D := jointCoefficient (AttachmentStage.coreWeight x p q R) p i j
    (a + b) * S a b + (a + b) * (a * b) =
      b * S 0 (a + b) + a * S (a + b) 0 + (a + b) * (a * b * D) := by
  have hcore := cycle_core_interpolation R hij hi hj x p q a b
  have hoff := offCycle_interpolation R hij hi hj x p q a b
  dsimp only at hcore hoff ⊢
  rw [mul_add] at hoff
  simp only [multiScore, mul_add]
  calc
    _ = ((a + b) * (∑ v ∈ R, offCycle (replacePair x i j a b v) (p v) (q v)) +
            (a + b) * (a * b)) +
        (a + b) * (∑ I ∈ connectedSupports m, ∏ v ∈ I,
          AttachmentStage.coreWeight (replacePair x i j a b) p q R v) := by ac_rfl
    _ = _ := by rw [hoff, hcore]; ac_rfl

private theorem third_vertex (i j : V) : ∃ v : V, v ≠ i ∧ v ≠ j := by
  by_contra! hn
  have hsub : (univ : Finset V) ⊆ {i, j} := by
    intro v _
    simp only [mem_insert, mem_singleton]
    by_cases h : v = i
    · exact Or.inl h
    · exact Or.inr (hn v h)
  have h := card_le_card hsub
  simp only [card_univ, Fintype.card_fin] at h
  have hb : ({i, j} : Finset V).card ≤ 2 := by
    exact (card_insert_le i {j}).trans (by simp)
  omega

theorem two_le_jointCoefficient (w : V → ℕ) (hw : ∀ v, 0 < w v)
    (p : V → ℕ) (i j : V) :
    2 ≤ jointCoefficient w p i j := by
  obtain ⟨z, hzi, hzj⟩ := third_vertex i j
  let T : Finset V := univ.erase z
  have hT : T ∈ connectedSupports m := by
    rw [mem_connectedSupports]
    have he : (T : Set V) = ({z} : Set V)ᶜ := by ext; simp [T]
    rw [he]
    exact not_not.mp (cycle_not_cut m z)
  have hU : (univ : Finset V) ∈ connectedSupports m := by
    rw [mem_connectedSupports, coe_univ]
    exact ((cycleGraph (m + 3)).induceUnivIso.connected_iff).mpr connected_cycleGraph_add_one
  have hTU : T ≠ univ := by
    intro h
    have hz : z ∈ T := h.symm ▸ mem_univ z
    simp [T] at hz
  have hsub : ({T, univ} : Finset (Finset V)) ⊆
      (connectedSupports m).filter (fun I => i ∈ I ∧ j ∈ I) := by
    intro I hI
    simp only [mem_insert, mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact mem_filter.mpr ⟨hT, by simp [T, hzi.symm, hzj.symm]⟩
    · exact mem_filter.mpr ⟨hU, by simp⟩
  let f (I : Finset V) := (∏ v ∈ (I.erase i).erase j, w v) * 2 ^ p i * 2 ^ p j
  have hpos (I : Finset V) : 0 < f I :=
    mul_pos (mul_pos (prod_pos fun v _ => hw v) (pow_pos (by decide) _))
      (pow_pos (by decide) _)
  have hh := sum_le_sum_of_subset (f := f) hsub
  rw [sum_pair hTU] at hh
  change f T + f univ ≤ jointCoefficient w p i j at hh
  have ht := hpos T
  have hu := hpos univ
  omega

private theorem coreWeight_pos (R : Finset V) (x p q : V → ℕ) (v : V) :
    0 < AttachmentStage.coreWeight x p q R v := by
  unfold AttachmentStage.coreWeight
  split
  · exact mul_pos (pow_pos (by decide) _) (Nat.add_pos_right _ (pow_pos (by decide) _))
  · decide

/-- Exact excess over affine endpoint interpolation, scaled by the sum of
the two lengths so the identity is over the natural numbers. -/
theorem score_pair_excess (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (x p q : V → ℕ) (a b : ℕ) :
    let S := fun a b => multiScore R (replacePair x i j a b) p q
    let D := jointCoefficient (AttachmentStage.coreWeight x p q R) p i j
    (a + b) * S a b =
      b * S 0 (a + b) + a * S (a + b) 0 + (a + b) * (a * b * (D - 1)) := by
  let D := jointCoefficient (AttachmentStage.coreWeight x p q R) p i j
  have hd : 2 ≤ D := two_le_jointCoefficient _ (coreWeight_pos R x p q) p i j
  have hD : D = (D - 1) + 1 := by omega
  have h := score_pair_interpolation R hij hi hj x p q a b
  dsimp only at h ⊢
  change _ = _ + (a + b) * (a * b * (D - 1))
  change _ = _ + (a + b) * (a * b * D) at h
  conv at h => rhs; rhs; rw [hD, mul_add, mul_one, mul_add]
  omega

/-- Some endpoint is strictly smaller whenever both lengths are positive. -/
theorem score_pair_endpoint_lt (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (x p q : V → ℕ) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    let S := fun a b => multiScore R (replacePair x i j a b) p q
    S 0 (a + b) < S a b ∨ S (a + b) 0 < S a b := by
  dsimp only
  by_contra! h
  obtain ⟨hleft, hright⟩ := h
  have hle := Nat.add_le_add (Nat.mul_le_mul_left b hleft) (Nat.mul_le_mul_left a hright)
  rw [← add_mul, add_comm b a] at hle
  have hd := two_le_jointCoefficient _ (coreWeight_pos R x p q) p i j
  have hpos : 0 < (a + b) *
      (a * b * (jointCoefficient (AttachmentStage.coreWeight x p q R) p i j - 1)) :=
    mul_pos (Nat.add_pos_left ha _) (mul_pos (mul_pos ha hb) (by omega))
  have h := score_pair_excess R hij hi hj x p q a b
  dsimp only at h
  omega

private theorem sum_redistribute (R : Finset V) {i j : V} (hij : i ≠ j)
    (hi : i ∈ R) (hj : j ∈ R) (x offset : V → ℕ) {a b : ℕ}
    (hmass : a + b = x i + x j) :
    (∑ v ∈ R, (replacePair x i j a b v + offset v)) = ∑ v ∈ R, (x v + offset v) := by
  have h := sum_replacePair R hij hi hj x (fun v n => n + offset v) a b
  rw [h, sum_split_pair R hij hi hj (fun v => x v + offset v)]
  omega

open D5.S3.Combinatorics.Graph.UnicyclicMinimization (IsUnicyclic)

theorem cycleAttachments_redistribute (rs : List V) (hnd : rs.Nodup)
    {i j : V} (hij : i ≠ j) (hi : i ∈ rs) (hj : j ∈ rs)
    (x p q : V → ℕ) (hq : ∀ r ∈ rs, 0 < q r)
    {a b : ℕ} (hmass : a + b = x i + x j) :
    let A := cycleAttachments rs x p q
    let B := cycleAttachments rs (replacePair x i j a b) p q
    IsUnicyclic B.graph ∧ Nat.card B.Vertex = Nat.card A.Vertex ∧
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount B.graph = D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount A.graph := by
  dsimp only
  have hi' : i ∈ rs.toFinset := by simpa using hi
  have hj' : j ∈ rs.toFinset := by simpa using hj
  refine ⟨cycleAttachments_unicyclic _ hnd _ _ _, ?_, ?_⟩
  · rw [cycleAttachments_order rs hnd, cycleAttachments_order rs hnd]
    simp only [add_assoc]
    rw [sum_redistribute _ hij hi' hj' x (fun v => p v + q v) hmass]
  · rw [cycleAttachments_cutCount rs hnd _ _ _ hq, cycleAttachments_cutCount rs hnd _ _ _ hq]
    simpa using congrArg (rs.length + ·)
      (sum_redistribute _ hij hi' hj' x (fun _ => 0) hmass)

/-- Both endpoint graphs are feasible. At least one has a smaller connected
induced-set count than the graph with two positive lengths. -/
theorem cycleAttachments_improving_endpoint (rs : List V) (hnd : rs.Nodup)
    {i j : V} (hij : i ≠ j) (hi : i ∈ rs) (hj : j ∈ rs)
    (x p q : V → ℕ) (hq : ∀ r ∈ rs, 0 < q r) (hxi : 0 < x i) (hxj : 0 < x j) :
    let A := cycleAttachments rs x p q
    ∃ a b : ℕ, a + b = x i + x j ∧ (a = 0 ∨ b = 0) ∧
      let B := cycleAttachments rs (replacePair x i j a b) p q
      IsUnicyclic B.graph ∧ Nat.card B.Vertex = Nat.card A.Vertex ∧
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount B.graph = D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount A.graph ∧
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount B.graph <
        D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount A.graph := by
  have hcount (y : V → ℕ) :
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount (cycleAttachments rs y p q).graph =
        multiScore rs.toFinset y p q :=
    (D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount_eq _).trans (cycleAttachments_count rs hnd y p q)
  have hlower := score_pair_endpoint_lt rs.toFinset hij (by simpa using hi)
    (by simpa using hj) x p q hxi hxj
  dsimp only at hlower ⊢
  rw [replacePair_self] at hlower
  have build (a b : ℕ) (hmass : a + b = x i + x j) (hzero : a = 0 ∨ b = 0)
      (hlt : multiScore rs.toFinset (replacePair x i j a b) p q < multiScore rs.toFinset x p q) :
      ∃ a b : ℕ, a + b = x i + x j ∧ (a = 0 ∨ b = 0) ∧
        let B := cycleAttachments rs (replacePair x i j a b) p q
        IsUnicyclic B.graph ∧ Nat.card B.Vertex = Nat.card (cycleAttachments rs x p q).Vertex ∧
        D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount B.graph =
          D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount (cycleAttachments rs x p q).graph ∧
        D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount B.graph <
          D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount (cycleAttachments rs x p q).graph := by
    obtain ⟨hu, hn, hc⟩ := cycleAttachments_redistribute rs hnd hij hi hj x p q hq hmass
    exact ⟨a, b, hmass, hzero, hu, hn, hc, by simpa only [hcount] using hlt⟩
  rcases hlower with hl | hr
  · exact build 0 (x i + x j) (zero_add _) (Or.inl rfl) hl
  · exact build (x i + x j) 0 (add_zero _) (Or.inr rfl) hr

theorem cutCount_iso {A B : Type*} {H : SimpleGraph A} {K : SimpleGraph B} (e : H ≃g K) :
    D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount H = D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount K := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv e.toEquiv ?_
  intro v
  have hb : Set.BijOn e ({v} : Set A) {e v} :=
    ⟨by simp [Set.MapsTo], e.injective.injOn, by simp [Set.SurjOn]⟩
  exact not_congr (e.induce (hb.compl e.bijective)).connected_iff

/-- A minimum in its order and cut-count class has at most one positive
length, given a graph isomorphism to the indicated cycle construction. -/
theorem minimizer_concentrated_of_iso {W : Type*} [Finite W] (G : SimpleGraph W)
    (rs : List V) (hnd : rs.Nodup) (x p q : V → ℕ)
    (hq : ∀ r ∈ rs, 0 < q r)
    (e : G ≃g (cycleAttachments rs x p q).graph)
    (hmin : ∀ (U : Type) [Finite U] (H : SimpleGraph U), IsUnicyclic H →
      Nat.card U = Nat.card W →
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount H = D5.S3.Combinatorics.Graph.UnicyclicMinimization.cutCount G →
      D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount G ≤ D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount H)
    {i j : V} (hi : i ∈ rs) (hj : j ∈ rs) (hxi : 0 < x i) (hxj : 0 < x j) : i = j := by
  by_contra hij
  obtain ⟨a, b, _, _, hu, hn, hc, hlt⟩ :=
    cycleAttachments_improving_endpoint rs hnd hij hi hj x p q hq hxi hxj
  have h := hmin _ _ hu (hn.trans (Nat.card_congr e.toEquiv).symm) (hc.trans (cutCount_iso e).symm)
  rw [D5.S3.Combinatorics.Graph.UnicyclicMinimization.connectedSetCount_iso e] at h
  exact (not_lt_of_ge h) hlt

end Cycle
end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
