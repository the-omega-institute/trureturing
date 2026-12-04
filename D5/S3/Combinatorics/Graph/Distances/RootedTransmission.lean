/- GID: D5/S3/Combinatorics/Graph/Distances/RootedTransmission
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/RootedTransmission
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonnegative total transmission charge at a tree centroid. -/

import D5.S3.Combinatorics.Graph.Distances.TreeTransmission
import D5.S3.Combinatorics.Graph.Distances.ArmSplit

/-! # Nonnegative total transmission charge at a tree centroid. -/

open scoped BigOperators
open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.Distances.Transmission

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}

omit [DecidableEq V] [Fintype V] in
private theorem edgeWalk_isPath {u v : V} (h : G.Adj u v) :
    (Walk.cons h Walk.nil).IsPath :=
  Walk.IsPath.nil.cons (by simpa using h.ne)

omit [Fintype V] in
private theorem snd_of_adj_mem {u x v : V} (hG : G.IsTree) (h : G.Adj u v)
    (hv : v ∈ (treePath hG u x).support) : (treePath hG u x).snd = v := by
  let p := treePath hG u x
  have htake : p.takeUntil v hv = Walk.cons h Walk.nil :=
    (hG.existsUnique_path u v).unique ((treePath_isPath hG u x).takeUntil hv)
      (edgeWalk_isPath h)
  have hs := p.snd_takeUntil h.ne.symm hv
  rw [htake, Walk.snd_cons] at hs
  exact hs.symm

omit [DecidableEq V] [Fintype V] in
private theorem treePath_self (hG : G.IsTree) (v : V) : treePath hG v v = Walk.nil :=
  (hG.existsUnique_path v v).unique (treePath_isPath hG v v) Walk.IsPath.nil

omit [DecidableEq V] [Fintype V] in
private theorem exists_adj_mem (hG : G.IsTree) {v x : V} (h : x ≠ v) :
    ∃ w, G.Adj v w ∧ w ∈ (treePath hG v x).support := by
  generalize treePath hG v x = p
  cases p with
  | nil => exact (h rfl).elim
  | cons hadj p => exact ⟨_, hadj, by simp⟩

@[simp] theorem mem_childSide (hG : G.IsTree) (p v x : V) :
    x ∈ childSide hG p v ↔ v ∈ (treePath hG p x).support := by
  simp [childSide]

private theorem mem_childSide_iff_notMem_reverse (hG : G.IsTree) {p v x : V}
    (h : G.Adj p v) :
    x ∈ childSide hG p v ↔ x ∉ childSide hG v p := by
  simp only [mem_childSide]
  constructor
  · intro hv hp
    have h₁ := edge_distance_of_mem hG h hv
    have h₂ := edge_distance_of_mem hG h.symm hp
    omega
  · intro hp
    by_contra hv
    have h₁ := edge_distance_of_notMem hG h hv
    have h₂ := edge_distance_of_notMem hG h.symm hp
    omega

private noncomputable def branches (G : SimpleGraph V) (v : V) : Finset V :=
  open Classical in univ.filter (G.Adj v)

omit [DecidableEq V] in
@[simp] private theorem mem_branches (v w : V) : w ∈ branches G v ↔ G.Adj v w := by
  classical
  simp [branches]

private theorem side_disjoint (hG : G.IsTree) {v w z : V} (hw : G.Adj v w)
    (hz : G.Adj v z) (hwz : w ≠ z) :
    Disjoint (childSide hG v w) (childSide hG v z) := by
  refine Finset.disjoint_left.mpr fun x hxw hxz => hwz ?_
  exact (snd_of_adj_mem hG hw ((mem_childSide hG v w x).mp hxw)).symm.trans
    (snd_of_adj_mem hG hz ((mem_childSide hG v z x).mp hxz))

private theorem side_partition (hG : G.IsTree) {p v : V} (hpv : G.Adj p v) :
    (childSide hG p v).erase v =
      ((branches G v).erase p).biUnion (childSide hG v) := by
  ext x
  simp only [mem_erase, mem_biUnion, mem_branches]
  constructor
  · rintro ⟨hxv, hx⟩
    obtain ⟨w, hw, hm⟩ := exists_adj_mem hG hxv
    have hn := (mem_childSide_iff_notMem_reverse hG hpv).mp hx
    have hwp : w ≠ p := by
      rintro rfl
      exact hn ((mem_childSide hG v _ x).mpr hm)
    exact ⟨w, ⟨hwp, hw⟩, (mem_childSide hG v _ x).mpr hm⟩
  · rintro ⟨w, ⟨hwp, hw⟩, hm⟩
    refine ⟨?_, (mem_childSide_iff_notMem_reverse hG hpv).mpr ?_⟩
    · intro hxv
      have hs := (mem_childSide hG v w x).mp hm
      rw [hxv, treePath_self hG v] at hs
      exact hw.ne.symm (by simpa using hs)
    · exact fun hx => (Finset.disjoint_left.mp (side_disjoint hG hw hpv.symm hwp)) hm hx

private theorem root_partition (hG : G.IsTree) (c : V) :
    (univ : Finset V).erase c = (branches G c).biUnion (childSide hG c) := by
  ext x
  simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_branches]
  constructor
  · intro hx
    obtain ⟨w, hw, hm⟩ := exists_adj_mem hG hx
    exact ⟨w, hw, (mem_childSide hG c w x).mpr hm⟩
  · rintro ⟨w, hw, hm⟩ hxc
    have hs := (mem_childSide hG c w x).mp hm
    rw [hxc, treePath_self hG c] at hs
    exact hw.ne.symm (by simpa using hs)

private theorem side_pairwise (hG : G.IsTree) (v : V) {B : Finset V}
    (hB : B ⊆ branches G v) : (B : Set V).PairwiseDisjoint (childSide hG v) := by
  intro w hw z hz hwz
  exact side_disjoint hG ((mem_branches v w).mp (hB hw))
    ((mem_branches v z).mp (hB hz)) hwz

private theorem tip_mem (hG : G.IsTree) (p v : V) : v ∈ childSide hG p v :=
  (mem_childSide hG p v v).mpr (treePath hG p v).end_mem_support

private theorem side_pos (hG : G.IsTree) (p v : V) : 0 < (childSide hG p v).card :=
  Finset.card_pos.mpr ⟨v, tip_mem hG p v⟩

private theorem armSucc (n α β H : ℚ) (a : ℕ) :
    armSum n α β (a + 1) H =
      (min (H + (n - 2 * (↑(a + 1 : ℕ) : ℚ))) α -
          max 0 (H + (n - 2 * (↑(a + 1 : ℕ) : ℚ)) - β)) +
        armSum n α β a (H + (n - 2 * (↑(a + 1 : ℕ) : ℚ))) := by
  have hshift : H + g n (↑(a + 1 : ℕ) : ℚ) =
      H + (n - 2 * (↑(a + 1 : ℕ) : ℚ)) + g n a := by
    push_cast
    unfold g
    ring
  unfold armSum
  simp only [upperTerm]
  rw [sum_range_succ]
  simp only [hshift]
  have htip : H + (n - 2 * (↑(a + 1 : ℕ) : ℚ)) + g n a - g n a =
      H + (n - 2 * (↑(a + 1 : ℕ) : ℚ)) := by ring
  rw [htip, add_comm]

private theorem armStepBound (n α β H : ℚ) (a m : ℕ) (ha : a ≤ m)
    (hn : 2 * (m : ℚ) ≤ n) (hα : 0 ≤ α) (hab : α ≤ β)
    (hH : 0 ≤ H + (n - 2 * (↑(a + 1 : ℕ) : ℚ))) :
    (min (H + (n - 2 * (↑(a + 1 : ℕ) : ℚ))) α -
        max 0 (H + (n - 2 * (↑(a + 1 : ℕ) : ℚ)) - β)) +
      min 0 (armSum n α β a (H + (n - 2 * (↑(a + 1 : ℕ) : ℚ)))) ≥
      min 0 (armSum n α β (a + 1) H) := by
  rw [armSucc]
  let X := H + (n - 2 * (↑(a + 1 : ℕ) : ℚ))
  change min 0 ((min X α - max 0 (X - β)) + armSum n α β a X) ≤
    (min X α - max 0 (X - β)) + min 0 (armSum n α β a X)
  by_cases hF : armSum n α β a X ≤ 0
  · rw [min_eq_right hF]
    exact min_le_right _ _
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hF)), add_zero]
    by_cases hf : 0 ≤ min X α - max 0 (X - β)
    · exact (min_le_left _ _).trans hf
    · have hX : α + β < X := by
        by_contra! hX
        apply hf
        rcases le_total X α with h | h
        · have hn' : X ≤ β := h.trans hab
          rw [min_eq_left h, max_eq_left (sub_nonpos.mpr hn'), sub_zero]
          exact hH
        · rw [min_eq_right h]
          exact sub_nonneg.mpr (max_le hα (by linarith))
      exfalso
      apply hF
      unfold armSum
      apply sum_nonpos
      intro j hj
      have hj' := (g_monotone n m hn) j a (show j ≤ a from Nat.le_of_lt (mem_range.mp hj)) ha
      have hentry : α + β < X + g n a - g n j := by linarith
      unfold upperTerm
      have hβ : 0 ≤ β := hα.trans hab
      rw [min_eq_right (show α ≤ X + g n a - g n j by linarith),
        max_eq_right (show 0 ≤ X + g n a - g n j - β by linarith)]
      linarith

def capCharge (α β x : ℚ) : ℚ := min x α - max 0 (x - β)

noncomputable def centeredHeight (G : SimpleGraph V) (c v : V) : ℚ :=
  (transmission G v : ℚ) - (transmission G c : ℚ)

private theorem centeredHeight_edge (hG : G.IsTree) (c : V) {p v : V} (h : G.Adj p v) :
    centeredHeight G c v = centeredHeight G c p +
      ((Fintype.card V : ℚ) - 2 * ((childSide hG p v).card : ℚ)) := by
  have he := congrArg (fun z : ℤ => (z : ℚ)) (transmission_edge hG h)
  push_cast at he
  unfold centeredHeight
  linarith

private theorem forestBound {I : Type*} (B : Finset I) (size : I → ℕ)
    (n α β H : ℚ) (m : ℕ) (hn : 2 * (m : ℚ) ≤ n)
    (hsize : (∑ w ∈ B, size w) ≤ m)
    (hH : H ≤ g n m - g n (↑(∑ w ∈ B, size w) : ℚ))
    (hsplit : ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ m →
      H ≤ g n m - g n (↑(a + b : ℕ) : ℚ) →
      min 0 (armSum n α β (a + b) H) ≤
        min 0 (armSum n α β a H) + min 0 (armSum n α β b H)) :
    min 0 (armSum n α β (∑ w ∈ B, size w) H) ≤
      ∑ w ∈ B, min 0 (armSum n α β (size w) H) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [armSum]
  | insert w B hw ih =>
    rw [sum_insert hw] at hsize hH
    rw [sum_insert hw, sum_insert hw]
    let a := size w
    let b := ∑ z ∈ B, size z
    change a + b ≤ m at hsize
    change H ≤ g n m - g n (↑(a + b : ℕ) : ℚ) at hH
    change min 0 (armSum n α β (a + b) H) ≤
      min 0 (armSum n α β a H) + ∑ z ∈ B, min 0 (armSum n α β (size z) H)
    have hb : b ≤ m := by omega
    have hHb : H ≤ g n m - g n b := by
      have hg := g_monotone n m hn b (a + b) (by omega) hsize
      linarith
    refine le_trans ?_ (add_le_add le_rfl (ih hb hHb))
    have hzero : armSum n α β 0 H = 0 := by simp [armSum]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · rw [ha, zero_add, hzero, min_self, zero_add]
    rcases Nat.eq_zero_or_pos b with hb' | hb'
    · change min 0 (armSum n α β (a + b) H) ≤
        min 0 (armSum n α β a H) + min 0 (armSum n α β b H)
      rw [hb', add_zero, hzero, min_self, add_zero]
    exact hsplit a b ha hb' hsize hH

private theorem subtreeBound (hG : G.IsTree) (c : V) (hmin : ∀ v, transmission G c ≤ transmission G v)
    (m : ℕ) (α β : ℚ) (hn : 2 * (m : ℚ) ≤ Fintype.card V)
    (hα : 0 ≤ α) (hab : α ≤ β)
    (hsplit : ∀ (H : ℚ) (a b : ℕ), 0 < a → 0 < b → a + b ≤ m → 0 ≤ H →
      H ≤ g (Fintype.card V) m - g (Fintype.card V) (↑(a + b : ℕ) : ℚ) →
      min 0 (armSum (Fintype.card V) α β (a + b) H) ≤
        min 0 (armSum (Fintype.card V) α β a H) + min 0 (armSum (Fintype.card V) α β b H))
    (s : ℕ) :
    ∀ {p v : V}, G.Adj p v → (childSide hG p v).card = s → s ≤ m →
      centeredHeight G c p ≤ g (Fintype.card V) m - g (Fintype.card V) s →
      min 0 (armSum (Fintype.card V) α β s (centeredHeight G c p)) ≤
        ∑ x ∈ childSide hG p v, capCharge α β (centeredHeight G c x) := by
  classical
  have h0 (v : V) : 0 ≤ centeredHeight G c v := by
    unfold centeredHeight
    exact sub_nonneg.mpr (by exact_mod_cast hmin v)
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p v hpv hs hsm hH
    have hspos : 0 < s := hs ▸ side_pos hG p v
    let B := (branches G v).erase p
    let size : V → ℕ := fun w => (childSide hG v w).card
    let a := ∑ w ∈ B, size w
    have hB : B ⊆ branches G v := erase_subset _ _
    have hdis := side_pairwise hG v hB
    have hparts := side_partition hG hpv
    have ha : s = a + 1 := by
      have he := congrArg Finset.card hparts
      rw [card_erase_of_mem (tip_mem hG p v), hs, card_biUnion hdis] at he
      change s - 1 = a at he
      omega
    have ham : a ≤ m := by omega
    let H := centeredHeight G c p
    let X := centeredHeight G c v
    let n := (Fintype.card V : ℚ)
    have hX : X = H + (n - 2 * (↑(a + 1 : ℕ) : ℚ)) := by
      dsimp only [X, H, n]
      rw [centeredHeight_edge hG c hpv, hs, ha]
    have hXa : X ≤ g n m - g n a := by
      have hshift : g n (↑(a + 1 : ℕ) : ℚ) - g n a = n - 2 * (↑(a + 1 : ℕ) : ℚ) := by
        push_cast
        unfold g
        ring
      change H ≤ g n m - g n s at hH
      rw [ha] at hH
      linarith
    have hsize (w : V) (hw : w ∈ B) : size w ≤ a :=
      single_le_sum (f := size) (fun _ _ => Nat.zero_le _) hw
    have hind (w : V) (hw : w ∈ B) :
        min 0 (armSum n α β (size w) X) ≤
          ∑ x ∈ childSide hG v w, capCharge α β (centeredHeight G c x) := by
      have hwa := hsize w hw
      have hgm := g_monotone n m hn (size w) a hwa ham
      exact ih (size w) (by omega) ((mem_branches v w).mp (hB hw)) rfl (by omega)
        (by change X ≤ g n m - g n (size w); linarith)
    have hforest := forestBound B size n α β X m hn ham hXa
      (fun i j hi hj hij hXij => hsplit X i j hi hj hij (h0 v) hXij)
    have hF := hforest.trans (sum_le_sum hind)
    have hsum :
        (∑ x ∈ childSide hG p v, capCharge α β (centeredHeight G c x)) =
          capCharge α β X +
            ∑ w ∈ B, ∑ x ∈ childSide hG v w, capCharge α β (centeredHeight G c x) := by
      classical
      conv_lhs => rw [← sum_erase_add _ _ (tip_mem hG p v), hparts, sum_biUnion hdis]
      exact add_comm _ _
    rw [hsum, ha]
    refine le_trans ?_ (add_le_add le_rfl hF)
    have hpos : 0 ≤ H + (n - 2 * (↑(a + 1 : ℕ) : ℚ)) := by
      rw [← hX]
      exact h0 v
    change min 0 (armSum n α β (a + 1) H) ≤ capCharge α β X + min 0 (armSum n α β a X)
    rw [hX, capCharge]
    exact armStepBound n α β H a m ham hn hα hab hpos

theorem treeCharge_nonneg (hG : G.IsTree) (r M : ℕ) (ep kap : ℚ)
    (hep0 : 0 ≤ ep) (hep1 : ep ≤ 1) (hkap0 : 0 ≤ kap) (hkap1 : kap ≤ 1)
    (hn : (Fintype.card V : ℚ) = 2 * ((r : ℚ) + M) + ep)
    (hα : 0 ≤ (r : ℚ) * (r + kap))
    (hab : (r : ℚ) * (r + kap) ≤ M * (M + ep - kap)) :
    ∃ c : V, 0 ≤ ∑ x : V, capCharge (r * (r + kap)) (M * (M + ep - kap)) (centeredHeight G c x) := by
  classical
  let : Nonempty V := hG.connected.nonempty
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image (univ : Finset V) (transmission G) univ_nonempty
  have hmin (v : V) := hc v (mem_univ v)
  let n := (Fintype.card V : ℚ)
  let m := r + M
  let α : ℚ := r * (r + kap)
  let β : ℚ := M * (M + ep - kap)
  have hm : 2 * (m : ℚ) ≤ n := by
    change _ ≤ (Fintype.card V : ℚ)
    rw [hn]
    dsimp [m]
    push_cast
    linarith
  have hsplit (H : ℚ) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : a + b ≤ m)
      (hH0 : 0 ≤ H) (hH : H ≤ g n m - g n (↑(a + b : ℕ) : ℚ)) :
      min 0 (armSum n α β (a + b) H) ≤
        min 0 (armSum n α β a H) + min 0 (armSum n α β b H) := by
    dsimp only [n, m] at hH
    rw [hn, Nat.cast_add] at hH
    dsimp only [n, α, β]
    rw [hn]
    exact arm_split ep kap H r M a b hep0 hep1 hkap0 hkap1 ha hb hs hab hH0 hH
  have hcenter : centeredHeight G c c = 0 := sub_self _
  have hbranch (w : V) (hw : w ∈ branches G c) :
      0 ≤ ∑ x ∈ childSide hG c w, capCharge α β (centeredHeight G c x) := by
    let s := (childSide hG c w).card
    have hadj := (mem_branches c w).mp hw
    have hstep := centeredHeight_edge hG c hadj
    have hheight : 0 ≤ centeredHeight G c w := by
      unfold centeredHeight
      exact sub_nonneg.mpr (by exact_mod_cast hmin w)
    have hcast : 2 * (s : ℚ) ≤ n := by
      change centeredHeight G c w = centeredHeight G c c + (n - 2 * (s : ℚ)) at hstep
      linarith
    have hsm : s ≤ m := by
      by_contra! hsm
      have hs' : (m : ℚ) + 1 ≤ s := by exact_mod_cast (show m + 1 ≤ s by omega)
      have hnm : n = 2 * (m : ℚ) + ep := by simpa [n, m, Nat.cast_add] using hn
      linarith
    have hbound := subtreeBound hG c hmin m α β hm hα hab hsplit s hadj rfl hsm
      (by rw [hcenter]; exact sub_nonneg.mpr (g_monotone n m hm s m hsm le_rfl))
    rw [hcenter, min_eq_left] at hbound
    · exact hbound
    · dsimp only [n, α, β]
      rw [hn]
      exact arm_nonneg ep kap r M s hep0 hep1 hkap0 hkap1 hsm hab
  refine ⟨c, ?_⟩
  change 0 ≤ ∑ x : V, capCharge α β (centeredHeight G c x)
  rw [← sum_erase_add _ _ (mem_univ c), root_partition hG c,
    sum_biUnion (side_pairwise hG c (fun _ hx => hx)), hcenter]
  have hroot : capCharge α β 0 = 0 := by
    unfold capCharge
    rw [min_eq_left hα, max_eq_left (sub_nonpos.mpr (hα.trans hab)), sub_zero]
  rw [hroot, add_zero]
  exact sum_nonneg hbranch

end D5.S3.Combinatorics.Graph.Distances.Transmission
