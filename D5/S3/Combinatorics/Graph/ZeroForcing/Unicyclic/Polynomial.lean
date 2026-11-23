/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/Unicyclic/Polynomial
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The endpoint-sensitive cycle formula counts connected zero forcing sets in every degree. -/

import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.NativeForest
import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.RootedEnumeration
import D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
import Mathlib.Algebra.Polynomial.Coeff
import D5.S3.Combinatorics.Graph.ZeroForcing.CycleConnectedForcing
import D5.S3.Combinatorics.Graph.ZeroForcing.ContingentThreshold

import Batteries.Tactic.OpenPrivate

namespace D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic

open private residual_adj_or_cycle_edge cycleVertex cycleVertex_injective mem_cycleSupport_iff cycleVertex_adj_iff root root_mem_support root_eq_of_reachable root_eq_self selectedIndices mem_selectedIndices isFort_of_second_neighbor two_selected_cycle_vertices selectedIndices_full_or_arc Child Descendant depth_eq_zero_iff descendant_root child_subtree_boundary descendant_of_root native_adj_iff_child_or_cycle ParentClosed AtMostOneWhiteChild parentClosed_of_connected ParentClosed.ancestor_mem ParentClosed.root_mem connected_of_parentClosed_and_cycle atMostOneWhiteChild_of_forces force_after_cycle chronological_force_after_cycle
  from D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.NativeForest

open private enumerator enumerator_coeff restrict mem_restrict packedFamily mem_packedFamily_iff_restrict enumerator_packedFamily UnaryBelow RootedValid validFamily rootStateFamily mem_rootStateFamily rootStatePolynomial rootPolynomial computedRoot_eq computedRootState_eq
  from D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.RootedEnumeration

section

/-! ### Indexing a gap with its two selected endpoints -/

open SimpleGraph
open scoped Fin.NatCast
open D5.S3.Combinatorics.Graph.ZeroForcing.CycleConnectedForcing (arc mem_arc)

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {m : ℕ}
variable {hG : G.Connected}

private def gapIndex (b : Fin (m + 3)) (j : ℕ) : Fin (m + 3) := b + (j : Fin (m + 3))

private def gapVertex (c : G.Walk a a) (b : Fin (m + 3)) (j : ℕ) : V :=
  cycleVertex c (gapIndex b j)

private theorem gapVertex_mem_support (b : Fin (m + 3)) (j : ℕ) :
    gapVertex c b j ∈ c.support := c.getVert_mem_support _

private theorem gapIndex_succ (b : Fin (m + 3)) (j : ℕ) :
    gapIndex b (j + 1) = gapIndex b j + 1 := by
  simp [gapIndex, Nat.cast_add, add_assoc]

@[simp] private theorem gapVertex_wrap (b : Fin (m + 3)) :
    gapVertex c b (m + 3) = gapVertex c b 0 := by
  have h : ((m + 3 : ℕ) : Fin (m + 3)) = 0 := by
    apply Fin.ext
    simp [Fin.val_natCast]
  simp [gapVertex, gapIndex, h]

private theorem gapIndex_injOn (b : Fin (m + 3)) {i j : ℕ}
    (hi : i < m + 3) (hj : j < m + 3) (he : gapIndex b i = gapIndex b j) : i = j := by
  have h := congrArg (fun x : Fin (m + 3) => x.val) (add_left_cancel he)
  simpa [Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h

private theorem gapVertex_injOn (hc : UniqueCycle c) (hlen : c.length = m + 3) (b : Fin (m + 3))
    {i j : ℕ} (hi : i < m + 3) (hj : j < m + 3) (he : gapVertex c b i = gapVertex c b j) :
    i = j :=
  gapIndex_injOn b hi hj (cycleVertex_injective hc.1 hlen he)

private theorem cycle_support_iff_gapVertex (hlen : c.length = m + 3) (b : Fin (m + 3)) (v : V) :
    v ∈ c.support ↔ ∃ i < m + 3, gapVertex c b i = v := by
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := (mem_cycleSupport_iff hlen v).mp hv
    refine ⟨(x - b).val, (x - b).isLt, ?_⟩
    have he : (((x - b).val : ℕ) : Fin (m + 3)) = x - b := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt (x - b).isLt
    simpa [gapVertex, gapIndex, he] using hx
  · rintro ⟨i, _, rfl⟩
    exact gapVertex_mem_support b i

private theorem gapVertex_adj_succ (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (b : Fin (m + 3)) (i : ℕ) : G.Adj (gapVertex c b i) (gapVertex c b (i+1)) := by
  apply (cycleVertex_adj_iff hc hlen _ _).mpr
  rw [gapIndex_succ]
  change _ ∈ (cycleGraph (m + 3)).neighborSet (gapIndex b i)
  rw [cycleGraph_neighborSet]
  simp

/-- The native neighbors of the i-th vertex are its children and its two cycle neighbors. -/
private theorem gapVertex_neighbor_cases (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (b : Fin (m + 3)) {i : ℕ} {v : V} (h : G.Adj (gapVertex c b i) v) :
    Child c hG (gapVertex c b i) v ∨
      v = gapVertex c b (if i = 0 then m + 2 else i - 1) ∨
      v = gapVertex c b (i + 1) := by
  rcases (native_adj_iff_child_or_cycle (hG := hG) hc hlen _ _).mp h with
    hch | hp | ⟨u, w, hu, rfl, hadj⟩
  · exact Or.inl hch
  · have hz := (depth_eq_zero_iff (hG := hG) hc _).mpr (gapVertex_mem_support b i)
    have := hp.2
    omega
  · have he : u = gapIndex b i := cycleVertex_injective hc.1 hlen hu
    subst u
    change w ∈ (cycleGraph (m + 3)).neighborSet (gapIndex b i) at hadj
    rw [cycleGraph_neighborSet] at hadj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hadj
    right
    rcases hadj with rfl | rfl
    · left
      have he : gapIndex b (if i = 0 then m + 2 else i - 1) + 1 = gapIndex b i := by
        rw [← gapIndex_succ]
        by_cases hi : i = 0
        · subst i
          have hw : ((m + 2 + 1 : ℕ) : Fin (m + 3)) = 0 := by
            apply Fin.ext
            simp [Fin.val_natCast]
          simp [gapIndex, hw]
        · simp [hi, Nat.sub_add_cancel (Nat.zero_lt_of_ne_zero hi)]
      change cycleVertex c (gapIndex b i - 1) =
        cycleVertex c (gapIndex b (if i = 0 then m + 2 else i - 1))
      rw [← he, add_sub_cancel_right]
    · right
      simp [gapVertex, gapIndex_succ]

/-- Translating the last selected vertex to index zero makes the unselected
cycle interval exactly the indices from 1 through n-k. -/
private theorem gapIndex_mem_arc (start : Fin (m + 3)) {k i : ℕ}
    (hk : 2 ≤ k) (hk' : k < m + 3) (hi : i < m + 3) :
    gapIndex (gapIndex start (k - 1)) i ∈ arc start k ↔ i = 0 ∨ m + 3 - k + 1 ≤ i := by
  rw [mem_arc]
  have he : gapIndex (gapIndex start (k - 1)) i - start = ((k - 1 + i : ℕ) : Fin (m + 3)) := by
    simp only [gapIndex, Nat.cast_add]
    abel
  rw [he, Fin.val_natCast]
  by_cases h : k - 1 + i < m + 3
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hge : m + 3 ≤ k - 1 + i := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : k - 1 + i - (m + 3) < m + 3)]
    omega

private theorem gapVertex_mem_of_selected_arc [DecidableEq V] {S : Finset V} {start : Fin (m + 3)}
    {k i : ℕ} (hk : 2 ≤ k) (hk' : k < m + 3) (hi : i < m + 3)
    (hS : selectedIndices (m := m) c S = arc start k) :
    gapVertex c (gapIndex start (k - 1)) i ∈ S ↔ i = 0 ∨ m + 3 - k + 1 ≤ i := by
  change cycleVertex c (gapIndex (gapIndex start (k - 1)) i) ∈ S ↔ _
  rw [← mem_selectedIndices, hS]
  exact gapIndex_mem_arc start hk hk' hi

end

section

/-! ### Forts and sweeps in the gap -/

open SimpleGraph
open Relation (ReflTransGen)
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite
open D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation (connectedForcing)
open D5.S3.Combinatorics.Graph.ZeroForcing.ContingentThreshold
  (LegalRun chronological_iff_zero_forcing)
open D5.S3.Combinatorics.Graph.ZeroForcing.CycleConnectedForcing (arc arc_connected)

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {hG : G.Connected}
variable {m : ℕ} {b : Fin (m + 3)} {S : Set V}

/-- A cycle position has a branch still white at the start. The positions include the two endpoints. -/
private def Blocked (c : G.Walk a a) (hG : G.Connected) (S : Set V) (b : Fin (m + 3)) (i : ℕ) : Prop :=
  ∃ w, Child c hG (gapVertex c b i) w ∧ w ∉ S

private def GapGood (c : G.Walk a a) (hG : G.Connected) (S : Set V) (b : Fin (m + 3))
    (t : ℕ) : Prop :=
  ∀ ⦃i j : ℕ⦄, j ≤ t + 1 → i + 2 ≤ j → Blocked c hG S b i → ¬ Blocked c hG S b j

/-- Separated blocked positions bound a fort containing the intervening whole trees
and one white child subtree at each of the two bounding positions. -/
private theorem separated_blocks_fort [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hc : UniqueCycle c) (hlen : c.length = m + 3) {T : Finset V}
    (hP : ParentClosed c hG (T : Set V))
    {i j : ℕ} (hij : i + 2 ≤ j) (hj : j < m + 3)
    (hwhite : ∀ k, i < k → k < j → gapVertex c b k ∉ T)
    (hBi : Blocked c hG (T : Set V) b i) (hBj : Blocked c hG (T : Set V) b j) :
    ∃ F, IsFort G F ∧ Disjoint T F := by
  classical
  obtain ⟨x, hx, hxW⟩ := hBi
  obtain ⟨y, hy, hyW⟩ := hBj
  let Inside : V → Prop := fun v => ∃ k, i < k ∧ k < j ∧ root c hG v = gapVertex c b k
  let F := Finset.univ.filter (fun v => Inside v ∨ Descendant c hG x v ∨ Descendant c hG y v)
  have memF : ∀ v, v ∈ F ↔ Inside v ∨ Descendant c hG x v ∨ Descendant c hG y v := by
    intro v
    simp [F]
  have inside_root (k : ℕ) (h₁ : i < k) (h₂ : k < j) : gapVertex c b k ∈ F :=
    (memF _).mpr (Or.inl ⟨k, h₁, h₂, root_eq_self hc hG (gapVertex_mem_support b k)⟩)
  have hxF : x ∈ F := (memF _).mpr (Or.inr (Or.inl ReflTransGen.refl))
  have hyF : y ∈ F := (memF _).mpr (Or.inr (Or.inr ReflTransGen.refl))
  have hL : gapVertex c b (i + 1) ∈ F := inside_root _ (by omega) (by omega)
  have hR : gapVertex c b (j - 1) ∈ F := inside_root _ (by omega) (by omega)
  have hLa := gapVertex_adj_succ hc hlen b i
  have hRa : G.Adj (gapVertex c b j) (gapVertex c b (j - 1)) := by
    have h := gapVertex_adj_succ hc hlen b (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
    exact h.symm
  have hxne : gapVertex c b (i + 1) ≠ x := by
    intro h
    have h0 := (depth_eq_zero_iff (hG := hG) hc _).mpr (h ▸ gapVertex_mem_support b (i+1))
    have := hx.2
    omega
  have hyne : gapVertex c b (j - 1) ≠ y := by
    intro h
    have h0 := (depth_eq_zero_iff (hG := hG) hc _).mpr (h ▸ gapVertex_mem_support b (j-1))
    have := hy.2
    omega
  have secondLeft (w : V) : ∃ z ∈ F, G.Adj (gapVertex c b i) z ∧ z ≠ w := by
    by_cases he : x = w
    · exact ⟨_, hL, hLa, fun h => hxne (h.trans he.symm)⟩
    · exact ⟨x, hxF, (G.deleteEdges_le c.edgeSet) hx.1, he⟩
  have secondRight (w : V) : ∃ z ∈ F, G.Adj (gapVertex c b j) z ∧ z ≠ w := by
    by_cases he : y = w
    · exact ⟨_, hR, hRa, fun h => hyne (h.trans he.symm)⟩
    · exact ⟨y, hyF, (G.deleteEdges_le c.edgeSet) hy.1, he⟩
  refine ⟨F, isFort_of_second_neighbor ⟨_, hL⟩ ?_, ?_⟩
  · intro u hu w hw hadj
    have hno (h : Inside u ∨ Descendant c hG x u ∨ Descendant c hG y u) : False :=
      hu ((memF _).mpr h)
    rcases (memF _).mp hw with ⟨k, hik, hkj, hr⟩ | hwx | hwy
    · rcases residual_adj_or_cycle_edge.mp hadj with h | he
      · exact (hno (Or.inl ⟨k, hik, hkj, (root_eq_of_reachable hc hG h.reachable).trans hr⟩)).elim
      · have hcore := c.snd_mem_support_of_mem_edges he
        have hew := (root_eq_self hc hG hcore).symm.trans hr
        subst w
        have huC := c.fst_mem_support_of_mem_edges he
        rcases gapVertex_neighbor_cases (hG := hG) hc hlen b hadj.symm with hch | hl | hnext
        · have h0 := (depth_eq_zero_iff (hG := hG) hc u).mpr huC
          have := hch.2
          omega
        · simp only [if_neg (by omega : k ≠ 0)] at hl
          subst u
          by_cases hki : k - 1 = i
          · rw [hki]
            exact secondLeft _
          · exact (hu (inside_root _ (by omega) (by omega))).elim
        · subst u
          by_cases hkj' : k + 1 = j
          · rw [hkj']
            exact secondRight _
          · exact (hu (inside_root _ (by omega) (by omega))).elim
    · have hu' := child_subtree_boundary hc hx hwx (fun h => hno (Or.inr (Or.inl h))) hadj
      rw [hu'.1]
      exact secondLeft w
    · have hu' := child_subtree_boundary hc hy hwy (fun h => hno (Or.inr (Or.inr h))) hadj
      rw [hu'.1]
      exact secondRight w
  · apply Finset.disjoint_left.mpr
    intro v hv hvF
    rcases (memF _).mp hvF with ⟨k, hik, hkj, he⟩ | h | h
    · exact hwhite k hik hkj (he ▸ ParentClosed.root_mem hc hP hv)
    · exact hxW (ParentClosed.ancestor_mem hP h hv)
    · exact hyW (ParentClosed.ancestor_mem hP h hv)

private theorem gapGood_of_forcing [Fintype V] [DecidableEq V]
    (hc : UniqueCycle c) (hlen : c.length = m + 3) {T : Finset V} {t : ℕ}
    (ht : t + 1 < m + 3)
    (hwhite : ∀ k, 0 < k → k < t + 1 → gapVertex c b k ∉ T)
    (hP : ParentClosed c hG (T : Set V)) (hZ : IsZeroForcing G (T : Set V)) :
    GapGood c hG (T : Set V) b t := by
  classical
  intro i j hj hij hBi hBj
  obtain ⟨F, hF, hd⟩ := separated_blocks_fort hc hlen hP hij (by omega)
    (fun k hik hkj => hwhite k (by omega) (by omega)) hBi hBj
  obtain ⟨w, hw⟩ := hF.1
  exact IsFort.not_black_of_disjoint G T F hF hd hw (hZ w)

private theorem whiteChild_absent_black {i : ℕ} {w : V}
    (hfree : ¬ Blocked c hG S b i) (hch : Child c hG (gapVertex c b i) w) :
    Black G S w := by
  classical
  by_cases hw : w ∈ S
  · exact Black.init hw
  · exact (hfree ⟨w, hch, hw⟩).elim

private theorem gap_force_next (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {i : ℕ} (hi : Black G S (gapVertex c b i))
    (hp : Black G S (gapVertex c b (if i = 0 then m + 2 else i-1)))
    (hfree : ¬ Blocked c hG S b i) :
    Black G S (gapVertex c b (i+1)) := by
  refine Black.force hi (gapVertex_adj_succ hc hlen b i) ?_
  intro w hw hne
  rcases gapVertex_neighbor_cases (hG := hG) hc hlen b hw with h | rfl | rfl
  · exact whiteChild_absent_black hfree h
  · exact hp
  · exact (hne rfl).elim

private theorem gap_force_previous (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {i : ℕ} (hip : 0 < i) (hi : Black G S (gapVertex c b i))
    (hs : Black G S (gapVertex c b (i+1)))
    (hfree : ¬ Blocked c hG S b i) :
    Black G S (gapVertex c b (i-1)) := by
  have hadj := gapVertex_adj_succ hc hlen b (i-1)
  rw [Nat.sub_add_cancel hip] at hadj
  refine Black.force hi hadj.symm ?_
  intro w hw hne
  rcases gapVertex_neighbor_cases (hG := hG) hc hlen b hw with h | h | rfl
  · exact whiteChild_absent_black hfree h
  · exact (hne (by simpa [Nat.ne_of_gt hip] using h)).elim
  · exact hs

private theorem sweep_from_left (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (hzero : Black G S (gapVertex c b 0))
    (hlast : Black G S (gapVertex c b (m+2))) (j : ℕ)
    (hfree : ∀ i < j, ¬ Blocked c hG S b i) : Black G S (gapVertex c b j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact hzero
    | succ i =>
      have hi := ih i (by omega) (fun k hk => hfree k (by omega))
      have hp : Black G S (gapVertex c b (if i = 0 then m + 2 else i-1)) := by
        by_cases he : i = 0
        · simpa [he] using hlast
        · rw [if_neg he]
          exact ih (i-1) (by omega) (fun k hk => hfree k (by omega))
      exact gap_force_next hc hlen hi hp (hfree i (by omega))

private theorem sweep_from_right (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {r : ℕ} (hr : Black G S (gapVertex c b r))
    (hr' : Black G S (gapVertex c b (r+1))) {j : ℕ} (hj : j ≤ r)
    (hfree : ∀ i, j < i → i ≤ r → ¬ Blocked c hG S b i) :
    Black G S (gapVertex c b j) := by
  generalize he : r - j = n
  induction n using Nat.strong_induction_on generalizing j with
  | h n ih =>
    by_cases hjr : j = r
    · rwa [hjr]
    have hj1 : j + 1 ≤ r := by omega
    have h₁ := ih (r-(j+1)) (by omega) hj1 (fun k hk hl => hfree k (by omega) hl) rfl
    have h₂ : Black G S (gapVertex c b (j+1+1)) := by
      by_cases hj2 : j + 1 + 1 ≤ r
      · exact ih (r-(j+1+1)) (by omega) hj2 (fun k hk hl => hfree k (by omega) hl) rfl
      · have he' : j + 1 + 1 = r + 1 := by omega
        rwa [he']
    have h := gap_force_previous hc hlen (i := j+1) (by omega) h₁ h₂
      (hfree (j+1) (by omega) hj1)
    simpa using h

/-- Two inward ordinary sweeps can color every vertex of the cycle when
the blocked positions are equal or consecutive. -/
private theorem cycle_black_of_gapGood (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {t : ℕ} (ht : t + 1 < m + 3)
    (hselect : ∀ i < m + 3, gapVertex c b i ∈ S ↔ i = 0 ∨ t + 1 ≤ i)
    (hgood : GapGood c hG S b t) : ∀ v ∈ c.support, Black G S v := by
  classical
  have h0 : Black G S (gapVertex c b 0) := Black.init ((hselect 0 (by omega)).mpr (Or.inl rfl))
  have hL : Black G S (gapVertex c b (m+2)) :=
    Black.init ((hselect (m+2) (by omega)).mpr (Or.inr (by omega)))
  have hR : Black G S (gapVertex c b (t+1)) :=
    Black.init ((hselect (t+1) ht).mpr (Or.inr le_rfl))
  have hR' : Black G S (gapVertex c b (t+1+1)) := by
    by_cases h : t+1+1 < m+3
    · exact Black.init ((hselect _ h).mpr (Or.inr (by omega)))
    · have he : t+1+1 = m+3 := by omega
      simpa [he] using h0
  intro v hv
  obtain ⟨j, hj, rfl⟩ := (cycle_support_iff_gapVertex hlen b v).mp hv
  by_cases hin : j = 0 ∨ t + 1 ≤ j
  · exact Black.init ((hselect _ hj).mpr hin)
  have hji : j < t + 1 := by omega
  by_cases hfree : ∀ i < j, ¬ Blocked c hG S b i
  · exact sweep_from_left hc hlen h0 hL j hfree
  · push Not at hfree
    obtain ⟨i, hij, hBi⟩ := hfree
    exact sweep_from_right hc hlen hR hR' (by omega)
      (fun k hjk hk => hgood hk (by omega) hBi)

/-- Both directions for the actual endpoints and all interior positions of a proper selected arc. -/
private theorem properArc_chronological_iff [Fintype V] [DecidableEq V]
    (hc : UniqueCycle c) (hlen : c.length = m + 3) {T : Finset V}
    {start : Fin (m + 3)} {k : ℕ} (hk : 2 ≤ k) (hk' : k < m + 3)
    (hA : selectedIndices (m := m) c T = arc start k)
    (hP : ParentClosed c hG (T : Set V)) :
    (∃ L, LegalRun G T L Finset.univ) ↔
    AtMostOneWhiteChild c hG (T : Set V) ∧
      GapGood c hG (T : Set V) (gapIndex start (k - 1)) (m + 3 - k) := by
  have hshape (i : ℕ) (hi : i < m + 3) :
      gapVertex c (gapIndex start (k-1)) i ∈ (T : Set V) ↔
        i = 0 ∨ m + 3 - k + 1 ≤ i :=
    gapVertex_mem_of_selected_arc hk hk' hi hA
  constructor
  · intro hrun
    have hZ := (chronological_iff_zero_forcing G T).mp hrun
    refine ⟨atMostOneWhiteChild_of_forces hc hP hZ, gapGood_of_forcing hc hlen (by omega) ?_ hP hZ⟩
    intro i hi hi' hmem
    have h := (hshape i (by omega)).mp hmem
    omega
  · rintro ⟨hW, hgood⟩
    exact chronological_force_after_cycle hc hlen hW
      (cycle_black_of_gapGood hc hlen (by omega) hshape hgood)

/-- Characterization of all labeled initial sets on the actual graph. -/
private theorem connectedForcing_iff [Fintype V] [DecidableEq V]
    (hc : UniqueCycle c) (hlen : c.length = m + 3) (T : Finset V) :
    connectedForcing G T ↔
      ParentClosed c hG (T : Set V) ∧ AtMostOneWhiteChild c hG (T : Set V) ∧
        (selectedIndices (m := m) c T = Finset.univ ∨
          ∃ (start : Fin (m + 3)) (k : ℕ), 2 ≤ k ∧ k < m + 3 ∧
            selectedIndices (m := m) c T = arc start k ∧
            GapGood c hG (T : Set V) (gapIndex start (k-1)) (m + 3 - k)) := by
  constructor
  · intro hT
    have hcard := two_selected_cycle_vertices hG hc hlen hT
    have hpos : 0 < (selectedIndices (m := m) c T).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hP := parentClosed_of_connected (hG := hG) hc hT.1
      ⟨_, mem_selectedIndices.mp hi, c.getVert_mem_support i.val⟩
    refine ⟨hP, atMostOneWhiteChild_of_forces hc hP hT.2, ?_⟩
    rcases selectedIndices_full_or_arc hG hc hlen hT with hfull | ⟨⟨start, k⟩, ⟨hk, hk', hA⟩, _⟩
    · exact Or.inl hfull
    · exact Or.inr ⟨start, k, hk, hk', hA,
        ((properArc_chronological_iff hc hlen hk hk' hA hP).mp
          ((chronological_iff_zero_forcing G T).mpr hT.2)).2⟩
  · rintro ⟨hP, hW, hfull | ⟨start, k, hk, hk', hA, hgood⟩⟩
    · refine ⟨connected_of_parentClosed_and_cycle hc hlen hP ?_,
        force_after_cycle hc hlen hW ?_⟩
      · rw [hfull, Finset.coe_univ]
        exact (SimpleGraph.induceUnivIso _).connected_iff.mpr
          SimpleGraph.connected_cycleGraph_add_one
      · intro v hv
        obtain ⟨i, rfl⟩ := (mem_cycleSupport_iff hlen _).mp hv
        exact Black.init (mem_selectedIndices.mp (hfull ▸ Finset.mem_univ i : _))
    · refine ⟨connected_of_parentClosed_and_cycle hc hlen hP ?_, ?_⟩
      · rw [hA]
        exact arc_connected start k (by omega)
      · exact (chronological_iff_zero_forcing G T).mp
          ((properArc_chronological_iff hc hlen hk hk' hA hP).mpr ⟨hW, hgood⟩)

end

section

/-! ### Combining the attached trees -/

open SimpleGraph Polynomial
open Relation (ReflTransGen)
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {hG : G.Connected}
variable {m : ℕ} [Fintype V] [DecidableEq V]

/-- The component at the i-th actual cycle vertex. -/
private def cycleCone (c : G.Walk a a) (hG : G.Connected) (i : Fin (m + 3)) : Set V :=
  {v | Descendant c hG (cycleVertex c i) v}

private theorem mem_cycleCone_iff (hc : UniqueCycle c) (i : Fin (m + 3)) (v : V) :
    v ∈ cycleCone c hG i ↔ root c hG v = cycleVertex c i := by
  constructor
  · intro hv
    have he := descendant_root hc hv
    rw [root_eq_self hc hG (show cycleVertex c i ∈ c.support from c.getVert_mem_support _)] at he
    exact he.symm
  · intro hv
    have hd := descendant_of_root (hG := hG) hc v
    rwa [hv] at hd

private theorem cycleCone_pairwise (hc : UniqueCycle c) (hlen : c.length = m + 3) :
    Pairwise (fun i j : Fin (m+3) => Disjoint (cycleCone c hG i) (cycleCone c hG j)) := by
  intro i j hne
  rw [Set.disjoint_left]
  intro v hi hj
  exact hne (cycleVertex_injective hc.1 hlen
    (((mem_cycleCone_iff hc i v).mp hi).symm.trans ((mem_cycleCone_iff hc j v).mp hj)))

private theorem cycleCone_cover (hc : UniqueCycle c) (hlen : c.length = m + 3) (v : V) :
    ∃ i : Fin (m + 3), v ∈ cycleCone c hG i := by
  obtain ⟨i, hi⟩ := (mem_cycleSupport_iff hlen _).mp (root_mem_support hG v)
  exact ⟨i, (mem_cycleCone_iff hc i v).mpr hi.symm⟩

/-- Omitted roots must each have a single path below them, possibly a single vertex. -/
private def OmittedPaths (c : G.Walk a a) (hG : G.Connected) (A : Finset (Fin (m + 3))) : Prop :=
  ∀ i ∉ A, UnaryBelow c hG (cycleVertex c i)

private def WhiteChild (c : G.Walk a a) (hG : G.Connected) (S : Finset V) (v : V) : Prop :=
  ∃ w, Child c hG v w ∧ w ∉ S

private theorem cone_whiteChild_iff (S : Finset V) (i : Fin (m+3)) :
    WhiteChild c hG (restrict (cycleCone c hG) S i) (cycleVertex c i) ↔
    WhiteChild c hG S (cycleVertex c i) := by
  unfold WhiteChild
  constructor
  · rintro ⟨w, hw, hw'⟩
    exact ⟨w, hw, fun h => hw' ((mem_restrict _ _ _ _).mpr ⟨h, ReflTransGen.single hw⟩)⟩
  · rintro ⟨w, hw, hw'⟩
    exact ⟨w, hw, fun h => hw' ((mem_restrict _ _ _ _).mp h).1⟩

private theorem no_selection_in_omitted_cone {S : Finset V} (hP : ParentClosed c hG (S : Set V))
    {i : Fin (m + 3)} (hi : i ∉ selectedIndices (m := m) c S) :
    restrict (cycleCone c hG) S i = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hS, hiV⟩ := (mem_restrict _ _ _ _).mp hv
  exact hi (mem_selectedIndices.mpr (ParentClosed.ancestor_mem hP hiV hS))

private theorem omittedPaths_of_whiteChild {S : Finset V} (hP : ParentClosed c hG (S : Set V))
    (hW : AtMostOneWhiteChild c hG (S : Set V)) :
    OmittedPaths c hG (selectedIndices (m := m) c S) := by
  intro i hi
  intro u x y hu hx hy
  have hn {v : V} (hv : Descendant c hG (cycleVertex c i) v) : v ∉ S :=
    fun h => hi (mem_selectedIndices.mpr (ParentClosed.ancestor_mem hP hv h))
  exact hW hx (hn (hu.tail hx)) hy (hn (hu.tail hy))

/-- Each root has a labelled choice family, restricted to its state when one is specified. -/
private noncomputable def cycleChoices (c : G.Walk a a) (hG : G.Connected)
    (A : Finset (Fin (m + 3))) (flags : Fin (m + 3) → Option Bool)
    (i : Fin (m + 3)) : Finset (Finset V) :=
  if i ∈ A then
    match flags i with
    | none => validFamily c hG (cycleVertex c i)
    | some b => rootStateFamily c hG (cycleVertex c i) b
  else {∅}

private theorem cycleChoices_support (A : Finset (Fin (m+3))) (flags : Fin (m+3) → Option Bool)
    (i : Fin (m+3)) (T : Finset V) (hT : T ∈ cycleChoices c hG A flags i) :
    (T : Set V) ⊆ cycleCone c hG i := by
  by_cases hi : i ∈ A
  · cases hF : flags i with
    | none =>
      have h : RootedValid c hG (cycleVertex c i) T := by simpa [cycleChoices, hi, hF] using hT
      exact h.2.1
    | some b =>
      have h : RootedValid c hG (cycleVertex c i) T ∧
          (WhiteChild c hG T (cycleVertex c i) ↔ b = true) := by
        simpa [cycleChoices, hi, hF, WhiteChild] using hT
      exact h.1.2.1
  · have : T = ∅ := by simpa [cycleChoices, hi] using hT
    simp [this]

private noncomputable def cycleFamily (c : G.Walk a a) (hG : G.Connected)
    (A : Finset (Fin (m + 3))) (flags : Fin (m + 3) → Option Bool) :
    Finset (Finset V) :=
  packedFamily ∅ (cycleChoices c hG A flags)

private theorem mem_cycleFamily_iff (hc : UniqueCycle c) (hlen : c.length = m + 3)
    {A : Finset (Fin (m+3))} (hU : OmittedPaths c hG A) {flags : Fin (m+3) → Option Bool}
    {S : Finset V} :
    S ∈ cycleFamily c hG A flags ↔
      ParentClosed c hG (S : Set V) ∧ AtMostOneWhiteChild c hG (S : Set V) ∧
      selectedIndices (m := m) c S = A ∧
      ∀ i ∈ A, ∀ b, flags i = some b → (WhiteChild c hG S (cycleVertex c i) ↔ b = true) := by
  classical
  let P := cycleCone (m := m) c hG
  let R := restrict P S
  have hP (i : Fin (m+3)) (v : V) : v ∈ R i ↔ v ∈ S ∧ v ∈ P i :=
    mem_restrict _ _ _ _
  have memSelf (i : Fin (m+3)) : cycleVertex c i ∈ P i := ReflTransGen.refl
  have memChild {i : Fin (m+3)} {x y : V} (hx : x ∈ P i) (hxy : Child c hG x y) :
      y ∈ P i := ReflTransGen.tail hx hxy
  have hrestriction :
      S ∈ cycleFamily c hG A flags ↔ ∀ i, R i ∈ cycleChoices c hG A flags i := by
    unfold cycleFamily
    rw [mem_packedFamily_iff_restrict (cycleCone_pairwise (hG := hG) hc hlen)
      (fun i v hv => (Finset.notMem_empty v hv).elim) (cycleChoices_support A flags)]
    simp only [Finset.empty_subset, Finset.notMem_empty, false_or, true_and]
    simp [R, P, cycleCone_cover (hG := hG) hc hlen]
  have hchoice (i : Fin (m+3)) :
      R i ∈ cycleChoices c hG A flags i ↔
        (if i ∈ A then RootedValid c hG (cycleVertex c i) (R i) ∧
          ∀ b, flags i = some b → (WhiteChild c hG S (cycleVertex c i) ↔ b = true)
        else R i = ∅) := by
    by_cases hi : i ∈ A
    · cases he : flags i with
      | none => simp [cycleChoices, hi, he]
      | some b =>
        simp only [cycleChoices, hi, if_true, he, mem_rootStateFamily, Option.some.injEq,
          forall_eq']
        rw [← cone_whiteChild_iff (c := c) (hG := hG) S i]
        rfl
    · simp [cycleChoices, hi]
  rw [hrestriction]
  simp only [hchoice]
  constructor
  · intro H
    have hsel (i : Fin (m+3)) (hi : i ∈ A) :=
      (show RootedValid c hG (cycleVertex c i) (R i) ∧
        ∀ b, flags i = some b → (WhiteChild c hG S (cycleVertex c i) ↔ b = true) from
        by simpa [hi] using H i)
    have hnot (i : Fin (m+3)) (hi : i ∉ A) : R i = ∅ := by
      simpa [hi] using H i
    refine ⟨?_, ?_, ?_, fun i hi => (hsel i hi).2⟩
    · intro x y hxy hy
      obtain ⟨i, hx⟩ := cycleCone_cover (hG := hG) hc hlen x
      have hRy := (hP i y).mpr ⟨hy, memChild hx hxy⟩
      by_cases hi : i ∈ A
      · exact ((hP i x).mp ((hsel i hi).1.2.2.1 hx hxy hRy)).1
      · exact (Finset.notMem_empty y (hnot i hi ▸ hRy)).elim
    · intro u x y hx hxW hy hyW
      obtain ⟨i, hu⟩ := cycleCone_cover (hG := hG) hc hlen u
      by_cases hi : i ∈ A
      · exact (hsel i hi).1.2.2.2 hu hx (fun h => hxW ((hP i x).mp h).1)
          hy (fun h => hyW ((hP i y).mp h).1)
      · exact hU i hi hu hx hy
    · ext i
      rw [mem_selectedIndices]
      constructor
      · intro hS
        by_contra hi
        exact Finset.notMem_empty _ (hnot i hi ▸ (hP i _).mpr ⟨hS, memSelf i⟩)
      · intro hi
        exact ((hP i _).mp (hsel i hi).1.1).1
  · rintro ⟨hparent, hwhite, hA, hflags⟩ i
    by_cases hi : i ∈ A
    · rw [if_pos hi]
      have hS : cycleVertex c i ∈ S := mem_selectedIndices.mp (hA ▸ hi : _)
      refine ⟨⟨(hP i _).mpr ⟨hS, memSelf i⟩, ?_, ?_, ?_⟩, hflags i hi⟩
      · intro v hv
        exact ((hP i v).mp hv).2
      · intro u v hu huv hv
        exact (hP i u).mpr ⟨hparent huv ((hP i v).mp hv).1, hu⟩
      · intro u x y hu hx hxW hy hyW
        exact hwhite hx (fun h => hxW ((hP i x).mpr ⟨h, memChild hu hx⟩))
          hy (fun h => hyW ((hP i y).mpr ⟨h, memChild hu hy⟩))
    · rw [if_neg hi]
      exact no_selection_in_omitted_cone hparent (fun h => hi (hA ▸ h))

private theorem enumerator_cycleFamily (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (A : Finset (Fin (m+3))) (flags : Fin (m+3) → Option Bool) :
    enumerator (cycleFamily c hG A flags) =
      ∏ i, if i ∈ A then
        match flags i with
        | none => rootPolynomial c hG (cycleVertex c i)
        | some b => rootStatePolynomial c hG (cycleVertex c i) b
      else 1 := by
  classical
  unfold cycleFamily
  rw [enumerator_packedFamily (cycleCone_pairwise (hG := hG) hc hlen)
    (fun i v hv => (Finset.notMem_empty v hv).elim) (cycleChoices_support A flags)]
  simp only [Finset.card_empty, pow_zero, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · cases hF : flags i <;> simp [cycleChoices, hi, hF, rootPolynomial, rootStatePolynomial]
  · simp [cycleChoices, hi, enumerator]

end

section

/-! ### The full cycle and the proper arcs -/

open SimpleGraph Polynomial
open D5.S3.Combinatorics.Graph.ZeroForcing.ConnectedForcingCrossingRefutation
  (connectedForcing coefficient)
open D5.S3.Combinatorics.Graph.ZeroForcing.CycleConnectedForcing
  (arc card_arc arc_injective)
open scoped BigOperators Fin.NatCast

/-- A proper cycle arc has a start and a length between two and the cycle length minus one. -/
private def ProperArc (m : ℕ) := {p : Fin (m + 3) × Fin (m + 3) // 2 ≤ p.2.val}

noncomputable instance properArcFintype (m : ℕ) : Fintype (ProperArc m) := by
  unfold ProperArc
  exact Fintype.ofFinite _

noncomputable instance properArcDecidableEq (m : ℕ) : DecidableEq (ProperArc m) := Classical.decEq _

namespace ProperArc

variable {m : ℕ}

private def start (p : ProperArc m) : Fin (m + 3) := p.val.1
private def length (p : ProperArc m) : ℕ := p.val.2.val
private def vertices (p : ProperArc m) : Finset (Fin (m + 3)) := arc p.start p.length
private def gapSize (p : ProperArc m) : ℕ := m + 3 - p.length
private def gapBase (p : ProperArc m) : Fin (m + 3) := gapIndex p.start (p.length - 1)
private def left (p : ProperArc m) : Fin (m + 3) := gapIndex p.gapBase 0
private def right (p : ProperArc m) : Fin (m + 3) := gapIndex p.gapBase (p.gapSize + 1)

private theorem two_le_length (p : ProperArc m) : 2 ≤ p.length := p.property
private theorem length_lt (p : ProperArc m) : p.length < m + 3 := p.val.2.isLt
private theorem right_lt (p : ProperArc m) : p.gapSize + 1 < m + 3 := by
  have := p.two_le_length
  unfold gapSize
  omega

private theorem gap_index_mem (p : ProperArc m) {i : ℕ} (hi : i < m + 3) :
    gapIndex p.gapBase i ∈ p.vertices ↔ i = 0 ∨ p.gapSize + 1 ≤ i :=
  gapIndex_mem_arc p.start p.two_le_length p.length_lt hi

private theorem left_mem (p : ProperArc m) : p.left ∈ p.vertices :=
  (p.gap_index_mem (by omega)).mpr (Or.inl rfl)

private theorem right_mem (p : ProperArc m) : p.right ∈ p.vertices :=
  (p.gap_index_mem p.right_lt).mpr (Or.inr le_rfl)

private theorem left_ne_right (p : ProperArc m) : p.left ≠ p.right := by
  intro h
  have he := gapIndex_injOn p.gapBase (by omega : 0 < m+3) p.right_lt h
  omega

private theorem vertices_card (p : ProperArc m) : p.vertices.card = p.length := by
  simp [vertices, card_arc, min_eq_right p.length_lt.le]

private theorem vertices_ne_univ (p : ProperArc m) : p.vertices ≠ Finset.univ := by
  intro h
  have he := p.vertices_card
  rw [h, Finset.card_univ, Fintype.card_fin] at he
  have := p.length_lt
  omega

private theorem vertices_injective : Function.Injective (vertices : ProperArc m → _) := by
  intro p q h
  have hl : p.length = q.length := by rw [← p.vertices_card, ← q.vertices_card, h]
  have ha : p.start = q.start := by
    apply arc_injective p.length (by have := p.two_le_length; omega) p.length_lt
    simpa [vertices, ← hl] using h
  apply Subtype.ext
  exact Prod.ext ha (Fin.ext hl)

/-- The right endpoint of the aligned gap is the first vertex of the selected arc. -/
private theorem right_eq_start (p : ProperArc m) : p.right = p.start := by
  have hk := p.two_le_length
  have hl := p.length_lt
  have hs : p.length - 1 + (p.gapSize + 1) = m + 3 := by unfold gapSize; omega
  unfold right gapBase gapIndex
  rw [add_assoc, ← Nat.cast_add, hs]
  simp

private def state (p : ProperArc m) (f : Bool × Bool) (i : Fin (m + 3)) : Option Bool :=
  if i = p.left then some f.1 else if i = p.right then some f.2 else none

@[simp] private theorem state_left (p : ProperArc m) (f : Bool × Bool) :
    p.state f p.left = some f.1 := by simp [state]

@[simp] private theorem state_right (p : ProperArc m) (f : Bool × Bool) :
    p.state f p.right = some f.2 := by simp [state, p.left_ne_right.symm]

end ProperArc

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a} {hG : G.Connected}
variable {m : ℕ} [Fintype V] [DecidableEq V]

/-- A block inside the gap means the omitted root has a child. At the two
selected endpoints it means the corresponding state is one. -/
private def flaggedBlock (c : G.Walk a a) (hG : G.Connected)
    (p : ProperArc m) (flags : Bool × Bool) (i : ℕ) : Prop :=
  if i = 0 then flags.1 = true
  else if i = p.gapSize + 1 then flags.2 = true
  else ∃ w, Child c hG (gapVertex c p.gapBase i) w

private def GapTest (c : G.Walk a a) (hG : G.Connected)
    (p : ProperArc m) (flags : Bool × Bool) : Prop :=
  ∀ ⦃i j : ℕ⦄, j ≤ p.gapSize + 1 → i + 2 ≤ j →
    flaggedBlock c hG p flags i → ¬ flaggedBlock c hG p flags j

private theorem flaggedBlock_iff (p : ProperArc m) (flags : Bool × Bool) {S : Finset V}
    (hP : ParentClosed c hG (S : Set V))
    (hA : selectedIndices (m := m) c S = p.vertices)
    (hL : WhiteChild c hG S (cycleVertex c p.left) ↔ flags.1 = true)
    (hR : WhiteChild c hG S (cycleVertex c p.right) ↔ flags.2 = true)
    {i : ℕ} (hi : i ≤ p.gapSize + 1) :
    flaggedBlock c hG p flags i ↔ Blocked c hG (S : Set V) p.gapBase i := by
  by_cases hzero : i = 0
  · subst i
    simp only [flaggedBlock, ite_true, eq_self]
    exact hL.symm
  by_cases hright : i = p.gapSize + 1
  · subst i
    simp only [flaggedBlock, hzero, ite_false, ite_true, eq_self]
    exact hR.symm
  have hnot : gapVertex c p.gapBase i ∉ S := by
    intro hm
    have hj : gapIndex p.gapBase i ∈ p.vertices := hA ▸ mem_selectedIndices.mpr hm
    rcases (p.gap_index_mem (hi.trans_lt p.right_lt)).mp hj with e | e
    · exact hzero e
    · exact hright (le_antisymm hi e)
  simp only [flaggedBlock, hzero, hright, if_false, Blocked]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, hw, fun h => hnot (hP hw h)⟩,
    fun ⟨w, hw, _⟩ => ⟨w, hw⟩⟩

private theorem gapTest_iff_gapGood (p : ProperArc m) (flags : Bool × Bool) {S : Finset V}
    (hP : ParentClosed c hG (S : Set V))
    (hA : selectedIndices (m := m) c S = p.vertices)
    (hL : WhiteChild c hG S (cycleVertex c p.left) ↔ flags.1 = true)
    (hR : WhiteChild c hG S (cycleVertex c p.right) ↔ flags.2 = true) :
    GapTest c hG p flags ↔ GapGood c hG (S : Set V) p.gapBase p.gapSize := by
  have eqBlk := fun {i} hi => flaggedBlock_iff p flags hP hA hL hR (i := i) hi
  constructor
  · intro h i j hj hij hb hb'
    exact h hj hij ((eqBlk (by omega : i ≤ p.gapSize + 1)).mpr hb) ((eqBlk hj).mpr hb')
  · intro h i j hj hij hb hb'
    exact h hj hij ((eqBlk (by omega : i ≤ p.gapSize + 1)).mp hb) ((eqBlk hj).mp hb')

private theorem endpoint_states_iff (p : ProperArc m) (f : Bool × Bool) (S : Finset V) :
    (∀ i ∈ p.vertices, ∀ b, p.state f i = some b →
        (WhiteChild c hG S (cycleVertex c i) ↔ b = true)) ↔
      (WhiteChild c hG S (cycleVertex c p.left) ↔ f.1 = true) ∧
      (WhiteChild c hG S (cycleVertex c p.right) ↔ f.2 = true) := by
  constructor
  · intro h
    exact ⟨h _ p.left_mem _ (p.state_left f), h _ p.right_mem _ (p.state_right f)⟩
  · rintro ⟨hL, hR⟩ i hi b hb
    by_cases h : i = p.left
    · subst i
      rw [p.state_left, Option.some.injEq] at hb
      exact hb ▸ hL
    by_cases h' : i = p.right
    · subst i
      rw [p.state_right, Option.some.injEq] at hb
      exact hb ▸ hR
    · simp [ProperArc.state, h, h'] at hb

private noncomputable def gapCaseFamily (c : G.Walk a a) (hG : G.Connected)
    (p : ProperArc m) (f : Bool × Bool) : Finset (Finset V) := by
  classical
  exact if OmittedPaths c hG p.vertices ∧ GapTest c hG p f then
    cycleFamily c hG p.vertices (p.state f)
  else ∅

private theorem mem_gapCaseFamily_iff (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (p : ProperArc m) (f : Bool × Bool) (S : Finset V) :
    S ∈ gapCaseFamily c hG p f ↔
      ParentClosed c hG (S : Set V) ∧ AtMostOneWhiteChild c hG (S : Set V) ∧
      selectedIndices (m := m) c S = p.vertices ∧
      GapGood c hG (S : Set V) p.gapBase p.gapSize ∧
      (WhiteChild c hG S (cycleVertex c p.left) ↔ f.1 = true) ∧
      (WhiteChild c hG S (cycleVertex c p.right) ↔ f.2 = true) := by
  classical
  constructor
  · intro h
    unfold gapCaseFamily at h
    split at h
    · rename_i htest
      obtain ⟨hP, hW, hA, hflags⟩ := (mem_cycleFamily_iff hc hlen htest.1).mp h
      have hf := (endpoint_states_iff (c := c) (hG := hG) p f S).mp hflags
      exact ⟨hP, hW, hA, (gapTest_iff_gapGood p f hP hA hf.1 hf.2).mp htest.2, hf⟩
    · exact (Finset.notMem_empty _ h).elim
  · rintro ⟨hP, hW, hA, hgap, hL, hR⟩
    have hu : OmittedPaths c hG p.vertices := hA ▸ omittedPaths_of_whiteChild hP hW
    rw [gapCaseFamily, if_pos ⟨hu, (gapTest_iff_gapGood p f hP hA hL hR).mpr hgap⟩]
    exact (mem_cycleFamily_iff hc hlen hu).mpr
      ⟨hP, hW, hA, (endpoint_states_iff (c := c) (hG := hG) p f S).mpr ⟨hL, hR⟩⟩

private noncomputable def fullFamily (c : G.Walk a a) (hG : G.Connected) (m : ℕ) :
    Finset (Finset V) :=
  cycleFamily c hG (Finset.univ : Finset (Fin (m+3))) (fun _ => none)

private theorem mem_fullFamily_iff (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (S : Finset V) :
    S ∈ fullFamily c hG m ↔ ParentClosed c hG (S : Set V) ∧
      AtMostOneWhiteChild c hG (S : Set V) ∧ selectedIndices (m := m) c S = Finset.univ := by
  rw [fullFamily, mem_cycleFamily_iff hc hlen (fun i hi => (hi (Finset.mem_univ i)).elim)]
  simp

private noncomputable def connectedForcingFamily (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (connectedForcing G)

@[simp] private theorem mem_connectedForcingFamily (G : SimpleGraph V) (S : Finset V) :
    S ∈ connectedForcingFamily G ↔ connectedForcing G S := by
  classical
  simp [connectedForcingFamily]

private theorem flag_eq_of_iff {b b' : Bool} (h : b = true ↔ b' = true) : b = b' := by
  cases b <;> cases b' <;> simp_all

/-- Different arcs or different endpoint flags partition the labeled forcing sets. -/
private theorem gapCase_disjoint (hc : UniqueCycle c) (hlen : c.length = m + 3) :
    Pairwise (fun x y : ProperArc m × (Bool × Bool) =>
      Disjoint (gapCaseFamily c hG x.1 x.2) (gapCaseFamily c hG y.1 y.2)) := by
  intro x y hne
  apply Finset.disjoint_left.mpr
  intro S hx hy
  obtain ⟨_, _, hAx, _, hxL, hxR⟩ := (mem_gapCaseFamily_iff hc hlen x.1 x.2 S).mp hx
  obtain ⟨_, _, hAy, _, hyL, hyR⟩ := (mem_gapCaseFamily_iff hc hlen y.1 y.2 S).mp hy
  have ha : x.1 = y.1 := ProperArc.vertices_injective (hAx.symm.trans hAy)
  rw [← ha] at hyL hyR
  exact hne (Prod.ext ha (Prod.ext (flag_eq_of_iff (hxL.symm.trans hyL))
    (flag_eq_of_iff (hxR.symm.trans hyR))))

private theorem fullFamily_disjoint_gap (hc : UniqueCycle c) (hlen : c.length = m + 3) :
    Disjoint (fullFamily c hG m)
      ((Finset.univ : Finset (ProperArc m × (Bool × Bool))).biUnion
        (fun p => gapCaseFamily c hG p.1 p.2)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro S hfull hgap
  obtain ⟨p, _, hgap⟩ := Finset.mem_biUnion.mp hgap
  have hl := ((mem_fullFamily_iff hc hlen S).mp hfull).2.2
  have hr := ((mem_gapCaseFamily_iff hc hlen p.1 p.2 S).mp hgap).2.2.1
  exact p.1.vertices_ne_univ (hr.symm.trans hl)

private theorem connectedForcingFamily_partition (hc : UniqueCycle c) (hlen : c.length = m + 3) :
    connectedForcingFamily G = fullFamily c hG m ∪
      ((Finset.univ : Finset (ProperArc m × (Bool × Bool))).biUnion
        (fun p => gapCaseFamily c hG p.1 p.2)) := by
  classical
  ext S
  rw [mem_connectedForcingFamily, Finset.mem_union, Finset.mem_biUnion, mem_fullFamily_iff hc hlen]
  constructor
  · intro h
    obtain ⟨hP, hW, hfull | ⟨start, k, hk, hk', hA, hgood⟩⟩ :=
      (connectedForcing_iff (hG := hG) hc hlen S).mp h
    · exact Or.inl ⟨hP, hW, hfull⟩
    · let p : ProperArc m := ⟨(start, ⟨k, hk'⟩), hk⟩
      let f : Bool × Bool := (decide (WhiteChild c hG S (cycleVertex c p.left)),
        decide (WhiteChild c hG S (cycleVertex c p.right)))
      refine Or.inr ⟨(p, f), Finset.mem_univ _, (mem_gapCaseFamily_iff hc hlen p f S).mpr
        ⟨hP, hW, hA, hgood, ?_, ?_⟩⟩
      · simp [f]
      · simp [f]
  · rintro (⟨hP, hW, hA⟩ | ⟨⟨p, f⟩, _, h⟩)
    · exact (connectedForcing_iff (hG := hG) hc hlen S).mpr ⟨hP, hW, Or.inl hA⟩
    · obtain ⟨hP, hW, hA, hgood, _⟩ := (mem_gapCaseFamily_iff hc hlen p f S).mp h
      exact (connectedForcing_iff (hG := hG) hc hlen S).mpr
        ⟨hP, hW, Or.inr ⟨p.start, p.length, p.two_le_length, p.length_lt, hA, hgood⟩⟩

/-- contribution of an arc with the two prescribed endpoint states. -/
private noncomputable def arcContribution (c : G.Walk a a) (hG : G.Connected)
    (p : ProperArc m) (f : Bool × Bool) : ℕ[X] := by
  classical
  exact if OmittedPaths c hG p.vertices ∧ GapTest c hG p f then
    ∏ i : Fin (m+3), if i ∈ p.vertices then
      match p.state f i with
      | none => computedRoot c hG (cycleVertex c i)
      | some b => computedRootState c hG (cycleVertex c i) b
    else 1
  else 0

/-- The full-cycle term plus the sum over proper arcs with admissible endpoint flags. -/
private noncomputable def indexedPolynomial (c : G.Walk a a) (hG : G.Connected) (m : ℕ) : ℕ[X] :=
  (∏ i : Fin (m + 3), computedRoot c hG (cycleVertex c i)) +
    ∑ p : ProperArc m, ∑ f : Bool × Bool, arcContribution c hG p f

private theorem enumerator_gapCaseFamily (hc : UniqueCycle c) (hlen : c.length = m + 3)
    (p : ProperArc m) (f : Bool × Bool) :
    enumerator (gapCaseFamily c hG p f) = arcContribution c hG p f := by
  classical
  unfold gapCaseFamily arcContribution
  split_ifs with h
  · rw [enumerator_cycleFamily (hG := hG) hc hlen p.vertices (p.state f)]
    refine Finset.prod_congr rfl ?_
    intro i hi
    by_cases him : i ∈ p.vertices
    · cases hstate : p.state f i <;> simp [him, hstate, computedRoot_eq hc, computedRootState_eq hc]
    · simp [him]
  · simp [enumerator]

private theorem enumerator_eq_unicyclicPolynomial (hc : UniqueCycle c) (hlen : c.length = m + 3) :
    enumerator (connectedForcingFamily G) = indexedPolynomial c hG m := by
  classical
  rw [connectedForcingFamily_partition (hG := hG) hc hlen, enumerator,
    Finset.sum_union (fullFamily_disjoint_gap (hG := hG) hc hlen),
    Finset.sum_biUnion (fun _ _ _ _ hne => gapCase_disjoint (hG := hG) hc hlen hne)]
  change enumerator (fullFamily c hG m) + ∑ p : ProperArc m × (Bool × Bool),
    enumerator (gapCaseFamily c hG p.1 p.2) = _
  unfold indexedPolynomial
  rw [Fintype.sum_prod_type]
  congr 1
  · rw [fullFamily, enumerator_cycleFamily hc hlen]
    simp [computedRoot_eq hc]
  · exact Finset.sum_congr rfl (fun p _ =>
      Finset.sum_congr rfl (fun f _ => enumerator_gapCaseFamily hc hlen p f))

/-- The coefficients of the unicyclic formula equal the native connected forcing
counts for every natural degree and every cyclic ordering represented by c. -/
private theorem unicyclic_coeff_all (hG : G.Connected) (c : G.Walk a a) (hc : UniqueCycle c)
    (m : ℕ) (hlen : c.length = m + 3) (k : ℕ) :
    (indexedPolynomial c hG m).coeff k = coefficient G k := by
  classical
  rw [← enumerator_eq_unicyclicPolynomial hc hlen, enumerator_coeff, connectedForcingFamily,
    Finset.filter_filter, coefficient]
  congr 1
  ext S
  simp [and_comm]

/-- The connected zero forcing polynomial from the native cycle and the two rooted states. -/
noncomputable def unicyclicPolynomial (c : G.Walk a a) (hG : G.Connected) : ℕ[X] :=
  indexedPolynomial c hG (c.length - 3)

/-- The formula counts the actual initial connected zero forcing sets in every degree. -/
theorem result (hG : G.Connected) (c : G.Walk a a) (hc : UniqueCycle c) (k : ℕ) :
    (unicyclicPolynomial c hG).coeff k = coefficient G k := by
  have h := hc.1.three_le_length
  exact unicyclic_coeff_all hG c hc _ (by omega) k

end

end D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic
