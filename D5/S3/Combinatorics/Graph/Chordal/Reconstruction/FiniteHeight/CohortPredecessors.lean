/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/FiniteHeight/CohortPredecessors
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Birth-cohort laws and bounded predecessor path counts. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CliqueTreeBirth
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.FiniteHeight.CohortPathCount
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.WeightedTwoStepBFS
import Mathlib.Data.Finset.Union

/-! # Cohort weights on breadth-first predecessors -/

compile_only_with_mathlib

open scoped BigOperators

namespace SimpleGraph.FiniteHeight

/-- The predecessor weights used to move the two-step breadth-first potential. -/
structure CohortWeights {V I : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (birth : V → I) (F : V → ℕ) (w : V → V → ℝ) (h : ℕ) : Prop where
  valid : ValidPredecessorWeights G o w
  base : ∀ v, G.dist o v ≤ 1 → F v = 0
  three_halves : ∀ v, (F v : ℝ) ≤ 2 * ((3 / 2 : ℝ) ^ h - 1)
  cube_root_three : ∀ v, (F v : ℝ) ≤ 3 * ((3 : ℝ) ^ ((h : ℝ) / 3) - 1)
  same_pred : ∀ x y, x ≠ o → y ≠ o → birth x = birth y → bfsPred G o x = bfsPred G o y
  same_weights : ∀ x y, x ≠ o → y ≠ o → birth x = birth y → w x = w y
  selected : ∀ {x y}, x ∈ bfsPred G o y → 2 ≤ G.dist o y →
    ∃ p ∈ bfsPred G o y, birth p = birth x ∧ (F y : ℝ) * w y p = 1 + F x

private theorem mem_pred {V : Type*} [Fintype V] {G : SimpleGraph V} {o x y : V} :
    x ∈ bfsPred G o y ↔ G.Adj x y ∧ G.dist o x + 1 = G.dist o y := by
  simp [bfsPred, CliqueBoundedBanach.predecessors]

section Representatives

variable {W I : Type*} (o : W) (s : Finset W) (b : W → I)

private noncomputable def representative (j : I) : W := by
  classical
  exact if hj : j ∈ s.image b then (Finset.mem_image.mp hj).choose else o

private noncomputable def representatives : Finset W := by
  classical
  exact (s.image b).image (representative o s b)

open Classical in
private theorem representative_spec {j : I} (hj : j ∈ s.image b) :
    representative o s b j ∈ s ∧ b (representative o s b j) = j := by
  classical
  simpa [representative, hj] using (Finset.mem_image.mp hj).choose_spec

private theorem representatives_subset : representatives o s b ⊆ s := by
  classical
  intro p hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  exact (representative_spec o s b hj).1

private theorem representatives_inj :
    Set.InjOn b (representatives o s b : Set W) := by
  classical
  intro p hp q hq he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
  rw [(representative_spec o s b hi).2, (representative_spec o s b hj).2] at he
  rw [he]

private theorem exists_representative {x : W} (hx : x ∈ s) :
    ∃ p ∈ representatives o s b, b p = b x := by
  classical
  have hj := Finset.mem_image_of_mem b hx
  exact ⟨representative o s b (b x), Finset.mem_image_of_mem _ hj,
    (representative_spec o s b hj).2⟩

end Representatives

private def pathsThrough {W : Type*} (P : W → Finset W) : ℕ → W → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, v => ∑ p ∈ P v, (1 + pathsThrough P (n + 1) p)

private def layerCounts (A : ℕ → Finset ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (A (n + 1)).card :: layerCounts A n

private theorem layerCounts_sum (A : ℕ → Finset ℕ)
    (ha : ∀ i j, i ≠ j → Disjoint (A (i + 1)) (A (j + 1))) (n : ℕ) :
    (layerCounts A n).sum = ((Finset.range n).biUnion (fun j => A (j + 1))).card := by
  induction n with
  | zero => simp [layerCounts]
  | succ n ih =>
    rw [layerCounts, List.sum_cons, ih, Finset.range_add_one, Finset.biUnion_insert,
      Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (fun _ hm hu => by
      obtain ⟨j, hj, hjm⟩ := Finset.mem_biUnion.mp hu
      exact Finset.disjoint_left.mp (ha n j (ne_of_gt (Finset.mem_range.mp hj))) hm hjm)

/-- In a connected induced subgraph, the earliest birth depth is a suitable origin for
the predecessor laws. Ancestor depth bounds the number of cohorts along every such path. -/
theorem exists_cohort_weights {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I}
    {K : I → Set V} (hK : IsCliqueTree T G K) (r : I) {S : Set V} [Fintype S]
    (hconn : (G.induce S).Connected) {h : ℕ}
    (hdepth : ∀ i, (RootedAncestors.ofTree hK.isTree r).depth i ≤ h) :
    ∃ (o : S) (F : S → ℕ) (w : S → S → ℝ),
      CohortWeights (G.induce S) o (fun x : S => birthBag hK r x.val) F w h := by
  classical
  let H := G.induce S
  let R := RootedAncestors.ofTree hK.isTree r
  let b (x : S) := birthBag hK r x.val
  let dep (x : S) := R.depth (b x)
  let _ : Nonempty S := hconn.nonempty
  obtain ⟨o, _, hmin⟩ := Finset.exists_min_image Finset.univ dep Finset.univ_nonempty
  let d (x : S) := H.dist o x
  have dpos {x : S} (hx : x ≠ o) : 0 < d x :=
    Nat.pos_of_ne_zero (fun hz => hx (hconn.dist_eq_zero_iff.mp hz).symm)
  have in_bag {p x : S} (hp : H.Adj p x) (hd : dep p ≤ dep x) :
      p.val ∈ K (b x) ∧ R.atDepth (b x) (dep p) = b p :=
    adj_birthBag_of_depth_le hK r hp hd
  have same_adj {x y : S} (hb : b x = b y) (hne : x ≠ y) : H.Adj x y :=
    hK.clique (b y) (hb ▸ mem_birthBag hK r x.val) (mem_birthBag hK r y.val)
      (fun he => hne (Subtype.ext he))
  have ordered (n : ℕ) {p x : S} (hp : d p = n) (hpx : H.Adj p x)
      (hx : d p + 1 = d x) : dep p ≤ dep x ∧ (0 < d p → dep p < dep x) := by
    induction n generalizing p x with
    | zero =>
      have he := hconn.dist_eq_zero_iff.mp hp
      subst p
      exact ⟨hmin x (Finset.mem_univ _), fun hp' => (Nat.not_lt_zero _ (by simpa only [hp] using hp')).elim⟩
    | succ n ih =>
      obtain ⟨z, hzp, hz⟩ := exists_predecessor hp
      change d z = n at hz
      have hgap : d x = d z + 2 := by omega
      have hzmem := (in_bag hzp (ih hz hzp (by omega)).1).1
      have hs : dep p < dep x := by
        by_contra! hle
        have hxmem := (in_bag hpx.symm hle).1
        have hne : z ≠ x := by
          intro he
          have hdist := congrArg d he
          omega
        have hadj : H.Adj z x :=
          hK.clique (b p) hzmem hxmem (fun he => hne (Subtype.ext he))
        have hdiff := hadj.diff_dist_adj (u := o)
        change d x = d z ∨ d x = d z + 1 ∨ d x = d z - 1 at hdiff
        omega
      exact ⟨hs.le, fun _ => hs⟩
  have same_layer {x y : S} (hx : x ≠ o) (hy : y ≠ o) (hb : b x = b y) : d x = d y := by
    by_contra hne
    have hadj := same_adj hb (fun e => hne (congrArg d e))
    have hdiff := hadj.diff_dist_adj (u := o)
    change d y = d x ∨ d y = d x + 1 ∨ d y = d x - 1 at hdiff
    have he : dep x = dep y := congrArg R.depth hb
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · have ht := (ordered (d x) rfl hadj (by omega)).2 (dpos hx)
      omega
    · have ht := (ordered (d y) rfl hadj.symm (by omega)).2 (dpos hy)
      omega
  have pred_inclusion {x y : S} (hd : d x = d y) (hb : b x = b y) :
      bfsPred H o x ⊆ bfsPred H o y := by
    intro p hp
    obtain ⟨hpx, hpd⟩ := mem_pred.mp hp
    change d p + 1 = d x at hpd
    refine mem_pred.mpr ⟨?_, hpd.trans hd⟩
    by_cases hpo : p = o
    · subst p
      have hy : H.dist o y = 1 := by
        change d y = 1
        have hzero : d o = 0 := H.dist_self
        omega
      exact dist_eq_one_iff_adj.mp hy
    · have hpborn := (in_bag hpx (ordered (d p) rfl hpx hpd).1).1
      have hne : p ≠ y := by
        intro e
        subst y
        omega
      exact hK.clique (b y) (hb ▸ hpborn) (mem_birthBag hK r y.val)
        (fun e => hne (Subtype.ext e))
  have pred_eq (x y : S) (hx : x ≠ o) (hy : y ≠ o) (hb : b x = b y) :
      bfsPred H o x = bfsPred H o y := by
    have hd := same_layer hx hy hb
    exact Finset.Subset.antisymm (pred_inclusion hd hb) (pred_inclusion hd.symm hb.symm)
  let P (v : S) := representatives o (bfsPred H o v) b
  have psub (v : S) : P v ⊆ bfsPred H o v := representatives_subset o _ b
  have pspec (v : S) {p : S} (hp : p ∈ P v) : H.Adj p v ∧ d p + 1 = d v :=
    mem_pred.mp (psub v hp)
  let F (v : S) := pathsThrough P (d v) v
  have base (v : S) (hv : d v ≤ 1) : F v = 0 := by
    rcases (show d v = 0 ∨ d v = 1 by omega) with hd | hd <;> simp [F, hd, pathsThrough]
  have recurs (v : S) (hv : 2 ≤ d v) : F v = ∑ p ∈ P v, (1 + F p) := by
    obtain ⟨n, hn⟩ : ∃ n, d v = n + 2 := ⟨d v - 2, by omega⟩
    rw [show F v = pathsThrough P (n + 2) v by simp [F, hn], pathsThrough]
    apply Finset.sum_congr rfl
    intro p hp
    have hlayer := (pspec v hp).2
    have hp' : d p = n + 1 := by omega
    simp [F, hp']
  have counter_eq {x y : S} (hx : x ≠ o) (hy : y ≠ o) (hb : b x = b y) :
      F x = F y := by
    have hd := same_layer hx hy hb
    by_cases hb₁ : d x ≤ 1
    · rw [base x hb₁, base y (hd ▸ hb₁)]
    · have hP : P x = P y := by simp only [P, pred_eq x y hx hy hb]
      rw [recurs x (by omega), recurs y (by omega), hP]
  have listBound (v : S) : ∃ ns, ns.sum ≤ h ∧ F v ≤ cohortPathCount ns := by
    by_cases hv : d v ≤ 1
    · exact ⟨[], by simp, by simp [base v hv, cohortPathCount]⟩
    let a := b v
    let onPath (x : S) := dep x ≤ R.depth a ∧ R.atDepth a (dep x) = b x
    let A (j : ℕ) := (Finset.range (R.depth a)).filter (fun i =>
      ∃ x : S, d x = j ∧ b x = R.atDepth a i)
    have ha {i j : ℕ} (hij : i ≠ j) : Disjoint (A (i + 1)) (A (j + 1)) := by
      apply Finset.disjoint_left.mpr
      intro k hki hkj
      obtain ⟨x, hxi, hx⟩ := (Finset.mem_filter.mp hki).2
      obtain ⟨y, hyj, hy⟩ := (Finset.mem_filter.mp hkj).2
      have hzero : d o = 0 := H.dist_self
      have hxy := same_layer (x := x) (y := y) (by rintro rfl; omega)
        (by rintro rfl; omega) (hx.trans hy.symm)
      omega
    have hinherit {x p : S} (hx : onPath x) (hp : p ∈ P x) (hd : 0 < d p) :
        dep p < R.depth a ∧ R.atDepth a (dep p) = b p := by
      obtain ⟨hadj, hdist⟩ := pspec x hp
      have he := (ordered (d p) rfl hadj hdist).2 hd
      refine ⟨he.trans_le hx.1, ?_⟩
      calc
        R.atDepth a (dep p) = R.atDepth (R.atDepth a (dep x)) (dep p) :=
          (R.atDepth_atDepth a (dep p) (dep x) he.le hx.1).symm
        _ = b p := by rw [hx.2, (in_bag hadj he.le).2]
    have estimate (n : ℕ) : ∀ x : S, d x = n + 1 → onPath x →
        F x ≤ cohortPathCount (layerCounts A n) := by
      induction n with
      | zero =>
        intro x hd _
        rw [base x (by omega)]
        exact Nat.zero_le _
      | succ n ih =>
        intro x hd hx
        have hpdist (p : S) (hp : p ∈ P x) : d p = n + 1 := by
          have := (pspec x hp).2
          omega
        have hin (p : S) (hp : p ∈ P x) : dep p ∈ A (n + 1) := by
          have hz := hinherit hx hp (by have := hpdist p hp; omega)
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hz.1, p, hpdist p hp, hz.2.symm⟩
        have hcard : (P x).card ≤ (A (n + 1)).card := by
          apply Finset.card_le_card_of_injOn dep (fun p hp => hin p hp)
          intro p hp q hq he
          apply representatives_inj o (bfsPred H o x) b hp hq
          have hp' := hinherit hx hp (by have := hpdist p hp; omega)
          have hq' := hinherit hx hq (by have := hpdist q hq; omega)
          rw [← hp'.2, ← hq'.2, he]
        rw [recurs x (by omega), layerCounts, cohortPathCount]
        calc
          _ ≤ ∑ _p ∈ P x, (1 + cohortPathCount (layerCounts A n)) := by
            apply Finset.sum_le_sum
            intro p hp
            have ht := hinherit hx hp (by have := hpdist p hp; omega)
            exact Nat.add_le_add_left (ih p (hpdist p hp) ⟨ht.1.le, ht.2⟩) 1
          _ = (P x).card * (1 + cohortPathCount (layerCounts A n)) := by
            simp [Nat.mul_comm]
          _ ≤ _ := Nat.mul_le_mul_right _ hcard
    have hsum (n : ℕ) : (layerCounts A n).sum ≤ h := by
      rw [layerCounts_sum A (fun _ _ hn => ha hn)]
      refine (Finset.card_le_card (t := Finset.range (R.depth a)) ?_).trans ?_
      · intro j hj
        obtain ⟨_, _, hj'⟩ := Finset.mem_biUnion.mp hj
        exact (Finset.mem_filter.mp hj').1
      · rw [Finset.card_range]
        exact hdepth a
    refine ⟨layerCounts A (d v - 1), hsum _, estimate _ v (by omega) ?_⟩
    exact ⟨le_rfl, R.atDepth_self a⟩
  let total (v : S) : ℝ := ∑ p ∈ P v, (1 + (F p : ℝ))
  let w (v p : S) : ℝ := if p ∈ P v then (1 + (F p : ℝ)) / total v else 0
  have total_pos {v : S} (hv : v ≠ o) : 0 < total v := by
    have hn : d v = (d v - 1) + 1 := by have := dpos hv; omega
    obtain ⟨p, hp, hp'⟩ := exists_predecessor hn
    change d p = d v - 1 at hp'
    have hp'' : p ∈ bfsPred H o v := mem_pred.mpr ⟨hp, by change d p + 1 = d v; omega⟩
    obtain ⟨q, hq, _⟩ := exists_representative o (bfsPred H o v) b hp''
    exact Finset.sum_pos (fun _ _ => by positivity) ⟨q, hq⟩
  have total_eq {v : S} (hv : 2 ≤ d v) : (F v : ℝ) = total v := by
    rw [recurs v hv]
    norm_num [total, Nat.cast_sum]
  refine ⟨o, F, w, ⟨?_, base, ?_, ?_, pred_eq, ?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro v p
      unfold w
      split_ifs with hp
      · have hv : v ≠ o := by
          intro he
          subst v
          have ht := (pspec o hp).2
          have hz : d o = 0 := H.dist_self
          omega
        exact div_nonneg (by positivity) (total_pos hv).le
      · exact le_rfl
    · intro v p hp
      exact ite_eq_right (fun hm => hp (psub v hm))
    · intro v hv
      rw [← Finset.sum_subset (psub v) (fun p _ hp => show w v p = 0 from ite_eq_right hp)]
      calc
        _ = ∑ p ∈ P v, (1 + (F p : ℝ)) / total v := by
          exact Finset.sum_congr rfl (fun p hp => ite_eq_left hp)
        _ = 1 := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul]
          exact mul_inv_cancel₀ (total_pos hv).ne'
  · intro v
    obtain ⟨ns, hn, hf⟩ := listBound v
    exact (show (F v : ℝ) ≤ (cohortPathCount ns : ℝ) by exact_mod_cast hf).trans
      (cohort_path_count_le_three_halves ns hn)
  · intro v
    obtain ⟨ns, hn, hf⟩ := listBound v
    exact (show (F v : ℝ) ≤ (cohortPathCount ns : ℝ) by exact_mod_cast hf).trans
      (cohort_path_count_le_cube_root_three ns hn)
  · intro x y hx hy hb
    have hP : P x = P y := by simp only [P, pred_eq x y hx hy hb]
    funext p
    simp only [w, total, hP]
  · intro x y hp hy
    obtain ⟨p, hp', hb⟩ := exists_representative o (bfsPred H o y) b hp
    have hxD : d x + 1 = d y := (mem_pred.mp hp).2
    have hpD := (pspec y hp').2
    have hzero : d o = 0 := H.dist_self
    have hyD : 2 ≤ d y := hy
    have hpne : p ≠ o := by
      intro he
      have hd := congrArg d he
      omega
    have hxne : x ≠ o := by
      intro he
      have hd := congrArg d he
      omega
    have hyne : y ≠ o := by
      intro he
      have hd := congrArg d he
      omega
    refine ⟨p, psub y hp', hb, ?_⟩
    rw [show w y p = (1 + (F p : ℝ)) / total y from ite_eq_left hp',
      total_eq hy, counter_eq hpne hxne hb]
    field_simp [(total_pos hyne).ne']

end SimpleGraph.FiniteHeight
