/- GID: D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedMetric
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The first-hit metric of a simple graph from its suppressed core. -/

import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.SuppressedCore
import D5.S3.Combinatorics.NonBacktracking.ExpandedChain.CoreSupport

/-! # The dart first-hit metric after suppression

The finite core preserves the branching probabilities. Its weak support
connectivity follows by projecting original graph dart steps to strands.
-/

open Matrix Relation

namespace D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) (hb : Nonempty (Branch G))

local notation "rev" => reverse G hc hd hb
local notation "finish" => head G hc hd hb
local notation "entry" => tail G
local notation "darts" => label G hc hd hb

/-- The uniform nonbacktracking jump between oriented strands of the core. -/
noncomputable def coreTransition : Matrix (Start G) (Start G) ℝ := fun i j =>
  if finish i = entry j ∧ j ≠ rev i then 1 / ((G.degree (finish i).val : ℝ) - 1) else 0

local notation "Q" => coreTransition G hc hd hb

omit [DecidableEq V] in
private theorem denominator_pos (v : Branch G) : 0 < (G.degree v.val : ℝ) - 1 := by
  have h : (3 : ℝ) ≤ (G.degree v.val : ℝ) := by exact_mod_cast v.property
  linarith

private theorem coreTransition_pos {i j : Start G}
    (h : finish i = entry j ∧ j ≠ rev i) : 0 < Q i j := by
  rw [coreTransition, ite_eq_left h]
  exact one_div_pos.mpr (denominator_pos G _)

private theorem coreTransition_reverse (i j : Start G) : Q i j = Q (rev j) (rev i) := by
  unfold coreTransition
  rw [head_reverse, tail_reverse, reverse_involutive G hc hd hb j]
  by_cases he : finish i = entry j
  · rw [he]
    by_cases h : j = rev i
    · rw [ite_eq_right (fun hp => hp.2 h), ite_eq_right (fun hp => hp.2 h.symm)]
    · rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left ⟨rfl, Ne.symm h⟩]
  · rw [ite_eq_right (fun hp => he hp.1), ite_eq_right (fun hp => he hp.1.symm)]

/-- The suppressed nonbacktracking transition is doubly stochastic. -/
theorem coreTransition_stochastic :
    Q ∈ rowStochastic ℝ (Start G) ∧ Q ∈ colStochastic ℝ (Start G) := by
  classical
  have hnonneg (i j : Start G) : 0 ≤ Q i j := by
    unfold coreTransition
    split
    · exact (one_div_pos.mpr (denominator_pos G _)).le
    · exact le_rfl
  have hrow (i : Start G) : ∑ j, Q i j = 1 := by
    let outgoing : Finset (Start G) := {j | entry j = finish i}
    have hcard : outgoing.card = G.degree (finish i).val := card_outgoing G _
    have hrev : rev i ∈ outgoing := by simp [outgoing]
    have hc' := Finset.card_erase_add_one hrev
    have hcount : ((outgoing.erase (rev i)).card : ℝ) = (G.degree (finish i).val : ℝ) - 1 := by
      rw [hcard] at hc'
      have hcast : ((outgoing.erase (rev i)).card : ℝ) + 1 = G.degree (finish i).val := by
        exact_mod_cast hc'
      linarith
    calc
      _ = ∑ j, if j ∈ outgoing.erase (rev i) then
            1 / ((G.degree (finish i).val : ℝ) - 1) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        simp [coreTransition, outgoing, and_comm, eq_comm (a := entry j)]
      _ = ∑ _j ∈ outgoing.erase (rev i), 1 / ((G.degree (finish i).val : ℝ) - 1) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcount]
        exact mul_one_div_cancel (denominator_pos G _).ne'
  refine ⟨mem_rowStochastic_iff_sum.mpr ⟨hnonneg, hrow⟩,
    mem_colStochastic_iff_sum.mpr ⟨hnonneg, fun j => ?_⟩⟩
  calc
    (∑ i, Q i j) = ∑ i, Q (rev j) (rev i) :=
      Finset.sum_congr rfl fun i _ => coreTransition_reverse G hc hd hb i j
    _ = 1 := by
      exact (Equiv.sum_comp ((reverse_involutive G hc hd hb).toPerm)
        (fun k => Q (rev j) k)).trans (hrow _)

omit [DecidableEq V] in
private theorem label_apply (i : Start G) (s : Fin (length G hc hd hb i)) :
    darts ⟨i, s⟩ = atIndex G i s := rfl

private theorem projected_step {a b : G.Dart} (hadj : a.snd = b.fst) (hne : b ≠ a.symm) :
    ReflTransGen (fun i j => 0 < Q i j ∨ 0 < Q j i)
      ((label G hc hd hb).symm a).1 ((label G hc hd hb).symm b).1 := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (label G hc hd hb).surjective a
  obtain ⟨⟨j, t⟩, rfl⟩ := (label G hc hd hb).surjective b
  simp only [Equiv.symm_apply_apply]
  rw [label_apply, label_apply] at hadj hne
  have hs : s.val ≤ terminal G hc hd hb i := Nat.le_of_lt_succ s.isLt
  have ht : t.val ≤ terminal G hc hd hb j := Nat.le_of_lt_succ t.isLt
  by_cases hi : s.val < terminal G hc hd hb i
  · have hp := step_atIndex G hc hd hb (a := i.val) hi
    have he := unique_next_at_degree_two G hp.1 ⟨hadj, hne⟩ hp.2
    have hidx := (label G hc hd hb).injective (show darts ⟨j, t⟩ =
      darts ⟨i, ⟨s.val + 1, Nat.succ_lt_succ hi⟩⟩ from he)
    have hji : j = i := congrArg Sigma.fst hidx
    rw [hji]
  · have he : s.val = terminal G hc hd hb i := le_antisymm hs (le_of_not_gt hi)
    rw [he] at hadj hne
    have hz : t.val = 0 := by
      by_contra h
      have htwo := internal_tail G hc hd hb (a := j.val) (Nat.pos_of_ne_zero h) ht
      have hbranch := terminal_head G hc hd hb i.val
      rw [← hadj] at htwo
      omega
    rw [hz, atIndex_zero] at hadj hne
    exact ReflTransGen.single (Or.inl (coreTransition_pos G hc hd hb
      ⟨Subtype.ext hadj, fun hr => hne (congrArg Subtype.val hr)⟩))

/-- Suppression preserves enough of the original dart support for the balanced
core transition to be irreducible. -/
theorem coreTransition_irreducible : Irreducible Q := by
  classical
  apply irreducible_of_connected_support (coreTransition_stochastic G hc hd hb).1
    (coreTransition_stochastic G hc hd hb).2
  intro i j
  let weak := ReflTransGen (fun i j => 0 < Q i j ∨ 0 < Q j i)
  let owns (a : G.Dart) := ((label G hc hd hb).symm a).1
  let : Std.Symm (fun i j => 0 < Q i j ∨ 0 < Q j i) :=
    ⟨fun _ _ h => h.symm⟩
  have hsymm {i j : Start G} (h : weak i j) : weak j i := symm h
  have hex := hb
  obtain ⟨w⟩ := hex
  let F (u : V) : Finset G.Dart := {a | a.fst = u}
  have hcard (u : V) : (F u).card = G.degree u := G.dart_fst_fiber_card_eq_degree u
  have hmem (u : V) (a : G.Dart) : a ∈ F u ↔ a.fst = u := by simp [F]
  have hwpos : 0 < (F w.val).card := by rw [hcard]; have := w.property; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hwpos
  have hseed (b : G.Dart) (hbw : b.fst = w.val) : weak (owns a) (owns b) := by
    by_cases he : b = a
    · subst b
      exact .refl
    have hb' := Finset.mem_erase.mpr ⟨he, (hmem _ _).mpr hbw⟩
    have h₁ := Finset.card_erase_add_one ha
    have h₂ := Finset.card_erase_add_one hb'
    have h₃ : 3 ≤ (F w.val).card := by rw [hcard]; exact w.property
    obtain ⟨c, hc'⟩ := Finset.card_pos.mp
      (show 0 < (((F w.val).erase a).erase b).card by omega)
    obtain ⟨hcb, hca⟩ := Finset.mem_erase.mp hc'
    obtain ⟨hca, hcw⟩ := Finset.mem_erase.mp hca
    have hcs := (hmem _ _).mp hcw
    have ha' := projected_step G hc hd hb (a := c.symm) (b := a)
      (hcs.trans ((hmem _ _).mp ha).symm) (by simpa using hca.symm)
    have hb' := projected_step G hc hd hb (a := c.symm) (b := b)
      (hcs.trans hbw.symm) (by simpa using hcb.symm)
    exact (hsymm ha').trans hb'
  have hwalk {u v : V} (p : G.Walk u v)
      (hu : ∀ b : G.Dart, b.fst = u → weak (owns a) (owns b)) :
      ∀ b : G.Dart, b.fst = v → weak (owns a) (owns b) := by
    induction p with
    | nil => exact hu
    | @cons u v z huv p ih =>
      apply ih
      intro b hbf
      let c : G.Dart := ⟨(u, v), huv⟩
      by_cases he : b = c.symm
      · subst b
        have hcF : c ∈ F u := (hmem _ _).mpr rfl
        have hcount := Finset.card_erase_add_one hcF
        have hmin := hd u
        rw [hcard] at hcount
        obtain ⟨d, hdf⟩ := Finset.card_pos.mp
          (show 0 < ((F u).erase c).card by omega)
        obtain ⟨hne, hdf⟩ := Finset.mem_erase.mp hdf
        have hdu := (hmem _ _).mp hdf
        exact (hu d hdu).trans (hsymm (projected_step G hc hd hb
          (a := c.symm) (b := d) hdu.symm (by simpa using hne)))
      · exact (hu c rfl).trans (projected_step G hc hd hb hbf.symm he)
  have hall (b : G.Dart) : weak (owns a) (owns b) := by
    obtain ⟨p⟩ := hc w.val b.fst
    exact hwalk p hseed b rfl
  let first (k : Start G) : G.Dart := darts ⟨k, ⟨0, length_pos G hc hd hb k⟩⟩
  have hf (k : Start G) : owns (first k) = k := by simp [owns, first]
  have hi := hall (first i)
  have hj := hall (first j)
  rw [hf] at hi hj
  exact (hsymm hi).trans hj

omit [DecidableEq V] in
/-- Every branch is the tail of a strand start. -/
theorem exists_start_at (v : Branch G) : ∃ i : Start G, tail G i = v := by
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_nonempty (v := v.val)).mp
    (by have := v.property; omega)
  exact ⟨⟨⟨(v.val, w), hw⟩, v.property⟩, rfl⟩

omit [DecidableEq V] in
/-- The core edges connect all branch vertices, allowing either orientation
of each core edge. -/
theorem core_connected (u v : Branch G) :
    ReflTransGen (fun a b => ∃ i : Start G, tail G i = a ∧ finish i = b) u v := by
  classical
  obtain ⟨i, rfl⟩ := exists_start_at G u
  obtain ⟨j, rfl⟩ := exists_start_at G v
  induction coreTransition_irreducible G hc hd hb i j with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    have he : finish a = tail G b := by
      by_contra h
      simp [coreTransition, h] at hab
    exact ih.tail ⟨a, rfl, he⟩

omit [DecidableEq V] in
/-- Every nonconstant coloring of the branch vertices is crossed by a core
edge, regardless of the orientation chosen to represent that edge. -/
theorem core_crosses_cut {C : Type*} (color : Branch G → C) (u v : Branch G)
    (h : color u ≠ color v) :
    ∃ e : Edge G hc hd hb, color (tail G (orient G hc hd hb (e, 0))) ≠
      color (finish (orient G hc hd hb (e, 0))) := by
  classical
  by_contra! hconst
  apply h
  clear h
  induction core_connected G hc hd hb u v with
  | refl => rfl
  | @tail a b _ hab ih =>
    obtain ⟨i, rfl, rfl⟩ := hab
    obtain ⟨⟨e, k⟩, rfl⟩ := (orient G hc hd hb).surjective i
    apply ih.trans
    rcases (show k = 0 ∨ k = 1 from by fin_cases k <;> decide) with rfl | rfl
    · exact hconst e
    · have hr : orient G hc hd hb (e, 1) = rev (orient G hc hd hb (e, 0)) := rfl
      simpa only [hr, tail_reverse, head_reverse] using (hconst e).symm

/-- The graph's dart Kemeny constant is the edge-length quadratic of its
actual suppressed core, with the original graph edge count as normalization. -/
theorem dart_kemeny_suppressed :
    dartKemeny G + 1 / 2 =
      edgeQuadratic Q (orient G hc hd hb) (fun e => edgeLength G hc hd hb e) /
        (2 * (G.edgeFinset.card : ℝ)) := by
  classical
  have : Nonempty (Start G) := by
    obtain ⟨w⟩ := hb
    obtain ⟨i, _⟩ := exists_start_at G w
    exact ⟨i⟩
  have hQ (i j : Start G) : Q i j =
      if (finish i).val = (entry j).val ∧ j ≠ rev i then
        1 / ((G.degree (finish i).val : ℝ) - 1) else 0 := by
    simp only [coreTransition, Subtype.ext_iff]
  have hs := coreTransition_stochastic G hc hd hb
  refine (dart_kemeny_of_strands G (orient G hc hd hb) (edgeLength G hc hd hb)
    (edgeLength_pos G hc hd hb) hs.1 hs.2 (coreTransition_irreducible G hc hd hb)
    (fun i => (finish i).val) (fun i => (entry i).val) rev hQ
    (edgeLabel G hc hd hb) ?_ ?_ ?_ ?_ ?_).2
  · intro a ha
    have hl := length_eq_edgeLength G hc hd hb a.1
    change terminal G hc hd hb a.1 + 1 = _ at hl
    change Step G (atIndex G a.1 a.2) (atIndex G a.1 (a.2.val + 1))
    exact step_atIndex G hc hd hb (by omega)
  · intro b h
    simp [h, tail]
  · intro a ha
    have hl := length_eq_edgeLength G hc hd hb a.1
    have hp : a.2.val < edgeLength G hc hd hb ((orient G hc hd hb).symm a.1).1 := a.2.isLt
    change terminal G hc hd hb a.1 + 1 = _ at hl
    have he : a.2.val = terminal G hc hd hb a.1 := by omega
    simp [he, head, last]
  · intro a b _ h
    have hl := length_eq_edgeLength G hc hd hb b.1
    have hp : b.2.val < edgeLength G hc hd hb ((orient G hc hd hb).symm b.1).1 := b.2.isLt
    change terminal G hc hd hb b.1 + 1 = _ at hl
    have hd₂ := internal_tail G hc hd hb (a := b.1.val) (n := b.2.val) (by omega) (by omega)
    intro he
    have hbranch := (finish a.1).property
    rw [he, edgeLabel_apply, hd₂] at hbranch
    omega
  · intro a ha
    have hl := length_eq_edgeLength G hc hd hb a.1
    have hp : a.2.val < edgeLength G hc hd hb ((orient G hc hd hb).symm a.1).1 := a.2.isLt
    change terminal G hc hd hb a.1 + 1 = _ at hl
    have he : a.2.val = terminal G hc hd hb a.1 := by omega
    simp [he, reverse, last]

end D5.S3.Combinatorics.NonBacktracking.ExpandedChain.Suppression
