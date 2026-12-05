/- GID: D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseQuotient
   generality: G
   mirror-B: none(waiver:explained-by-rozman-self-reverse-blueprint)
   mirror-E: none(waiver:unbounded-constructive-proof)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseInvolutions.quotient_involution_exhaustion; instance=D5/S3/ConceptDynamics/GraphColoring/RoseWindow/RoseQuotient.stabilizerEntry
   digest: Supporting results for the self-reverse distance magic obstruction for Rose window graphs. -/

import D5.S3.ConceptDynamics.GraphColoring.RoseWindow.RoseGenerators

namespace Rozman

abbrev QV := Vertex 24
abbrev Q := rose (16 : ZMod 24) 19

def qRoot : QV := (false, 0)

def qExchange : Aut Q := exchange 16 19 (by decide) (by decide)

def qSigma : Aut Q :=
  sigma (by decide : 3 ∣ 24) 6 (by decide) (by decide)

inductive Generator where
  | rotate | reflect | sigma | exchange
  deriving DecidableEq

def qGenerator : Generator → Aut Q
  | .rotate => rotation 1
  | .reflect => reflection 16 19
  | .sigma => qSigma
  | .exchange => qExchange

def evalWord {A : Type*} [Group A] (gen : Generator → A) : List Generator → A
  | [] => 1
  | x :: xs => gen x * evalWord gen xs

def rootWord : Fin 8 → List Generator :=
  ![[], [.reflect], [.sigma], [.sigma, .reflect], [.rotate, .sigma, .exchange],
    [.exchange, .sigma, .reflect, .rotate], [.rotate, .sigma, .exchange, .reflect],
    [.rotate, .sigma, .exchange, .sigma]]

def stabilizerEntry (j : Fin 8) : Aut Q := evalWord qGenerator (rootWord j)

def qMove (v : QV) : Aut Q :=
  rotation v.2 * (if v.1 then qExchange else 1)

theorem qMove_root (v : QV) : (qMove v).val qRoot = v := by
  rcases v with ⟨d, i⟩
  cases d
  · change (false, 0 + i) = (false, i)
    rw [zero_add]
  · change (true, -(19 : ZMod 24) * 0 + i) = (true, i)
    rw [mul_zero, zero_add]

private def common (x y : QV) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => Q.Adj (port 16 19 x i) y).card

private theorem qPortsInjective (x : QV) : Function.Injective (port 16 19 x) :=
  (by decide : ∀ x : QV, Function.Injective (port 16 19 x)) x

private theorem qPortsLoopless (x : QV) (i : Fin 4) : port 16 19 x i ≠ x :=
  (by decide : ∀ (x : QV) (i : Fin 4), port 16 19 x i ≠ x) x i

private theorem common_eq (x y : QV) :
    common x y = (Finset.univ.filter fun z => Q.Adj x z ∧ Q.Adj z y).card := by
  apply Finset.card_bij (fun i _ => port 16 19 x i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨⟨qPortsLoopless x i, i, rfl⟩, hi⟩
  · intro i hi j hj he
    exact qPortsInjective _ he
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨_, i, rfl⟩ := hz.1
    exact ⟨i, by simpa using hz.2, rfl⟩

private theorem common_aut (g : Aut Q) (x y : QV) :
    common (g.val x) (g.val y) = common x y := by
  rw [common_eq, common_eq]
  symm
  apply Finset.card_equiv g.val
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, aut_adj]

private def profile (anchors : List QV) (v : QV) : List (Bool × ℕ) :=
  anchors.map fun x => (decide (Q.Adj v x), common v x)

private theorem profile_aut (g : Aut Q) (xs : List QV) (v : QV) :
    profile (xs.map g.val) (g.val v) = profile xs v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [profile, List.map_cons] at ih ⊢
    simp only [aut_adj, common_aut, ih]

private def fromCode (i : ℕ) : QV := (decide (24 ≤ i), (i % 24 : ℕ))

private def firstAnchors : List QV := [0, 1, 23, 24, 32].map fromCode
private def nextAnchors : List QV := [11, 13, 36, 44].map fromCode
private def lastAnchors : List QV :=
  [5, 7, 12, 17, 19, 25, 26, 28, 30, 31, 34, 37, 38, 40, 42, 43, 46].map fromCode

private theorem extend_fixed (g : Aut Q) {xs ys : List QV}
    (hf : ∀ x ∈ xs, g.val x = x)
    (hu : ∀ y ∈ ys, ∀ v, profile xs y = profile xs v → y = v) :
    ∀ y ∈ xs ++ ys, g.val y = y := by
  have hm : xs.map g.val = xs := by
    calc
      _ = xs.map id := List.map_congr_left hf
      _ = xs := List.map_id _
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hf y hy
  · apply (hu y hy _ _).symm
    exact ((congrArg (fun as => profile as (g.val y)) hm).symm.trans (profile_aut g xs y)).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem next_unique :
    ∀ y ∈ nextAnchors, ∀ v, profile firstAnchors y = profile firstAnchors v → y = v := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem last_unique :
    ∀ y ∈ lastAnchors, ∀ v, profile (firstAnchors ++ nextAnchors) y =
      profile (firstAnchors ++ nextAnchors) v → y = v := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem profile_injective : Function.Injective (profile
    ((firstAnchors ++ nextAnchors) ++ lastAnchors)) := by decide +kernel

private theorem stabilizer_rigid (g : Aut Q) (hf : ∀ x ∈ firstAnchors, g.val x = x) : g = 1 := by
  have h1 := extend_fixed g hf next_unique
  have h2 := extend_fixed g h1 last_unique
  have hm : (((firstAnchors ++ nextAnchors) ++ lastAnchors).map g.val) =
      (firstAnchors ++ nextAnchors) ++ lastAnchors := by
    calc
      _ = (((firstAnchors ++ nextAnchors) ++ lastAnchors).map id) := List.map_congr_left h2
      _ = _ := List.map_id _
  apply Subtype.ext
  apply Equiv.ext
  intro v
  have he := profile_aut g ((firstAnchors ++ nextAnchors) ++ lastAnchors) v
  rw [hm] at he
  exact profile_injective he

/-- Number of vertices with the two selected anchors as their only
positive (one) common-neighbour counts, and with no direct anchor adjacency. -/
private def pairCount (xs : List QV) (u v : QV) : ℕ :=
  (Finset.univ.filter fun y : QV => xs.all fun x =>
    !decide (Q.Adj y x) && (common y x == if x == u || x == v then 1 else 0)).card

private theorem pairCount_aut (g : Aut Q) (xs : List QV) (u v : QV) :
    pairCount (xs.map g.val) (g.val u) (g.val v) = pairCount xs u v := by
  unfold pairCount
  symm
  apply Finset.card_equiv g.val
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_map,
    Function.comp_def]
  have e (x y : QV) : (g.val x == g.val y) = (x == y) := by
    cases h : (x == y) <;> simp_all [← Bool.not_eq_true, g.val.injective.eq_iff]
  simp [e, common_aut, aut_adj, List.all_eq_true]

private def rootPort := port 16 19 qRoot

private theorem firstAnchors_eq :
    firstAnchors = qRoot :: (List.finRange 4).map rootPort := by decide

private theorem root_pair_count :
    pairCount firstAnchors (rootPort 0) (rootPort 3) = 2 := by decide +kernel

private def followsPorts (g : Aut Q) (f : Fin 4 → Fin 4) : Prop :=
  ∀ i, g.val (rootPort i) = rootPort (f i)

private instance (g : Aut Q) (f : Fin 4 → Fin 4) : Decidable (followsPorts g f) :=
  inferInstanceAs (Decidable (∀ i : Fin 4, g.val (rootPort i) = rootPort (f i)))

/-- An input table covers the possible root-port actions allowed by the pair invariant. -/
private def CoversRootActions {n : ℕ} (entries : Fin n → Aut Q) : Prop :=
  ∀ (i j k l : Fin 4), Function.Injective (![i, j, k, l] : Fin 4 → Fin 4) →
    pairCount firstAnchors (rootPort i) (rootPort l) = 2 →
    ∃ e : Fin n, (entries e).val qRoot = qRoot ∧ followsPorts (entries e) ![i, j, k, l]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem root_action_certificate : CoversRootActions stabilizerEntry := by
  unfold CoversRootActions
  decide +kernel

private theorem root_action_sound {n : ℕ} {entries : Fin n → Aut Q}
    (checked : CoversRootActions entries) (g : Aut Q) (hg : g.val qRoot = qRoot) :
    ∃ j, g = entries j := by
  have getPort (i : Fin 4) : ∃ j, g.val (rootPort i) = rootPort j := by
    have ha : Q.Adj qRoot (rootPort i) := ⟨qPortsLoopless _ _, i, rfl⟩
    have hm := (aut_adj g _ _).mpr ha
    rw [hg] at hm
    obtain ⟨_, j, he⟩ := hm
    exact ⟨j, he.symm⟩
  let f : Fin 4 → Fin 4 := fun i => Classical.choose (getPort i)
  have hf : followsPorts g f := fun i => Classical.choose_spec (getPort i)
  have hi : Function.Injective f := by
    intro i j he
    exact qPortsInjective _ (g.val.injective ((hf i).trans ((congrArg rootPort he).trans (hf j).symm)))
  have ht (x : QV) : x ∈ firstAnchors.map g.val ↔ x ∈ firstAnchors := by
    rw [firstAnchors_eq, List.map_cons, hg, List.map_map]
    have hmap : (List.finRange 4).map (g.val ∘ rootPort) =
        (List.finRange 4).map (rootPort ∘ f) := List.map_congr_left fun i _ => hf i
    rw [hmap]
    simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and, Function.comp_def]
    apply or_congr_right
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨f i, hi⟩
    · rintro ⟨i, hix⟩
      obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.mp hi i
      exact ⟨j, hix⟩
  have hc : pairCount firstAnchors (rootPort (f 0)) (rootPort (f 3)) = 2 := by
    have he := pairCount_aut g firstAnchors (rootPort 0) (rootPort 3)
    rw [hf, hf, root_pair_count] at he
    unfold pairCount at he ⊢
    convert he using 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true]
    exact ⟨fun h x hx => h x ((ht x).mp hx), fun h x hx => h x ((ht x).mpr hx)⟩
  have ef : ![f 0, f 1, f 2, f 3] = f := by funext i; fin_cases i <;> rfl
  obtain ⟨j, hj, hp⟩ := checked (f 0) (f 1) (f 2) (f 3) (ef.symm ▸ hi) hc
  rw [ef] at hp
  have hh : (entries j)⁻¹ * g = 1 := by
    apply stabilizer_rigid
    rw [firstAnchors_eq]
    intro x hx
    change (entries j).val.symm (g.val x) = x
    simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact (congrArg (entries j).val.symm (hg.trans hj.symm)).trans (Equiv.symm_apply_apply _ _)
    · rw [hf i, ← hp i, Equiv.symm_apply_apply]
  exact ⟨j, by calc
    g = entries j * ((entries j)⁻¹ * g) := by group
    _ = _ := by rw [hh, mul_one]⟩

theorem quotient_stabilizer_exhaustion (g : Aut Q) (hg : g.val qRoot = qRoot) :
    ∃ j, g = stabilizerEntry j :=
  root_action_sound root_action_certificate g hg

def quotientEntry (v : QV) (j : Fin 8) : Aut Q := qMove v * stabilizerEntry j

theorem quotient_exhaustion (g : Aut Q) :
    ∃ (v : QV) (j : Fin 8), g = quotientEntry v j := by
  let v := g.val qRoot
  have hg : ((qMove v)⁻¹ * g).val qRoot = qRoot := by
    change (qMove v).val.symm v = qRoot
    exact (congrArg (qMove v).val.symm (qMove_root v).symm).trans (Equiv.symm_apply_apply _ _)
  obtain ⟨j, hj⟩ := quotient_stabilizer_exhaustion _ hg
  exact ⟨v, j, by rw [quotientEntry, ← hj]; group⟩

end Rozman
