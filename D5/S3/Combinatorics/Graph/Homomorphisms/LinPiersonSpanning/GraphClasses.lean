/- GID: D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/GraphClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cloning bounds exceptional graph classes and reduces their limiting proportion to normalized graph counts. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Graph classes and false-twin bounds

Cloning a marked vertex covers the isomorphism classes with false twins.
The adjacent-order graph-count ratio bounds every exceptional class
proportion whose defining property holds on point-determining graphs.
-/

@[expose] public section

namespace LinPiersonClone

def HasFalseTwins {α : Type*} (G : SimpleGraph α) : Prop :=
  ∃ u v : α, u ≠ v ∧ ∀ w, G.Adj u w ↔ G.Adj v w

private theorem hasFalseTwins_of_iso {α β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} (e : G ≃g H) (h : HasFalseTwins G) : HasFalseTwins H := by
  obtain ⟨u, v, huv, ht⟩ := h
  refine ⟨e u, e v, fun h ↦ huv (e.injective h), ?_⟩
  intro w
  obtain ⟨w, rfl⟩ := e.surjective w
  simpa only [e.map_adj_iff] using ht w

theorem hasFalseTwins_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (e : G ≃g H) : HasFalseTwins G ↔ HasFalseTwins H :=
  ⟨hasFalseTwins_of_iso e, hasFalseTwins_of_iso e.symm⟩

/-- The fresh vertex maps to the root. Pullback copies its open neighborhood. -/
def cloneRoot {α : Type*} (G : SimpleGraph α) (r : α) : SimpleGraph (Option α) :=
  G.comap (fun x ↦ x.getD r)

theorem cloneRoot_hasFalseTwins {α : Type*} (G : SimpleGraph α) (r : α) :
    HasFalseTwins (cloneRoot G r) :=
  ⟨none, some r, by simp, fun _ ↦ Iff.rfl⟩

def cloneRootIso {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {r : α} {s : β} (e : G ≃g H) (hr : e r = s) :
    cloneRoot G r ≃g cloneRoot H s where
  toEquiv := e.toEquiv.optionCongr
  map_rel_iff' := by
    have h (x : Option α) : (e.toEquiv.optionCongr x).getD s = e (x.getD r) := by
      cases x with
      | none => exact hr.symm
      | some x => rfl
    intro x y
    change H.Adj ((e.toEquiv.optionCongr x).getD s) ((e.toEquiv.optionCongr y).getD s) ↔
      G.Adj (x.getD r) (y.getD r)
    rw [h, h, e.map_adj_iff]

/-- Relabel the clone so it again has a standard finite vertex set. -/
def cloneFin {n : ℕ} (p : SimpleGraph (Fin n) × Fin n) :
    SimpleGraph (Fin (n + 1)) :=
  (cloneRoot p.1 p.2).comap (finSuccEquiv n)

/-- Deleting either twin and marking the other inverts cloning up to isomorphism. -/
theorem exists_cloneFin_iso {n : ℕ} {H : SimpleGraph (Fin (n + 1))}
    (h : HasFalseTwins H) :
    ∃ p : SimpleGraph (Fin n) × Fin n, Nonempty (cloneFin p ≃g H) := by
  obtain ⟨u, v, huv, ht⟩ := h
  let e := finSuccEquiv' u
  obtain ⟨r, hr⟩ : ∃ r, e v = some r := by
    cases hv : e v with
    | none => exact (huv (e.injective ((finSuccEquiv'_at u).trans hv.symm))).elim
    | some r => exact ⟨r, rfl⟩
  let K := H.comap e.symm
  have hK (w : Option (Fin n)) : K.Adj none w ↔ K.Adj (some r) w := by
    change H.Adj (e.symm none) (e.symm w) ↔ H.Adj (e.symm (some r)) (e.symm w)
    rw [← hr, e.symm_apply_apply, finSuccEquiv'_symm_none]
    exact ht _
  have hclone : cloneRoot (K.comap some) r = K := by
    ext x y
    change K.Adj (some (x.getD r)) (some (y.getD r)) ↔ K.Adj x y
    have hx (a b : Option (Fin n)) :
        K.Adj (some (a.getD r)) b ↔ K.Adj a b := by
      cases a with
      | none => exact (hK b).symm
      | some a => exact Iff.rfl
    rw [hx, K.adj_comm x _, hx, K.adj_comm y x]
  refine ⟨⟨K.comap some, r⟩, ⟨(SimpleGraph.Iso.comap (finSuccEquiv n) _).trans ?_⟩⟩
  change cloneRoot (K.comap some) r ≃g H
  rw [hclone]
  exact SimpleGraph.Iso.comap e.symm H

def graphIsoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n)) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ ↦ ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

def rootedGraphIsoSetoid (n : ℕ) : Setoid (SimpleGraph (Fin n) × Fin n) where
  r p q := ∃ e : p.1 ≃g q.1, e p.2 = q.2
  iseqv := by
    refine ⟨fun p ↦ ⟨SimpleGraph.Iso.refl, rfl⟩, ?_, ?_⟩
    · rintro p q ⟨e, he⟩
      exact ⟨e.symm, by rw [← he]; exact e.symm_apply_apply p.2⟩
    · rintro p q t ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e.trans f, by change f (e p.2) = t.2; rw [he, hf]⟩

abbrev GraphClass (n : ℕ) := Quotient (graphIsoSetoid n)
abbrev RootedGraphClass (n : ℕ) := Quotient (rootedGraphIsoSetoid n)

def ClassHasFalseTwins {n : ℕ} (g : GraphClass n) : Prop :=
  Quotient.lift (s := graphIsoSetoid n) HasFalseTwins
    (fun _ _ ⟨e⟩ ↦ propext (hasFalseTwins_iff e)) g

abbrev FalseTwinClass (n : ℕ) := {g : GraphClass n // ClassHasFalseTwins g}

def cloneClass (n : ℕ) : RootedGraphClass n → FalseTwinClass (n + 1) :=
  Quotient.lift
    (fun p ↦ ⟨Quotient.mk (graphIsoSetoid (n + 1)) (cloneFin p),
      (hasFalseTwins_iff (SimpleGraph.Iso.comap (finSuccEquiv n) _)).mpr
        (cloneRoot_hasFalseTwins p.1 p.2)⟩)
    (by
      rintro p q ⟨e, he⟩
      apply Subtype.ext
      exact Quotient.sound ⟨(SimpleGraph.Iso.comap (finSuccEquiv n) _).trans
        ((cloneRootIso e he).trans (SimpleGraph.Iso.comap (finSuccEquiv n) _).symm)⟩)

theorem cloneClass_surjective (n : ℕ) : Function.Surjective (cloneClass n) := by
  rintro ⟨g, hg⟩
  induction g using Quotient.inductionOn with
  | _ H =>
    change HasFalseTwins H at hg
    obtain ⟨p, hp⟩ := exists_cloneFin_iso hg
    exact ⟨Quotient.mk _ p, Subtype.ext (Quotient.sound hp)⟩

/-- Choose one labelling per graph class and allow all choices of the root. -/
noncomputable def rootRepresentative (n : ℕ) :
    GraphClass n × Fin n → RootedGraphClass n :=
  fun (g, r) ↦ Quotient.mk _ (g.out, r)

theorem rootRepresentative_surjective (n : ℕ) :
    Function.Surjective (rootRepresentative n) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ p =>
    let g : GraphClass n := Quotient.mk _ p.1
    have iso : Nonempty (g.out ≃g p.1) := Quotient.exact (Quotient.out_eq g)
    obtain ⟨e⟩ := iso
    exact ⟨(g, e.symm p.2), Quotient.sound ⟨e, e.apply_symm_apply p.2⟩⟩

noncomputable def graphCount (n : ℕ) : ℕ := Nat.card (GraphClass n)

theorem falseTwinClass_card_le (n : ℕ) :
    Nat.card (FalseTwinClass (n + 1)) ≤ n * graphCount n := by
  calc
    Nat.card (FalseTwinClass (n + 1)) ≤ Nat.card (GraphClass n × Fin n) :=
      Nat.card_le_card_of_surjective _ ((cloneClass_surjective n).comp
        (rootRepresentative_surjective n))
    _ = n * graphCount n := by rw [Nat.card_prod, Nat.card_fin, graphCount, Nat.mul_comm]

theorem falseTwinClass_card_le_all (n : ℕ) :
    Nat.card (FalseTwinClass n) ≤ (n - 1) * graphCount (n - 1) := by
  cases n with
  | zero =>
    have : IsEmpty (FalseTwinClass 0) := ⟨by
      rintro ⟨g, hg⟩
      induction g using Quotient.inductionOn with
      | _ H =>
        change HasFalseTwins H at hg
        obtain ⟨u, _, _⟩ := hg
        exact u.elim0⟩
    simp
  | succ n =>
    simpa using falseTwinClass_card_le n

/-- Every class failing a property guaranteed by distinct open neighborhoods is
counted by the false-twin bound. -/
theorem exceptionalClass_card_le (good : ∀ n, GraphClass n → Prop)
    (h : ∀ n g, ¬ ClassHasFalseTwins g → good n g) (n : ℕ) :
    Nat.card {g : GraphClass n // ¬ good n g} ≤ (n - 1) * graphCount (n - 1) := by
  classical
  let includeTwins : {g : GraphClass n // ¬ good n g} → FalseTwinClass n :=
    fun g ↦ ⟨g.1, by_contradiction (fun hn ↦ g.2 (h n g.1 hn))⟩
  refine (Nat.card_le_card_of_injective includeTwins ?_).trans (falseTwinClass_card_le_all n)
  intro x y hxy
  exact Subtype.ext (congrArg (fun g : FalseTwinClass n ↦ g.val) hxy)

open Filter Topology

private theorem graphCount_pos (n : ℕ) : 0 < graphCount n :=
  Nat.card_pos_iff.mpr ⟨⟨Quotient.mk _ ⊥⟩, inferInstance⟩

noncomputable def normalizedGraphCount (n : ℕ) : ℝ :=
  (graphCount n : ℝ) * (n.factorial : ℝ) / (2 : ℝ) ^ (n.choose 2)

/-- The quotient of the adjacent-order counts, with the exact factorial and
binomial factors exposed. -/
theorem adjacentGraphCount_ratio (n : ℕ) :
    (n : ℝ) * graphCount n / graphCount (n + 1) =
      ((n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n) *
        (normalizedGraphCount n / normalizedGraphCount (n + 1)) := by
  have hn : (n + 1).choose 2 = n + n.choose 2 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.choose_succ_succ', Nat.choose_one_right]
  have hG : (graphCount (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (graphCount_pos (n + 1)).ne'
  have hF : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hchoose : (2 : ℝ) ^ n.choose 2 ≠ 0 := by positivity
  simp only [normalizedGraphCount, hn, pow_add, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, div_pow, one_pow]
  field_simp [hG, hF, h2, hchoose]

theorem adjacentGraphCount_ratio_tendsto_zero
    (hEnum : Tendsto normalizedGraphCount atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * graphCount n / graphCount (n + 1)) atTop (𝓝 0) := by
  have hn1 : Tendsto (fun n : ℕ ↦ normalizedGraphCount (n + 1)) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).mpr hEnum
  have hRatio : Tendsto (fun n : ℕ ↦ normalizedGraphCount n / normalizedGraphCount (n + 1))
      atTop (𝓝 1) := by
    simpa only [Pi.div_def, one_div_one] using hEnum.div hn1 (one_ne_zero : (1 : ℝ) ≠ 0)
  have hExp (k : ℕ) : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num) (by norm_num)
  have hPoly : Tendsto (fun n : ℕ ↦ (n : ℝ) * (n + 1) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hsum := (hExp 2).add (hExp 1)
    simp only [zero_add] at hsum
    convert hsum using 1
    funext n
    ring
  simpa only [zero_mul, ← adjacentGraphCount_ratio] using hPoly.mul hRatio

noncomputable def classProportion {n : ℕ} (P : GraphClass n → Prop) : ℝ :=
  (Nat.card {g // P g} : ℝ) / graphCount n

theorem failureProportion_tendsto_zero
    (good : ∀ n, GraphClass n → Prop)
    (h : ∀ n g, ¬ ClassHasFalseTwins g → good n g)
    (hEnum : Tendsto normalizedGraphCount atTop (𝓝 1)) :
    Tendsto (fun n ↦ classProportion (fun g : GraphClass n ↦ ¬ good n g)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (adjacentGraphCount_ratio_tendsto_zero hEnum) ?_ ?_
  · intro n
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    change (Nat.card {g : GraphClass (n + 1) // ¬ good (n + 1) g} : ℝ) ≤
      (n : ℝ) * (graphCount n : ℝ)
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (by simpa using exceptionalClass_card_le good h (n + 1))

/-- A property and its complement partition the finite graph classes. -/
theorem classProportion_add_compl {n : ℕ} (P : GraphClass n → Prop) :
    classProportion P + classProportion (fun g ↦ ¬ P g) = 1 := by
  classical
  have hc : Nat.card {g // P g} + Nat.card {g // ¬ P g} = graphCount n :=
    (Nat.card_sum.symm.trans (Nat.card_congr (Equiv.sumCompl P)))
  have hG : (graphCount n : ℝ) ≠ 0 := by exact_mod_cast (graphCount_pos n).ne'
  rw [classProportion, classProportion, ← add_div, ← Nat.cast_add, hc, div_self hG]

theorem successProportion_tendsto_one
    (good : ∀ n, GraphClass n → Prop)
    (h : ∀ n g, ¬ ClassHasFalseTwins g → good n g)
    (hEnum : Tendsto normalizedGraphCount atTop (𝓝 1)) :
    Tendsto (fun n ↦ classProportion (good n)) atTop (𝓝 1) := by
  have hpoint (n : ℕ) :
      1 - classProportion (fun g : GraphClass n ↦ ¬ good n g) = classProportion (good n) :=
    sub_eq_of_eq_add (classProportion_add_compl (good n)).symm
  simpa only [sub_zero, hpoint] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (failureProportion_tendsto_zero good h hEnum)

end LinPiersonClone
