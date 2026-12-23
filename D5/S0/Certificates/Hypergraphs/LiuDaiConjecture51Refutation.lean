/- GID: D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation
   generality: I
   mirror-B: D5/B/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Pow.Real, mathlib/module/Mathlib.Logic.Equiv.Fintype]
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.claim; result=D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.result; claim=D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.claim
   digest: No single forbidden finite triple system has Turán growth of order n to the three halves. -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Liu–Dai, arXiv:2611.07290v1, Conjecture 5.1. The endpoint uses the
classical linear bounds for singleton-core sunflowers in triples, studied
by Duke–Erdős and Chung–Frankl. Here the upper bound follows by counting
directed paths from covers of the links.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace D5.S0.Certificates.Hypergraphs.LiuDaiConjecture51Refutation

open Finset

/-- A simple hypergraph on the entire carrier is represented by a finite set of edges. -/
def Uniform {V : Type*} (k : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.card = k

/-- A non-induced copy preserves edges and is injective on the whole vertex type. -/
def Copy {V W : Type*} [DecidableEq W] (F : Finset (Finset V))
    (H : Finset (Finset W)) : Prop :=
  ∃ f : V ↪ W, ∀ e ∈ F, e.image f ∈ H

/-- Maximum edge count of a free uniform host, with value zero for an empty family. -/
noncomputable def extremal {m : ℕ} (k n : ℕ) (F : Finset (Finset (Fin m))) : ℕ := by
  classical
  exact (univ.filter (fun H : Finset (Finset (Fin n)) =>
    Uniform k H ∧ ¬Copy F H)).sup card

/-- Eventual two-sided bounds with positive real constants. -/
def ThetaAt {m : ℕ} (k : ℕ) (r : ℚ) (F : Finset (Finset (Fin m))) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
    c * (n : ℝ) ^ (((k : ℚ) - r : ℚ) : ℝ) ≤ (extremal k n F : ℝ) ∧
      (extremal k n F : ℝ) ≤ C * (n : ℝ) ^ (((k : ℚ) - r : ℚ) : ℝ)

/-- Liu–Dai Conjecture 5.1, with finite vertex sets relabelled as `Fin m`. -/
def claim : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ r : ℚ, 1 ≤ r → r ≤ (k : ℚ) / 2 →
    ∃ m : ℕ, ∃ F : Finset (Finset (Fin m)), Uniform k F ∧ ThetaAt k r F

private theorem extremal_le {k m n B : ℕ} {F : Finset (Finset (Fin m))}
    (h : ∀ H : Finset (Finset (Fin n)), Uniform k H → ¬Copy F H → H.card ≤ B) :
    extremal k n F ≤ B := by
  classical
  unfold extremal
  exact Finset.sup_le fun H hH => h H (mem_filter.mp hH).2.1 (mem_filter.mp hH).2.2

private theorem le_extremal {k m n : ℕ} {F : Finset (Finset (Fin m))}
    {H : Finset (Finset (Fin n))} (hu : Uniform k H) (hf : ¬Copy F H) :
    H.card ≤ extremal k n F := by
  classical
  unfold extremal
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨mem_univ _, hu, hf⟩)

/-- A loop-free relation on three elements with an outgoing arc at each element
contains a directed path with three distinct vertices. -/
private theorem directed_path_three {V : Type*} [DecidableEq V]
    {e : Finset V} (he : e.card = 3) (R : V → V → Prop)
    (hout : ∀ x ∈ e, ∃ y ∈ e, x ≠ y ∧ R x y) :
    ∃ x y z, e = {x, y, z} ∧ R x y ∧ R y z := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp he
  have ha := hout a (by simp)
  have hb := hout b (by simp)
  have hc := hout c (by simp)
  simp only [mem_insert, mem_singleton] at ha hb hc
  have order₁ : ({a, b, c} : Finset V) = {a, c, b} := Finset.ext fun x => by
    simpa only [mem_insert, mem_singleton] using
      (or_congr_right or_comm :
        (x = a ∨ x = b ∨ x = c) ↔ (x = a ∨ x = c ∨ x = b))
  have order₂ : ({a, b, c} : Finset V) = {b, a, c} := insert_comm a b {c}
  have order₃ : ({a, b, c} : Finset V) = {b, c, a} := Finset.ext fun _ => by
    simp only [mem_insert, mem_singleton, or_left_comm, or_comm]
  have order₄ : ({a, b, c} : Finset V) = {c, a, b} := Finset.ext fun _ => by
    simp only [mem_insert, mem_singleton, or_left_comm, or_comm]
  have order₅ : ({a, b, c} : Finset V) = {c, b, a} := Finset.ext fun _ => by
    simp only [mem_insert, mem_singleton, or_left_comm, or_comm]
  have out_a : R a b ∨ R a c := by
    rcases ha with ⟨y, (rfl | rfl | rfl), hne, hy⟩
    · exact (hne rfl).elim
    · exact Or.inl hy
    · exact Or.inr hy
  have out_b : R b a ∨ R b c := by
    rcases hb with ⟨y, (rfl | rfl | rfl), hne, hy⟩
    · exact Or.inl hy
    · exact (hne rfl).elim
    · exact Or.inr hy
  have out_c : R c a ∨ R c b := by
    rcases hc with ⟨y, (rfl | rfl | rfl), hne, hy⟩
    · exact Or.inl hy
    · exact Or.inr hy
    · exact (hne rfl).elim
  rcases out_a with hab' | hac'
  · rcases out_b with hba' | hbc'
    · exact out_c.elim (fun h => ⟨c, a, b, order₄, h, hab'⟩)
        (fun h => ⟨c, b, a, order₅, h, hba'⟩)
    · exact ⟨a, b, c, rfl, hab', hbc'⟩
  · rcases out_c with hca' | hcb'
    · exact out_b.elim (fun h => ⟨b, a, c, order₂, h, hac'⟩)
        (fun h => ⟨b, c, a, order₃, h, hca'⟩)
    · exact ⟨a, c, b, order₁, hac', hcb'⟩

/-- Bounded local covers give a linear bound by charging each triple to a
two-step directed path. -/
private theorem card_le_of_link_covers {V : Type*} [Fintype V]
    {H : Finset (Finset V)} (hu : Uniform 3 H) {s : ℕ}
    (S : V → Finset V) (hcard : ∀ x, (S x).card ≤ s)
    (hcover : ∀ e ∈ H, ∀ x ∈ e, ∃ y ∈ e, x ≠ y ∧ y ∈ S x) :
    H.card ≤ Fintype.card V * s ^ 2 := by
  classical
  have hex (e : H) : ∃ x y z, e.val = {x, y, z} ∧ y ∈ S x ∧ z ∈ S y :=
    directed_path_three (hu _ e.property) (fun x y => y ∈ S x) (hcover _ e.property)
  choose x y z he hy hz using hex
  let label (v : V) : S v ↪ Fin s :=
    (Fintype.equivFin (S v)).toEmbedding.trans
      (Fin.castLEEmb (by simpa using hcard v))
  let path (e : H) : V × Fin s × Fin s :=
    (x e, label (x e) ⟨y e, hy e⟩, label (y e) ⟨z e, hz e⟩)
  have hinj : Function.Injective path := by
    intro e f h
    have hx : x e = x f := congrArg Prod.fst h
    have decode {v v' u u' : V} (hv : v = v')
        (hu : u ∈ S v) (hu' : u' ∈ S v')
        (hl : label v ⟨u, hu⟩ = label v' ⟨u', hu'⟩) : u = u' := by
      subst v'
      exact congrArg Subtype.val ((label v).injective hl)
    have hy' := decode hx (hy e) (hy f)
      (congrArg (fun p : V × Fin s × Fin s => p.2.1) h)
    have hz' := decode hy' (hz e) (hz f)
      (congrArg (fun p : V × Fin s × Fin s => p.2.2) h)
    exact Subtype.ext (by rw [he e, he f, hx, hy', hz'])
  simpa [Fintype.card_prod, pow_two] using Fintype.card_le_of_injective path hinj


private def link {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (v : V) :
    Finset (Finset V) :=
  (H.filter (fun e => v ∈ e)).image (fun e => e.erase v)

private theorem mem_link_of_mem {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
    {e : Finset V} {v : V} (he : e ∈ H) (hv : v ∈ e) : e.erase v ∈ link H v :=
  mem_image_of_mem _ (mem_filter.mpr ⟨he, hv⟩)

private theorem link_pair {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
    (hu : Uniform 3 H) {v : V} {p : Finset V} (hp : p ∈ link H v) :
    p.card = 2 ∧ v ∉ p ∧ insert v p ∈ H := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hp
  obtain ⟨he, hv⟩ := mem_filter.mp he
  refine ⟨?_, notMem_erase _ _, ?_⟩
  · rw [card_erase_of_mem hv, hu _ he]
  · rwa [insert_erase hv]

private theorem matching_cover {V : Type*} (L : Finset (Finset V))
    (hpair : ∀ p ∈ L, p.card = 2) {t : ℕ}
    (hsmall : ∀ M ⊆ L, (↑M : Set (Finset V)).Pairwise Disjoint → M.card < t) :
    ∃ S : Finset V, S.card ≤ 2 * (t - 1) ∧ ∀ p ∈ L, ∃ u ∈ p, u ∈ S := by
  classical
  let candidates := L.powerset.filter fun M : Finset (Finset V) =>
    (↑M : Set (Finset V)).Pairwise Disjoint
  have hnonempty : candidates.Nonempty := ⟨∅, by simp [candidates]⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image candidates card hnonempty
  have hsub : M ⊆ L := mem_powerset.mp (mem_filter.mp hM).1
  have hdis : (↑M : Set (Finset V)).Pairwise Disjoint := (mem_filter.mp hM).2
  refine ⟨M.biUnion id, ?_, ?_⟩
  · have h := card_biUnion_le_card_mul M id 2 (fun p hp => (hpair p (hsub hp)).le)
    have ht := hsmall M hsub hdis
    exact h.trans (by rw [Nat.mul_comm]; gcongr; omega)
  · intro p hp
    by_contra! hmiss
    have hpM : p ∉ M := by
      obtain ⟨u, hu⟩ := card_pos.mp (by rw [hpair p hp]; decide)
      exact fun h => hmiss u hu (mem_biUnion.mpr ⟨p, h, hu⟩)
    have hdis' : ∀ q ∈ M, Disjoint p q := fun q hq =>
      Finset.disjoint_left.mpr fun u hup huq => hmiss u hup (mem_biUnion.mpr ⟨q, hq, huq⟩)
    have hnew : insert p M ∈ candidates := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hp hsub), ?_⟩
      intro a ha b hb hab
      change a ∈ insert p M at ha
      change b ∈ insert p M at hb
      rcases mem_insert.mp ha with hap | ha
      · subst a
        rcases mem_insert.mp hb with hbp | hb
        · exact (hab hbp.symm).elim
        · exact hdis' _ hb
      · rcases mem_insert.mp hb with hbp | hb
        · subst b
          exact (hdis' _ ha).symm
        · exact hdis ha hb hab
    have hm := hmax _ hnew
    rw [card_insert_of_notMem hpM] at hm
    omega

private theorem linear_bound {V : Type*} [DecidableEq V] [Fintype V]
    {H : Finset (Finset V)} (hu : Uniform 3 H) {t : ℕ}
    (hm : ∀ v : V, ∀ M ⊆ link H v, (↑M : Set (Finset V)).Pairwise Disjoint → M.card < t) :
    H.card ≤ Fintype.card V * (2 * (t - 1)) ^ 2 := by
  classical
  have hex (v : V) := matching_cover (link H v) (fun _ hp => (link_pair hu hp).1) (hm v)
  choose S hsize hcover using hex
  apply card_le_of_link_covers hu S hsize
  intro e he v hv
  obtain ⟨u, hu, hSu⟩ := hcover v (e.erase v) (mem_link_of_mem he hv)
  exact ⟨u, mem_of_mem_erase hu, (ne_of_mem_erase hu).symm, hSu⟩

private theorem block_injective {I X : Type*} {B : I → Finset X}
      (hd : Pairwise fun i j => Disjoint (B i) (B j)) :
    Function.Injective (fun p : (Σ i, B i) => p.2.val) := by
  rintro ⟨i, xi, hxi⟩ ⟨j, xj, hxj⟩ h
  change xi = xj at h
  subst xj
  have hij : i = j := by
    by_contra hn
    exact Finset.disjoint_left.mp (hd hn) hxi hxj
  subst j
  rfl

/-- Two families of disjoint blocks of equal respective sizes admit a
block-preserving injection of the full source carrier. -/
private theorem embed_blocks {I V W : Type*} [Finite I] [DecidableEq W]
    (base : V ↪ W) (P : I → Finset V) (Q : I → Finset W)
    (hp : Pairwise fun i j => Disjoint (P i) (P j))
    (hq : Pairwise fun i j => Disjoint (Q i) (Q j))
    (hc : ∀ i, (P i).card = (Q i).card) :
    ∃ f : V ↪ W, ∀ i, (P i).image f = Q i := by
  classical
  let e (i : I) : P i ≃ Q i := (P i).equivOfCardEq (hc i)
  let a (p : Σ i, P i) := base p.2.val
  let b (p : Σ i, P i) := (e p.1 p.2).val
  have ha : Function.Injective a := base.injective.comp (block_injective hp)
  have hb : Function.Injective b := (block_injective hq).comp (Equiv.sigmaCongrRight e).injective
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a b ha hb
  refine ⟨base.trans σ.toEmbedding, fun i => ?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    change σ (base x) ∈ Q i
    have h := hσ ⟨i, x, hx⟩
    change σ (base x) = (e i ⟨x, hx⟩).val at h
    exact h ▸ (e i ⟨x, hx⟩).property
  · rw [card_image_of_injective _ (base.trans σ.toEmbedding).injective, hc]

private theorem copy_of_matching {m n : ℕ} {F : Finset (Finset (Fin m))}
    {H : Finset (Finset (Fin n))} (hn : m ≤ n) (hF : Uniform 3 F)
    (hH : Uniform 3 H) {c : Fin m} (hc : ∀ e ∈ F, c ∈ e)
    (hd : (↑F : Set (Finset (Fin m))).Pairwise (fun e e' => Disjoint (e.erase c) (e'.erase c)))
    {v : Fin n} {M : Finset (Finset (Fin n))} (hm : M ⊆ link H v)
    (hmDis : (↑M : Set (Finset (Fin n))).Pairwise Disjoint) (hsize : F.card ≤ M.card) :
    Copy F H := by
  classical
  obtain ⟨T, hTM, hT⟩ := exists_subset_card_eq hsize
  let eqv : F ≃ T := F.equivOfCardEq hT.symm
  let P : Option F → Finset (Fin m) := fun i => i.elim {c} (fun e => e.val.erase c)
  let Q : Option F → Finset (Fin n) := fun i => i.elim {v} (fun e => (eqv e).val)
  have q_link (e : F) : (eqv e).val ∈ link H v := hm (hTM (eqv e).property)
  have hp : Pairwise fun i j => Disjoint (P i) (P j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => simp [P]
    | some i =>
      cases j with
      | none =>
        rw [disjoint_comm]
        simp [P]
      | some j => exact hd i.property j.property (fun h => hij (congrArg some (Subtype.ext h)))
  have hq : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => simpa [Q] using (link_pair hH (q_link j)).2.1
    | some i =>
      cases j with
      | none =>
        rw [disjoint_comm]
        simpa [Q] using (link_pair hH (q_link i)).2.1
      | some j =>
        exact hmDis (hTM (eqv i).property) (hTM (eqv j).property)
          (fun h => hij (congrArg some (eqv.injective (Subtype.ext h))))
  have hcard (i : Option F) : (P i).card = (Q i).card := by
    cases i with
    | none => simp [P, Q]
    | some e =>
      change (e.val.erase c).card = (eqv e).val.card
      rw [card_erase_of_mem (hc _ e.property), hF _ e.property, (link_pair hH (q_link e)).1]
  obtain ⟨f, hf⟩ := embed_blocks (Fin.castLEEmb hn) P Q hp hq hcard
  have hv : f c = v := by simpa [P, Q] using hf none
  refine ⟨f, fun e he => ?_⟩
  have he' := hf (some ⟨e, he⟩)
  change (e.erase c).image f = (eqv ⟨e, he⟩).val at he'
  rw [← insert_erase (hc e he), image_insert, he', hv]
  exact (link_pair hH (q_link ⟨e, he⟩)).2.2

private def tagged {q : ℕ} (a b c : Fin q) : Finset (Fin 3 × Fin q) :=
  {(0, a), (1, b), (2, c)}

private theorem tagged_card {q : ℕ} (a b c : Fin q) : (tagged a b c).card = 3 := by
  apply card_eq_three.mpr
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · exact fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h)
  · exact fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h)
  · exact fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h)

private theorem common_tagged {q : ℕ} {x : Fin 3 × Fin q} {a b c d e f : Fin q}
    (hx : x ∈ tagged a b c) (hx' : x ∈ tagged d e f) :
    (x = (0, a) ∧ a = d) ∨ (x = (1, b) ∧ b = e) ∨ (x = (2, c) ∧ c = f) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [tagged, mem_insert, mem_singleton] at hx hx'
  rcases hx with rfl | rfl | rfl <;>
    simpa [h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12] using hx'

/-- The two witnesses are instances of this tripartite construction. -/
private def tripartite {q : ℕ} (coords : Fin q × Fin q → Fin q × Fin q × Fin q) :
    Finset (Finset (Fin 3 × Fin q)) :=
  univ.image fun p => tagged (coords p).1 (coords p).2.1 (coords p).2.2

private theorem tripartite_uniform {q : ℕ}
    (coords : Fin q × Fin q → Fin q × Fin q × Fin q) : Uniform 3 (tripartite coords) := by
  intro e he
  obtain ⟨p, _, rfl⟩ := mem_image.mp he
  exact tagged_card _ _ _

private theorem tripartite_card {q : ℕ}
    {coords : Fin q × Fin q → Fin q × Fin q × Fin q} (hi : Function.Injective coords) :
    (tripartite coords).card = q ^ 2 := by
  have htag : Function.Injective (fun p : Fin q × Fin q × Fin q => tagged p.1 p.2.1 p.2.2) := by
    rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    change tagged a b c = tagged d e f at h
    have ha : (0, a) ∈ tagged d e f := h ▸ (by simp [tagged])
    have hb : (1, b) ∈ tagged d e f := h ▸ (by simp [tagged])
    have hc : (2, c) ∈ tagged d e f := h ▸ (by simp [tagged])
    have ha' : a = d := by simpa [tagged, h01, h02] using ha
    have hb' : b = e := by simpa [tagged, Ne.symm h01, h12] using hb
    have hc' : c = f := by simpa [tagged, Ne.symm h02, Ne.symm h12] using hc
    exact Prod.ext ha' (Prod.ext hb' hc')
  unfold tripartite
  rw [card_image_of_injective _ (show Function.Injective (fun p =>
    tagged (coords p).1 (coords p).2.1 (coords p).2.2) from htag.comp hi)]
  simp [Fintype.card_prod, pow_two]

private theorem latin_pair_unique {q : ℕ} {a b d e : Fin q}
    {x y : Fin 3 × Fin q}
    (hx : x ∈ tagged a b (a + b)) (hx' : x ∈ tagged d e (d + e))
    (hy : y ∈ tagged a b (a + b)) (hy' : y ∈ tagged d e (d + e)) (hne : x ≠ y) :
    tagged a b (a + b) = tagged d e (d + e) := by
  have hab (ha : a = d) (hb : b = e) :
      tagged a b (a + b) = tagged d e (d + e) := by rw [ha, hb]
  have left (ha : a = d) (hs : a + b = d + e) : b = e :=
    add_left_cancel (ha ▸ hs)
  have right (hb : b = e) (hs : a + b = d + e) : a = d :=
    add_right_cancel (hb ▸ hs)
  rcases common_tagged hx hx' with ⟨rfl, ha⟩ | ⟨rfl, hb⟩ | ⟨rfl, hs⟩ <;>
    rcases common_tagged hy hy' with ⟨rfl, ha'⟩ | ⟨rfl, hb'⟩ | ⟨rfl, hs'⟩
  · exact (hne rfl).elim
  · exact hab ha hb'
  · exact hab ha (left ha hs')
  · exact hab ha' hb
  · exact (hne rfl).elim
  · exact hab (right hb hs') hb
  · exact hab ha' (left ha' hs)
  · exact hab (right hb' hs) hb'
  · exact (hne rfl).elim

private theorem le_extremal_of_host {V : Type*} [DecidableEq V]
    {k m n : ℕ} {F : Finset (Finset (Fin m))} {H : Finset (Finset V)}
    (e : V ≃ Fin n) (hu : Uniform k H) (hf : ¬Copy F H) :
    H.card ≤ extremal k n F := by
  let host := H.image (image e)
  have he := image_injective e.injective
  have hcard : host.card = H.card := card_image_of_injective _ he
  rw [← hcard]
  apply le_extremal
  · intro p hp
    obtain ⟨u, hu', rfl⟩ := mem_image.mp hp
    rw [card_image_of_injective _ e.injective, hu u hu']
  · rintro ⟨f, hf'⟩
    apply hf
    refine ⟨f.trans e.symm.toEmbedding, fun p hp => ?_⟩
    obtain ⟨u, hu', h⟩ := mem_image.mp (hf' p hp)
    have hback := congrArg (image e.symm) h
    simp only [image_image, Equiv.symm_comp_self, image_id] at hback
    change p.image (e.symm ∘ f) ∈ H
    rwa [← hback]

private def HasCenter {V : Type*} (F : Finset (Finset V)) : Prop :=
  ∃ c : V, ∀ e ∈ F, c ∈ e

private def SharesPair {V : Type*} (F : Finset (Finset V)) : Prop :=
  ∃ e ∈ F, ∃ f ∈ F, e ≠ f ∧ ∃ x y : V, x ≠ y ∧ x ∈ e ∧ x ∈ f ∧ y ∈ e ∧ y ∈ f

private theorem star_lower {m q : ℕ} [NeZero q] {F : Finset (Finset (Fin m))}
    (hF : F.Nonempty) (hnc : ¬HasCenter F) :
    q ^ 2 ≤ extremal 3 (3 * q) F := by
  let coords (p : Fin q × Fin q) : Fin q × Fin q × Fin q := (0, p.1, p.2)
  have hcard := tripartite_card (coords := coords)
    (fun _ _ h => congrArg Prod.snd h)
  rw [← hcard]
  apply le_extremal_of_host (Fintype.equivOfCardEq (by simp [Fintype.card_prod]))
    (tripartite_uniform coords)
  rintro ⟨f, hf⟩
  apply hnc
  have hc (e : Finset (Fin m)) (he : e ∈ F) : ((0, 0) : Fin 3 × Fin q) ∈ e.image f := by
    obtain ⟨p, _, hp⟩ := mem_image.mp (hf e he)
    rw [← hp]
    simp [tagged, coords]
  obtain ⟨e, he⟩ := hF
  obtain ⟨c, _, hc'⟩ := mem_image.mp (hc e he)
  refine ⟨c, fun u hu => ?_⟩
  obtain ⟨d, hd, hd'⟩ := mem_image.mp (hc u hu)
  exact (f.injective (hc'.trans hd'.symm)).symm ▸ hd

private theorem latin_lower {m q : ℕ} {F : Finset (Finset (Fin m))}
    (hp : SharesPair F) : q ^ 2 ≤ extremal 3 (3 * q) F := by
  let coords (p : Fin q × Fin q) : Fin q × Fin q × Fin q := (p.1, p.2, p.1 + p.2)
  have hcard := tripartite_card (coords := coords) (fun _ _ h =>
    Prod.ext (congrArg (fun p : Fin q × Fin q × Fin q => p.1) h)
      (congrArg (fun p : Fin q × Fin q × Fin q => p.2.1) h))
  rw [← hcard]
  apply le_extremal_of_host (Fintype.equivOfCardEq (by simp [Fintype.card_prod]))
    (tripartite_uniform coords)
  rintro ⟨f, hf⟩
  obtain ⟨e, he, e', he', hne, x, y, hxy, hxe, hxe', hye, hye'⟩ := hp
  obtain ⟨a, _, ha⟩ := mem_image.mp (hf e he)
  obtain ⟨b, _, hb⟩ := mem_image.mp (hf e' he')
  change tagged a.1 a.2 (a.1 + a.2) = e.image f at ha
  change tagged b.1 b.2 (b.1 + b.2) = e'.image f at hb
  have h := latin_pair_unique
    (ha.symm ▸ mem_image_of_mem f hxe) (hb.symm ▸ mem_image_of_mem f hxe')
    (ha.symm ▸ mem_image_of_mem f hye) (hb.symm ▸ mem_image_of_mem f hye')
    (fun h => hxy (f.injective h))
  exact hne (image_injective f.injective (ha.symm.trans (h.trans hb)))

private theorem star_upper {m n : ℕ} {F : Finset (Finset (Fin m))}
    (hn : m ≤ n) (hu : Uniform 3 F) (hc : HasCenter F) (hp : ¬SharesPair F) :
    extremal 3 n F ≤ n * (2 * (F.card - 1)) ^ 2 := by
  obtain ⟨c, hc⟩ := hc
  have hd : (↑F : Set (Finset (Fin m))).Pairwise
      (fun e e' => Disjoint (e.erase c) (e'.erase c)) := by
    intro e he f hf hne
    exact Finset.disjoint_left.mpr fun y hy hy' => hp
      ⟨e, he, f, hf, hne, c, y, (ne_of_mem_erase hy).symm, hc _ he, hc _ hf,
        mem_of_mem_erase hy, mem_of_mem_erase hy'⟩
  apply extremal_le
  intro H hH hfree
  have hm (v : Fin n) (M : Finset (Finset (Fin n))) (hM : M ⊆ link H v)
      (hdis : (↑M : Set (Finset (Fin n))).Pairwise Disjoint) : M.card < F.card :=
    not_le.mp fun hle => hfree (copy_of_matching hn hu hH hc hd hM hdis hle)
  simpa using linear_bound hH hm

private theorem empty_upper {m n : ℕ} (hn : m ≤ n) :
    extremal 3 n (∅ : Finset (Finset (Fin m))) ≤ 0 := by
  apply extremal_le
  intro H _ hfree
  exact (hfree ⟨Fin.castLEEmb hn, by simp⟩).elim

private theorem singleton_upper {m n : ℕ} {F : Finset (Finset (Fin m))}
    (hn : m ≤ n) (hu : Uniform 3 F) (hcard : F.card = 1) : extremal 3 n F ≤ 0 := by
  obtain ⟨e, rfl⟩ := card_eq_one.mp hcard
  obtain ⟨v, hv⟩ := card_pos.mp (by rw [hu e (mem_singleton_self e)]; decide)
  have hc : HasCenter ({e} : Finset (Finset (Fin m))) := ⟨v, by simpa using hv⟩
  have hp : ¬SharesPair ({e} : Finset (Finset (Fin m))) := by simp [SharesPair]
  simpa using star_upper hn hu hc hp

private theorem endpoint_square (n : ℕ) :
    ((n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n : ℝ) ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]

private theorem no_linear_theta {m A : ℕ} {F : Finset (Finset (Fin m))}
    (h : ∀ n ≥ m, extremal 3 n F ≤ n * A) : ¬ThetaAt 3 (3 / 2) F := by
  rintro ⟨c, C, hc, hC, N, hθ⟩
  have hexp : (((3 : ℕ) : ℚ) - 3 / 2 : ℚ) = 3 / 2 := by norm_num
  obtain ⟨j, hj⟩ := exists_nat_gt ((A : ℝ) ^ 2 / c ^ 2)
  let n := j + N + m + 1
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by dsimp [n]; omega)
  have hlo := (hθ n (by dsimp [n]; omega)).1
  rw [hexp] at hlo
  norm_num at hlo
  have hhi : (extremal 3 n F : ℝ) ≤ n * (A : ℝ) := by
    exact_mod_cast h n (by dsimp [n]; omega)
  have hsq := (sq_le_sq₀ (mul_nonneg hc.le (Real.rpow_nonneg hn.le _))
    (mul_nonneg hn.le (Nat.cast_nonneg A))).2 (hlo.trans hhi)
  rw [mul_pow, endpoint_square, mul_pow] at hsq
  have hle : c ^ 2 * (n : ℝ) ≤ (A : ℝ) ^ 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n : ℝ) ^ 2)
    convert hsq using 1 <;> ring
  have hlt := (div_lt_iff₀ (sq_pos_of_pos hc)).mp (hj.trans_le hjn)
  linarith

private theorem no_quadratic_theta {m : ℕ} {F : Finset (Finset (Fin m))}
    (h : ∀ q : ℕ, 0 < q → q ^ 2 ≤ extremal 3 (3 * q) F) :
    ¬ThetaAt 3 (3 / 2) F := by
  rintro ⟨c, C, hc, hC, N, hθ⟩
  have hexp : (((3 : ℕ) : ℚ) - 3 / 2 : ℚ) = 3 / 2 := by norm_num
  obtain ⟨j, hj⟩ := exists_nat_gt (27 * C ^ 2)
  let q := j + N + 1
  have hq : 0 < q := by dsimp [q]; omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hjq : (j : ℝ) ≤ q := by exact_mod_cast (show j ≤ q by dsimp [q]; omega)
  have hhi := (hθ (3 * q) (by dsimp [q]; omega)).2
  rw [hexp] at hhi
  norm_num at hhi
  have hlo : (q : ℝ) ^ 2 ≤ (extremal 3 (3 * q) F : ℝ) := by exact_mod_cast h q hq
  have hhi' : (extremal 3 (3 * q) F : ℝ) ≤ C * ((3 * q : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using hhi
  have hsq := (sq_le_sq₀ (sq_nonneg (q : ℝ))
    (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg (3 * q)) _))).2 (hlo.trans hhi')
  rw [mul_pow, endpoint_square] at hsq
  push_cast at hsq
  have hle : (q : ℝ) ≤ 27 * C ^ 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (q : ℝ) ^ 3)
    convert hsq using 1 <;> ring
  exact (not_lt_of_ge hle) (hj.trans_le hjq)

/-- The rational endpoint `k = 3, r = 3/2` refutes the full conjecture. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨m, F, hF, hθ⟩ := h 3 (by decide) (3 / 2) (by norm_num) (by norm_num)
  by_cases hempty : F = ∅
  · subst F
    exact no_linear_theta (A := 0) (fun n hn => by simpa using empty_upper hn) hθ
  by_cases hsingle : F.card = 1
  · exact no_linear_theta (A := 0) (fun _ hn => by simpa using singleton_upper hn hF hsingle) hθ
  by_cases hpair : SharesPair F
  · exact no_quadratic_theta (fun q _ => latin_lower (q := q) hpair) hθ
  by_cases hcenter : HasCenter F
  · exact no_linear_theta (fun _ hn => star_upper hn hF hcenter hpair) hθ
  · apply no_quadratic_theta _ hθ
    intro q hq
    let : NeZero q := ⟨hq.ne'⟩
    exact star_lower (nonempty_iff_ne_empty.mpr hempty) hcenter

#print axioms result

end D5.S0.Certificates.Hypergraphs.LiuDaiConjecture51Refutation
