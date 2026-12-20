/- GID: D5/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/ColorSurvival/Forward
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.AdjMatrix]
   utility: none
   digest: Uniform-neighbor survival on a balanced regular graph is a linear readout of rational profile frequencies. -/

import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section

open scoped BigOperators Classical
open Finset Matrix

namespace GrayJohnson

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The subgraph retaining exactly the edges whose endpoints have the same colour. -/
def monoGraph (G : SimpleGraph V) (colour : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ colour u = colour v
  symm := ⟨fun _ _ h => ⟨G.adj_symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

instance (colour : V → Bool) : DecidableRel (monoGraph G colour).Adj :=
  fun u v => inferInstanceAs (Decidable (G.Adj u v ∧ colour u = colour v))

omit [DecidableEq V] in
theorem mono_neighbors (colour : V → Bool) (v : V) :
    (monoGraph G colour).neighborFinset v =
      (G.neighborFinset v).filter (fun u => colour u = colour v) := by
  ext u
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  change (G.Adj v u ∧ colour v = colour u) ↔ (G.Adj v u ∧ colour u = colour v)
  rw [eq_comm (a := colour v)]

/-- Number of walks of a fixed length out of a vertex, with arbitrary endpoint. -/
def walkCount (k : ℕ) (v : V) : ℕ :=
  ∑ u, (G.adjMatrix ℕ ^ k) v u

private theorem walkCount_eq_card (k : ℕ) (v : V) :
    walkCount G k v = ∑ u, Fintype.card {p : G.Walk v u // p.length = k} := by
  exact Finset.sum_congr rfl fun u _ => G.adjMatrix_pow_apply_eq_card_walk k v u

theorem walkCount_zero (v : V) : walkCount G 0 v = 1 := by
  simp [walkCount, Matrix.one_apply, eq_comm (a := v)]

theorem walkCount_succ (k : ℕ) (v : V) :
    walkCount G (k + 1) v = ∑ u ∈ G.neighborFinset v, walkCount G k u := by
  simp only [walkCount, pow_succ', SimpleGraph.adjMatrix_mul_apply]
  rw [Finset.sum_comm]

abbrev monoWalkCount (colour : V → Bool) := walkCount (monoGraph G colour)

theorem monoWalkCount_succ (colour : V → Bool) (k : ℕ) (v : V) :
    monoWalkCount G colour (k + 1) v =
      ∑ u ∈ (G.neighborFinset v).filter (fun u => colour u = colour v),
        monoWalkCount G colour k u := by
  change walkCount (monoGraph G colour) (k + 1) v = _
  rw [walkCount_succ, mono_neighbors]

theorem walkCount_regular {d : ℕ} (regular : G.IsRegularOfDegree d)
    (k : ℕ) (v : V) : walkCount G k v = d ^ k := by
  induction k generalizing v with
  | zero => simp [walkCount_zero]
  | succ k ih =>
    rw [walkCount_succ]
    simp [ih, regular v, pow_succ']

theorem monoWalkCount_le {d : ℕ} (regular : G.IsRegularOfDegree d)
    (colour : V → Bool) (k : ℕ) (v : V) : monoWalkCount G colour k v ≤ d ^ k := by
  induction k generalizing v with
  | zero => simp [walkCount_zero]
  | succ k ih =>
    rw [monoWalkCount_succ]
    calc
      _ ≤ ∑ _u ∈ (G.neighborFinset v).filter (fun u => colour u = colour v), d ^ k :=
        Finset.sum_le_sum (fun u _ => ih u)
      _ ≤ ∑ _u ∈ G.neighborFinset v, d ^ k :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = d ^ (k + 1) := by simp [regular v, pow_succ']

/-- Group a finite sum of weights according to the fibres of a tag. -/
private theorem sum_card_filter_mul {U A R : Type*} [Fintype A] [DecidableEq A] [Semiring R]
    (s : Finset U) (tag : U → A) (f : A → R) :
    ∑ a, ((s.filter (fun u => tag u = a)).card : R) * f a =
      ∑ u ∈ s, f (tag u) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_fiberwise' s tag f

/-- A colour and the counts at all lengths from zero through the horizon. -/
abbrev LocalType (d t : ℕ) := Bool × ((k : Fin (t + 1)) → Fin (d ^ (k : ℕ) + 1))

/-- The neighbour counts are indexed by the base types, independent of their own profiles. -/
abbrev ProfileData (d t : ℕ) := LocalType d t × (LocalType d t → Fin (d + 1))

def ValidProfile {d t : ℕ} (p : ProfileData d t) : Prop :=
  (p.1.2 0 : ℕ) = 1 ∧
  (∑ b, (p.2 b : ℕ)) = d ∧
  ∀ k : Fin t,
    (p.1.2 k.succ : ℕ) =
      ∑ b, if b.1 = p.1.1 then (p.2 b : ℕ) * (b.2 k.castSucc : ℕ) else 0

abbrev Profile (d t : ℕ) := {p : ProfileData d t // ValidProfile p}

variable (colour : V → Bool)

def localType {d : ℕ} (regular : G.IsRegularOfDegree d) (t : ℕ) (v : V) :
    LocalType d t :=
  (colour v, fun k => ⟨monoWalkCount G colour k v,
    Nat.lt_succ_of_le (monoWalkCount_le G regular colour k v)⟩)

def neighborCount {A : Type*} [DecidableEq A] (tag : V → A) (v : V) (b : A) : ℕ :=
  ((G.neighborFinset v).filter (fun u => tag u = b)).card

omit [DecidableEq V] in
theorem neighborCount_le {A : Type*} [DecidableEq A] (tag : V → A) (v : V) (b : A) :
    neighborCount G tag v b ≤ G.degree v :=
  Finset.card_filter_le _ _

omit [DecidableEq V] in
theorem sum_neighborCount {A : Type*} [Fintype A] [DecidableEq A] (tag : V → A) (v : V) :
    ∑ b, neighborCount G tag v b = G.degree v := by
  simpa [neighborCount] using
    (sum_card_filter_mul (G.neighborFinset v) tag (fun _ => (1 : ℕ)))

theorem monoWalkCount_neighborCount {d t : ℕ} (regular : G.IsRegularOfDegree d)
    (v : V) (k : Fin t) :
    monoWalkCount G colour ((k : ℕ) + 1) v =
      ∑ b : LocalType d t, if b.1 = colour v then
        neighborCount G (localType G colour regular t) v b * (b.2 k.castSucc : ℕ)
      else 0 := by
  let weight (b : LocalType d t) : ℕ :=
    if b.1 = colour v then (b.2 k.castSucc : ℕ) else 0
  calc
    _ = ∑ u ∈ G.neighborFinset v, weight (localType G colour regular t u) := by
      rw [monoWalkCount_succ, Finset.sum_filter]
      rfl
    _ = ∑ b, neighborCount G (localType G colour regular t) v b * weight b :=
      (sum_card_filter_mul (G.neighborFinset v) (localType G colour regular t) weight).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      simp [weight, mul_ite]

def vertexProfile {d : ℕ} (regular : G.IsRegularOfDegree d) (t : ℕ) (v : V) :
    Profile d t :=
  ⟨(localType G colour regular t v,
      fun b => ⟨neighborCount G (localType G colour regular t) v b,
        Nat.lt_succ_of_le ((neighborCount_le G _ v b).trans (regular v).le)⟩),
    walkCount_zero _ v,
    (sum_neighborCount G _ v).trans (regular v),
    monoWalkCount_neighborCount G colour regular v⟩

def colourClass (c : Bool) : Finset V := univ.filter (fun v => colour v = c)

def Balanced : Prop :=
  (colourClass colour false).card = (colourClass colour true).card

omit [DecidableEq V] in
theorem colourClass_twice (balanced : Balanced colour) (c : Bool) :
    2 * (colourClass colour c).card = Fintype.card V := by
  have partition := sum_card_filter_mul (univ : Finset V) colour (fun _ => (1 : ℕ))
  simp only [Nat.cast_id, mul_one, Fintype.sum_bool, sum_const, nsmul_eq_mul,
    card_univ] at partition
  have h : (colourClass colour false).card + (colourClass colour true).card =
      Fintype.card V := by
    simpa [colourClass, add_comm] using partition
  unfold Balanced at balanced
  cases c <;> omega

variable {R : Type*} [Field R]

/-- A readout with a row for each starting colour, over either the rationals or the reals. -/
def readout (R : Type*) [Field R] (d t : ℕ) : (Profile d t → R) →ₗ[R] (Bool → R) where
  toFun x c := (2 / (d : R) ^ t) *
    ∑ p, x p * (if p.1.1.1 = c then ((p.1.1.2 (Fin.last t) : ℕ) : R) else 0)
  map_add' x y := by
    funext c
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a x := by
    funext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring

/-- Mass of a profile under a uniform choice among all vertices. -/
def frequency (R : Type*) [Field R] {d : ℕ} (regular : G.IsRegularOfDegree d)
    (t : ℕ) (p : Profile d t) : R :=
  ((univ.filter (fun v => vertexProfile G colour regular t v = p)).card : R) /
    (Fintype.card V : R)

theorem sum_frequency_mul {d : ℕ} (regular : G.IsRegularOfDegree d) (t : ℕ)
    (f : Profile d t → R) :
    ∑ p, frequency G colour R regular t p * f p =
      (∑ v, f (vertexProfile G colour regular t v)) / (Fintype.card V : R) := by
  simp only [frequency, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sum_card_filter_mul]

/-- The mass of stubs from base type a to base type b. -/
def stubMass {d t : ℕ} (x : Profile d t → R) (a b : LocalType d t) : R :=
  ∑ p, x p * (if p.1.1 = a then ((p.1.2 b : ℕ) : R) else 0)

def colourMass {d t : ℕ} (x : Profile d t → R) (c : Bool) : R :=
  ∑ p, x p * (if p.1.1.1 = c then 1 else 0)

def Feasible {F : Type*} [Field F] [LE F] {d t : ℕ} (x : Profile d t → F) : Prop :=
  (∀ p, 0 ≤ x p) ∧
  (∀ c, colourMass x c = 1 / 2) ∧
  (∀ a b, stubMass x a b = stubMass x b a)

omit [DecidableEq V] in
private theorem neighborCount_indicator {A : Type*} [DecidableEq A] (tag : V → A) (v : V) (b : A) :
    (neighborCount G tag v b : R) =
      ∑ u, if G.Adj v u ∧ tag u = b then 1 else 0 := by
  rw [neighborCount, G.neighborFinset_eq_filter, Finset.filter_filter]
  exact Finset.natCast_card_filter _ _

theorem stubMass_frequency_symm {d t : ℕ} (regular : G.IsRegularOfDegree d)
    (a b : LocalType d t) :
    stubMass (frequency G colour R regular t) a b =
      stubMass (frequency G colour R regular t) b a := by
  let tag := localType G colour regular t
  simp only [stubMass, sum_frequency_mul]
  congr 1
  change (∑ v, if tag v = a then (neighborCount G tag v b : R) else 0) =
    ∑ v, if tag v = b then (neighborCount G tag v a : R) else 0
  simp only [neighborCount_indicator, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  by_cases ha : tag v = a <;> by_cases hb : tag u = b <;>
    simp [ha, hb, G.adj_comm u v]

/-- Survival mass from a fixed start, using the uniform transition at each step. -/
def survival (d : ℕ) : ℕ → V → ℚ
  | 0, _ => 1
  | k + 1, v =>
    (∑ u ∈ (G.neighborFinset v).filter (fun u => colour u = colour v),
      survival d k u) / d

/-- Average survival under the uniform distribution on the starting colour class. -/
def probability (d t : ℕ) (c : Bool) : ℚ :=
  (∑ v ∈ colourClass colour c, survival G colour d t v) / (colourClass colour c).card

theorem survival_eq_count (d k : ℕ) (v : V) :
    survival G colour d k v = (monoWalkCount G colour k v : ℚ) / (d : ℚ) ^ k := by
  induction k generalizing v with
  | zero => simp [survival, walkCount_zero]
  | succ k ih =>
    rw [survival, monoWalkCount_succ]
    simp_rw [ih]
    rw [← Finset.sum_div, Nat.cast_sum, div_div, pow_succ]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem monoWalk_support {v u : V} (p : (monoGraph G colour).Walk v u) :
    ∀ x ∈ p.support, colour x = colour v := by
  induction p with
  | nil => simp
  | cons h p ih =>
    intro x hx
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact (ih x hx).trans h.2.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem monoWalk_edges {v u : V} (p : G.Walk v u)
    (h : ∀ x ∈ p.support, colour x = colour v) :
    ∀ e ∈ p.edges, e ∈ (monoGraph G colour).edgeSet := by
  induction p with
  | nil => simp
  | @cons v w u hvw p ih =>
    have hw : colour w = colour v := h w (by simp [p.start_mem_support])
    intro e he
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨hvw, hw.symm⟩
    · exact ih (fun x hx => (h x (List.mem_cons_of_mem _ hx)).trans hw.symm) e he

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private def monoWalkEquiv (v u : V) (t : ℕ) :
    {p : (monoGraph G colour).Walk v u // p.length = t} ≃
      {p : {w : G.Walk v u // w.length = t} //
        ∀ x ∈ p.1.support, colour x = colour v} where
  toFun p :=
    let hle : monoGraph G colour ≤ G := fun _ _ h => h.1
    let hG e he := SimpleGraph.edgeSet_mono hle (p.1.edges_subset_edgeSet he)
    ⟨⟨p.1.transfer G hG, by simpa using p.2⟩, by
      simpa using monoWalk_support G colour p.1⟩
  invFun p := ⟨p.1.1.transfer (monoGraph G colour) (monoWalk_edges G colour p.1.1 p.2),
    by simpa using p.1.2⟩
  left_inv p := Subtype.ext (by simp [SimpleGraph.Walk.transfer_self])
  right_inv p := Subtype.ext (Subtype.ext (by simp [SimpleGraph.Walk.transfer_self]))

/-- The numerator counts original-graph walks whose entire support has the starting colour. -/
theorem probability_eq_walk_ratio {d : ℕ} (regular : G.IsRegularOfDegree d)
    (t : ℕ) (c : Bool) :
    probability G colour d t c =
      (∑ v ∈ colourClass colour c, ∑ u, (Fintype.card
        {p : {w : G.Walk v u // w.length = t} //
          ∀ x ∈ p.1.support, colour x = colour v} : ℚ)) /
        (∑ v ∈ colourClass colour c, ∑ u,
          (Fintype.card {p : G.Walk v u // p.length = t} : ℚ)) := by
  have hmono (v : V) : monoWalkCount G colour t v =
      ∑ u, Fintype.card {p : {w : G.Walk v u // w.length = t} //
        ∀ x ∈ p.1.support, colour x = colour v} := by
    rw [show monoWalkCount G colour t v = walkCount (monoGraph G colour) t v from rfl,
      walkCount_eq_card]
    exact Finset.sum_congr rfl fun u _ => Fintype.card_congr (monoWalkEquiv G colour v u t)
  have htotal (v : V) : (∑ u, (Fintype.card {p : G.Walk v u // p.length = t} : ℚ)) =
      (d : ℚ) ^ t := by
    rw [← Nat.cast_sum, ← walkCount_eq_card, walkCount_regular G regular, Nat.cast_pow]
  simp_rw [htotal]
  unfold probability
  simp_rw [← Nat.cast_sum, ← hmono, survival_eq_count]
  rw [← Finset.sum_div, div_div, Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.cast_sum]

theorem probability_eq_readout [Nonempty V] {d : ℕ} (regular : G.IsRegularOfDegree d)
    (hd : 0 < d) (balanced : Balanced colour) (t : ℕ) (c : Bool) :
    probability G colour d t c =
      readout ℚ d t (frequency G colour ℚ regular t) c := by
  have hc : 2 * ((colourClass colour c).card : ℚ) = (Fintype.card V : ℚ) := by
    exact_mod_cast colourClass_twice colour balanced c
  have hn : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hclass : ((colourClass colour c).card : ℚ) ≠ 0 := by
    intro he
    exact hn (by simpa [he] using hc.symm)
  have hdegree : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold probability readout
  change _ = (2 / (d : ℚ) ^ t) * (∑ p, frequency G colour ℚ regular t p *
    (if p.1.1.1 = c then ((p.1.1.2 (Fin.last t) : ℕ) : ℚ) else 0))
  rw [sum_frequency_mul]
  change _ = (2 / (d : ℚ) ^ t) *
    ((∑ v, if colour v = c then (monoWalkCount G colour t v : ℚ) else 0) /
      (Fintype.card V : ℚ))
  simp_rw [survival_eq_count]
  rw [← Finset.sum_div, ← Finset.sum_filter, ← hc]
  change _ = (2 / (d : ℚ) ^ t) *
    ((∑ v ∈ colourClass colour c, (monoWalkCount G colour t v : ℚ)) /
      (2 * ((colourClass colour c).card : ℚ)))
  field_simp

theorem feasible_frequency [Nonempty V] {d t : ℕ} (regular : G.IsRegularOfDegree d)
    (balanced : Balanced colour) : Feasible (frequency G colour ℚ regular t) := by
  refine ⟨fun p => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_, ?_⟩
  · intro c
    simp only [colourMass, sum_frequency_mul]
    change (∑ v, if colour v = c then (1 : ℚ) else 0) / (Fintype.card V : ℚ) = 1 / 2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : 2 * ((colourClass colour c).card : ℚ) = (Fintype.card V : ℚ) := by
      exact_mod_cast colourClass_twice colour balanced c
    have hn : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change ((colourClass colour c).card : ℚ) / (Fintype.card V : ℚ) = 1 / 2
    exact (div_eq_div_iff hn (by norm_num)).mpr (by simpa [mul_comm] using hc)
  · exact stubMass_frequency_symm G colour regular

/-- The probability pair of every admissible graph is the readout of feasible rational weights. -/
theorem exists_feasible_probability [Nonempty V] {d : ℕ} (regular : G.IsRegularOfDegree d)
    (hd : 0 < d) (balanced : Balanced colour) (t : ℕ) :
    ∃ x : Profile d t → ℚ, Feasible x ∧ probability G colour d t = readout ℚ d t x :=
  ⟨frequency G colour ℚ regular t, feasible_frequency G colour regular balanced,
    funext (probability_eq_readout G colour regular hd balanced t)⟩

end GrayJohnson
