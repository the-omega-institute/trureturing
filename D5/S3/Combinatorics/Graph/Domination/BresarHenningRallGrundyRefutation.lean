/- GID: D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.claim; result=D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.result; claim=D5/S3/Combinatorics/Graph/Domination/BresarHenningRallGrundyRefutation.claim
   digest: Prime-field incidence graphs refute a uniform linear lower bound on Grundy total domination. -/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Choose
import D5.S3.Combinatorics.Graph.SubQuorum.C4RepresentativeBounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import D5.S3.Geometry.FiniteGeometry.AffinePlaneLines
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-! # Grundy total domination in bipartite graphs without four-cycles

The legal sequence and maximum are those of Brešar, Henning and Rall,
*Total dominating sequences in graphs*, arXiv:1601.07525v1, p. 2.
The target is §9, Question 1. Earlier point–line incidence bounds of
Vinh and of De Winter, Schillewaert and Verstraete also imply the
negative answer via the prefix and fresh-neighbor rectangle.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Domination.BresarHenningRallGrundyRefutation

variable {V : Type} (G : SimpleGraph V) {m : ℕ}

/-- The paper explicitly requires freshness at indices 2 through m. -/
private def PaperLegal (v : Fin m → V) : Prop :=
  Function.Injective v ∧
    ∀ i, 0 < i.val → ∃ w, G.Adj (v i) w ∧ ∀ j, j < i → ¬ G.Adj (v j) w

private def PaperTotal (v : Fin m → V) : Prop :=
  PaperLegal G v ∧ ∀ w, ∃ i, G.Adj (v i) w

private def Witnesses (v w : Fin m → V) : Prop :=
  (∀ i, G.Adj (v i) (w i)) ∧ ∀ i j, j < i → ¬ G.Adj (v j) (w i)

private theorem Witnesses.injective_left {v w : Fin m → V} (h : Witnesses G v w) :
    Function.Injective v := by
  intro i j he
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (h.2 j i hij (he.symm ▸ h.1 j)).elim
  · rfl
  · exact (h.2 i j hji (he ▸ h.1 i)).elim

private theorem Witnesses.injective_right {v w : Fin m → V} (h : Witnesses G v w) :
    Function.Injective w := by
  intro i j he
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (h.2 j i hij (he ▸ h.1 i)).elim
  · rfl
  · exact (h.2 i j hji (he.symm ▸ h.1 j)).elim

private theorem paperLegal_iff_witnesses (hG : ∀ x, ∃ y, G.Adj x y) (v : Fin m → V) :
    PaperLegal G v ↔ ∃ w, Witnesses G v w := by
  constructor
  · intro h
    have hw (i : Fin m) : ∃ w, G.Adj (v i) w ∧ ∀ j, j < i → ¬ G.Adj (v j) w := by
      by_cases hi : 0 < i.val
      · exact h.2 i hi
      · obtain ⟨w, hw⟩ := hG (v i)
        refine ⟨w, hw, ?_⟩
        intro j hj
        have : j.val < i.val := hj
        omega
    choose w hw using hw
    exact ⟨w, fun i => (hw i).1, fun i => (hw i).2⟩
  · rintro ⟨w, hw⟩
    exact ⟨hw.injective_left G, fun i _ => ⟨w i, hw.1 i, hw.2 i⟩⟩

private theorem witness_rectangle {v w : Fin m → V} (h : Witnesses G v w)
    (color : V → Bool) (hcolor : ∀ {x y}, G.Adj x y → color x ≠ color y)
    (c : Bool) (k : ℕ)
    (hk : k ≤ (Finset.univ.filter (fun i => color (v i) = c)).card) :
    ∃ S T : Finset V,
      S.card = k ∧
      T.card = (Finset.univ.filter (fun i => color (v i) = c)).card - k ∧
      (∀ x ∈ S, color x = c) ∧ (∀ y ∈ T, color y ≠ c) ∧
      ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := by
  classical
  let I := Finset.univ.filter (fun i => color (v i) = c)
  let rank := I.orderEmbOfFin rfl
  let pre (i : Fin k) : Fin I.card := ⟨i, lt_of_lt_of_le i.isLt hk⟩
  let post (i : Fin (I.card - k)) : Fin I.card := ⟨k + i.val, by omega⟩
  have hpre : Function.Injective pre := fun i j e => Fin.ext (congrArg (fun a : Fin I.card => a.val) e)
  have hpost : Function.Injective post :=
    fun i j e => Fin.ext (Nat.add_left_cancel (congrArg (fun a : Fin I.card => a.val) e))
  have hr (i : Fin I.card) : color (v (rank i)) = c :=
    (Finset.mem_filter.mp (I.orderEmbOfFin_mem rfl i)).2
  let S := Finset.univ.image (v ∘ rank ∘ pre)
  let T := Finset.univ.image (w ∘ rank ∘ post)
  refine ⟨S, T, ?_, ?_, ?_, ?_, ?_⟩
  · simp [S, Finset.card_image_of_injective _ ((h.injective_left G).comp
      (rank.injective.comp hpre))]
  · simp [T, I, Finset.card_image_of_injective _ ((h.injective_right G).comp
      (rank.injective.comp hpost))]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hr _
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact fun he => hcolor (h.1 _) ((hr _).trans he.symm)
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    apply h.2 _ _ (rank.strictMono ?_)
    change i.val < k + j.val
    omega

end D5.S3.Combinatorics.Graph.Domination.BresarHenningRallGrundyRefutation

namespace D5.S3.Combinatorics.Graph.Domination.BresarHenningRallGrundyRefutation
open D5.S3.Combinatorics.Graph.SubQuorum.C4FreeRepresentatives
open scoped BigOperators

private theorem mul_pred_int (b : ℕ) :
    ((b * (b - 1) : ℕ) : ℤ) = (b : ℤ) * ((b : ℤ) - 1) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b)]
    simp

private theorem rectangle_product {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : NoFourCycle G.Adj)
    (q : ℕ) (U S T : Finset V) (hU : U.card = q^2) (hdis : Disjoint U S)
    (hreg : ∀ x ∈ S, (U.filter (G.Adj x)).card = q)
    (hT : T ⊆ U) (hzero : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) :
    S.card * T.card ≤ q^2 * (q - 1) := by
  let n (z : V) := (S.filter (G.Adj z)).card
  let d (z : V) : ℤ := n z
  let t : ℤ := S.card
  let s : ℤ := T.card
  let p : ℤ := q
  have hfirstNat : ∑ z ∈ U, n z = S.card * q := by
    calc
      _ = ∑ x ∈ S, (U.filter (G.Adj x)).card := by
        simpa only [n, Finset.bipartiteAbove, Finset.bipartiteBelow, G.adj_comm] using
          (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := S) (t := U)).symm
      _ = _ := by simp [Finset.sum_congr rfl hreg]
  have hfirst : ∑ z ∈ U, d z = t * p := by
    dsimp [d, t, p]
    exact_mod_cast hfirstNat
  have hsecond : (∑ z ∈ U, (d z)^2) ≤ t^2 + (p - 1) * t := by
    have hpNat := pair_packing G hfree U S hdis
    have hpInt : ((∑ z ∈ U, n z * (n z - 1) : ℕ) : ℤ) ≤
        ((S.card * (S.card - 1) : ℕ) : ℤ) := by exact_mod_cast hpNat
    simp only [Nat.cast_sum, mul_pred_int] at hpInt
    change (∑ z ∈ U, d z * (d z - 1)) ≤ t * (t - 1) at hpInt
    simp only [mul_sub, mul_one, ← pow_two, Finset.sum_sub_distrib, hfirst] at hpInt
    linarith
  have hzeroD : ∀ z ∈ T, d z = 0 := by
    intro z hz
    have hempty : S.filter (G.Adj z) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hzx
      exact hzero x hx z hz hzx.symm
    simp [d, n, hempty]
  let energy (z : V) := (p * d z - t)^2
  have hbelow : s * t^2 ≤ ∑ z ∈ U, energy z := by
    calc
      _ = ∑ z ∈ T, energy z := by
        have hval : ∀ z ∈ T, energy z = t^2 := by
          intro z hz
          simp [energy, hzeroD z hz]
        rw [Finset.sum_congr rfl hval]
        simp [s]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT (fun z _ _ => sq_nonneg _)
  have hcard : (U.card : ℤ) = p^2 := by
    dsimp [p]
    exact_mod_cast hU
  have hexpand : ∑ z ∈ U, energy z = p^2 * ((∑ z ∈ U, (d z)^2) - t^2) := by
    have hval (z : V) : energy z = p^2 * (d z)^2 - (2*p*t) * d z + t^2 := by
      dsimp [energy]
      ring
    simp only [hval, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, hfirst, hcard]
    ring
  have hbound : s * t^2 ≤ p^2 * (p - 1) * t := by
    rw [hexpand] at hbelow
    have h := mul_le_mul_of_nonneg_left
      (show (∑ z ∈ U, (d z)^2) - t^2 ≤ (p - 1) * t by linarith) (sq_nonneg p)
    linear_combination hbelow + h
  by_cases ht : S.card = 0
  · simp [ht]
  by_cases hp : q = 0
  · have hempty : U = ∅ := by simpa [hp] using hU
    have hTempty : T = ∅ := Finset.subset_empty.mp (hempty ▸ hT)
    simp [hTempty]
  have htpos : 0 < t := by
    dsimp [t]
    exact_mod_cast Nat.pos_of_ne_zero ht
  have hcancel : t * s ≤ p^2 * (p - 1) := by
    apply le_of_mul_le_mul_right _ htpos
    calc
      (t * s) * t = s * t^2 := by ring
      _ ≤ _ := hbound
  have hp1 : 1 ≤ q := Nat.pos_of_ne_zero hp
  have hcast : ((S.card * T.card : ℕ) : ℤ) ≤ ((q^2 * (q-1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hp1]
    exact hcancel
  exact Int.ofNat_le.mp hcast

end D5.S3.Combinatorics.Graph.Domination.BresarHenningRallGrundyRefutation

namespace D5.S3.Combinatorics.Graph.Domination.BresarHenningRallGrundyRefutation
open D5.S3.Geometry.FiniteGeometry.AffinePlaneLines
open D5.S3.Combinatorics.Graph.SubQuorum.C4FreeRepresentatives

private abbrev Coordinates (F : Type) := F × F
private abbrev Vertex (F : Type) := Coordinates F ⊕ Coordinates F

private def incident {F : Type} [Field F] (pt line : Coordinates F) : Prop :=
  pt ∈ AffineLine.graph line.1 line.2

private def planeAdj {F : Type} [Field F] : Vertex F → Vertex F → Prop
  | .inl pt, .inr line => incident pt line
  | .inr line, .inl pt => incident pt line
  | _, _ => False

private def plane (F : Type) [Field F] : SimpleGraph (Vertex F) where
  Adj := planeAdj
  symm := by constructor; intro x y; cases x <;> cases y <;> exact id
  loopless := by constructor; intro x; cases x <;> exact id

private instance planeAdjDecidable {F : Type} [Field F] [DecidableEq F] : DecidableRel (plane F).Adj := by
  intro x y
  cases x <;> cases y
  · exact isFalse id
  · exact decEq _ _
  · exact decEq _ _
  · exact isFalse id

private def side {F : Type} : Vertex F → Bool
  | .inl _ => false
  | .inr _ => true

private theorem plane_bipartite {F : Type} [Field F] {x y : Vertex F}
    (h : (plane F).Adj x y) : side x ≠ side y := by
  cases x <;> cases y <;> simp_all [plane, planeAdj, side]

private theorem line_unique {F : Type} [Field F] {a b l k : Coordinates F}
    (hne : a ≠ b) (hal : incident a l) (hbl : incident b l)
    (hak : incident a k) (hbk : incident b k) : l = k := by
  obtain ⟨u, _, hu⟩ := exists_unique_line_through_distinct_points a b hne
  have he := (hu _ ⟨hal, hbl⟩).trans (hu _ ⟨hak, hbk⟩).symm
  cases l; cases k
  simpa using he

private theorem plane_c4free (F : Type) [Field F] : NoFourCycle (plane F).Adj := by
  intro a b x y hab hxy _ _ _ _ hax hay hbx hby
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp_all only [plane, planeAdj]
  · exact hxy (congrArg Sum.inr (line_unique (fun he => hab (congrArg Sum.inl he)) hax hbx hay hby))
  · exact hab (congrArg Sum.inr (line_unique (fun he => hxy (congrArg Sum.inl he)) hax hay hbx hby))

private theorem plane_has_neighbor {F : Type} [Field F] (v : Vertex F) :
    ∃ w, (plane F).Adj v w := by
  cases v with
  | inl pt =>
      exact ⟨Sum.inr (0, pt.2), by change pt.2 = 0 * pt.1 + pt.2; simp⟩
  | inr line =>
      exact ⟨Sum.inl (0, line.2), by change line.2 = line.1 * 0 + line.2; simp⟩

private theorem plane_degree {F : Type} [Field F] [Fintype F] [DecidableEq F] (v : Vertex F) :
    (plane F).degree v = Fintype.card F := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  cases v with
  | inl pt =>
      let f (a : F) : Vertex F := Sum.inr (a, pt.2 - a * pt.1)
      have hi : Function.Injective f := by
        intro a b he
        exact congrArg Prod.fst (Sum.inr.inj he)
      have he : Finset.univ.filter ((plane F).Adj (.inl pt)) = Finset.univ.image f := by
        ext v
        rw [Finset.mem_filter]
        cases v with
        | inl p => simp [plane, planeAdj, f]
        | inr l =>
            rcases l with ⟨a,b⟩
            simp only [Finset.mem_univ, true_and, Finset.mem_image,
              plane, planeAdj, f, Sum.inr.injEq, Prod.mk.injEq]
            change pt.2 = a * pt.1 + b ↔ ∃ x : F, x = a ∧ pt.2 - x * pt.1 = b
            constructor
            · intro h
              exact ⟨a, rfl, by linear_combination h⟩
            · rintro ⟨_, rfl, h⟩
              linear_combination h
      rw [he, Finset.card_image_of_injective _ hi, Finset.card_univ]
  | inr line =>
      let f (x : F) : Vertex F := Sum.inl (x, line.1 * x + line.2)
      have hi : Function.Injective f := by
        intro x y he
        exact congrArg Prod.fst (Sum.inl.inj he)
      have he : Finset.univ.filter ((plane F).Adj (.inr line)) = Finset.univ.image f := by
        ext v
        rw [Finset.mem_filter]
        cases v with
        | inr l => simp [plane, planeAdj, f]
        | inl pt =>
            rcases pt with ⟨x,y⟩
            simp only [Finset.mem_univ, true_and, Finset.mem_image,
              plane, planeAdj, f, Sum.inl.injEq, Prod.mk.injEq]
            change y = line.1 * x + line.2 ↔ ∃ u : F, u = x ∧ line.1 * u + line.2 = y
            exact ⟨fun h => ⟨x, rfl, h.symm⟩, by rintro ⟨_, rfl, h⟩; exact h.symm⟩
      rw [he, Finset.card_image_of_injective _ hi, Finset.card_univ]

private theorem plane_side_card (F : Type) [Fintype F] (c : Bool) :
    (Finset.univ.filter (fun x : Vertex F => side x = c)).card = (Fintype.card F)^2 := by
  classical
  cases c
  · have h : Finset.univ.filter (fun x : Vertex F => side x = false) =
        Finset.univ.image (Sum.inl : Coordinates F → Vertex F) := by
      ext x
      rw [Finset.mem_filter]
      cases x <;> simp [side]
    rw [h, Finset.card_image_of_injective _ Sum.inl_injective]
    simp [pow_two]
  · have h : Finset.univ.filter (fun x : Vertex F => side x = true) =
        Finset.univ.image (Sum.inr : Coordinates F → Vertex F) := by
      ext x
      rw [Finset.mem_filter]
      cases x <;> simp [side]
    rw [h, Finset.card_image_of_injective _ Sum.inr_injective]
    simp [pow_two]

end D5.S3.Combinatorics.Graph.Domination.BresarHenningRallGrundyRefutation

namespace D5.S3.Combinatorics.Graph.Domination.BresarHenningRallGrundyRefutation
open D5.S3.Combinatorics.Graph.SubQuorum.C4FreeRepresentatives

private theorem side_length_square (m : ℕ) :
    m^2 ≤ 4 * ((m / 2) * (m - m / 2)) + 1 := by
  have hm : m = 2 * (m / 2) + m % 2 := by omega
  have hsub : m - m / 2 = m / 2 + m % 2 := by omega
  have hparity : m % 2 = 0 ∨ m % 2 = 1 := by omega
  generalize m / 2 = k at *
  rw [hsub]
  rcases hparity with he | he <;> rw [he] at hm ⊢ <;> rw [hm] <;> nlinarith

private theorem witness_length_square {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Bool) (hcolor : ∀ {x y}, G.Adj x y → color x ≠ color y)
    (hfree : NoFourCycle G.Adj)
    (q : ℕ) (hq : 1 ≤ q) (hdeg : ∀ x, G.degree x = q)
    (hsize : ∀ c, (Finset.univ.filter (fun x => color x = c)).card = q^2)
    {m : ℕ} {v w : Fin m → V} (h : Witnesses G v w) :
    m^2 ≤ 16*q^3 := by
  let length (c : Bool) := (Finset.univ.filter (fun i => color (v i) = c)).card
  have hsplit : length false + length true = m := by
    have hp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i => color (v i) = false)
    have he : (Finset.univ.filter (fun i : Fin m => ¬color (v i) = false)) =
        Finset.univ.filter (fun i => color (v i) = true) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      cases color (v i) <;> simp
    rw [he] at hp
    simpa [length] using hp
  have hside (c : Bool) : (length c)^2 ≤ 4*(q^2*(q-1)) + 1 := by
    obtain ⟨S,T,hS,hT,hSc,hTc,hzero⟩ := witness_rectangle G h color hcolor c
      (length c / 2) (by change _ ≤ length c; omega)
    let U := Finset.univ.filter (fun x => color x = !c)
    have hcol (x : V) (hx : color x ≠ c) : color x = !c := by
      cases he : color x <;> cases c <;> simp_all
    have hTS : T ⊆ U := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol x (hTc x hx)⟩
    have hdis : Disjoint U S := by
      apply Finset.disjoint_left.mpr
      intro x hxU hxS
      have he := (Finset.mem_filter.mp hxU).2
      rw [hSc x hxS] at he
      cases c <;> simp at he
    have hreg (x : V) (hx : x ∈ S) : (U.filter (G.Adj x)).card = q := by
      have he : U.filter (G.Adj x) = G.neighborFinset x := by
        rw [SimpleGraph.neighborFinset_eq_filter]
        ext y
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨And.right, fun hxy => ⟨hcol y ?_, hxy⟩⟩
        rw [← hSc x hx]
        exact (hcolor hxy).symm
      rw [he, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
    have hp := rectangle_product G hfree q U S T (hsize _) hdis hreg hTS hzero
    rw [hS, hT] at hp
    exact (side_length_square _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hp) 1)
  have ha := hside false
  have hb := hside true
  have hsq (a b : ℕ) : (a+b)^2 ≤ 2*a^2+2*b^2 := by
    have hZ : ((a : ℤ)+(b : ℤ))^2 ≤ 2*(a : ℤ)^2+2*(b : ℤ)^2 := by
      nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    exact_mod_cast hZ
  calc
    m^2 = (length false + length true)^2 := by rw [hsplit]
    _ ≤ 2*(length false)^2 + 2*(length true)^2 := hsq _ _
    _ ≤ 16*(q^2*(q-1)) + 4 := by omega
    _ ≤ 16*q^3 := by
      have hid : q^2*(q-1) + q^2 = q^3 := by
        calc
          _ = q^2 * ((q-1)+1) := by ring
          _ = q^3 := by rw [Nat.sub_add_cancel hq]; ring
      have hq2 : 1 ≤ q^2 := Nat.one_le_pow 2 q hq
      omega

private noncomputable def grundyTotal {V : Type} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => ∃ v : Fin m → V, PaperTotal G v) (Fintype.card V)

private theorem total_length_le_grundy {V : Type} [Fintype V] (G : SimpleGraph V)
    {m : ℕ} {v : Fin m → V} (hv : PaperTotal G v) :
    m ≤ grundyTotal G := by
  classical
  unfold grundyTotal
  exact Nat.le_findGreatest (by simpa using Fintype.card_le_of_injective v hv.1.1) ⟨v, hv⟩

private theorem grundy_attained {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : ∀ x, ∃ y, G.Adj x y) :
    ∃ v : Fin (grundyTotal G) → V, PaperTotal G v := by
  classical
  let P (m : ℕ) := ∃ v w : Fin m → V, Witnesses G v w
  let k := Nat.findGreatest P (Fintype.card V)
  have hzero : P 0 := ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) hzero
  obtain ⟨v,w,hw⟩ := hk
  have htotal : PaperTotal G v := by
    refine ⟨(paperLegal_iff_witnesses G hG v).mpr ⟨w,hw⟩, ?_⟩
    intro y
    by_contra! hy
    obtain ⟨x,hx⟩ := hG y
    have hnew : Witnesses G (Fin.snoc v x) (Fin.snoc w y) := by
      constructor
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using hx.symm
        | cast i => simpa using hw.1 i
      · intro i j hji
        induction i using Fin.lastCases with
        | last =>
            induction j using Fin.lastCases with
            | last => exact (lt_irrefl _ hji).elim
            | cast j => simpa using hy j
        | cast i =>
            induction j using Fin.lastCases with
            | last => exact ((not_lt_of_ge (Fin.le_last _)) hji).elim
            | cast j => simpa using hw.2 i j (by simpa using hji)
    have hcap : k+1 ≤ Fintype.card V := by
      simpa using Fintype.card_le_of_injective _ (hnew.injective_left G)
    have hbound : k+1 ≤ k :=
      Nat.le_findGreatest hcap (show P (k+1) from ⟨_,_,hnew⟩)
    omega
  have hle : k ≤ grundyTotal G := total_length_le_grundy G htotal
  have hge : grundyTotal G ≤ k := by
    unfold grundyTotal
    by_cases hn : Nat.findGreatest (fun m => ∃ v : Fin m → V, PaperTotal G v) (Fintype.card V) = 0
    · rw [hn]
      exact Nat.zero_le _
    · have h := Nat.findGreatest_eq_iff.mp (Eq.refl (Nat.findGreatest
          (fun m => ∃ v : Fin m → V, PaperTotal G v) (Fintype.card V)))
      obtain ⟨v,hv⟩ := h.2.1 hn
      obtain ⟨w, hw⟩ := (paperLegal_iff_witnesses G hG v).mp hv.1
      exact Nat.le_findGreatest h.1 (show P _ from ⟨v,w,hw⟩)
  rw [Nat.le_antisymm hge hle]
  exact ⟨v,htotal⟩

private theorem grundy_square (p : ℕ) [Fact p.Prime] :
    (grundyTotal (plane (ZMod p)))^2 ≤ 16*p^3 := by
  classical
  let G := plane (ZMod p)
  have hq : 1 ≤ p := (Fact.out : p.Prime).pos
  obtain ⟨v,hv⟩ := grundy_attained G plane_has_neighbor
  obtain ⟨w,hw⟩ := (paperLegal_iff_witnesses G plane_has_neighbor v).mp hv.1
  exact witness_length_square G side plane_bipartite (plane_c4free _) p hq
    (fun x => by rw [plane_degree, ZMod.card])
    (fun b => by rw [plane_side_card, ZMod.card]) hw

private theorem question_one_negative (c : ℝ) (hc : 0 < c) :
    ∃ (p : ℕ) (hp : p.Prime),
      let _ : Fact p.Prime := ⟨hp⟩
      (plane (ZMod p)).IsBipartite ∧ NoFourCycle (plane (ZMod p)).Adj ∧
      (∀ x, 2 ≤ (plane (ZMod p)).degree x) ∧
      (grundyTotal (plane (ZMod p)) : ℝ) < c * (Fintype.card (Vertex (ZMod p)) : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / c^2)
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  let _ : Fact p.Prime := ⟨hp⟩
  have hbip : (plane (ZMod p)).IsBipartite := by
    apply SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    refine ⟨{v | side v = false}, {v | side v = true}, ?_, ?_⟩
    · exact Set.disjoint_left.mpr (fun x h0 h1 => Bool.false_ne_true (h0.symm.trans h1))
    · intro x y hxy
      have hs := plane_bipartite hxy
      cases h0 : side x <;> cases h1 : side y <;> simp_all
  refine ⟨p,hp,hbip,plane_c4free _,fun x => ?_,?_⟩
  · rw [plane_degree, ZMod.card]
    exact hp.two_le
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcp : 4 < c^2 * p := by
    have hp' : (n : ℝ) ≤ p := by exact_mod_cast hnp
    have h := (div_lt_iff₀ (sq_pos_of_pos hc)).mp (hn.trans_le hp')
    simpa [mul_comm] using h
  have hs : (grundyTotal (plane (ZMod p)) : ℝ)^2 ≤ 16*(p : ℝ)^3 := by
    exact_mod_cast grundy_square p
  have ht : 16*(p : ℝ)^3 < (c * (2*(p : ℝ)^2))^2 := by
    have h := mul_lt_mul_of_pos_right hcp (show 0 < 4*(p : ℝ)^3 by positivity)
    linear_combination h
  have hcard : Fintype.card (Vertex (ZMod p)) = 2*p^2 := by
    simp [Vertex, Coordinates, Fintype.card_sum, Fintype.card_prod, ZMod.card, pow_two, two_mul]
  simp only [hcard, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  by_contra! hh
  have hf := mul_self_le_mul_self (show 0 ≤ c*(2*(p : ℝ)^2) by positivity) hh
  rw [← pow_two, ← pow_two] at hf
  exact (not_lt_of_ge hf) (hs.trans_lt ht)

open D5.S3.Combinatorics.Graph.SubQuorum.C4FreeRepresentatives

/-- The uniform lower bound asked for in Question 1. Finite graphs can be
represented on small vertex types by labeling their vertices. -/
noncomputable def claim : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBipartite → NoFourCycle G.Adj → (∀ x, 2 ≤ G.degree x) →
      c * (Fintype.card V : ℝ) ≤ (grundyTotal G : ℝ)

/-- Prime-field point–line incidence graphs disprove the uniform lower bound. -/
theorem result : ¬ claim := by
  rintro ⟨c, hc, h⟩
  obtain ⟨p, hp, hbip, hfree, hdegree, hsmall⟩ := question_one_negative c hc
  let _ : Fact p.Prime := ⟨hp⟩
  exact (not_lt_of_ge (h (Vertex (ZMod p)) (plane (ZMod p)) hbip hfree hdegree)) hsmall

end D5.S3.Combinatorics.Graph.Domination.BresarHenningRallGrundyRefutation
