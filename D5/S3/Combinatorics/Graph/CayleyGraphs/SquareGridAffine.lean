/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridAffine
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/SquareGridAffine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Affine rigidity and the host order bound at degree four. -/

import D5.S3.Combinatorics.Graph.Products.CayleyIndependence
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
Interior saturation forces affine coordinates. Inducedness restricts their integer kernel,
which gives a square or tilted rectangle of distinct host vertices.
-/

namespace CayleyGridAffine

open SimpleGraph
open scoped Classical

/-- The square grid with side length `r`. -/
private abbrev grid (r : ℕ) : SimpleGraph (Fin r × Fin r) :=
  (pathGraph r).boxProd (pathGraph r)

variable {r : ℕ} {A : Type*} [AddCommGroup A]

private abbrev Consecutive (i j : Fin r) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

private def Inner (i : Fin r) : Prop := 0 < i.val ∧ i.val + 1 < r

private abbrev Interior (p : Fin r × Fin r) : Prop := Inner p.1 ∧ Inner p.2

private theorem adj_iff {p q : Fin r × Fin r} :
    (grid r).Adj p q ↔
      (Consecutive p.1 q.1 ∧ p.2 = q.2) ∨ (Consecutive p.2 q.2 ∧ p.1 = q.1) := by
  simp only [grid, boxProd_adj, pathGraph_adj]

private theorem horizontal_adj {i i' j : Fin r} (h : Consecutive i i') :
    (grid r).Adj (i, j) (i', j) :=
  adj_iff.mpr (Or.inl ⟨h, rfl⟩)

private theorem vertical_adj {i j j' : Fin r} (h : Consecutive j j') :
    (grid r).Adj (i, j) (i, j') :=
  adj_iff.mpr (Or.inr ⟨h, rfl⟩)

private theorem adj_swap (p q : Fin r × Fin r) :
    (grid r).Adj p.swap q.swap ↔ (grid r).Adj p q := by
  simp only [adj_iff, Prod.fst_swap, Prod.snd_swap, or_comm]

private theorem common_horizontal {l i u j : Fin r}
    (hli : l.val + 1 = i.val) (hiu : i.val + 1 = u.val)
    {q : Fin r × Fin r} (hl : (grid r).Adj (l, j) q)
    (hu : (grid r).Adj (u, j) q) : q = (i, j) := by
  rw [adj_iff] at hl hu
  dsimp only [Prod.fst, Prod.snd] at hl hu
  rcases hl with ⟨hl, hy⟩ | ⟨_, hx⟩ <;>
    rcases hu with ⟨hu, _⟩ | ⟨_, hx'⟩
  · refine Prod.ext (Fin.ext ?_) hy.symm
    change q.1.val = i.val
    rcases hl with hl | hl <;> rcases hu with hu | hu <;> omega
  · have := congrArg Fin.val hx'
    omega
  · have := congrArg Fin.val hx
    omega
  · have := congrArg Fin.val (hx.trans hx'.symm)
    omega

private theorem common_diagonal {i i' j j' : Fin r}
    (_hi : Consecutive i i') (hj : Consecutive j j')
    {q : Fin r × Fin r} (hp : (grid r).Adj (i, j) q)
    (hz : (grid r).Adj (i', j') q) : q = (i', j) ∨ q = (i, j') := by
  rw [adj_iff] at hp hz
  dsimp only [Prod.fst, Prod.snd] at hp hz
  rcases hp with ⟨_, hy⟩ | ⟨_, hx⟩ <;>
    rcases hz with ⟨_, hy'⟩ | ⟨_, hx'⟩
  · have := congrArg Fin.val (hy.trans hy'.symm)
    omega
  · exact Or.inl (Prod.ext hx'.symm hy.symm)
  · exact Or.inr (Prod.ext hx.symm hy'.symm)
  · have := congrArg Fin.val (hx.trans hx'.symm)
    omega

section Labels

variable {f : Fin r × Fin r → A} {S : Finset A}
variable (hf : Function.Injective f)
variable (hAdj : ∀ p q, (grid r).Adj p q ↔ f q - f p ∈ S)
variable (hS : S.card = 4)

include hAdj in

private theorem mem_of_adj {p q : Fin r × Fin r} (hpq : (grid r).Adj p q) :
    f q - f p ∈ S := (hAdj p q).mp hpq

include hf hAdj hS in
private theorem neighbor_differences {p : Fin r × Fin r}
    (x : Fin 4 → Fin r × Fin r) (hx : Function.Injective x)
    (hpx : ∀ k, (grid r).Adj p (x k)) :
    ((Finset.univ : Finset (Fin 4)).image fun k => f (x k) - f p) = S := by
  classical
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro d hd
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hd
    exact mem_of_adj hAdj (hpx k)
  · rw [Finset.card_image_of_injective, hS, Finset.card_univ, Fintype.card_fin]
    intro k k' h
    exact hx (hf (sub_left_inj.mp h))

include hf hAdj hS in
private theorem saturated {p : Fin r × Fin r} (hp : Interior p) {d : A}
    (hd : d ∈ S) : ∃ q, f q = f p + d := by
  classical
  rcases p with ⟨i, j⟩
  obtain ⟨⟨hil, hiu⟩, ⟨hjl, hju⟩⟩ := hp
  change 0 < i.val at hil
  change i.val + 1 < r at hiu
  change 0 < j.val at hjl
  change j.val + 1 < r at hju
  let il : Fin r := ⟨i.val - 1, by have := i.isLt; omega⟩
  let iu : Fin r := ⟨i.val + 1, hiu⟩
  let jl : Fin r := ⟨j.val - 1, by have := j.isLt; omega⟩
  let ju : Fin r := ⟨j.val + 1, hju⟩
  let x : Fin 4 → Fin r × Fin r := ![(il, j), (iu, j), (i, jl), (i, ju)]
  have hx : Function.Injective x := by
    intro k k' h
    have h₁ := congrArg (fun p : Fin r × Fin r => p.1.val) h
    have h₂ := congrArg (fun p : Fin r × Fin r => p.2.val) h
    fin_cases k <;> fin_cases k' <;>
      simp [x, il, iu, jl, ju] at h₁ h₂ ⊢ <;> omega
  have hpx : ∀ k, (grid r).Adj (i, j) (x k) := by
    intro k
    fin_cases k
    · exact horizontal_adj (Or.inr (by dsimp [il]; omega))
    · exact horizontal_adj (Or.inl rfl)
    · exact vertical_adj (Or.inr (by dsimp [jl]; omega))
    · exact vertical_adj (Or.inl rfl)
  rw [← neighbor_differences hf hAdj hS x hx hpx] at hd
  obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hd
  exact ⟨x k, by rw [← hk]; abel⟩

include hf hAdj hS in
/-- Opposite neighbors of an interior vertex have opposite displacements
when at least one neighbor is also interior. -/
private theorem opposite {p x y : Fin r × Fin r}
    (hpx : (grid r).Adj p x) (hpy : (grid r).Adj p y)
    (hinner : Interior x ∨ Interior y)
    (hcommon : ∀ q, (grid r).Adj x q → (grid r).Adj y q → q = p) :
    f x + f y = f p + f p := by
  have hx := mem_of_adj hAdj hpx
  have hy := mem_of_adj hAdj hpy
  have hw : ∃ w, f w = f x + f y - f p := by
    rcases hinner with hi | hi
    · obtain ⟨w, hw⟩ := saturated hf hAdj hS hi hy
      exact ⟨w, by rw [hw]; abel⟩
    · obtain ⟨w, hw⟩ := saturated hf hAdj hS hi hx
      exact ⟨w, by rw [hw]; abel⟩
  obtain ⟨w, hw⟩ := hw
  have hxw : (grid r).Adj x w :=
    (hAdj x w).mpr (by convert hy using 1; rw [hw]; abel)
  have hyw : (grid r).Adj y w :=
    (hAdj y w).mpr (by convert hx using 1; rw [hw]; abel)
  rw [hcommon w hxw hyw] at hw
  calc
    f x + f y = (f x + f y - f p) + f p := by abel
    _ = f p + f p := by rw [← hw]

include hf hAdj hS in
private theorem horizontal_straight (hr : 4 ≤ r) {l i u j : Fin r}
    (hli : l.val + 1 = i.val) (hiu : i.val + 1 = u.val) (hj : Inner j) :
    f (u, j) - f (i, j) = f (i, j) - f (l, j) := by
  have hl := l.isLt
  have hu := u.isLt
  have hinner : Interior (l, j) ∨ Interior (u, j) := by
    by_cases h : 0 < l.val
    · exact Or.inl ⟨⟨h, by change l.val + 1 < r; omega⟩, hj⟩
    · exact Or.inr ⟨⟨by change 0 < u.val; omega, by change u.val + 1 < r; omega⟩, hj⟩
  have h := opposite hf hAdj hS (horizontal_adj (Or.inr hli))
    (horizontal_adj (Or.inl hiu)) hinner (fun _ => common_horizontal hli hiu)
  rw [sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using h

include hAdj in
private theorem swapped_adj (p q : Fin r × Fin r) :
    (grid r).Adj p q ↔ f q.swap - f p.swap ∈ S :=
  (adj_swap p q).symm.trans (hAdj p.swap q.swap)

omit [AddCommGroup A] in
include hf in
private theorem swapped_injective : Function.Injective (fun p : Fin r × Fin r => f p.swap) :=
  fun _ _ h => by simpa using congrArg Prod.swap (hf h)

include hf hAdj hS in
private theorem horizontal_step (hr : 4 ≤ r) {l i u j : Fin r}
    (hli : Consecutive l i) (hiu : Consecutive i u) (hlu : l ≠ u)
    (hj : Inner j) : f (u, j) - f (i, j) = f (i, j) - f (l, j) := by
  have hne : l.val ≠ u.val := fun h => hlu (Fin.ext h)
  rcases hli with hli | hil <;> rcases hiu with hiu | hui
  · exact horizontal_straight hf hAdj hS hr hli hiu hj
  · omega
  · omega
  · have h := horizontal_straight hf hAdj hS hr hui hil hj
    calc
      f (u, j) - f (i, j) = -(f (i, j) - f (u, j)) := by abel
      _ = -(f (l, j) - f (i, j)) := by rw [h]
      _ = f (i, j) - f (l, j) := by abel

private theorem consecutive_ne {i j : Fin r} (h : Consecutive i j) : i ≠ j := by
  rintro rfl
  omega

private theorem across {i j : Fin r} (hi : Inner i) (hij : Consecutive i j) :
    ∃ k, Consecutive j i ∧ Consecutive i k ∧ j ≠ k := by
  obtain ⟨hlo, hhi⟩ := hi
  rcases hij with hij | hji
  · refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, Or.inr hij, Or.inr ?_, ?_⟩
    · change i.val - 1 + 1 = i.val
      omega
    · intro h
      have h' : j.val = i.val - 1 := congrArg Fin.val h
      omega
  · refine ⟨⟨i.val + 1, hhi⟩, Or.inl hji, Or.inl rfl, ?_⟩
    intro h
    have h' : j.val = i.val + 1 := congrArg Fin.val h
    omega

private theorem inward_steps (hr : 4 ≤ r) {i j : Fin r} (hij : Consecutive i j)
    (hj : ¬ Inner j) :
    ∃ k m, Consecutive j i ∧ Consecutive i k ∧ Consecutive k m ∧ j ≠ k ∧ i ≠ m := by
  have hi := i.isLt
  have hj' := j.isLt
  unfold Inner at hj
  rcases hij with hij | hji
  · let k : Fin r := ⟨i.val - 1, by omega⟩
    let m : Fin r := ⟨i.val - 2, by omega⟩
    refine ⟨k, m, Or.inr hij, Or.inr ?_, Or.inr ?_, ?_, ?_⟩
    · change i.val - 1 + 1 = i.val
      omega
    · change i.val - 2 + 1 = i.val - 1
      omega
    · intro h
      have h' : j.val = i.val - 1 := congrArg Fin.val h
      omega
    · intro h
      have h' : i.val = i.val - 2 := congrArg Fin.val h
      omega
  · let k : Fin r := ⟨i.val + 1, by omega⟩
    let m : Fin r := ⟨i.val + 2, by omega⟩
    refine ⟨k, m, Or.inl hji, Or.inl rfl, Or.inl rfl, ?_, ?_⟩
    · intro h
      have h' : j.val = i.val + 1 := congrArg Fin.val h
      omega
    · intro h
      have h' : i.val = i.val + 2 := congrArg Fin.val h
      omega

include hf hAdj hS in
private theorem interior_horizontal_edge_square (hr : 4 ≤ r) {i i' j j' : Fin r}
    (hi : Consecutive i i') (hj : Consecutive j j')
    (hp : Interior (i, j)) (hx : Interior (i', j)) :
    f (i', j') + f (i, j) = f (i', j) + f (i, j') := by
  let a := f (i', j) - f (i, j)
  let b := f (i, j') - f (i, j)
  have ha : a ∈ S := mem_of_adj hAdj (horizontal_adj hi)
  have hb : b ∈ S := mem_of_adj hAdj (vertical_adj hj)
  obtain ⟨k, h₁, h₂, hne⟩ := across hp.1 hi
  have hk := horizontal_step hf hAdj hS hr h₁ h₂ hne hp.2
  have hbase : f (k, j) + a = f (i, j) := calc
    f (k, j) + a = (f (k, j) - f (i, j)) + (f (i', j) - f (i, j)) + f (i, j) := by
      dsimp [a]
      abel
    _ = f (i, j) := by rw [hk]; abel
  obtain ⟨w, hw⟩ := saturated hf hAdj hS hx hb
  have hxw : (grid r).Adj (i', j) w :=
    (hAdj _ _).mpr (by convert hb using 1; rw [hw]; abel)
  have hyw : (grid r).Adj (i, j') w :=
    (hAdj _ _).mpr (by convert ha using 1; rw [hw]; dsimp [a, b]; abel)
  rcases common_diagonal hi.symm hj hxw hyw with he | he
  · have he' : f (k, j) = f (i, j') := calc
      f (k, j) = f (i, j) - a := by rw [← hbase]; abel
      _ = f (i, j') := by
        rw [he] at hw
        calc
          f (i, j) - a = (f (i', j) + b) - a := congrArg (· - a) hw
          _ = _ := by dsimp [a, b]; abel
    exact (consecutive_ne hj (congrArg Prod.snd (hf he'))).elim
  · rw [he] at hw
    rw [hw]
    dsimp [b]
    abel

include hf hAdj hS in
private theorem square_turn {i i' j j' : Fin r}
    (hi : Consecutive i i') (hj : Consecutive j j') (hp : Interior (i, j)) :
    f (i', j') + f (i, j) = f (i', j) + f (i, j') ∨
      f (i', j') + f (i, j) = f (i', j) + f (i', j) := by
  let c := f (i', j') - f (i', j)
  have hc : c ∈ S := mem_of_adj hAdj (vertical_adj hj)
  obtain ⟨w, hw⟩ := saturated hf hAdj hS hp hc
  have hpw : (grid r).Adj (i, j) w :=
    (hAdj _ _).mpr (by convert hc using 1; rw [hw]; abel)
  have hwz : (grid r).Adj w (i', j') :=
    (hAdj _ _).mpr (by
      have hx := mem_of_adj hAdj (horizontal_adj (j := j) hi)
      convert hx using 1
      rw [hw]
      dsimp [c]
      abel)
  have hsum : f (i', j') + f (i, j) = f (i', j) + f w := by
    rw [hw]
    dsimp [c]
    abel
  rcases common_diagonal hi hj hpw hwz.symm with he | he
  · exact Or.inr (by simpa only [he] using hsum)
  · exact Or.inl (by simpa only [he] using hsum)

include hf hAdj hS in
private theorem inward_double (hr : 4 ≤ r) {i i' j : Fin r}
    (hi : Consecutive i i') (hj : Inner j) (hx : ¬ Inner i') :
    ∃ m : Fin r, i ≠ m ∧ f (m, j) + (f (i', j) + f (i', j)) =
      f (i, j) + f (i, j) + f (i, j) := by
  obtain ⟨k, m, h₁, h₂, h₃, h₄, h₅⟩ := inward_steps hr hi hx
  have hm₁ := horizontal_step hf hAdj hS hr h₁ h₂ h₄ hj
  have hm₂ := horizontal_step hf hAdj hS hr h₂ h₃ h₅ hj
  refine ⟨m, h₅, ?_⟩
  calc
    _ = (f (m, j) - f (k, j)) + (f (k, j) - f (i, j)) + f (i, j) +
        (f (i', j) + f (i', j)) := by abel
    _ = _ := by rw [hm₂, hm₁]; abel

include hf hAdj hS in
private theorem corner_square (hr : 4 ≤ r) {i i' j j' : Fin r}
    (hi : Consecutive i i') (hj : Consecutive j j') (hp : Interior (i, j))
    (hx : ¬ Inner i') (hy : ¬ Inner j') :
    f (i', j') + f (i, j) = f (i', j) + f (i, j') := by
  rcases square_turn hf hAdj hS hi hj hp with h | ha
  · exact h
  rcases square_turn (swapped_injective hf) (swapped_adj hAdj) hS hj hi
      ⟨hp.2, hp.1⟩ with h | hb
  · simpa only [add_comm, Prod.swap_prod_mk] using h
  change f (i', j') + f (i, j) = f (i, j') + f (i, j') at hb
  obtain ⟨m, hm, hma⟩ := inward_double hf hAdj hS hr hi hp.2 hx
  obtain ⟨n, _, hnb⟩ := inward_double (swapped_injective hf) (swapped_adj hAdj) hS hr hj hp.1 hy
  change f (i, n) + (f (i, j') + f (i, j')) = _ at hnb
  have hmn : f (m, j) = f (i, n) := by
    apply add_right_cancel (b := f (i, j') + f (i, j'))
    calc
      _ = f (m, j) + (f (i', j) + f (i', j)) := by rw [← hb, ha]
      _ = f (i, j) + f (i, j) + f (i, j) := hma
      _ = _ := hnb.symm
  exact (hm (congrArg Prod.fst (hf hmn)).symm).elim

include hf hAdj hS in
private theorem square_at_interior (hr : 4 ≤ r) {i i' j j' : Fin r}
    (hi : Consecutive i i') (hj : Consecutive j j') (hp : Interior (i, j)) :
    f (i', j') + f (i, j) = f (i', j) + f (i, j') := by
  by_cases hx : Inner i'
  · exact interior_horizontal_edge_square hf hAdj hS hr hi hj hp ⟨hx, hp.2⟩
  by_cases hy : Inner j'
  · have h := interior_horizontal_edge_square (swapped_injective hf) (swapped_adj hAdj)
      hS hr hj hi ⟨hp.2, hp.1⟩ ⟨hy, hp.1⟩
    simpa only [Prod.swap_prod_mk, add_comm] using h
  exact corner_square hf hAdj hS hr hi hj hp hx hy

private theorem inner_endpoint (hr : 4 ≤ r) {i i' : Fin r} (hi : Consecutive i i') :
    Inner i ∨ Inner i' := by
  have hlo := i.isLt
  have hhi := i'.isLt
  unfold Inner
  rcases hi with hi | hi <;> omega

include hf hAdj hS in
private theorem square (hr : 4 ≤ r) {i i' j j' : Fin r}
    (hi : Consecutive i i') (hj : Consecutive j j') :
    f (i', j') + f (i, j) = f (i', j) + f (i, j') := by
  rcases inner_endpoint hr hi with hi₀ | hi₁ <;>
    rcases inner_endpoint hr hj with hj₀ | hj₁
  · exact square_at_interior hf hAdj hS hr hi hj ⟨hi₀, hj₀⟩
  · simpa only [add_comm] using
      (square_at_interior hf hAdj hS hr hi hj.symm ⟨hi₀, hj₁⟩).symm
  · simpa only [add_comm] using
      (square_at_interior hf hAdj hS hr hi.symm hj ⟨hi₁, hj₀⟩).symm
  · simpa only [add_comm] using square_at_interior hf hAdj hS hr hi.symm hj.symm ⟨hi₁, hj₁⟩

end Labels

private theorem affine_line {g : Fin r → A} {d : A} (h0 : 0 < r)
    (hstep : ∀ (i i' : Fin r), i.val + 1 = i'.val → g i' - g i = d) (i : Fin r) :
    g i = g ⟨0, h0⟩ + i.val • d := by
  suffices ∀ (n : ℕ) (hn : n < r), g ⟨n, hn⟩ = g ⟨0, h0⟩ + n • d from this i.val i.isLt
  intro n
  induction n with
  | zero => intro hn; simp
  | succ n ih =>
      intro hn
      have hn' : n < r := by omega
      have hs := hstep ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl
      calc
        g ⟨n + 1, hn⟩ = g ⟨n, hn'⟩ + d := by rw [← hs]; abel
        _ = g ⟨0, h0⟩ + (n + 1) • d := by rw [ih hn', succ_nsmul, add_assoc]

section Labels

variable {f : Fin r × Fin r → A} {S : Finset A}
variable (hf : Function.Injective f)
variable (hAdj : ∀ p q, (grid r).Adj p q ↔ f q - f p ∈ S)
variable (hS : S.card = 4)

include hf hAdj hS in
private theorem horizontal_affine (hr : 4 ≤ r) :
    ∃ a : A, ∀ i j : Fin r, f (i, j) = f (⟨0, by omega⟩, j) + i.val • a := by
  let zero : Fin r := ⟨0, by omega⟩
  let one : Fin r := ⟨1, by omega⟩
  have hOne : Inner one := ⟨by change 0 < 1; omega, by change 2 < r; omega⟩
  let a := f (one, one) - f (zero, one)
  have hRow : ∀ (n : ℕ) (hn : n + 1 < r),
      f (⟨n + 1, hn⟩, one) - f (⟨n, by omega⟩, one) = a := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
        intro hn
        have hs := horizontal_straight hf hAdj hS hr
          (l := ⟨n, by omega⟩) (i := ⟨n + 1, by omega⟩)
          (u := ⟨n + 2, hn⟩) rfl rfl hOne
        exact hs.trans (ih (by omega))
  refine ⟨a, fun i j => affine_line (g := fun i => f (i, j)) (by omega) ?_ i⟩
  intro i₀ i₁ hi
  let g : Fin r → A := fun k => f (i₁, k) - f (i₀, k)
  have hStep : ∀ (k k' : Fin r), k.val + 1 = k'.val → g k' - g k = 0 := by
    intro k k' hk
    apply sub_eq_zero.mpr
    exact sub_eq_sub_iff_add_eq_add.mpr (square hf hAdj hS hr (Or.inl hi) (Or.inl hk))
  have hConst (k : Fin r) : g k = g zero := by
    simpa [zero] using affine_line (g := g) (by omega) hStep k
  calc
    g j = g zero := hConst j
    _ = g one := (hConst one).symm
    _ = a := by
      have he : i₁ = ⟨i₀.val + 1, by rw [hi]; exact i₁.isLt⟩ := Fin.ext hi.symm
      simpa only [g, he] using hRow i₀.val (by rw [hi]; exact i₁.isLt)

include hf hAdj hS in
/-- An induced square grid of side at least four in an abelian Cayley graph of
degree four has affine labels and uses the two signed coordinate directions.
The difference-membership hypothesis includes all ordered pairs, so symmetry
of the connection set follows from the conclusion. -/
private theorem affine_of_degree_four (hr : 4 ≤ r) :
    ∃ a b : A,
      (∀ i j : Fin r,
        f (i, j) = f (⟨0, by omega⟩, ⟨0, by omega⟩) + i.val • a + j.val • b) ∧
      S = {a, -a, b, -b} := by
  obtain ⟨a, hX⟩ := horizontal_affine hf hAdj hS hr
  obtain ⟨b, hY⟩ := horizontal_affine (swapped_injective hf) (swapped_adj hAdj) hS hr
  let zero : Fin r := ⟨0, by omega⟩
  let one : Fin r := ⟨1, by omega⟩
  let two : Fin r := ⟨2, by omega⟩
  have hFormula (i j : Fin r) :
      f (i, j) = f (zero, zero) + i.val • a + j.val • b := calc
    f (i, j) = f (zero, j) + i.val • a := hX i j
    _ = (f (zero, zero) + j.val • b) + i.val • a := congrArg (· + i.val • a) (hY j zero)
    _ = _ := by abel
  refine ⟨a, b, hFormula, ?_⟩
  let x : Fin 4 → Fin r × Fin r := ![(two, one), (zero, one), (one, two), (one, zero)]
  have hx : Function.Injective x := by
    intro k k' h
    have h₁ := congrArg (fun p : Fin r × Fin r => p.1.val) h
    have h₂ := congrArg (fun p : Fin r × Fin r => p.2.val) h
    fin_cases k <;> fin_cases k' <;> simp [x, zero, one, two] at h₁ h₂ ⊢
  have hpx : ∀ k, (grid r).Adj (one, one) (x k) := by
    intro k
    fin_cases k
    · exact horizontal_adj (Or.inl rfl)
    · exact horizontal_adj (Or.inr rfl)
    · exact vertical_adj (Or.inl rfl)
    · exact vertical_adj (Or.inr rfl)
  rw [← neighbor_differences hf hAdj hS x hx hpx]
  have h₀ : f (two, one) - f (one, one) = a := by
    rw [hFormula two one, hFormula one one]
    simp only [two, one, one_nsmul, two_nsmul]
    abel
  have h₁ : f (zero, one) - f (one, one) = -a := by
    rw [hFormula zero one, hFormula one one]
    simp only [zero, one, one_nsmul, zero_nsmul]
    abel
  have h₂ : f (one, two) - f (one, one) = b := by
    rw [hFormula one two, hFormula one one]
    simp only [two, one, one_nsmul, two_nsmul]
    abel
  have h₃ : f (one, zero) - f (one, one) = -b := by
    rw [hFormula one zero, hFormula one one]
    simp only [zero, one, one_nsmul, zero_nsmul]
    abel
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact Or.inl h₀
    · exact Or.inr (Or.inl h₁)
    · exact Or.inr (Or.inr (Or.inl h₂))
    · exact Or.inr (Or.inr (Or.inr h₃))
  · rintro (he | he | he | he)
    · exact ⟨0, h₀.trans he.symm⟩
    · exact ⟨1, h₁.trans he.symm⟩
    · exact ⟨2, h₂.trans he.symm⟩
    · exact ⟨3, h₃.trans he.symm⟩

end Labels

end CayleyGridAffine

namespace CayleyGrid

variable {A : Type*} [AddCommGroup A]

/-- The additive image of an integer coordinate pair. -/
private def coordinate (a b : A) (u v : ℤ) : A :=
  u • a + v • b

/-- Both coordinates lie at an endpoint of the box. -/
private def IsCorner (r : ℕ) (u v : ℤ) : Prop :=
  (u = r ∨ u = -(r : ℤ)) ∧ (v = r ∨ v = -(r : ℤ))

/-- The box kernel contains only the origin and possible corner relations. -/
private def BoxKernel (r : ℕ) (a b : A) : Prop :=
  ∀ u v : ℤ, -(r : ℤ) ≤ u → u ≤ r → -(r : ℤ) ≤ v → v ≤ r →
    coordinate a b u v = 0 → (u = 0 ∧ v = 0) ∨ IsCorner r u v

private theorem coordinate_add (a b : A) (u v x y : ℤ) :
    coordinate a b (u + x) (v + y) = coordinate a b u v + coordinate a b x y := by
  simp only [coordinate, add_zsmul]
  abel

private theorem coordinate_sub (a b : A) (u v x y : ℤ) :
    coordinate a b (u - x) (v - y) = coordinate a b u v - coordinate a b x y := by
  simp only [coordinate, sub_zsmul]
  abel

private theorem coordinate_neg (a b : A) (u v : ℤ) :
    coordinate a b (-u) (-v) = -coordinate a b u v := by
  simp [coordinate, add_comm]

private theorem coordinate_neg_right (a b : A) (u v : ℤ) :
    coordinate a (-b) u v = coordinate a b u (-v) := by
  simp [coordinate]

private theorem BoxKernel.neg_right {r : ℕ} {a b : A} (h : BoxKernel r a b) :
    BoxKernel r a (-b) := by
  intro u v hul huu hvl hvu hzero
  rw [coordinate_neg_right] at hzero
  rcases h u (-v) hul huu (by omega) (by omega) hzero with h0 | hc
  · exact Or.inl ⟨h0.1, by omega⟩
  · exact Or.inr ⟨hc.1, by have hv := hc.2; omega⟩

private theorem card_ge_square_of_no_corner [Fintype A] {r : ℕ} {a b : A}
    (hbox : BoxKernel r a b) (hnocorner : ∀ u v, IsCorner r u v → coordinate a b u v ≠ 0) :
    (r + 1) * (r + 1) ≤ Fintype.card A := by
  let f (p : Fin (r + 1) × Fin (r + 1)) := coordinate a b p.1.val p.2.val
  have hf : Function.Injective f := by
    intro p q h
    change coordinate a b p.1.val p.2.val = coordinate a b q.1.val q.2.val at h
    have hp₁ := p.1.isLt
    have hp₂ := p.2.isLt
    have hq₁ := q.1.isLt
    have hq₂ := q.2.isLt
    have hzero : coordinate a b ((p.1.val : ℤ) - q.1.val) ((p.2.val : ℤ) - q.2.val) = 0 := by
      rw [coordinate_sub, h, sub_self]
    rcases hbox _ _ (by omega) (by omega) (by omega) (by omega) hzero with h0 | hc
    · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · exact (hnocorner _ _ hc hzero).elim
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- An ordered difference of two candidate pairs can only be zero. -/
private theorem diagonal_difference_eq_zero {r : ℕ} {a b : A} (hr : 4 ≤ r)
    (hbox : BoxKernel r a b) (hdiag : coordinate a b r r = 0)
    {u t : ℤ} (hul : -(r : ℤ) < u) (huu : u < r) (htl : 0 ≤ t) (htu : t ≤ (r : ℤ) + 1)
    (h : coordinate a b u (u + t) = 0) : u = 0 ∧ t = 0 := by
  -- One translation by the corner suffices to put the first coordinate in [0,r).
  let x : ℤ := if u < 0 then u + r else u
  have hx_bounds : 0 ≤ x ∧ x < r := by
    dsimp [x]
    split <;> omega
  have hx_relation : coordinate a b x (x + t) = 0 := by
    by_cases hu : u < 0
    · rw [show x = u + r by simp [x, hu], show u + (r : ℤ) + t = (u + t) + r by omega,
        coordinate_add, h, hdiag, add_zero]
    · simpa [x, hu] using h
  by_cases ht : x + t ≤ r
  · rcases hbox x (x + t) (by omega) (by omega) (by omega) ht hx_relation with h0 | hc
    · have hu0 : u = 0 := by
        have hx0 := h0.1
        dsimp [x] at hx0
        split at hx0 <;> omega
      exact ⟨hu0, by omega⟩
    · have hxc := hc.1
      omega
  · -- The first coordinate is now negative and the second positive.
    have hshift : coordinate a b (x - r) (x + t - r) = 0 := by
      rw [coordinate_sub, hx_relation, hdiag, sub_self]
    rcases hbox _ _ (by omega) (by omega) (by omega) (by omega) hshift with h0 | hc
    · omega
    · obtain ⟨h₁, h₂⟩ := hc
      omega

private theorem card_ge_rectangle_of_diagonal [Fintype A] {r : ℕ} {a b : A}
    (hr : 4 ≤ r) (hbox : BoxKernel r a b) (hdiag : coordinate a b r r = 0) :
    r * (r + 2) ≤ Fintype.card A := by
  let f (p : Fin r × Fin (r + 2)) := coordinate a b p.1.val ((p.1.val : ℤ) + p.2.val)
  have ordered : ∀ p q : Fin r × Fin (r + 2), q.2.val ≤ p.2.val → f p = f q → p = q := by
    intro p q he h
    change coordinate a b p.1.val ((p.1.val : ℤ) + p.2.val) =
      coordinate a b q.1.val ((q.1.val : ℤ) + q.2.val) at h
    have hp₁ := p.1.isLt
    have hq₁ := q.1.isLt
    have hp₂ := p.2.isLt
    let u : ℤ := (p.1.val : ℤ) - q.1.val
    let t : ℤ := (p.2.val : ℤ) - q.2.val
    have hzero : coordinate a b u (u + t) = 0 := by
      rw [show u + t = (p.1.val + (p.2.val : ℤ)) - (q.1.val + (q.2.val : ℤ)) by
        dsimp [u, t]
        omega]
      rw [show u = (p.1.val : ℤ) - q.1.val by rfl, coordinate_sub, h, sub_self]
    obtain ⟨hu, ht⟩ := diagonal_difference_eq_zero hr hbox hdiag
      (u := u) (t := t) (by dsimp [u]; omega) (by dsimp [u]; omega)
      (by dsimp [t]; omega) (by dsimp [t]; omega) hzero
    dsimp [u] at hu
    dsimp [t] at ht
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hf : Function.Injective f := by
    intro p q h
    rcases le_total q.2.val p.2.val with he | he
    · exact ordered p q he h
    · exact (ordered q p he h.symm).symm
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- The box-kernel restriction gives the degree-four counting lower bound. -/
private theorem card_ge_of_boxKernel [Fintype A] {r : ℕ} {a b : A}
    (hr : 4 ≤ r) (hbox : BoxKernel r a b) : r * (r + 2) ≤ Fintype.card A := by
  by_cases hdiag : coordinate a b r r = 0
  · exact card_ge_rectangle_of_diagonal hr hbox hdiag
  by_cases hanti : coordinate a b r (-(r : ℤ)) = 0
  · exact card_ge_rectangle_of_diagonal hr hbox.neg_right
      ((coordinate_neg_right a b r r).trans hanti)
  have hsquare := card_ge_square_of_no_corner hbox (by
    intro u v hc h
    rcases hc with ⟨hu | hu, hv | hv⟩
    · exact hdiag (by simpa only [hu, hv] using h)
    · exact hanti (by simpa only [hu, hv] using h)
    · apply hanti
      have hneg := coordinate_neg a b u v
      rw [h, neg_zero] at hneg
      simpa only [hu, hv, neg_neg] using hneg
    · apply hdiag
      have hneg := coordinate_neg a b u v
      rw [h, neg_zero] at hneg
      simpa only [hu, hv, neg_neg] using hneg)
  have hsize : r * (r + 2) ≤ (r + 1) * (r + 1) := by
    simp only [Nat.add_mul, Nat.mul_succ]
    omega
  exact hsize.trans hsquare

end CayleyGrid

namespace CayleyGrid

open SimpleGraph

variable {A : Type*} [AddCommGroup A]

private theorem exists_fin_difference {r : ℕ} {u : ℤ} (hl : -(r : ℤ) < u) (hu : u < r) :
    ∃ i j : Fin r, (i.val : ℤ) - j.val = u := by
  have hr : 0 < r := by omega
  by_cases h : 0 ≤ u
  · refine ⟨⟨u.toNat, by omega⟩, ⟨0, hr⟩, ?_⟩
    change (u.toNat : ℤ) - 0 = u
    omega
  · refine ⟨⟨0, hr⟩, ⟨(-u).toNat, by omega⟩, ?_⟩
    change 0 - ((-u).toNat : ℤ) = u
    omega

private theorem unit_difference_of_grid_adj {r : ℕ} {p q : Fin r × Fin r} {u v : ℤ}
    (hu : (p.1.val : ℤ) - q.1.val = u) (hv : (p.2.val : ℤ) - q.2.val = v)
    (hadj : (pathGraph r □ pathGraph r).Adj p q) :
    ((u = 1 ∨ u = -1) ∧ v = 0) ∨ ((v = 1 ∨ v = -1) ∧ u = 0) := by
  rw [boxProd_adj, pathGraph_adj, pathGraph_adj] at hadj
  rcases hadj with ⟨h, he⟩ | ⟨h, he⟩
  · have he' := congrArg Fin.val he
    exact Or.inl ⟨by omega, by omega⟩
  · have he' := congrArg Fin.val he
    exact Or.inr ⟨by omega, by omega⟩

/-- An affine induced grid restricts the kernel of its coordinate map to the
origin and possible corners of the closed box. -/
private theorem boxKernel_of_affine_grid {r : ℕ} (hr : 4 ≤ r) {S : Set A} {c a b : A}
    (f : (pathGraph r □ pathGraph r) ↪g addCayley S)
    (ha : a ∈ S) (hb : b ∈ S) (hzero : (0 : A) ∉ S)
    (haffine : ∀ p : Fin r × Fin r, f p = c + (p.1.val : ℤ) • a + (p.2.val : ℤ) • b) :
    BoxKernel r a b := by
  have strict_box {u v : ℤ}
      (hul : -(r : ℤ) < u) (huu : u < r) (hvl : -(r : ℤ) < v) (hvu : v < r) :
      (coordinate a b u v = 0 → u = 0 ∧ v = 0) ∧
      (coordinate a b u v ∈ S ∨ -coordinate a b u v ∈ S →
        ((u = 1 ∨ u = -1) ∧ v = 0) ∨ ((v = 1 ∨ v = -1) ∧ u = 0)) := by
    obtain ⟨i, j, hu⟩ := exists_fin_difference hul huu
    obtain ⟨k, l, hv⟩ := exists_fin_difference hvl hvu
    let p : Fin r × Fin r := (i, k)
    let q : Fin r × Fin r := (j, l)
    have hdiff : f p - f q = coordinate a b u v := by
      rw [haffine p, haffine q, ← hu, ← hv, coordinate_sub]
      dsimp [p, q, coordinate]
      abel
    have hinj : coordinate a b u v = 0 → u = 0 ∧ v = 0 := by
      intro h
      have he : p = q := f.injective (sub_eq_zero.mp (hdiff.trans h))
      have he₁ : i.val = j.val := congrArg (fun x : Fin r × Fin r => x.1.val) he
      have he₂ : k.val = l.val := congrArg (fun x : Fin r × Fin r => x.2.val) he
      exact ⟨by omega, by omega⟩
    refine ⟨hinj, ?_⟩
    intro hmem
    have hadj : (addCayley S).Adj (f q) (f p) := by
      simp only [addCayley_adj, neg_add_eq_sub, ← neg_sub (f p) (f q), hdiff]
      refine ⟨?_, hmem⟩
      intro he
      have hd : coordinate a b u v = 0 := by rw [← hdiff, he, sub_self]
      rcases hmem with h | h
      · exact hzero (hd ▸ h)
      · exact hzero (by simpa only [hd, neg_zero] using h)
    exact unit_difference_of_grid_adj hu hv (f.map_adj_iff.mp hadj).symm
  intro u v hul huu hvl hvu hrel
  by_cases huc : u = r ∨ u = -(r : ℤ)
  · by_cases hvc : v = r ∨ v = -(r : ℤ)
    · exact Or.inr ⟨huc, hvc⟩
    · rcases huc with h | h
      · have hstep : coordinate a b (u - 1) v = -a := by
          rw [show v = v - 0 by omega, coordinate_sub]
          rw [hrel]
          simp [coordinate]
        have hmem : -coordinate a b (u - 1) v ∈ S := by simpa [hstep] using ha
        have hunit := (strict_box (u := u - 1) (v := v)
          (by omega) (by omega) (by omega) (by omega)).2 (Or.inr hmem)
        omega
      · have hstep : coordinate a b (u + 1) v = a := by
          rw [show u + 1 = u - (-1) by omega, show v = v - 0 by omega, coordinate_sub]
          rw [hrel]
          simp [coordinate]
        have hmem : coordinate a b (u + 1) v ∈ S := by
          rw [hstep]
          exact ha
        have hunit := (strict_box (u := u + 1) (v := v)
          (by omega) (by omega) (by omega) (by omega)).2 (Or.inl hmem)
        omega
  · rcases (show v = r ∨ v = -(r : ℤ) ∨ (-(r : ℤ) < v ∧ v < r) by omega) with h | h | hv
    · have hstep : coordinate a b u (v - 1) = -b := by
        rw [show u = u - 0 by omega, coordinate_sub]
        rw [hrel]
        simp [coordinate]
      have hmem : -coordinate a b u (v - 1) ∈ S := by simpa [hstep] using hb
      have hunit := (strict_box (u := u) (v := v - 1)
        (by omega) (by omega) (by omega) (by omega)).2 (Or.inr hmem)
      omega
    · have hstep : coordinate a b u (v + 1) = b := by
        rw [show v + 1 = v - (-1) by omega, show u = u - 0 by omega, coordinate_sub]
        rw [hrel]
        simp [coordinate]
      have hmem : coordinate a b u (v + 1) ∈ S := by
        rw [hstep]
        exact hb
      have hunit := (strict_box (u := u) (v := v + 1)
        (by omega) (by omega) (by omega) (by omega)).2 (Or.inl hmem)
      omega
    · exact Or.inl ((strict_box (by omega) (by omega) hv.1 hv.2).1 hrel)

/-- The square grid lower bound when the induced embedding is affine. -/
private theorem card_ge_of_affine_grid [Fintype A] {r : ℕ} (hr : 4 ≤ r) {S : Set A} {c a b : A}
    (f : (pathGraph r □ pathGraph r) ↪g addCayley S)
    (ha : a ∈ S) (hb : b ∈ S) (hzero : (0 : A) ∉ S)
    (haffine : ∀ p : Fin r × Fin r, f p = c + (p.1.val : ℤ) • a + (p.2.val : ℤ) • b) :
    r * (r + 2) ≤ Fintype.card A :=
  card_ge_of_boxKernel hr (boxKernel_of_affine_grid hr f ha hb hzero haffine)

end CayleyGrid

namespace CayleyGrid

open SimpleGraph

theorem card_ge_of_degree_four {A : Type*} [AddCommGroup A] [Fintype A]
    {r : ℕ} (hr : 4 ≤ r) {S : Finset A} (hzero : (0 : A) ∉ S)
    (hneg : ∀ x ∈ S, -x ∈ S) (hdegree : S.card = 4)
    (f : (pathGraph r).boxProd (pathGraph r) ↪g SimpleGraph.addCayley (S : Set A)) :
    r * (r + 2) ≤ Fintype.card A := by
  classical
  have hAdj (p q : Fin r × Fin r) :
      (CayleyGridAffine.grid r).Adj p q ↔ f q - f p ∈ S :=
    f.map_adj_iff.symm.trans (CayleySquare.cayley_adj_iff (S : Set A) hzero hneg _ _)
  obtain ⟨a, b, haffine, hS⟩ :=
    CayleyGridAffine.affine_of_degree_four f.injective hAdj hdegree hr
  have ha : a ∈ (S : Set A) := by simp [hS]
  have hb : b ∈ (S : Set A) := by simp [hS]
  apply card_ge_of_affine_grid hr f ha hb hzero
  rintro ⟨i, j⟩
  simpa only [natCast_zsmul] using haffine i j

end CayleyGrid
