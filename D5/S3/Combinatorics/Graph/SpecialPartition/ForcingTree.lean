/- GID: D5/S3/Combinatorics/Graph/SpecialPartition/ForcingTree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpecialPartition/ForcingTree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The forcing tree has separated tips at exact root distance and a partition into bounded equal-size blocks. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.SplitIfs

open scoped ENat

namespace D5.S3.Combinatorics.Graph.SpecialPartition.ForcingTree

abbrev Vertex (ell b r : ℕ) :=
  Fin (ell + 1) ⊕ (Fin (ell + 1) × (Fin b ⊕ Fin r))

variable {ell b r : ℕ}

def stem (i : Fin (ell + 1)) : Vertex ell b r := .inl i
private def path (j : Fin (ell + 1)) (t : Fin b) : Vertex ell b r := .inr (j, .inl t)
private def leaf (j : Fin (ell + 1)) (e : Fin r) : Vertex ell b r := .inr (j, .inr e)

private def adjacent : Vertex ell b r → Vertex ell b r → Prop
  | .inl i, .inl h => i.val + 1 = h.val ∨ h.val + 1 = i.val
  | .inl i, .inr (_, .inl t) => i.val = ell ∧ t.val = 0
  | .inr (_, .inl t), .inl i => i.val = ell ∧ t.val = 0
  | .inr (j, .inl t), .inr (h, .inl u) =>
      j = h ∧ (t.val + 1 = u.val ∨ u.val + 1 = t.val)
  | .inr (j, .inl t), .inr (h, .inr _) => j = h ∧ t.val + 2 = b
  | .inr (j, .inr _), .inr (h, .inl t) => j = h ∧ t.val + 2 = b
  | _, _ => False

def tree (ell b r : ℕ) : SimpleGraph (Vertex ell b r) where
  Adj := adjacent
  symm.symm x y h := by
    rcases x with i | ⟨j, t | e⟩ <;>
      rcases y with i' | ⟨j', t' | e'⟩ <;>
      simp [adjacent, eq_comm, or_comm] at h ⊢ <;> assumption
  loopless.irrefl x h := by
    rcases x with i | ⟨j, t | e⟩ <;> simp [adjacent] at h

def root : Vertex ell b r := stem ⟨0, by omega⟩
private def junction : Vertex ell b r := stem ⟨ell, by omega⟩
def tip (hb : 2 ≤ b) (j : Fin (ell + 1)) : Vertex ell b r :=
  path j ⟨b - 1, by omega⟩

/-- Distance from the designated tip of branch j. -/
private def tipLabel (j : Fin (ell + 1)) : Vertex ell b r → ℕ
  | .inl i => b + (ell - i.val)
  | .inr (h, .inl t) => if h = j then b - (t.val + 1) else b + t.val + 1
  | .inr (h, .inr _) => if h = j then 2 else b + b

private theorem tipLabel_step (_hb : 2 ≤ b) (j : Fin (ell + 1))
    {x y : Vertex ell b r} (h : (tree ell b r).Adj x y) :
    tipLabel j y ≤ tipLabel j x + 1 := by
  change adjacent x y at h
  rcases x with i | ⟨a, t | e⟩ <;> rcases y with i' | ⟨a', t' | e'⟩ <;>
    simp only [adjacent, tipLabel] at h ⊢
  all_goals try obtain ⟨rfl, h⟩ := h
  all_goals (try split_ifs) <;> try omega

private theorem label_walk {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    (step : ∀ {x y}, G.Adj x y → f y ≤ f x + 1)
    {x y : V} (p : G.Walk x y) : f y ≤ f x + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hs := step h
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem label_lower {V : Type*} {G : SimpleGraph V} (f : V → ℕ)
    (step : ∀ {x y}, G.Adj x y → f y ≤ f x + 1)
    {x y : V} (hx : f x = 0) : (f y : ℕ∞) ≤ G.edist x y := by
  by_cases hr : G.Reachable x y
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp, ENat.natCast_le_natCast]
    simpa [hx] using label_walk f step p
  · rw [G.edist_eq_top_of_not_reachable hr]
    exact le_top

private theorem tip_root_lower (hb : 2 ≤ b) (j : Fin (ell + 1)) :
    ((ell + b : ℕ) : ℕ∞) ≤ (tree ell b r).edist (tip hb j) root := by
  have h := label_lower (G := tree ell b r) (tipLabel (r := r) j) (tipLabel_step hb j)
    (x := tip hb j) (y := root) (by
      simp [tip, path, tipLabel]
      omega)
  simpa [tipLabel, root, stem, Nat.add_comm] using h

private theorem tips_lower (hb : 2 ≤ b) {j h : Fin (ell + 1)} (hne : j ≠ h) :
    ((2 * b : ℕ) : ℕ∞) ≤ (tree ell b r).edist (tip hb j) (tip hb h) := by
  have hl := label_lower (G := tree ell b r) (tipLabel (r := r) j) (tipLabel_step hb j)
    (x := tip hb j) (y := tip hb h) (by
      simp [tip, path, tipLabel]
      omega)
  have he : tipLabel (r := r) j (tip hb h) = 2 * b := by
    simp [tip, path, tipLabel, Ne.symm hne]
    omega
  rw [he] at hl
  exact hl

/-- Consecutive positions yield an upper bound on distance. -/
private theorem chain_upper {V : Type*} (G : SimpleGraph V) {n : ℕ}
    (v : Fin n → V)
    (hs : ∀ (i j : Fin n), i.val + 1 = j.val → G.Adj (v i) (v j))
    (i j : Fin n) (hij : i.val ≤ j.val) :
    G.edist (v i) (v j) ≤ ((j.val - i.val : ℕ) : ℕ∞) := by
  induction hj : j.val - i.val generalizing j with
  | zero =>
    have he : i = j := Fin.ext (by omega)
    subst j
    simp
  | succ m ih =>
    let z : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hz : z.val + 1 = j.val := by dsimp [z]; omega
    have hd := ih z (by dsimp [z]; omega) (by dsimp [z]; omega)
    have ha := SimpleGraph.edist_eq_one_iff_adj.mpr (hs z j hz)
    have ht := G.edist_triangle (u := v i) (v := v z) (w := v j)
    rw [ha] at ht
    rw [Nat.cast_add, Nat.cast_one]
    exact ht.trans (add_le_add_left hd 1)

theorem stem_upper (i j : Fin (ell + 1)) (hij : i.val ≤ j.val) :
    (tree ell b r).edist (stem i) (stem j) ≤ ((j.val - i.val : ℕ) : ℕ∞) :=
  chain_upper _ stem (fun _ _ h => Or.inl h) i j hij

private theorem path_upper (j : Fin (ell + 1)) (t u : Fin b) (htu : t.val ≤ u.val) :
    (tree ell b r).edist (path j t) (path j u) ≤ ((u.val - t.val : ℕ) : ℕ∞) :=
  chain_upper (tree ell b r) (path j) (fun _ _ h => ⟨rfl, Or.inl h⟩) t u htu

private theorem junction_path_upper (hb : 2 ≤ b) (j : Fin (ell + 1)) (t : Fin b) :
    (tree ell b r).edist junction (path j t) ≤ ((t.val + 1 : ℕ) : ℕ∞) := by
  let z : Fin b := ⟨0, by omega⟩
  have ha : (tree ell b r).Adj junction (path j z) := ⟨rfl, rfl⟩
  have hd := path_upper (r := r) j z t (Nat.zero_le _)
  have ht := (tree ell b r).edist_triangle (u := junction) (v := path j z) (w := path j t)
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha] at ht
  simpa [z, Nat.cast_add, add_comm] using ht.trans (add_le_add_right hd 1)

private theorem junction_leaf_upper (hb : 2 ≤ b) (j : Fin (ell + 1)) (e : Fin r) :
    (tree ell b r).edist junction (leaf j e) ≤ (b : ℕ∞) := by
  let p : Fin b := ⟨b - 2, by omega⟩
  have ha : (tree ell b r).Adj (path j p) (leaf j e) := ⟨rfl, by dsimp [p]; omega⟩
  have hd := junction_path_upper (r := r) hb j p
  have ht := (tree ell b r).edist_triangle (u := junction) (v := path j p) (w := leaf j e)
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha] at ht
  have he : p.val + 1 + 1 = b := by dsimp [p]; omega
  calc
    _ ≤ ((p.val + 1 : ℕ) : ℕ∞) + 1 := ht.trans (add_le_add_left hd 1)
    _ = (b : ℕ∞) := by simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ℕ∞)) he

theorem tip_root_exact (hb : 2 ≤ b) (j : Fin (ell + 1)) :
    (tree ell b r).edist (tip hb j) root = ((ell + b : ℕ) : ℕ∞) := by
  apply le_antisymm _ (tip_root_lower hb j)
  have hs := stem_upper (b := b) (r := r) (⟨0, by omega⟩ : Fin (ell + 1)) ⟨ell, by omega⟩ (Nat.zero_le _)
  have hp := junction_path_upper (r := r) hb j ⟨b - 1, by omega⟩
  have he : b - 1 + 1 = b := by omega
  rw [SimpleGraph.edist_comm]
  have ht := (tree ell b r).edist_triangle (u := root) (v := junction) (w := tip hb j)
  exact ht.trans (by simpa [root, junction, tip, he, Nat.cast_add] using add_le_add hs hp)

theorem tips_exact (hb : 2 ≤ b) {j h : Fin (ell + 1)} (hne : j ≠ h) :
    (tree ell b r).edist (tip hb j) (tip hb h) = ((2 * b : ℕ) : ℕ∞) := by
  apply le_antisymm _ (tips_lower hb hne)
  have he : b - 1 + 1 = b := by omega
  have hj := junction_path_upper (r := r) hb j ⟨b - 1, by omega⟩
  have hh := junction_path_upper (r := r) hb h ⟨b - 1, by omega⟩
  have ht := (tree ell b r).edist_triangle (u := tip hb j) (v := junction) (w := tip hb h)
  rw [SimpleGraph.edist_comm (u := tip hb j) (v := junction)] at ht
  exact ht.trans (by simpa [tip, he, two_mul, Nat.cast_add] using add_le_add hj hh)

private theorem paths_upper (j : Fin (ell + 1)) (t u : Fin b) :
    (tree ell b r).edist (path j t) (path j u) ≤ ((b - 1 : ℕ) : ℕ∞) := by
  rcases le_total t.val u.val with h | h
  · exact (path_upper j t u h).trans (ENat.natCast_le_natCast.mpr (by omega))
  · rw [SimpleGraph.edist_comm]
    exact (path_upper j u t h).trans (ENat.natCast_le_natCast.mpr (by omega))

private theorem path_leaf_upper (hb : 2 ≤ b) (j : Fin (ell + 1)) (t : Fin b) (e : Fin r) :
    (tree ell b r).edist (path j t) (leaf j e) ≤ (b : ℕ∞) := by
  let p : Fin b := ⟨b - 2, by omega⟩
  have ha : (tree ell b r).Adj (path j p) (leaf j e) := ⟨rfl, by dsimp [p]; omega⟩
  have ht := (tree ell b r).edist_triangle (u := path j t) (v := path j p) (w := leaf j e)
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha] at ht
  calc
    _ ≤ ((b - 1 : ℕ) : ℕ∞) + 1 := ht.trans (add_le_add_left (paths_upper j t p) 1)
    _ = (b : ℕ∞) := by
      have he : b - 1 + 1 = b := by omega
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : ℕ∞)) he

private theorem leaves_upper (hb : 2 ≤ b) (j : Fin (ell + 1)) (e f : Fin r) :
    (tree ell b r).edist (leaf j e) (leaf j f) ≤ (b : ℕ∞) := by
  let p : Fin b := ⟨b - 2, by omega⟩
  have ha : (tree ell b r).Adj (path j p) (leaf j e) := ⟨rfl, by dsimp [p]; omega⟩
  have hf : (tree ell b r).Adj (path j p) (leaf j f) := ⟨rfl, by dsimp [p]; omega⟩
  have ht := (tree ell b r).edist_triangle (u := leaf j e) (v := path j p) (w := leaf j f)
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha.symm, SimpleGraph.edist_eq_one_iff_adj.mpr hf] at ht
  exact ht.trans (by
    have h := ENat.natCast_le_natCast.mpr hb
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using h)

private theorem stem_path_upper (hb : 2 ≤ b) (i j : Fin (ell + 1)) (t : Fin b) :
    (tree ell b r).edist (stem i) (path j t) ≤ ((ell + b : ℕ) : ℕ∞) := by
  have hs := stem_upper (b := b) (r := r) i ⟨ell, by omega⟩ (by change i.val ≤ ell; omega)
  have ht := (tree ell b r).edist_triangle (u := stem i) (v := junction) (w := path j t)
  calc
    _ ≤ ((ell - i.val : ℕ) : ℕ∞) + ((t.val + 1 : ℕ) : ℕ∞) :=
      ht.trans (add_le_add hs (junction_path_upper hb j t))
    _ ≤ _ := by
      rw [← Nat.cast_add, ENat.natCast_le_natCast]
      omega

private theorem stem_leaf_upper (hb : 2 ≤ b) (i j : Fin (ell + 1)) (e : Fin r) :
    (tree ell b r).edist (stem i) (leaf j e) ≤ ((ell + b : ℕ) : ℕ∞) := by
  have hs := stem_upper (b := b) (r := r) i ⟨ell, by omega⟩ (by change i.val ≤ ell; omega)
  have ht := (tree ell b r).edist_triangle (u := stem i) (v := junction) (w := leaf j e)
  calc
    _ ≤ ((ell - i.val : ℕ) : ℕ∞) + (b : ℕ∞) :=
      ht.trans (add_le_add hs (junction_leaf_upper hb j e))
    _ ≤ _ := by
      rw [← Nat.cast_add, ENat.natCast_le_natCast]
      omega

/-- Each part contains its indexed stem position and its entire branch. -/
def partIndex : Vertex ell b r → Fin (ell + 1)
  | .inl i => i
  | .inr (j, _) => j

private def partEquiv (j : Fin (ell + 1)) :
    (Unit ⊕ (Fin b ⊕ Fin r)) ≃ {x : Vertex ell b r // partIndex x = j} where
  toFun
    | .inl _ => ⟨stem j, rfl⟩
    | .inr t => ⟨.inr (j, t), rfl⟩
  invFun x := match x.val with
    | .inl _ => .inl ()
    | .inr (_, t) => .inr t
  left_inv := by rintro (⟨⟩ | t) <;> rfl
  right_inv := by
    rintro ⟨i | ⟨i, t⟩, hi⟩ <;> change i = j at hi <;> subst i <;> rfl

def part (j : Fin (ell + 1)) : Finset (Vertex ell b r) :=
  Finset.univ.filter (fun x => partIndex x = j)

theorem mem_part (j : Fin (ell + 1)) (x : Vertex ell b r) :
    x ∈ part j ↔ partIndex x = j := by simp [part]

theorem part_size (j : Fin (ell + 1)) (k : ℕ) (hk : 1 + b ≤ k)
    (hr : r = k - b - 1) : (part (b := b) (r := r) j).card = k := by
  have hc := Fintype.card_congr (partEquiv (b := b) (r := r) j)
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin] at hc
  have hf : (part (b := b) (r := r) j).card =
      Fintype.card {x : Vertex ell b r // partIndex x = j} := by
    exact (Fintype.card_of_subtype (part j) (fun x => mem_part j x)).symm
  omega

theorem part_diameter (hb : 2 ≤ b) (j : Fin (ell + 1))
    {x y : Vertex ell b r} (hx : x ∈ part j) (hy : y ∈ part j) :
    (tree ell b r).edist x y ≤ ((ell + b : ℕ) : ℕ∞) := by
  have hx' := (mem_part j x).mp hx
  have hy' := (mem_part j y).mp hy
  have hb' : (b : ℕ∞) ≤ ((ell + b : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.mpr (by omega)
  have hb'' : ((b - 1 : ℕ) : ℕ∞) ≤ ((ell + b : ℕ) : ℕ∞) :=
    ENat.natCast_le_natCast.mpr (by omega)
  rcases x with i | ⟨a, t | e⟩ <;> rcases y with i' | ⟨a', t' | e'⟩ <;>
    simp only [partIndex] at hx' hy' <;>
    first | (subst i; subst i') | (subst i; subst a') | (subst a; subst i') | (subst a; subst a')
  · simp
  · exact stem_path_upper hb j j t'
  · exact stem_leaf_upper hb j j e'
  · rw [SimpleGraph.edist_comm]
    exact stem_path_upper hb j j t
  · exact (paths_upper j t t').trans hb''
  · exact (path_leaf_upper hb j t e').trans hb'
  · rw [SimpleGraph.edist_comm]
    exact stem_leaf_upper hb j j e
  · rw [SimpleGraph.edist_comm]
    exact (path_leaf_upper hb j t' e).trans hb'
  · exact (leaves_upper hb j e e').trans hb'

theorem order (k : ℕ) (hk : 1 + b ≤ k) (hr : r = k - b - 1) :
    Fintype.card (Vertex ell b r) = (ell + 1) * k := by
  simp only [Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h : 1 + (b + r) = k := by omega
  rw [← h]
  simp [Nat.mul_add]

end D5.S3.Combinatorics.Graph.SpecialPartition.ForcingTree
