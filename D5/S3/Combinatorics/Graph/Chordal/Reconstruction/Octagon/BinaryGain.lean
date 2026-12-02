/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/Octagon/BinaryGain
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Octagonal gains on the binary prefix graph. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.BinaryTree
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.Profiles
import D5.S3.Combinatorics.Graph.Chordal.ChordalResidualExtension

/-! # Gains on the binary prefix graph -/

namespace OctagonReconstruction.BinaryTree

open SimpleGraph.ChordalResidualExtension (Skew holonomy holonomy_rotate)

open Classical

noncomputable section

variable {d : ℕ}

/-- Cumulative heading in the local frame of a binary prefix. -/
def heading : List Bool → Fin 8
  | [] => 0
  | a :: p => turn a + heading p

@[simp] theorem heading_append (p q : List Bool) : heading (p ++ q) = heading p + heading q := by
  induction p with
  | nil => simp [heading]
  | cons a p ih => simp [heading, ih, add_assoc]

private def bit (p : List Bool) : Bool := p.headD false

private def oldGain (d : ℕ) : List Bool → List Bool → OctagonPlane
  | [], _ => 0
  | _ :: _, [] => 0
  | false :: p, false :: q => rotate (turn false) (oldGain (d - 1) p q)
  | true :: p, true :: q => rotate (turn true) (oldGain (d - 1) p q)
  | false :: p, true :: q => oldCross d (bit p) (bit q)
  | true :: p, false :: q => -oldCross d (bit q) (bit p)

private theorem oldGain_skew (d : ℕ) : Skew (oldGain d) := by
  intro p q
  induction p generalizing q d with
  | nil => cases q <;> simp [oldGain]
  | cons a p ih =>
    cases q with
    | nil => simp [oldGain]
    | cons b q =>
      cases a <;> cases b <;> simp [oldGain, ih, rotate_neg]

private theorem oldGain_cap {d : ℕ} {p q : List Bool}
    (hp : p.length = d) (hq : q.length = d) : ‖oldGain d p q‖ ≤ 1 := by
  induction p generalizing q d with
  | nil => simp [oldGain]
  | cons a p ih =>
    cases q with
    | nil => simp [oldGain]
    | cons b q =>
      have hpos : 0 < d := by simp at hp; omega
      have hp' : p.length = d - 1 := by simp only [List.length_cons] at hp; omega
      have hq' : q.length = d - 1 := by simp only [List.length_cons] at hq; omega
      cases a <;> cases b
      · simpa [oldGain, norm_rotate] using ih hp' hq'
      · exact oldCross_cap d hpos (bit p) (bit q)
      · simpa [oldGain] using oldCross_cap d hpos (bit q) (bit p)
      · simpa [oldGain, norm_rotate] using ih hp' hq'

private theorem oldGain_append (p x y : List Bool) (k : ℕ) :
    oldGain (p.length + k) (p ++ x) (p ++ y) = rotate (heading p) (oldGain k x y) := by
  induction p with
  | nil => simp [heading, rotate_zero_angle]
  | cons a p ih =>
    have he : (a :: p).length + k - 1 = p.length + k := by simp
    cases a <;>
      simp only [List.cons_append, oldGain, he, ih, heading, rotate_rotate]

private theorem norm_holonomy_swap (g : V → V → OctagonPlane) (hg : Skew g)
    (x y z : V) : ‖holonomy g y x z‖ = ‖holonomy g x y z‖ := by
  have he : holonomy g y x z = -holonomy g x y z := by
    unfold holonomy
    rw [hg x y]
    abel
  rw [he, norm_neg]

private theorem norm_holonomy_swap_last (g : V → V → OctagonPlane) (hg : Skew g)
    (x y z : V) : ‖holonomy g x z y‖ = ‖holonomy g x y z‖ := by
  rw [holonomy_rotate g hg y x z, norm_holonomy_swap g hg x y z]

private theorem old_triangle_left {d : ℕ} {p q r : List Bool}
    (hp : p.length + 1 = d) (hq : q.length + 1 = d) :
    ‖holonomy (oldGain d) (false :: p) (false :: q) (true :: r)‖ ≤ 1 := by
  by_cases hb : bit p = bit q
  · have hcap : ‖oldGain d (false :: p) (false :: q)‖ ≤ 1 :=
      oldGain_cap (by simpa using hp) (by simpa using hq)
    simpa [holonomy, oldGain, hb] using hcap
  · have hpne : p ≠ [] := by
      intro h
      have hq0 : q.length = 0 := by simp [h] at hp; omega
      have h' : q = [] := List.length_eq_zero_iff.mp hq0
      exact hb (by simp [h, h'])
    have hqne : q ≠ [] := by
      intro h
      have hp0 : p.length = 0 := by simp [h] at hq; omega
      have h' : p = [] := List.length_eq_zero_iff.mp hp0
      exact hb (by simp [h, h'])
    obtain ⟨a, p', rfl⟩ := List.exists_cons_of_ne_nil hpne
    obtain ⟨b, q', rfl⟩ := List.exists_cons_of_ne_nil hqne
    have hd : 2 ≤ d := by simp at hp; omega
    cases a <;> cases b
    · exact (hb rfl).elim
    · simpa [holonomy, oldGain, bit, turn] using
        triangle_old_left_cap d hd (bit p') (bit q') (bit r)
    · rw [← norm_holonomy_swap _ (oldGain_skew d) (false :: true :: p') _ _]
      simpa [holonomy, oldGain, bit, turn] using
        triangle_old_left_cap d hd (bit q') (bit p') (bit r)
    · exact (hb rfl).elim

private theorem old_triangle_right {d : ℕ} {p q r : List Bool}
    (hq : q.length + 1 = d) (hr : r.length + 1 = d) :
    ‖holonomy (oldGain d) (false :: p) (true :: q) (true :: r)‖ ≤ 1 := by
  by_cases hb : bit q = bit r
  · have hcap : ‖oldGain d (true :: q) (true :: r)‖ ≤ 1 :=
      oldGain_cap (by simpa using hq) (by simpa using hr)
    have he : holonomy (oldGain d) (false :: p) (true :: q) (true :: r) =
        oldGain d (true :: q) (true :: r) := by
      unfold holonomy
      simp only [oldGain, hb]
      abel
    simpa only [he] using hcap
  · have hqne : q ≠ [] := by
      intro h
      have hlen : r.length = 0 := by simp [h] at hq; omega
      exact hb (by simp [h, List.length_eq_zero_iff.mp hlen])
    have hrne : r ≠ [] := by
      intro h
      have hlen : q.length = 0 := by simp [h] at hr; omega
      exact hb (by simp [h, List.length_eq_zero_iff.mp hlen])
    obtain ⟨a, q', rfl⟩ := List.exists_cons_of_ne_nil hqne
    obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hrne
    have hd : 2 ≤ d := by simp at hq; omega
    cases a <;> cases b
    · exact (hb rfl).elim
    · simpa [holonomy, oldGain, bit, turn] using
        triangle_old_right_cap d hd (bit p) (bit q') (bit r')
    · rw [← norm_holonomy_swap_last _ (oldGain_skew d) _ (true :: true :: q') _]
      simpa [holonomy, oldGain, bit, turn] using
        triangle_old_right_cap d hd (bit p) (bit r') (bit q')
    · exact (hb rfl).elim

private theorem old_triangle {d : ℕ} {p q r : List Bool}
    (hp : p.length = d) (hq : q.length = d) (hr : r.length = d) :
    ‖holonomy (oldGain d) p q r‖ ≤ 1 := by
  induction p generalizing d q r with
  | nil =>
    have hq0 : q = [] := List.length_eq_zero_iff.mp (by simpa [← hp] using hq)
    have hr0 : r = [] := List.length_eq_zero_iff.mp (by simpa [← hp] using hr)
    simp [hq0, hr0, holonomy, oldGain]
  | cons a p ih =>
    have hd : 0 < d := by simp at hp; omega
    have hqne : q ≠ [] := fun h => by simp [h] at hq; omega
    have hrne : r ≠ [] := fun h => by simp [h] at hr; omega
    obtain ⟨b, q, rfl⟩ := List.exists_cons_of_ne_nil hqne
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil hrne
    obtain ⟨h₁, h₂, h₃⟩ : p.length = d - 1 ∧ q.length = d - 1 ∧ r.length = d - 1 := by
      simp at hp hq hr
      omega
    change p.length + 1 = d at hp
    change q.length + 1 = d at hq
    change r.length + 1 = d at hr
    cases a <;> cases b <;> cases c
    · simpa [holonomy, oldGain, ← rotate_add, ← rotate_sub, norm_rotate] using ih h₁ h₂ h₃
    · exact old_triangle_left hp hq
    · rw [holonomy_rotate _ (oldGain_skew d) (false :: r) (false :: p) (true :: q)]
      exact old_triangle_left hr hp
    · exact old_triangle_right hq hr
    · rw [← holonomy_rotate _ (oldGain_skew d) (true :: p) (false :: q) (false :: r)]
      exact old_triangle_left hq hr
    · rw [← holonomy_rotate _ (oldGain_skew d) (true :: p) (false :: q) (true :: r)]
      exact old_triangle_right hr hp
    · rw [holonomy_rotate _ (oldGain_skew d) (false :: r) (true :: p) (true :: q)]
      exact old_triangle_right hp hq
    · simpa [holonomy, oldGain, ← rotate_add, ← rotate_sub, norm_rotate] using ih h₁ h₂ h₃

/-- Gain on a spoke directed from an old word to one of its prefixes. -/
def spokeGain (d : ℕ) (p x : List Bool) : OctagonPlane :=
  let tail := x.drop p.length
  rotate (heading p) (spoke (d - p.length) (bit tail) (bit tail.tail))

/-- Gain on the tree edge from a prefix to its indicated child. -/
def linkGain (d : ℕ) (p : List Bool) (b : Bool) : OctagonPlane :=
  rotate (heading p) (link (d - p.length) b)

private def freshGain (d : ℕ) (p q : List Bool) : OctagonPlane :=
  if Child p q then linkGain d p (bit (q.drop p.length))
  else if Child q p then -linkGain d q (bit (p.drop q.length)) else 0

private theorem freshGain_skew (d : ℕ) : Skew (freshGain d) := by
  intro p q
  by_cases h : Child p q
  · have h' : ¬ Child q p := by
      intro hh
      have h₁ := child_length h
      have h₂ := child_length hh
      omega
    simp [freshGain, h, h']
  · by_cases h' : Child q p <;> simp [freshGain, h, h']

/-- The skew gain defined by lowest common ancestors, spokes, and tree edges. -/
def gain (d : ℕ) : Vertex d → Vertex d → OctagonPlane
  | .inl x, .inl y => oldGain d x.toList y.toList
  | .inl x, .inr p => spokeGain d p.val x.toList
  | .inr p, .inl x => -spokeGain d p.val x.toList
  | .inr p, .inr q => freshGain d p.val q.val

theorem gain_skew (d : ℕ) : Skew (gain d) := by
  intro x y
  cases x <;> cases y
  · exact oldGain_skew d _ _
  · rfl
  · simp [gain]
  · exact freshGain_skew d _ _

theorem gain_old_cap (x y : Leaf d) : ‖gain d (.inl x) (.inl y)‖ ≤ 1 :=
  oldGain_cap (List.Vector.toList_length _) (List.Vector.toList_length _)

theorem gain_fresh_child (p q : Fresh d) (b : Bool) (h : q.val = p.val ++ [b]) :
    gain d (.inr p) (.inr q) = linkGain d p.val b := by
  simp [gain, freshGain, h, bit]

theorem gain_terminal_child (p : Fresh d) (x : Leaf d) (b : Bool)
    (h : x.toList = p.val ++ [b]) :
    gain d (.inr p) (.inl x) = linkGain d p.val b := by
  have hlen := List.Vector.toList_length x
  rw [h] at hlen
  have hheight : d - p.val.length = 1 := by simp at hlen; omega
  simp [gain, spokeGain, linkGain, h, hheight, bit, spoke_one, rotate_neg]

theorem gain_spoke_cap (x : Leaf d) (p : Fresh d) :
    ‖gain d (.inl x) (.inr p)‖ ≤ 2 := by
  have hp := p.property
  unfold gain spokeGain
  rw [norm_rotate]
  exact spoke_cap _ (by omega) _ _

private def spokeRow (d : ℕ) (x : List Bool) : OctagonPlane :=
  spoke d (bit x) (bit x.tail)

private theorem two_old_rows {d : ℕ} {x y : List Bool}
    (hx : x.length = d) (hy : y.length = d) (hd : 0 < d) :
    ‖oldGain d x y + spokeRow d y - spokeRow d x‖ ≤ 1 := by
  have hswap : ‖oldGain d y x + spokeRow d x - spokeRow d y‖ =
      ‖oldGain d x y + spokeRow d y - spokeRow d x‖ := by
    have he : oldGain d y x + spokeRow d x - spokeRow d y =
        -(oldGain d x y + spokeRow d y - spokeRow d x) := by
      rw [oldGain_skew d x y]
      abel
    rw [he, norm_neg]
  have hxne : x ≠ [] := fun h => by simp [h] at hx; omega
  have hyne : y ≠ [] := fun h => by simp [h] at hy; omega
  obtain ⟨a, p, rfl⟩ := List.exists_cons_of_ne_nil hxne
  obtain ⟨b, q, rfl⟩ := List.exists_cons_of_ne_nil hyne
  have hsame (c : Bool) :
      ‖oldGain d (c :: p) (c :: q) + spokeRow d (c :: q) - spokeRow d (c :: p)‖ ≤ 1 := by
    by_cases hb : bit p = bit q
    · change ‖oldGain d (c :: p) (c :: q) + spoke d c (bit q) - spoke d c (bit p)‖ ≤ 1
      rw [hb, add_sub_cancel_right]
      exact oldGain_cap (by simpa using hx) (by simpa using hy)
    · have hpne : p ≠ [] := by
        intro h
        have hz : q.length = 0 := by simp [h] at hx; simp at hy; omega
        exact hb (by simp [h, List.length_eq_zero_iff.mp hz])
      have hqne : q ≠ [] := by
        intro h
        have hz : p.length = 0 := by simp [h] at hy; simp at hx; omega
        exact hb (by simp [h, List.length_eq_zero_iff.mp hz])
      obtain ⟨u, p, rfl⟩ := List.exists_cons_of_ne_nil hpne
      obtain ⟨v, q, rfl⟩ := List.exists_cons_of_ne_nil hqne
      have hd' : 2 ≤ d := by simp at hx; omega
      have hs (u v : List Bool) : oldGain d (c :: u) (c :: v) =
          rotate (turn c) (oldGain (d - 1) u v) := by cases c <;> rfl
      rw [hs]
      cases u <;> cases v
      · exact (hb rfl).elim
      · simpa [spokeRow, bit, oldGain] using triangle_spoke_same_cap d hd' c (bit p) (bit q)
      · have he : rotate (turn c) (oldGain (d - 1) (true :: p) (false :: q)) +
              spokeRow d (c :: false :: q) - spokeRow d (c :: true :: p) =
            -(rotate (turn c) (oldCross (d - 1) (bit q) (bit p)) +
              spoke d c true - spoke d c false) := by
          simp only [oldGain, rotate_neg, spokeRow, bit, List.headD_cons, List.tail_cons]
          abel
        rw [he, norm_neg]
        exact triangle_spoke_same_cap d hd' c (bit q) (bit p)
      · exact (hb rfl).elim
  cases a <;> cases b
  · exact hsame false
  · simpa [spokeRow, oldGain, bit] using triangle_spoke_cross_cap d hd (bit p) (bit q)
  · rw [← hswap]
    simpa [spokeRow, oldGain, bit] using triangle_spoke_cross_cap d hd (bit q) (bit p)
  · exact hsame true

private theorem two_old_cap (p : Fresh d) (x y : Leaf d)
    (hx : p.val <+: x.toList) (hy : p.val <+: y.toList) :
    ‖holonomy (gain d) (.inl x) (.inl y) (.inr p)‖ ≤ 1 := by
  obtain ⟨xs, hxs⟩ := hx
  obtain ⟨ys, hys⟩ := hy
  have hlx := List.Vector.toList_length x
  have hly := List.Vector.toList_length y
  rw [← hxs, List.length_append] at hlx
  rw [← hys, List.length_append] at hly
  have hsx : xs.length = d - p.val.length := by omega
  have hsy : ys.length = d - p.val.length := by omega
  have hp := p.property
  simp only [holonomy, gain, spokeGain, ← hxs, ← hys, List.drop_left]
  have he : oldGain d (p.val ++ xs) (p.val ++ ys) =
      rotate (heading p.val) (oldGain (d - p.val.length) xs ys) := by
    calc
      _ = oldGain (p.val.length + xs.length) (p.val ++ xs) (p.val ++ ys) :=
        congrArg (fun k => oldGain k (p.val ++ xs) (p.val ++ ys)) hlx.symm
      _ = rotate (heading p.val) (oldGain xs.length xs ys) := oldGain_append _ _ _ _
      _ = _ := congrArg (fun k => rotate (heading p.val) (oldGain k xs ys)) hsx
  rw [he, ← rotate_add, ← rotate_sub, norm_rotate]
  exact two_old_rows hsx hsy (by omega)

private theorem one_old_cap (x : Leaf d) (p q : Fresh d)
    (hpq : Child p.val q.val) (hqx : q.val <+: x.toList) :
    ‖holonomy (gain d) (.inl x) (.inr p) (.inr q)‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := hpq
  obtain ⟨rs, hrs⟩ := hqx
  have hp := p.property
  have hq := q.property
  rw [hb, List.length_append] at hq
  have hheight : 2 ≤ d - p.val.length := by simp at hq; omega
  have hnext : d - q.val.length = (d - p.val.length) - 1 := by
    rw [hb, List.length_append]
    simp
    omega
  have hword : x.toList = p.val ++ b :: rs := by
    rw [← hrs, hb, List.append_assoc]
    rfl
  have hhead : heading q.val = heading p.val + turn b := by
    simp [hb, heading]
  have hleft : gain d (.inl x) (.inr p) =
      rotate (heading p.val) (spoke (d - p.val.length) b (bit rs)) := by
    simp [gain, spokeGain, hword, bit]
  have hright : gain d (.inl x) (.inr q) =
      rotate (heading p.val) (rotate (turn b) (spoke (d - p.val.length - 1)
        (bit rs) (bit rs.tail))) := by
    simp [gain, spokeGain, ← hrs, hhead, hnext, rotate_rotate]
  rw [holonomy, gain_fresh_child p q b hb, hleft, hright]
  unfold linkGain
  rw [← rotate_add, ← rotate_sub, norm_rotate]
  have he (a b c : OctagonPlane) : a + b - c = a - c + b := by abel
  rw [he]
  exact triangle_link_cap (d - p.val.length) hheight b (bit rs) (bit rs.tail)

private theorem no_fresh_triangle (p q r : Fresh d)
    (hpq : (graph d).Adj (.inr p) (.inr q))
    (hqr : (graph d).Adj (.inr q) (.inr r))
    (hpr : (graph d).Adj (.inr p) (.inr r)) : False := by
  rcases fresh_adj.mp hpq with h₁ | h₁ <;>
    rcases fresh_adj.mp hqr with h₂ | h₂ <;>
    rcases fresh_adj.mp hpr with h₃ | h₃ <;>
    have h₁' := child_length h₁ <;> have h₂' := child_length h₂ <;>
    have h₃' := child_length h₃ <;> omega

/-- All graph triangles satisfy the unit holonomy cap. -/
theorem gain_triangle_cap (x y z : Vertex d)
    (hxy : (graph d).Adj x y) (hyz : (graph d).Adj y z) (hxz : (graph d).Adj x z) :
    ‖holonomy (gain d) x y z‖ ≤ 1 := by
  let g := gain d
  have hs := gain_skew d
  change ‖holonomy g x y z‖ ≤ 1
  have hold (a b : Leaf d) (p : Fresh d)
      (hpa : (graph d).Adj (.inr p) (.inl a)) (hpb : (graph d).Adj (.inr p) (.inl b)) :
      ‖holonomy g (.inl a) (.inl b) (.inr p)‖ ≤ 1 :=
    two_old_cap p a b (spoke_adj.mp hpa) (spoke_adj.mp hpb)
  have hfresh (a : Leaf d) (p q : Fresh d)
      (hpa : (graph d).Adj (.inr p) (.inl a)) (hqa : (graph d).Adj (.inr q) (.inl a))
      (hpq : (graph d).Adj (.inr p) (.inr q)) :
      ‖holonomy g (.inl a) (.inr p) (.inr q)‖ ≤ 1 := by
    rcases fresh_adj.mp hpq with h | h
    · exact one_old_cap a p q h (spoke_adj.mp hqa)
    · rw [← norm_holonomy_swap_last g hs]
      exact one_old_cap a q p h (spoke_adj.mp hpa)
  cases x <;> cases y <;> cases z
  · exact old_triangle (List.Vector.toList_length _) (List.Vector.toList_length _)
      (List.Vector.toList_length _)
  · exact hold _ _ _ hxz.symm hyz.symm
  · rw [holonomy_rotate g hs]
    exact hold _ _ _ hyz hxy.symm
  · exact hfresh _ _ _ hxy.symm hxz.symm hyz
  · rw [← holonomy_rotate g hs]
    exact hold _ _ _ hxy hxz
  · rw [← holonomy_rotate g hs]
    exact hfresh _ _ _ hyz.symm hxy hxz.symm
  · rw [holonomy_rotate g hs]
    exact hfresh _ _ _ hxz hyz hxy
  · exact (no_fresh_triangle _ _ _ hxy hyz hxz).elim

end

end OctagonReconstruction.BinaryTree
