/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/RankLayouts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marked integer layouts and finite uniform separation of vertex sites. -/

/- Source: Hazel Everett, Sylvain Lazard, Giuseppe Liotta and Stephen Wismath,
Small Universal Point Sets for Planar Graphs, DOI 10.1007/s00454-009-9149-3,
and the Lean4Human 84F0 target, frozen at 222c809fa7c5dc3337995337edeaf426aa7655e5.
The independently checked construction is credited to the authors and the public
Lean4Human issue 2 discussion; original Lean contributions also remain available
under CC BY 4.0 in the pinned 84F0 research checkpoint. -/

import D5.S3.Combinatorics.Graph.OneBendUniversal.Geometry
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2

open OneBendTarget

namespace OneBendLines

noncomputable def codeX (i : ℕ) : ℝ := -((1/32:ℝ)^i)

theorem code_negative (i : ℕ) : codeX i < 0 := by
  unfold codeX
  exact neg_lt_zero.mpr (by positivity)

theorem code_separation {i j : ℕ} (h : i < j) :
    codeX i ≤ 16*codeX j ∧ codeX i/2 < codeX j := by
  have hp : (1/32:ℝ)^j ≤ (1/32:ℝ)^(i+1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_succ] at hp
  have hn := code_negative j
  unfold codeX at *
  constructor <;> linarith

theorem code_strictMono : StrictMono codeX := by
  intro i j h
  have hs := (code_separation h).1
  have hn := code_negative j
  linarith

private theorem code_min (i j : ℕ) :
    min (codeX i) (codeX j) = codeX (min i j) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h,min_eq_left (code_strictMono.monotone h)]
  · rw [min_eq_right h,min_eq_right (code_strictMono.monotone h)]

private theorem code_max (i j : ℕ) :
    max (codeX i) (codeX j) = codeX (max i j) := by
  rcases le_total i j with h | h
  · rw [max_eq_right h,max_eq_right (code_strictMono.monotone h)]
  · rw [max_eq_left h,max_eq_left (code_strictMono.monotone h)]

/-- The purely order-theoretic data sufficient for the geometric construction
on a linearly ordered set of vertex and mark positions. -/
def MarkedLayout {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (mark : Sym2 (Fin n) → ℕ) : Prop :=
  Function.Injective p ∧
  (∀ i j, G.Adj i j → min (p i) (p j) < mark s(i,j) ∧ mark s(i,j) < max (p i) (p j)) ∧
  (∀ i j, G.Adj i j → ∀ k, p k ≠ mark s(i,j)) ∧
  (∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) → mark s(i,j) ≠ mark s(u,v)) ∧
  (∀ i j u v, G.Adj i j → G.Adj u v → s(i,j) ≠ s(u,v) →
    mark s(i,j) < mark s(u,v) →
    (min (p u) (p v) ≤ min (p i) (p j) ∨ mark s(i,j) < min (p u) (p v)) ∧
    (max (p u) (p v) ≤ max (p i) (p j) ∨ max (p i) (p j) < mark s(u,v)))

theorem marked_layout_draws {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (mark : Sym2 (Fin n) → ℕ) (h : MarkedLayout G p mark) :
    oneBend45 G (graphSites (codeX ∘ p)) (edgeBends (codeX ∘ p) (codeX ∘ mark)) := by
  obtain ⟨hinj,hbetween,hvertices,hmarks,hpages⟩ := h
  apply graph_one_bend
  · exact code_strictMono.injective.comp hinj
  · intro i
    exact code_negative (p i)
  · intro i j hij
    obtain ⟨h₁,h₂⟩ := hbetween i j hij
    simp only [Function.comp_apply,code_min,code_max]
    exact ⟨(code_separation h₁).1,(code_separation h₂).2⟩
  · intro i j hij k
    rcases lt_or_gt_of_ne (hvertices i j hij k) with hk | hk
    · exact Or.inl (code_strictMono hk)
    · exact Or.inr (code_separation hk).2
  · intro i j u v hij huv hne
    exact fun he => hmarks i j u v hij huv hne (code_strictMono.injective he)
  · intro i j u v hij huv hne hlt
    have horder := code_strictMono.lt_iff_lt.mp hlt
    obtain ⟨hupper,hlower⟩ := hpages i j u v hij huv hne horder
    simp only [Function.comp_apply,code_min,code_max]
    refine ⟨(code_separation horder).2,?_,?_⟩
    · rcases hupper with h | h
      · exact Or.inl (code_strictMono.monotone h)
      · exact Or.inr (code_separation h).2
    · rcases hlower with h | h
      · exact Or.inl (code_strictMono.monotone h)
      · exact Or.inr (code_strictMono h)

/-- For a fixed positive code spacing M, permutations of the vertex ranks
all use one common set of n sites. -/
theorem universal_from_marked_layouts (n M : ℕ) (hM : 0 < M)
    (layouts : ∀ G : SimpleGraph (Fin n), planar45 G →
      ∃ rank : Equiv.Perm (Fin n), ∃ mark : Sym2 (Fin n) → ℕ,
        MarkedLayout G (fun i => (rank i).val*M) mark) :
    ∃ P : Finset Pt45, P.card = n ∧
      ∀ G : SimpleGraph (Fin n), planar45 G →
        ∃ p b, oneBend45 G p b ∧ ∀ i, p i ∈ P := by
  classical
  let sites := graphSites (fun i : Fin n => codeX (i.val*M))
  have hinj : Function.Injective sites := by
    intro i j h
    apply Fin.ext
    have hx := congrArg (fun p : Pt45 => p 0) h
    have he : i.val*M = j.val*M := code_strictMono.injective hx
    exact Nat.eq_of_mul_eq_mul_right hM he
  refine ⟨Finset.univ.image sites, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  · intro G planar
    obtain ⟨rank,mark,hlayout⟩ := layouts G planar
    let p := fun i : Fin n => (rank i).val*M
    refine ⟨graphSites (codeX ∘ p),edgeBends (codeX ∘ p) (codeX ∘ mark),
      marked_layout_draws G p mark hlayout,?_⟩
    intro i
    apply Finset.mem_image.mpr
    exact ⟨rank i,Finset.mem_univ _,rfl⟩

end OneBendLines

namespace OneBendLines

open Finset

def rankCount {n : ℕ} (p : Fin n → ℕ) (t : ℕ) : ℕ :=
  (univ.filter fun i => p i < t).card

theorem rankCount_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (rankCount p) := by
  intro t u h
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le h⟩

theorem rankCount_strict {n : ℕ} (p : Fin n → ℕ) {t u : ℕ}
    (h : t ≤ u) (w : ∃ i, t ≤ p i ∧ p i < u) :
    rankCount p t < rankCount p u := by
  obtain ⟨i,hi,hj⟩ := w
  apply card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro j hj'
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj').2.trans_le h⟩
  · intro he
    have hm : i ∈ univ.filter (fun j => p j < u) := mem_filter.mpr ⟨mem_univ _,hj⟩
    rw [← he] at hm
    exact (not_lt_of_ge hi) (mem_filter.mp hm).2

theorem rankCount_lt_n {n : ℕ} (p : Fin n → ℕ) (i : Fin n) :
    rankCount p (p i) < n := by
  have hm : i ∉ univ.filter (fun j => p j < p i) := by simp
  have hc : (univ.filter (fun j => p j < p i)).card < (univ : Finset (Fin n)).card := by
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun h => hm (by rw [h]; exact mem_univ i)⟩)
  simpa [rankCount] using hc

noncomputable def rankPerm {n : ℕ} (p : Fin n → ℕ) (hinj : Function.Injective p) :
    Equiv.Perm (Fin n) := by
  let f (i : Fin n) : Fin n := ⟨rankCount p (p i),rankCount_lt_n p i⟩
  have hf : Function.Injective f := by
    intro i j he
    by_contra hij
    have hneq : p i ≠ p j := fun h => hij (hinj h)
    have heq := congrArg Fin.val he
    rcases lt_or_gt_of_ne hneq with h | h
    · exact (ne_of_lt (rankCount_strict p h.le ⟨i,le_rfl,h⟩)) heq
    · exact (ne_of_lt (rankCount_strict p h.le ⟨j,le_rfl,h⟩)) heq.symm
  exact Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩

@[simp] theorem rankPerm_val {n : ℕ} (p : Fin n → ℕ) (hinj : Function.Injective p) (i : Fin n) :
    (rankPerm p hinj i).val = rankCount p (p i) := rfl

noncomputable def packedPosition {n : ℕ} (p : Fin n → ℕ) (M t : ℕ) : ℕ :=
  if ∃ i, p i = t then rankCount p t*M
  else (rankCount p t-1)*M+(t+1)

theorem packedPosition_vertex {n : ℕ} (p : Fin n → ℕ) (M : ℕ) (i : Fin n) :
    packedPosition p M (p i) = rankCount p (p i)*M := by
  unfold packedPosition
  rw [ite_eq_left ⟨i,rfl⟩]

/-- Stretch all marked positions so that the vertex ranks are spaced by M.
Every relevant nonvertex position has a vertex strictly before it. -/
theorem packedPosition_strict {n : ℕ} (p : Fin n → ℕ) (M t u : ℕ)
    (hM : 0 < M) (h : t < u) (htM : t+1 < M)
    (ht : ∃ i, p i ≤ t) (hu : ∃ i, p i ≤ u) :
    packedPosition p M t < packedPosition p M u := by
  let r := rankCount p t
  let s := rankCount p u
  have hrs : r ≤ s := rankCount_mono p h.le
  have hrS : ¬ (∃ i, p i = t) → 0 < r := by
    intro hn
    obtain ⟨i,hi⟩ := ht
    have hi' : p i < t := lt_of_le_of_ne hi (fun he => hn ⟨i,he⟩)
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  have hsS : ¬ (∃ i, p i = u) → 0 < s := by
    intro hn
    obtain ⟨i,hi⟩ := hu
    have hi' : p i < u := lt_of_le_of_ne hi (fun he => hn ⟨i,he⟩)
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
  unfold packedPosition
  by_cases tv : ∃ i, p i = t
  · rw [ite_eq_left tv]
    have hrs' : r < s := by
      obtain ⟨i,he⟩ := tv
      exact rankCount_strict p h.le ⟨i,by omega,by omega⟩
    by_cases uv : ∃ i, p i = u
    · rw [ite_eq_left uv]
      exact Nat.mul_lt_mul_of_pos_right hrs' hM
    · rw [ite_eq_right uv]
      have hh := Nat.mul_le_mul_right M (show r ≤ s-1 by omega)
      change r*M < (s-1)*M+(u+1)
      omega
  · rw [ite_eq_right tv]
    have hr := hrS tv
    have hleft : (r-1)*M+(t+1) < r*M := by
      have he : (r-1+1)*M = r*M := by rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
      rw [Nat.add_mul,one_mul] at he
      omega
    by_cases uv : ∃ i, p i = u
    · rw [ite_eq_left uv]
      exact hleft.trans_le (Nat.mul_le_mul_right M hrs)
    · rw [ite_eq_right uv]
      change (r-1)*M+(t+1) < (s-1)*M+(u+1)
      have hh := Nat.mul_le_mul_right M (show r-1 ≤ s-1 by omega)
      omega

end OneBendLines

namespace OneBendLines

/-- Stretch a marked layout to a fixed rank spacing without changing any
orders among its vertices or edge marks. -/
theorem stretch_layout {n M : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (mark : Sym2 (Fin n) → ℕ) (h : MarkedLayout G p mark)
    (hM : 0 < M)
    (boundV : ∀ i, p i+1 < M)
    (boundE : ∀ i j, G.Adj i j → mark s(i,j)+1 < M) :
    ∃ rank : Equiv.Perm (Fin n), ∃ marks : Sym2 (Fin n) → ℕ,
      MarkedLayout G (fun i => (rank i).val*M) marks := by
  obtain ⟨hinj,hbetween,hvertices,hmarks,hpages⟩ := h
  let f := packedPosition p M
  let good (t : ℕ) : Prop := t+1 < M ∧ ∃ i, p i ≤ t
  have gv (i : Fin n) : good (p i) := ⟨boundV i,i,le_rfl⟩
  have ge (i j : Fin n) (hij : G.Adj i j) : good (mark s(i,j)) := by
    refine ⟨boundE i j hij,?_⟩
    have hm := (hbetween i j hij).1
    rcases min_choice (p i) (p j) with h | h
    · exact ⟨i,by omega⟩
    · exact ⟨j,by omega⟩
  have strict {t u : ℕ} (ht : good t) (hu : good u) (hlt : t < u) : f t < f u :=
    packedPosition_strict p M t u hM hlt ht.1 ht.2 hu.2
  have mono {t u : ℕ} (ht : good t) (hu : good u) (hle : t ≤ u) : f t ≤ f u := by
    rcases lt_or_eq_of_le hle with h | rfl
    · exact (strict ht hu h).le
    · rfl
  have injective {t u : ℕ} (ht : good t) (hu : good u) (heq : f t = f u) : t = u := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact (strict ht hu h).ne heq
    · exact (strict hu ht h).ne heq.symm
  have orderBack {t u : ℕ} (ht : good t) (hu : good u) (hlt : f t < f u) : t < u := by
    by_contra! h
    exact (not_lt_of_ge (mono hu ht h)) hlt
  have gmin (i j : Fin n) : good (min (p i) (p j)) := by
    rcases min_choice (p i) (p j) with h | h
    · rw [h]; exact gv i
    · rw [h]; exact gv j
  have gmax (i j : Fin n) : good (max (p i) (p j)) := by
    rcases max_choice (p i) (p j) with h | h
    · rw [h]; exact gv i
    · rw [h]; exact gv j
  have fmin (i j : Fin n) : min (f (p i)) (f (p j)) = f (min (p i) (p j)) := by
    rcases le_total (p i) (p j) with h | h
    · rw [min_eq_left h,min_eq_left (mono (gv i) (gv j) h)]
    · rw [min_eq_right h,min_eq_right (mono (gv j) (gv i) h)]
  have fmax (i j : Fin n) : max (f (p i)) (f (p j)) = f (max (p i) (p j)) := by
    rcases le_total (p i) (p j) with h | h
    · rw [max_eq_right h,max_eq_right (mono (gv i) (gv j) h)]
    · rw [max_eq_left h,max_eq_left (mono (gv j) (gv i) h)]
  have layout : MarkedLayout G (f ∘ p) (f ∘ mark) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro i j he
      exact hinj (injective (gv i) (gv j) he)
    · intro i j hij
      simp only [Function.comp_apply,fmin,fmax]
      exact ⟨strict (gmin i j) (ge i j hij) (hbetween i j hij).1,
        strict (ge i j hij) (gmax i j) (hbetween i j hij).2⟩
    · intro i j hij k he
      exact hvertices i j hij k (injective (gv k) (ge i j hij) he)
    · intro i j u v hij huv hne he
      exact hmarks i j u v hij huv hne (injective (ge i j hij) (ge u v huv) he)
    · intro i j u v hij huv hne hlt
      have ho := orderBack (ge i j hij) (ge u v huv) hlt
      obtain ⟨hU,hL⟩ := hpages i j u v hij huv hne ho
      simp only [Function.comp_apply,fmin,fmax]
      constructor
      · rcases hU with h | h
        · exact Or.inl (mono (gmin u v) (gmin i j) h)
        · exact Or.inr (strict (ge i j hij) (gmin u v) h)
      · rcases hL with h | h
        · exact Or.inl (mono (gmax u v) (gmax i j) h)
        · exact Or.inr (strict (gmax i j) (ge u v huv) h)
  refine ⟨rankPerm p hinj,f ∘ mark,?_⟩
  have he : (fun i => (rankPerm p hinj i).val*M) = f ∘ p := by
    funext i
    rw [rankPerm_val]
    exact (packedPosition_vertex p M i).symm
  rw [he]
  exact layout

end OneBendLines

namespace OneBendLines

open Finset

/-- The remaining combinatorial assertion is existence of the marked
two-page layout. Finiteness supplies a single spacing for each order. -/
theorem universal_of_integer_layouts
    (h : ∀ n (G : SimpleGraph (Fin n)), planar45 G →
      ∃ p : Fin n → ℕ, ∃ mark : Sym2 (Fin n) → ℕ, MarkedLayout G p mark) :
    OneBendTarget.UniversalStatement := by
  intro n
  classical
  let LayoutGraph := {G : SimpleGraph (Fin n) // planar45 G}
  let : Fintype LayoutGraph := Fintype.ofFinite LayoutGraph
  let : Fintype (Sym2 (Fin n)) := Fintype.ofFinite _
  let p (g : LayoutGraph) := Classical.choose (h n g.val g.property)
  let mark (g : LayoutGraph) := Classical.choose (Classical.choose_spec (h n g.val g.property))
  have good (g : LayoutGraph) : MarkedLayout g.val (p g) (mark g) :=
    Classical.choose_spec (Classical.choose_spec (h n g.val g.property))
  let bound (g : LayoutGraph) :=
    (univ : Finset (Fin n)).sup (p g) + (univ : Finset (Sym2 (Fin n))).sup (mark g)+2
  let M := (univ : Finset LayoutGraph).sup bound+1
  apply universal_from_marked_layouts n M (by dsimp [M]; omega)
  intro G hG
  let g : LayoutGraph := ⟨G,hG⟩
  have hB : bound g ≤ (univ : Finset LayoutGraph).sup bound :=
    le_sup (mem_univ g)
  apply stretch_layout G (p g) (mark g) (good g) (by dsimp [M]; omega)
  · intro i
    have hi : p g i ≤ (univ : Finset (Fin n)).sup (p g) := le_sup (mem_univ i)
    change (univ : Finset (Fin n)).sup (p g) + (univ : Finset (Sym2 (Fin n))).sup (mark g)+2 ≤
      (univ : Finset LayoutGraph).sup bound at hB
    change _ + 1 < (univ : Finset LayoutGraph).sup bound + 1
    omega
  · intro i j _
    have hi : mark g s(i,j) ≤ (univ : Finset (Sym2 (Fin n))).sup (mark g) :=
      le_sup (mem_univ _)
    change (univ : Finset (Fin n)).sup (p g) + (univ : Finset (Sym2 (Fin n))).sup (mark g)+2 ≤
      (univ : Finset LayoutGraph).sup bound at hB
    change _ + 1 < (univ : Finset LayoutGraph).sup bound + 1
    omega

end OneBendLines
