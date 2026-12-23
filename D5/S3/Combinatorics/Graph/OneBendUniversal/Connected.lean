/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/Connected
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/Connected
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Planar-map augmentation and marked layouts for connected straight drawings. -/

/- Source: Hazel Everett, Sylvain Lazard, Giuseppe Liotta and Stephen Wismath,
Small Universal Point Sets for Planar Graphs, DOI 10.1007/s00454-009-9149-3,
and the Lean4Human 84F0 target, frozen at 222c809fa7c5dc3337995337edeaf426aa7655e5.
The independently checked construction is credited to the authors and the public
Lean4Human issue 2 discussion; original Lean contributions also remain available
under CC BY 4.0 in the pinned 84F0 research checkpoint. -/

import D5.S3.Combinatorics.Graph.OneBendUniversal.External.CanonicalNear
import D5.S3.Combinatorics.Graph.OneBendUniversal.CanonicalBook
import D5.S3.Combinatorics.Graph.OneBendUniversal.External.PaperLib.Combinatorics.PlanarIncidence.StraightLineEuler
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Complex.Norm
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open OneBendTarget

namespace MonotoneBook

open SimpleGraph
open Papers.arxiv_2410_12083
open OneBendLines

/-- A finite two-connected graph with a spherical rotation map has a
marked layout in the model of the frozen one-bend target. -/
theorem marked_of_planarMap {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 3 ≤ n) (h2 : G.IsVertexConnected 2) (M : PlanarMap G)
    (d_out : G.Dart) : ∃ p m, MarkedLayout G p m := by
  obtain ⟨T, MT, d_outT, hGT, hT2, _, _, _, htri⟩ :=
    exists_nearTriangulation h2 M d_out
  obtain ⟨k, hk3, hper, _, hc_inj, _, hsame⟩ :=
    MT.exists_faceCycle_enum hT2 d_outT
  obtain ⟨C, _, _⟩ :=
    exists_canonicalOrdering_of_nearTriangulation n (by simp) hn hT2
      MT d_outT htri k hk3 hper hc_inj hsame
  obtain ⟨p,m,hm⟩ := marked_canonical T C
  exact ⟨p,m,marked_subgraph hGT hm⟩

end MonotoneBook

namespace MonotoneBook

open SimpleGraph Equiv Equiv.Perm
open OneBendLines

private theorem maximal_step {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (hmax : ∀ T, G ≤ T → Nonempty (PlanarMap T) → T ≤ G)
    (d : G.Dart) : d.snd = (M.rot d).snd ∨ G.Adj d.snd (M.rot d).snd := by
  by_cases hne : d.snd = (M.rot d).snd
  · exact Or.inl hne
  right
  by_contra hnadj
  let a := d.symm
  let b := M.facePerm (M.facePerm a)
  have ha : a.fst = d.snd := rfl
  have hb : b.fst = (M.rot d).snd := by
    rw [show b.fst = (M.facePerm a).snd from M.facePerm_fst _]
    simp only [a, PlanarMap.facePerm_def, Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]
  have hface : M.SameFace a b := ⟨2, by simp [b,pow_two]⟩
  have hne' : a.fst ≠ b.fst := by rw [ha,hb]; exact hne
  have hn' : ¬ G.Adj a.fst b.fst := by rw [ha,hb]; exact hnadj
  let T := addEdgeGraph G a.fst b.fst
  have hle : T ≤ G := hmax T (le_addEdgeGraph _ _ _) ⟨M.addChord hface hne' hn'⟩
  exact hn' (hle (addEdgeGraph_adj_of_ne G hne'))

private def away {V : Type*} {G : SimpleGraph V} (w : V) (d : G.Dart)
    (hd : d.fst = w) : ↥({w}ᶜ : Set V) :=
  ⟨d.snd, by simp [← hd]⟩

/-- All neighbours of a vertex lie in one component after deleting it in
a chord-maximal planar map. Rotation transitivity and chord addition suffice. -/
private theorem neighbours_linked {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (hmax : ∀ T, G ≤ T → Nonempty (PlanarMap T) → T ≤ G)
    (w : V) (d e : G.Dart) (hd : d.fst = w) (he : e.fst = w) :
    (G.induce ({w}ᶜ : Set V)).Reachable (away w d hd) (away w e he) := by
  have hstep (a : G.Dart) (ha : a.fst = w) :
      (G.induce ({w}ᶜ : Set V)).Reachable (away w a ha)
        (away w (M.rot a) ((M.rot_fst a).trans ha)) := by
    rcases maximal_step M hmax a with h|h
    · have eq : away w a ha = away w (M.rot a) ((M.rot_fst a).trans ha) := Subtype.ext h
      rw [eq]
    · exact Adj.reachable h
  have htail (k : ℕ) : ((M.rot ^ k) d).fst = w := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ', Perm.mul_apply, M.rot_fst]; exact ih
  have hpow (k : ℕ) : (G.induce ({w}ᶜ : Set V)).Reachable (away w d hd)
      (away w ((M.rot ^ k) d) (htail k)) := by
    induction k with
    | zero => simp only [pow_zero, Perm.one_apply]; exact Reachable.rfl
    | succ k ih =>
      have h := ih.trans (hstep ((M.rot ^ k) d) (htail k))
      simpa only [pow_succ', Perm.mul_apply] using h
  let _ : Finite G.Dart := M.finite_dart
  obtain ⟨k,hk⟩ := (M.sameCycle_of_fst_eq d e (hd.trans he.symm)).exists_nat_pow_eq
  exact hk ▸ hpow k

private theorem exists_neighbour_path {V : Type*} {G : SimpleGraph V}
    (hc : G.Connected) (w : V) (x : ↥({w}ᶜ : Set V)) :
    ∃ (d : G.Dart) (hd : d.fst = w),
      (G.induce ({w}ᶜ : Set V)).Reachable (away w d hd) x := by
  obtain ⟨p,hp,_⟩ := hc.exists_path_of_dist w x.val
  have hx : x.val ≠ w := x.property
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne hx.symm
  have hfirst := p.adj_snd hnil
  let d : G.Dart := ⟨(w,p.snd),hfirst⟩
  have hp' : (Walk.cons hfirst p.tail).IsPath := by rwa [p.cons_tail_eq hnil]
  have hnot := (Walk.cons_isPath_iff hfirst p.tail).mp hp' |>.2
  refine ⟨d,rfl,?_⟩
  have hmem : ∀ u ∈ p.tail.support, u ∈ ({w}ᶜ : Set V) := by
    intro u hu
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    intro e
    exact hnot (e ▸ hu)
  exact ⟨p.tail.induce _ hmem⟩

theorem maximal_planarMap_two_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hn : 3 ≤ n) (hc : G.Connected)
    (M : PlanarMap G) (hmax : ∀ T, G ≤ T → Nonempty (PlanarMap T) → T ≤ G) :
    G.IsVertexConnected 2 := by
  rw [isVertexConnected_two_iff_card]
  refine ⟨by simpa using hn,?_⟩
  intro w
  have hne : Nonempty ↥({w}ᶜ : Set (Fin n)) := by
    obtain ⟨v,hv⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) w
    exact ⟨⟨v,by simpa using hv⟩⟩
  let _ := hne
  apply Connected.mk
  intro x y
  obtain ⟨d,hd,hxd⟩ := exists_neighbour_path hc w x
  obtain ⟨e,he,hye⟩ := exists_neighbour_path hc w y
  exact hxd.symm.trans ((neighbours_linked M hmax w d e hd he).trans hye)

/-- A connected graph on at least three vertices with a planar map has
a marked layout. Enlarge the map to a maximal planar supergraph, then
apply the verified two-connected near-triangulation construction. -/
theorem marked_of_connected_map {n : ℕ} (G : SimpleGraph (Fin n))
    (hn : 3 ≤ n) (hc : G.Connected) (M : PlanarMap G) :
    ∃ p m, MarkedLayout G p m := by
  classical
  let S := {T : SimpleGraph (Fin n) | G ≤ T ∧ Nonempty (PlanarMap T)}
  obtain ⟨T,hmax⟩ := (Set.toFinite S).exists_maximal ⟨G,le_rfl,⟨M⟩⟩
  obtain ⟨hGT,⟨MT⟩⟩ := hmax.1
  have hcT : T.Connected := hc.mono hGT
  have hm : ∀ U, T ≤ U → Nonempty (PlanarMap U) → U ≤ T := by
    intro U hTU hU
    exact hmax.2 (show U ∈ S from ⟨hGT.trans hTU,hU⟩) hTU
  have h2 := maximal_planarMap_two_connected hn hcT MT hm
  have hnon : Nonempty T.Dart := by
    let w : Fin n := ⟨0,by omega⟩
    let v : Fin n := ⟨1,by omega⟩
    have hv : v ∈ ({w}ᶜ : Set (Fin n)) := by simp [v,w,Fin.ext_iff]
    obtain ⟨d,_,_⟩ := exists_neighbour_path hcT w ⟨v,hv⟩
    exact ⟨d⟩
  obtain ⟨d⟩ := hnon
  obtain ⟨p,m,hp⟩ := marked_of_planarMap T hn h2 MT d
  exact ⟨p,m,marked_subgraph hGT hp⟩

end MonotoneBook

namespace MonotoneBook

open Set Function
open scoped unitInterval

noncomputable def toComplex (x : Pt45) : ℂ := ⟨x 0,x 1⟩

theorem toComplex_injective : Function.Injective toComplex := by
  intro a b h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem complex_segment (a b : Pt45) (t : unitInterval) :
    Path.segment (toComplex a) (toComplex b) t = toComplex (Path.segment a b t) := by
  change AffineMap.lineMap (toComplex a) (toComplex b) (t : ℝ) =
    toComplex (AffineMap.lineMap a b (t : ℝ))
  apply Complex.ext <;>
    simp [AffineMap.lineMap_apply_module, toComplex, PiLp.add_apply, PiLp.smul_apply]

end MonotoneBook

namespace MonotoneBook

open SimpleGraph Equiv Equiv.Perm
open Set Function OneBendLines
open scoped unitInterval

/-- The open segment is the path restricted to the open unit interval. -/
private theorem path_open (a b : ℂ) :
    openSegment ℝ a b = Path.segment a b '' Ioo (0 : unitInterval) 1 := by
  rw [openSegment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,⟨ht.1.le,ht.2.le⟩⟩,ht,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(t : ℝ),ht,rfl⟩

theorem straight_complex {n : ℕ} {G : SimpleGraph (Fin n)} (h : planar45 G) :
    ∃ pos : Fin n → ℂ, G.IsStraightLinePlanarDrawing pos := by
  obtain ⟨p,hp⟩ := h
  let ν := toComplex ∘ p
  have hinj : Injective ν := toComplex_injective.comp hp.1.1
  have hpath {u v : Fin n} (hG : G.Adj u v) : Injective (Path.segment (p u) (p v)) :=
    Path.segment_injective_of_ne (fun e => hG.ne (hp.1.1 e))
  have hno {u v : Fin n} (hG : G.Adj u v) (w : Fin n) :
      ν w ∉ Path.segment (ν u) (ν v) '' Ioo (0 : unitInterval) 1 := by
    rintro ⟨t,ht,he⟩
    have hback : Path.segment (p u) (p v) t = p w := by
      apply toComplex_injective
      rw [← complex_segment]
      exact he
    have hm : p w ∈ segment ℝ (p u) (p v) := by
      rw [← Path.range_segment]
      exact ⟨t,hback⟩
    rcases hp.2 u v hG w hm with rfl|rfl
    · have hz : t = 0 := hpath hG (by simpa using hback)
      exact (ne_of_gt ht.1) hz
    · have hz : t = 1 := hpath hG (by simpa using hback)
      exact (ne_of_lt ht.2) hz
  refine ⟨ν,hinj,?_,?_⟩
  · intro u v huv w
    rw [path_open]
    exact hno huv w
  · intro u v x y huv hxy hne
    rw [path_open,path_open]
    apply Set.disjoint_left.2
    intro z hz hz'
    obtain ⟨t,ht,he⟩ := hz
    obtain ⟨s,hs,he'⟩ := hz'
    have hback : Path.segment (p u) (p v) t = Path.segment (p x) (p y) s := by
      apply toComplex_injective
      rw [← complex_segment,← complex_segment]
      exact he.trans he'.symm
    have hleft : Path.segment (p u) (p v) t ∈ segment ℝ (p u) (p v) := by
      rw [← Path.range_segment]
      exact ⟨t,rfl⟩
    have hright : Path.segment (p u) (p v) t ∈ segment ℝ (p x) (p y) := by
      rw [hback,← Path.range_segment]
      exact ⟨s,rfl⟩
    obtain ⟨w,hw,hwe⟩ := hp.1.2 u v x y huv hxy hne ⟨hleft,hright⟩
    apply hno huv w
    refine ⟨t,ht,?_⟩
    change Path.segment (toComplex (p u)) (toComplex (p v)) t = toComplex (p w)
    rw [complex_segment,← hwe]

private theorem rotation_count {n : ℕ} {G : SimpleGraph (Fin n)}
    (R : G.RotationScheme) (hnoiso : ∀ v, ∃ w, G.Adj v w) :
    TauCeti.orbitCount R.rot = n := by
  classical
  have hfst_zpow : ∀ (k : ℤ) (d : G.Dart), ((R.rot ^ k) d).fst = d.fst := by
    intro k
    refine Int.induction_on k (fun d ↦ by simp) ?_ ?_
    · intro n ih d
      rw [zpow_add_one, Perm.mul_apply, ih, R.fst_rot]
    · intro n ih d
      rw [zpow_sub_one, Perm.mul_apply, ih]
      simp
  let φ : Quotient (SameCycle.setoid R.rot) → Fin n :=
    Quotient.lift (fun d : G.Dart ↦ d.fst) fun d₁ d₂ ⟨k,hk⟩ ↦ by
      rw [← hk,hfst_zpow]
  have hinj : Function.Injective φ := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | _ d₁ =>
    induction q₂ using Quotient.inductionOn with | _ d₂ =>
    exact Quotient.sound (R.sameCycle_of_fst_eq h)
  have hsurj : Function.Surjective φ := by
    intro v
    obtain ⟨w,hvw⟩ := hnoiso v
    exact ⟨Quotient.mk _ ⟨(v,w),hvw⟩,rfl⟩
  rw [TauCeti.orbitCount_def, Nat.card_congr (Equiv.ofBijective φ ⟨hinj,hsurj⟩)]
  simp

/-- Identify the Euler formula of the geometric rotation model with the
dart Euler formula used by the canonical-ordering theorem. The two libraries
define their involutions and orbit counts independently. -/
theorem planarmap_of_rotation {n : ℕ} {G : SimpleGraph (Fin n)}
    (R : G.RotationScheme) (hR : IsPlanarMap R)
    (hc : G.Connected) (hn : 2 ≤ n) : Nonempty (PlanarMap G) := by
  classical
  have hnoiso : ∀ v, ∃ w, G.Adj v w := by
    intro v
    obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) v
    obtain ⟨p,_,_⟩ := hc.exists_path_of_dist v w
    exact ⟨p.snd,p.adj_snd (Walk.not_nil_of_ne hw.symm)⟩
  have hc1 : compCount G = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨hc.preconnected.subsingleton_connectedComponent, Nonempty.map G.connectedComponentMk hc.nonempty⟩
  have hi0 : isoCount G = 0 := by
    let _ : IsEmpty {v : Fin n // ∀ w, ¬ G.Adj v w} :=
      ⟨fun ⟨v,hv⟩ => (hnoiso v).elim fun w hw => hv w hw⟩
    exact Nat.card_of_isEmpty
  have hrot := rotation_count R hnoiso
  have hcard : Nat.card G.Dart = 2 * Nat.card G.edgeSet := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges, G.card_edgeSet]
  have he2 := G.isPerfectMatching_dartSymmPerm.two_mul_orbitCount
  have hE : TauCeti.orbitCount G.dartSymmPerm = Nat.card G.edgeSet := by omega
  have hface : R.facePerm = R.rot * G.dartSymmPerm := rfl
  rw [isPlanarMap_iff, RotationScheme.eulerChar, RotationScheme.faceCount, hi0,add_zero,hc1] at hR
  change (Nat.card (Fin n) : ℤ) - (Nat.card G.edgeSet : ℤ) +
    (TauCeti.orbitCount R.facePerm : ℤ) = 2 * (1 : ℤ) at hR
  rw [hface,Nat.card_fin] at hR
  refine ⟨⟨R.rot,R.fst_rot,fun d e h => R.sameCycle_of_fst_eq h,?_⟩⟩
  rw [TauCeti.orbitCount_mul_comm G.dartSymmPerm R.rot, hrot, hE,hcard]
  omega

theorem marked_connected_straight {n : ℕ} {G : SimpleGraph (Fin n)}
    (hc : G.Connected) (h : planar45 G) : ∃ p m, MarkedLayout G p m := by
  by_cases hn : n < 3
  · exact marked_small G hn
  obtain ⟨pos,hpos⟩ := straight_complex h
  let R := geomCCWRotationScheme G pos hpos
  obtain ⟨M⟩ := planarmap_of_rotation R (isPlanarMap_geomCCWRotationScheme G pos hpos) hc (by omega)
  exact marked_of_connected_map G (by omega) hc M

end MonotoneBook
