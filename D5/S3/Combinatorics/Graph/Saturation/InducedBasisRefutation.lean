/- GID: D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.claim; result=D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.result; claim=D5/S3/Combinatorics/Graph/Saturation/InducedBasisRefutation.claim
   digest: An induced maximal triangle-free pair refutes the finite induced basis conjecture. -/
import D5.S3.Combinatorics.Graph.Saturation.ClebschSequenceSeparation
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith

/-! Conjecture 5.2 of Łuczak, Polcyn and Reiher, arXiv:2406.10745v1,
page 37. The vertex labels 5,...,12 mean a,u,b,v,c,w,x,y. The positive
graph is the Vega graph Υ₂⁰⁰ of Section 4; the proof of its sequence
property uses integer neighborhood weights directly. -/

namespace D5.S3.Combinatorics.Graph.Saturation.InducedBasisRefutation

open Finset SimpleGraph
open ClebschSequenceSeparation

universe u

private def carrierClaim : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (V : ι → Type u)
    (_ : ∀ i, Finite (V i)) (F : ∀ i, SimpleGraph (V i)),
    ∀ (W : Type u) (_ : Finite W) (G : SimpleGraph W),
      2 ≤ Nat.card W → Maximal (fun H : SimpleGraph W => H.CliqueFree 3) G →
        (HasD G 4 ↔ ∀ i, ¬ Nonempty (F i ↪g G))

/-- The whole event in finite-cardinal normal form. The private theorem
`carrier_normal_form` proves equivalence to arbitrary finite carriers at every universe. -/
def claim : Prop :=
  ∃ (t : ℕ) (n : Fin t → ℕ) (F : ∀ i, SimpleGraph (Fin (n i))),
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
      2 ≤ m → Maximal (fun H : SimpleGraph (Fin m) => H.CliqueFree 3) G →
        (HasD G 4 ↔ ∀ i, ¬ Nonempty (F i ↪g G))

private abbrev Vertex (n : ℕ) := ULift.{u} (Fin n)

private def edges : Finset (ℕ × ℕ) :=
  {(0, 2), (0, 3), (1, 3), (1, 4), (2, 4),
   (5, 8), (8, 9), (9, 6), (6, 7), (7, 10), (10, 5),
   (0, 5), (0, 6), (1, 5), (1, 6), (2, 7), (2, 8),
   (3, 7), (3, 8), (4, 9), (4, 10),
   (11, 12), (11, 5), (11, 7), (11, 9), (12, 6), (12, 8), (12, 10)}

private def K : SimpleGraph (Vertex.{u} 13) where
  Adj a b := a.down ≠ b.down ∧
    ((a.down.val, b.down.val) ∈ edges ∨ (b.down.val, a.down.val) ∈ edges)
  symm := ⟨by intro a b h; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

private instance : DecidableRel K.{u}.Adj := fun a b =>
  inferInstanceAs (Decidable (a.down ≠ b.down ∧
    ((a.down.val, b.down.val) ∈ edges ∨ (b.down.val, a.down.val) ∈ edges)))

private def inclusion : Vertex.{u} 11 ↪ Vertex.{u} 13 where
  toFun a := ⟨⟨a.down.val, by omega⟩⟩
  inj' := by
    intro a b h
    apply ULift.ext
    apply Fin.ext
    exact congrArg (fun z : Vertex.{u} 13 => z.down.val) h

private def G : SimpleGraph (Vertex.{u} 11) := K.{u}.comap inclusion.{u}

private instance : DecidableRel G.{u}.Adj := fun a b =>
  inferInstanceAs (Decidable (K.{u}.Adj (inclusion.{u} a) (inclusion.{u} b)))

private def inducedInclusion : G.{u} ↪g K.{u} where
  toEmbedding := inclusion.{u}
  map_rel_iff' := Iff.rfl

private theorem maximal_of_data {V : Type*} (A : SimpleGraph V)
    (htri : ∀ a b c, A.Adj a b → A.Adj b c → ¬ A.Adj a c)
    (hcommon : ∀ a b, a ≠ b → ¬ A.Adj a b → ∃ c, A.Adj a c ∧ A.Adj b c) :
    Maximal (fun H : SimpleGraph V => H.CliqueFree 3) A := by
  classical
  constructor
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    exact htri a b c hab hbc hac
  · intro H hH hle a b hab
    by_contra hmissing
    obtain ⟨c, hac, hbc⟩ := hcommon a b hab.ne hmissing
    exact hH {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hle hac, hle hbc⟩)

private theorem maximalG : Maximal (fun H : SimpleGraph (Vertex.{u} 11) => H.CliqueFree 3) G :=
  maximal_of_data G (by decide) (by decide)

private theorem maximalK : Maximal (fun H : SimpleGraph (Vertex.{u} 13) => H.CliqueFree 3) K :=
  maximal_of_data K (by decide) (by decide)

private def badSequence (i : Fin (3 * 2)) : Vertex.{u} 11 :=
  ⟨![5, 8, 9, 6, 7, 10] i⟩

private theorem not_hasD_G : ¬ HasD G.{u} 4 := by
  intro h
  unfold HasD at h
  rw [Subsingleton.elim (Classical.decRel G.Adj) (inferInstance : DecidableRel G.Adj)] at h
  obtain ⟨y, hy⟩ := h 2 (by decide) (by decide) badSequence
  have hc : ∀ y : Vertex.{u} 11,
      (univ.filter fun i => G.{u}.Adj y (badSequence.{u} i)).card = 2 := by decide
  rw [hc] at hy
  omega

private def weight (v : Vertex.{u} 13) : ℕ :=
  ![1, 3, 3, 1, 3, 4, 4, 4, 4, 3, 3, 1, 1] v.down

private theorem weight_total : ∑ v : Vertex.{u} 13, weight v = 35 := by decide

private theorem neighborhood_weight : ∀ z : Vertex.{u} 13,
    (∑ v ∈ univ.filter (fun v => K.Adj v z), weight v) = 12 := by decide

private theorem weighted_positions {V : Type*} [Fintype V]
    (A : SimpleGraph V) [DecidableRel A.Adj] (w : V → ℕ) (W d : ℕ)
    (htotal : ∑ v, w v = W)
    (hlocal : ∀ z, (∑ v ∈ univ.filter (fun v => A.Adj v z), w v) = d)
    (hgap : W < 3 * d) (j : ℕ) (hj : 1 ≤ j) (s : Fin (3 * j) → V) :
    ∃ y, j + 1 ≤ (univ.filter fun i => A.Adj y (s i)).card := by
  classical
  by_contra! hbad
  have hbound : ∀ y, (univ.filter fun i => A.Adj y (s i)).card ≤ j := by
    intro y
    have := hbad y
    omega
  have hid : (∑ y, w y * (univ.filter fun i => A.Adj y (s i)).card) = (3 * j) * d := by
    calc
      _ = ∑ y, ∑ i : Fin (3 * j), if A.Adj y (s i) then w y else 0 := by
        apply sum_congr rfl
        intro y _
        rw [← sum_filter]
        simp [Nat.mul_comm]
      _ = ∑ i : Fin (3 * j), ∑ y, if A.Adj y (s i) then w y else 0 := sum_comm
      _ = ∑ i : Fin (3 * j), d := by
        apply sum_congr rfl
        intro i _
        simpa only [sum_filter] using hlocal (s i)
      _ = (3 * j) * d := by simp
  have hupper : (∑ y, w y * (univ.filter fun i => A.Adj y (s i)).card) ≤ W * j := by
    calc
      _ ≤ ∑ y, w y * j := sum_le_sum fun y _ => Nat.mul_le_mul_left _ (hbound y)
      _ = W * j := by rw [← sum_mul, htotal]
  have hstrict := Nat.mul_lt_mul_of_pos_right hgap (by omega : 0 < j)
  nlinarith

private theorem hasD_K : HasD K.{u} 4 := by
  unfold HasD
  rw [Subsingleton.elim (Classical.decRel K.Adj) (inferInstance : DecidableRel K.Adj)]
  intro j hj _ s
  exact weighted_positions K weight 35 12 weight_total neighborhood_weight (by decide) j hj s

private theorem not_carrierClaim : ¬ carrierClaim.{u} := by
  rintro ⟨ι, hι, V, hV, F, hfamily⟩
  have hk := hfamily (Vertex.{u} 13) inferInstance K
    (by simp [Nat.card_eq_fintype_card]) maximalK
  have hg := hfamily (Vertex.{u} 11) inferInstance G
    (by simp [Nat.card_eq_fintype_card]) maximalG
  apply not_hasD_G
  apply hg.mpr
  intro i hi
  obtain ⟨e⟩ := hi
  exact hk.mp hasD_K i ⟨inducedInclusion.comp e⟩

private theorem hasD_iso_forward {A B : Type*} {X : SimpleGraph A} {Y : SimpleGraph B}
    (e : X ≃g Y) (h : HasD X 4) : HasD Y 4 := by
  classical
  unfold HasD at h ⊢
  intro j hj hk s
  obtain ⟨y, hy⟩ := h j hj hk (fun i => e.symm (s i))
  refine ⟨e y, ?_⟩
  have heq : (univ.filter fun i => Y.Adj (e y) (s i)) =
      (univ.filter fun i => X.Adj y (e.symm (s i))) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    simpa only [RelIso.apply_symm_apply] using
      (e.map_adj_iff (v := y) (w := e.symm (s i)))
  simpa only [heq] using hy

private theorem hasD_iso {A B : Type*} {X : SimpleGraph A} {Y : SimpleGraph B}
    (e : X ≃g Y) : HasD X 4 ↔ HasD Y 4 :=
  ⟨hasD_iso_forward e, hasD_iso_forward e.symm⟩

private theorem maximal_iso_forward {A B : Type*} {X : SimpleGraph A} {Y : SimpleGraph B}
    (e : X ≃g Y) (h : Maximal (fun H : SimpleGraph A => H.CliqueFree 3) X) :
    Maximal (fun H : SimpleGraph B => H.CliqueFree 3) Y := by
  refine ⟨CliqueFree.comap e.symm.isContained h.1, ?_⟩
  intro Z hZ hYZ a b hab
  have hp : (Z.comap e).CliqueFree 3 :=
    CliqueFree.comap (Embedding.comap e.toEquiv.toEmbedding Z).isContained hZ
  have hXP : X ≤ Z.comap e := fun _ _ hxy => hYZ (e.map_adj_iff.mpr hxy)
  have hback := h.2 hp hXP
  have hxy : X.Adj (e.symm a) (e.symm b) := hback (by simpa using hab)
  simpa only [RelIso.apply_symm_apply] using e.map_adj_iff.mpr hxy

private theorem maximal_iso {A B : Type*} {X : SimpleGraph A} {Y : SimpleGraph B}
    (e : X ≃g Y) :
    Maximal (fun H : SimpleGraph A => H.CliqueFree 3) X ↔
      Maximal (fun H : SimpleGraph B => H.CliqueFree 3) Y :=
  ⟨maximal_iso_forward e, maximal_iso_forward e.symm⟩

private theorem embedding_iso {A B C D : Type*}
    {X : SimpleGraph A} {Y : SimpleGraph B} {X' : SimpleGraph C} {Y' : SimpleGraph D}
    (e : X ≃g X') (f : Y ≃g Y') : Nonempty (X ↪g Y) ↔ Nonempty (X' ↪g Y') := by
  constructor
  · rintro ⟨g⟩
    exact ⟨f.toEmbedding.comp (g.comp e.symm.toEmbedding)⟩
  · rintro ⟨g⟩
    exact ⟨f.symm.toEmbedding.comp (g.comp e.toEmbedding)⟩

private theorem carrier_normal_form : carrierClaim.{u} ↔ claim := by
  classical
  constructor
  · rintro ⟨I, hI, V, hV, F, h⟩
    letI := hI
    letI (i : I) : Finite (V i) := hV i
    let ei := Finite.equivFin I
    let n : Fin (Nat.card I) → ℕ := fun i => Nat.card (V (ei.symm i))
    let F' : ∀ i, SimpleGraph (Fin (n i)) := fun i =>
      (F (ei.symm i)).comap (Finite.equivFin (V (ei.symm i))).symm
    let ef (i) : F' i ≃g F (ei.symm i) :=
      Iso.comap (Finite.equivFin (V (ei.symm i))).symm (F (ei.symm i))
    refine ⟨Nat.card I, n, F', ?_⟩
    intro m Y hm hmax
    let X : SimpleGraph (ULift.{u} (Fin m)) := Y.comap Equiv.ulift
    let e : X ≃g Y := Iso.comap Equiv.ulift Y
    have hh := h _ inferInstance X (by simpa using hm) ((maximal_iso e).mpr hmax)
    rw [hasD_iso e] at hh
    refine hh.trans ⟨?_, ?_⟩
    · intro ha i
      exact (not_congr (embedding_iso (ef i) e.symm)).mpr (ha (ei.symm i))
    · intro ha i
      have hi := (not_congr (embedding_iso (ef (ei i)) e.symm)).mp (ha (ei i))
      simpa only [Equiv.symm_apply_apply] using hi
  · rintro ⟨t, n, F, h⟩
    let I := ULift.{u} (Fin t)
    let V : I → Type u := fun i => ULift.{u} (Fin (n i.down))
    let F' : ∀ i, SimpleGraph (V i) := fun i => (F i.down).comap Equiv.ulift
    let ef (i : I) : F' i ≃g F i.down := Iso.comap Equiv.ulift (F i.down)
    refine ⟨I, inferInstance, V, fun _ => inferInstance, F', ?_⟩
    intro W hW Y hm hmax
    letI := hW
    let ew := Finite.equivFin W
    let X : SimpleGraph (Fin (Nat.card W)) := Y.comap ew.symm
    let e : X ≃g Y := Iso.comap ew.symm Y
    have hh := h _ X hm ((maximal_iso e).mpr hmax)
    rw [hasD_iso e] at hh
    refine hh.trans ⟨?_, ?_⟩
    · intro ha i
      exact (not_congr (embedding_iso (ef i) e.symm)).mpr (ha i.down)
    · intro ha i
      exact (not_congr (embedding_iso (ef ⟨i⟩) e.symm)).mp (ha ⟨i⟩)

/-- The literal negation of the entire finite induced-basis conjecture. -/
theorem result : ¬ claim := fun h => not_carrierClaim.{0} (carrier_normal_form.mpr h)

end D5.S3.Combinatorics.Graph.Saturation.InducedBasisRefutation
