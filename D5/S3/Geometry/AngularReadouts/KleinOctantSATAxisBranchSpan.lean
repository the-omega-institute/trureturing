/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisBranchSpan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisBranchSpan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Centred indicator tables with zero row and face-column sums admit four root generators and two more per extra vertex-link sector. Relative row differences propagate in both directions between representatives. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisLinkExcess

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBranchSpan

open Finset KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
  KleinOctantSATAxisSurfaceSupport KleinOctantSATAxisLinkExcess
set_option autoImplicit false
variable {V F M : Type} [AddCommGroup M] [Module ℚ M]
variable {f : Faces V F} {k : V → ℕ}

private theorem two_entries (U : Submodule ℚ M) (g : Axis → M) (zero : ∑ i, g i = 0)
    {i j : Axis} (ne : i ≠ j) (hi : g i ∈ U) (hj : g j ∈ U) : ∀ t, g t ∈ U := by
  rw [Fin.sum_univ_three] at zero
  have third {a b c : M} (ha : a ∈ U) (hb : b ∈ U) (h : a+b+c=0) : c ∈ U := by
    rw [eq_neg_of_add_eq_zero_right h]
    exact U.neg_mem (U.add_mem ha hb)
  intro t
  fin_cases i <;> fin_cases j <;> fin_cases t <;> first
    | exact (ne rfl).elim
    | exact hi
    | exact hj
    | exact third hi hj (by rw [←zero]; ac_rfl)

def Balanced (f : Faces V F) (d : V → Axis → M) :=
  (∀ v, ∑ c, d v c = 0) ∧ ∀ s c, ∑ i, d (f s i) c = 0

private abbrev OnFace (d : V → Axis → M) (U : Submodule ℚ M) (s : F) :=
  ∀ i t, d (f s i) t ∈ U

private theorem from_rows (d : V → Axis → M) (bal : Balanced f d) (U : Submodule ℚ M)
    {s : F} {i j : Axis} (ne : i≠j) (hi : ∀ t, d (f s i) t ∈ U) (hj : ∀ t, d (f s j) t ∈ U) :
    OnFace (f:=f) d U s := fun l t =>
  two_entries U (fun u => d (f s u) t) (bal.2 s t) ne (hi t) (hj t) l

private theorem link_agrees (d : V → Axis → M) (bal : Balanced f d) (U : Submodule ℚ M)
    {v s t} (path : Relation.ReflTransGen (LinkStep f v) s t) : OnFace (f:=f) d U s ↔ OnFace (f:=f) d U t := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨i,j,l,m,hi,hl,eq,ne⟩ := step
    apply ih.trans
    constructor
    · intro h
      apply from_rows d bal U (i:=l) (j:=m) (fun same => ne (same ▸ hl))
      · simpa only [hl,←hi] using h i
      · simpa only [←eq] using h j
    · intro h
      apply from_rows d bal U (i:=i) (j:=j) (fun same => ne (eq ▸ (same ▸ hi)))
      · simpa only [hi,←hl] using h l
      · simpa only [eq] using h m

abbrev Key (k : V → ℕ) := (Fin 2 × Fin 2) ⊕ (((v : V) × Fin (k v)) × Fin 2)

private noncomputable def corner (sectors : Sectors f k) (v : V) (i : Fin (k v+1)) : Axis :=
  (sectors.incident v i).choose

private def nextCorner (i : Axis) := i+1
private theorem next_ne : ∀ i : Axis, i≠nextCorner i := by decide

private noncomputable def other (sectors : Sectors f k) (v : V) (i : Fin (k v+1)) :=
  f (sectors.rep v i) (nextCorner (corner sectors v i))

noncomputable def generators (sectors : Sectors f k) (seed : F) (d : V → Axis → M) : Key k → M
  | .inl (i,t) => d (f seed i.castSucc) t.castSucc
  | .inr (⟨v,i⟩,t) => d (other sectors v i.succ) t.castSucc - d (other sectors v 0) t.castSucc

theorem spans (sectors : Sectors f k) (seed : F) (connected : ∀ t, Relation.ReflTransGen (Meet f) seed t)
    (d : V → Axis → M) (bal : Balanced f d) (v : V) (t : Axis) :
    d v t ∈ Submodule.span ℚ (Set.range (generators sectors seed d)) := by
  let U := Submodule.span ℚ (Set.range (generators sectors seed d))
  have gen (j : Key k) : generators sectors seed d j ∈ U := Submodule.subset_span ⟨j,rfl⟩
  have row (v : V) (h : ∀ i : Fin 2, d v i.castSucc ∈ U) : ∀ c, d v c ∈ U :=
    two_entries U (d v) (bal.1 v) (i:=0) (j:=1) (by decide) (h 0) (h 1)
  have root : OnFace (f:=f) d U seed :=
    from_rows d bal U (i:=0) (j:=1) (by decide) (row _ (fun t => gen (.inl (0,t))))
      (row _ (fun t => gen (.inl (1,t))))
  have rep_equiv (v : V) (j : Fin (k v)) :
      OnFace (f:=f) d U (sectors.rep v 0) ↔ OnFace (f:=f) d U (sectors.rep v j.succ) := by
    have atCorner (i : Fin (k v+1)) : f (sectors.rep v i) (corner sectors v i) = v :=
      (sectors.incident v i).choose_spec
    have delta (t : Fin 2) : d (other sectors v j.succ) t.castSucc - d (other sectors v 0) t.castSucc ∈ U :=
      gen (.inr (⟨v,j⟩,t))
    constructor
    · intro h
      apply from_rows d bal U (next_ne (corner sectors v j.succ))
      · simpa only [atCorner] using h (corner sectors v 0)
      · apply row
        intro i
        simpa only [other,sub_add_cancel] using U.add_mem (delta i) (h (nextCorner (corner sectors v 0)) i.castSucc)
    · intro h
      apply from_rows d bal U (next_ne (corner sectors v 0))
      · simpa only [atCorner] using h (corner sectors v j.succ)
      · apply row
        intro i
        simpa only [other,sub_sub_cancel] using U.sub_mem (h (nextCorner (corner sectors v j.succ)) i.castSucc) (delta i)
  have toBase (v : V) (s : F) (hs : AtVertex f v s) : OnFace (f:=f) d U s ↔ OnFace (f:=f) d U (sectors.rep v 0) := by
    obtain ⟨i,path⟩ := sectors.covers v s hs
    apply (link_agrees d bal U path).trans
    exact Fin.cases Iff.rfl (fun j => (rep_equiv v j).symm) i
  have allFaces (s : F) : OnFace (f:=f) d U s := by
    induction connected s with
    | refl => exact root
    | tail _ h ih =>
      obtain ⟨w,hs,ht⟩ := h
      exact (toBase w _ ht).mpr ((toBase w _ hs).mp ih)
  obtain ⟨i,hi⟩ := sectors.incident v 0
  simpa only [hi] using allFaces (sectors.rep v 0) i t

theorem budget [Fintype V] (k : V → ℕ) : Fintype.card (Key k) = 4+2*(∑ v, k v) := by
  simp [Key,Fintype.card_sigma,Nat.mul_comm]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBranchSpan
