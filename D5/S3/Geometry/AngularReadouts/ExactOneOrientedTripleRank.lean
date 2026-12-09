/- GID: D5/S3/Geometry/AngularReadouts/ExactOneOrientedTripleRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneOrientedTripleRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting the residual edges and the components for uncovered elements gives the exact selector cost and the full-support three-dimensional matching threshold. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleCover
import D5.S3.Geometry.AngularReadouts.ExactOneQuarticGap

namespace D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleRank
open ExactOneOrientedTripleCover ExactOneMatchingChordCode ExactOneVertexMarginal ExactOneBudgetChoice
open Finset
set_option autoImplicit false
variable {t q : ℕ}

private abbrev remaining (G : Input t q) (R : Finset (Slot t)) :=
  graph (mask G) (Equiv.refl _) (pinned R)

private def free (R : Finset (Slot t)) : Node t → Prop := Sum.elim (fun s => s∈R) (fun _ => True)

private theorem retained (G : Input t q) (R : Finset (Slot t)) (a b : Node t) :
    remaining G R (number a) (number b)=true ↔ allowed G a b=true ∧ (a=b ∨ free R a) := by
  change (mask G (number a) (number b) && decide (number b=number a ∨ ∀ v : pinned R,
    ExactOneChordParity.incident v.val (number a,number b)=false))=true ↔ _
  simp only [mask,Equiv.symm_apply_apply,Bool.and_eq_true,decide_eq_true_eq,EmbeddingLike.apply_eq_iff_eq]
  apply and_congr_right
  intro _
  have noPins : (∀ v : pinned R, ExactOneChordParity.incident v.val (number a,number b)=false) ↔ free R a := by
    cases a with
    | inl s =>
      constructor
      · intro h
        by_contra out
        have hv : selector s∈pinned R := mem_image_of_mem _ (mem_compl.mpr out)
        have bad := h ⟨_,hv⟩
        simp [ExactOneChordParity.incident,src,dst,selector] at bad
      · intro hs ⟨_,hv⟩
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
        have ne : s≠u := fun eq => (mem_compl.mp hu) (eq ▸ hs)
        simp [ExactOneChordParity.incident,src,dst,selector,ne]
    | inr a =>
      refine ⟨fun _ => trivial,?_⟩
      rintro _ ⟨_,hv⟩
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      simp [ExactOneChordParity.incident,src,dst,selector]
  rw [noPins]
  exact or_congr_left eq_comm

private abbrev Label (R : Finset (Slot t)) := Node t ⊕ Anchor t ⊕ Slot t ⊕ (R × Fin 3)

private def edge (G : Input t q) (R : Finset (Slot t)) : Label R → Node t × Node t
  | .inl a => (a,a)
  | .inr (.inl a) => (.inr a,.inr (next G a))
  | .inr (.inr (.inl s)) => (.inr (parent s),.inl s)
  | .inr (.inr (.inr (s,i))) => (.inl s.val,.inr (arrival s.val (s.val.2.succAbove i)))

private theorem edges (G : Input t q) (R : Finset (Slot t)) (a b : Node t) :
    remaining G R (number a) (number b)=true ↔ ∃ z, edge G R z=(a,b) := by
  rw [retained]
  constructor
  · rintro ⟨ok,live⟩
    cases a with
    | inl s =>
      cases b with
      | inl u =>
        obtain rfl : s=u := of_decide_eq_true ok
        exact ⟨.inl (.inl s),rfl⟩
      | inr b =>
        have hs : s∈R := live.resolve_left (by simp)
        obtain ⟨ne,eq⟩ : s.2≠b.1.2 ∧ b=arrival s b.1.2 := of_decide_eq_true ok
        obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq ne.symm
        exact ⟨.inr (.inr (.inr (⟨s,hs⟩,i))),by simp [edge,hi,eq.symm]⟩
    | inr a =>
      cases b with
      | inl s =>
        obtain rfl : a=parent s := of_decide_eq_true ok
        exact ⟨.inr (.inr (.inl s)),rfl⟩
      | inr b =>
        rcases (of_decide_eq_true ok : a=b ∨ next G a=b) with rfl|rfl
        · exact ⟨.inl (.inr a),rfl⟩
        · exact ⟨.inr (.inl a),rfl⟩
  · rintro ⟨(x|x|s|⟨s,i⟩),eq⟩ <;> simp only [edge,Prod.mk.injEq] at eq <;> obtain ⟨rfl,rfl⟩ := eq
    · cases x <;> simp [allowed]
    · exact ⟨by simp [allowed],Or.inr trivial⟩
    · exact ⟨by simp [allowed],Or.inr trivial⟩
    · exact ⟨by simp [allowed,arrival,Fin.ne_succAbove],Or.inr s.property⟩

private theorem distinct_edges (G : Input t q) (R : Finset (Slot t)) : Function.Injective (edge G R) := by
  rintro (a|a|a|⟨s,i⟩) (b|b|b|⟨v,j⟩) eq <;>
    simp only [edge,Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
      false_and,and_false] at eq ⊢
  · exact eq.1
  · exact next_ne G b (Sum.inr.inj (eq.2.symm.trans eq.1))
  · exact Sum.inr_ne_inl (eq.1.symm.trans eq.2)
  · exact Sum.inl_ne_inr (eq.1.symm.trans eq.2)
  · exact next_ne G a (Sum.inr.inj (eq.2.trans eq.1.symm))
  · exact eq.1
  · exact Sum.inr_ne_inl (eq.1.trans eq.2.symm)
  · exact eq.2
  · exact Sum.inl_ne_inr (eq.1.trans eq.2.symm)
  · obtain ⟨hs,ha⟩ := eq
    obtain rfl : s=v := Subtype.ext hs
    exact ⟨rfl,Fin.succAbove_right_injective (congrArg (fun p : Anchor t => p.1.2) ha)⟩

private def numbered (p : Node t × Node t) : Cell (size t) := (number p.1,number p.2)

theorem edge_count (G : Input t q) (R : Finset (Slot t)) :
    (cells (remaining G R)).length=40*t+3*R.card := by
  let f := numbered ∘ edge G R
  have inj : Function.Injective f := by
    intro x y h
    exact distinct_edges G R (Prod.ext (number.injective (congrArg Prod.fst h))
      (number.injective (congrArg Prod.snd h)))
  have allCells : (cells (remaining G R)).toFinset=univ.image f := by
    ext ⟨i,j⟩
    obtain ⟨a,rfl⟩ := number.surjective i
    obtain ⟨b,rfl⟩ := number.surjective j
    simp only [List.mem_toFinset,mem_cells,edges,mem_image,mem_univ,true_and]
    exact exists_congr (fun z => by simp [f,numbered,Prod.ext_iff])
  rw [← List.toFinset_card_of_nodup (ExactOneMatchingChordCode.nodup _),allCells,
    card_image_of_injective _ inj]
  simp [Label,Node,Anchor,Slot,Fintype.card_sum,Fintype.card_prod]
  omega

private abbrev Element (q : ℕ) := Fin 3 × Fin q
private def missed (G : Input t q) (R : Finset (Slot t)) : Finset (Element q) :=
  univ.filter (fun e => ∀ s∈R, G s.1 e.1≠e.2)

private def nameOf (M : Finset (Element q)) : Option (Element q) → Option (Element q)
  | none => none
  | some e => if e∈M then some e else none

private def slotOf : Node t → Slot t := Sum.elim id Prod.fst

private theorem live_name (G : Input t q) (R : Finset (Slot t)) (s : Slot t) (live : s∈R) (j : Fin 4) :
    nameOf (missed G R) (group G (s.1,j))=none := by
  refine Fin.cases rfl (fun a => ?_) j
  change (if (a,G s.1 a)∈missed G R then _ else _) = none
  have absent : (a,G s.1 a)∉missed G R := by intro h; exact (mem_filter.mp h).2 s live rfl
  rw [ite_eq_right absent]

private def token (G : Input t q) (R : Finset (Slot t)) (v : Vertex (size t)) :=
  nameOf (missed G R) (group G (slotOf (number.symm (v.elim id id))))

private theorem invariant (G : Input t q) (R : Finset (Slot t)) (x y : Vertex (size t))
    (eq : ForestChordCode.tag src dst (cells (remaining G R)) x =
      ForestChordCode.tag src dst (cells (remaining G R)) y) : token G R x=token G R y := by
  have conn := (ForestChordCode.components src dst _ _ _).mp eq
  clear eq
  induction conn with
  | rel _ _ edgeIn =>
    obtain ⟨⟨i,j⟩,ij,rfl,rfl⟩ := edgeIn
    obtain ⟨a,rfl⟩ := number.surjective i
    obtain ⟨b,rfl⟩ := number.surjective j
    obtain ⟨z,eq⟩ := (edges G R a b).mp ((mem_cells ..).mp ij)
    rcases z with n|a|s|⟨s,i⟩ <;> simp only [edge,Prod.mk.injEq] at eq <;> obtain ⟨rfl,rfl⟩ := eq
    · rfl
    · simp [token,src,dst,slotOf,next_group]
    · simp [token,src,dst,slotOf,parent]
    · simp only [token,src,dst,Sum.elim_inl,Sum.elim_inr,id_eq,Equiv.symm_apply_apply]
      exact (live_name G R s.val s.property s.val.2).trans (live_name G R s.val s.property _).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem component_count (G : Input t q) (R : Finset (Slot t)) (ht : 0 < t)
    (present : uncovered G univ=0) :
    (ForestChordCode.roots src dst (cells (remaining G R))).card=1+uncovered G R := by
  classical
  let tag := ForestChordCode.tag src dst (cells (remaining G R))
  let row (v : Node t) := tag (.inl (number v))
  let col (v : Node t) := tag (.inr (number v))
  have link (z : Label R) : row (edge G R z).1=col (edge G R z).2 := by
    apply (ForestChordCode.components src dst _ _ _).mpr
    exact .rel _ _ ⟨numbered (edge G R z),(mem_cells ..).mpr ((edges G R _ _).mpr ⟨z,rfl⟩),rfl,rfl⟩
  have diag (a : Node t) : row a=col a := link (.inl a)
  have join (z : Label R) : row (edge G R z).1=row (edge G R z).2 := (link z).trans (diag _).symm
  have port (s : Slot t) : row (.inr (parent s))=row (.inl s) := join (.inr (.inr (.inl s)))
  have ringTag (a b : Anchor t) (same : group G a.1=group G b.1) : row (.inr a)=row (.inr b) := by
    have path := ring_path G a b same
    clear same
    induction path with
    | refl => rfl
    | tail _ eq ih => subst_vars; exact ih.trans (join (.inr (.inl _)))
  have existsSlot (g : Option (Element q)) : ∃ s : Slot t, group G s=g := by
    cases g with
    | none => exact ⟨(⟨0,ht⟩,0),rfl⟩
    | some e =>
      obtain ⟨s,_,h⟩ := (covers G univ).mp present e.1 e.2
      exact ⟨(s.1,e.1.succ),by simp [group,h]⟩
  choose repr hrepr using existsSlot
  let key (g : Option (Element q)) := row (.inl (repr g))
  have grouped (v : Node t) : row v=key (group G (slotOf v)) := by
    let s := repr (group G (slotOf v))
    have g : group G s=group G (slotOf v) := hrepr _
    cases v with
    | inl v => exact (port v).symm.trans ((ringTag _ (parent s) g.symm).trans (port s))
    | inr a => exact (ringTag a (parent s) g.symm).trans (port s)
  have star (s : Slot t) (hs : s∈R) (j : Fin 4) : key (group G s)=key (group G (s.1,j)) := by
    by_cases eq : j=s.2
    · subst j; rfl
    · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq eq
      have wire := join (.inr (.inr (.inr (⟨s,hs⟩,i))))
      exact (grouped (.inl s)).symm.trans (wire.trans (by simpa [edge,slotOf,arrival,hi] using grouped (.inr (arrival s j))))
  let M := missed G R
  have collapsed (e : Element q) (hit : e∉M) : key (some e)=key none := by
    have ex : ∃ s∈R, G s.1 e.1=e.2 := by simpa [M,missed] using hit
    obtain ⟨s,hs,h⟩ := ex
    have z := (star s hs e.1.succ).symm.trans (star s hs 0)
    simpa [group,h] using z
  let mark (e : Element q) := key (some e)
  let reps := insert (key none) (M.image mark)
  have cover (v : Node t) : row v∈reps := by
    rw [grouped]
    cases h : group G (slotOf v) with
    | none => exact mem_insert_self ..
    | some e =>
      by_cases miss : e∈M
      · exact mem_insert_of_mem (mem_image_of_mem mark miss)
      · rw [collapsed e miss]; exact mem_insert_self ..
  have which : ForestChordCode.roots src dst (cells (remaining G R))=reps := by
    ext v
    constructor
    · intro hv
      obtain ⟨(i|j),_,rfl⟩ := mem_image.mp hv
      · obtain ⟨a,rfl⟩ := number.surjective i; exact cover a
      · obtain ⟨a,rfl⟩ := number.surjective j
        change col a∈reps
        rw [← diag]; exact cover a
    · intro hv
      rcases mem_insert.mp hv with rfl|him
      · exact mem_image_of_mem tag (mem_univ (Sum.inl (number (.inl (repr none)))))
      · obtain ⟨e,_,rfl⟩ := mem_image.mp him
        exact mem_image_of_mem tag (mem_univ (Sum.inl (number (.inl (repr (some e))))))
  have separate {g h} (eq : key g=key h) : nameOf M g=nameOf M h := by
    have names := invariant G R _ _ eq
    change token G R (.inl (number (.inl (repr g))))=token G R (.inl (number (.inl (repr h)))) at names
    simpa [token,slotOf,hrepr,M] using names
  have inj : Set.InjOn mark M := by
    intro e he f hf eq
    change e∈M at he
    change f∈M at hf
    have hh := separate (g:=some e) (h:=some f) eq
    simpa [nameOf,he,hf] using hh
  have fresh : key none∉M.image mark := by
    intro h; obtain ⟨e,he,eq⟩ := mem_image.mp h
    have hh := separate (g:=some e) (h:=none) eq
    simp [nameOf,he] at hh
  rw [which,show reps=insert (key none) (M.image mark) from rfl,card_insert_of_notMem fresh,
    card_image_of_injOn inj,Nat.add_comm]
  rfl

theorem residual_rank (G : Input t q) (R : Finset (Slot t)) (ht : 0 < t) (present : uncovered G univ=0) :
    rank (remaining G R)=3*R.card+1+uncovered G R := by
  have eq := rank_eq (remaining G R)
  rw [edge_count,component_count G R ht present] at eq
  dsimp only [size] at eq
  omega

theorem selector_cost (G : Input t q) (R : Finset (Slot t)) (ht : 0 < t) (present : uncovered G univ=0) :
    cost (mask G) (Equiv.refl _) (pinned R)=2^(12*t+1-(4*t-R.card)+uncovered G R) := by
  have factor : (∏ v∈pinned R, ExactOneSingleVertexChoice.degree (mask G) v)=4^(4*t-R.card) := by
    unfold pinned
    rw [prod_image (fun _ _ _ _ eq => selector_injective eq)]
    simp [selector_degree,card_compl,Slot,Fintype.card_prod,Nat.mul_comm]
  have nR : R.card≤4*t := by simpa [Slot,Fintype.card_prod,Nat.mul_comm] using card_le_univ R
  rw [cost,factor,residual_rank G R ht present,show 4=(2:ℕ)^2 by decide,←pow_mul,←pow_add]
  congr 1
  omega

/-- The three coordinate images are built from the input list even when q is very large. -/
def completeCoords (G : Input t q) := ∀ a, (univ.image (fun h => G h a)).card=q

instance (G : Input t q) : Decidable (completeCoords G) := inferInstanceAs (Decidable (∀ a, (univ.image (fun h => G h a)).card=q))

private theorem coord_coverage (G : Input t q) :
    completeCoords G ↔ ∀ a i, ∃ h, G h a=i := by
  constructor
  · intro complete a i
    have allValues := eq_univ_of_card _ ((complete a).trans (Fintype.card_fin q).symm)
    have hit : i∈univ.image (fun h => G h a) := allValues ▸ mem_univ _
    simpa using hit
  · intro allValues a
    have eq : univ.image (fun h => G h a)=univ := eq_univ_of_forall (fun i => by simpa using allValues a i)
    rw [eq,card_univ,Fintype.card_fin]

/-- Emit budget and limit for every source instance. An absent coordinate gets limit zero. -/
def parameters (G : Input t q) : ℕ × ℕ :=
  if q=0 then (0,1) else if completeCoords G then (4*t-q,2^(12*t+1-(4*t-q))) else (0,0)

theorem reduction (G : Input t q) :
    check (ExactOneMatchingEdges.prune (mask G) (Equiv.refl _)) (Equiv.refl _)
      (parameters G).1 (parameters G).2=true ↔ ∃ P, matching G P := by
  rw [full_support]
  by_cases empty : q=0
  · subst q
    obtain rfl : t=0 := by by_contra nz; exact Fin.elim0 (G ⟨0,by omega⟩ 0)
    constructor
    · intro _; exact ⟨∅,by simp [matching]⟩
    · intro _
      rw [check_iff _ _ (supported G)]
      exact ⟨∅,decide_eq_true ⟨by simp [parameters],by exact le_refl 1⟩⟩
  by_cases allValues : completeCoords G
  · have qt : q≤t := by
      have h := card_image_le (s:=univ) (f:=fun h => G h 0)
      rwa [allValues 0,card_univ,Fintype.card_fin] at h
    have present : uncovered G univ=0 := (covers G univ).mpr (by
      intro a i
      obtain ⟨h,eq⟩ := (coord_coverage G).mp allValues a i
      exact ⟨(h,0),mem_univ _,eq⟩)
    simpa [parameters,empty,allValues] using
      threshold_of_score G (by omega) present (fun R => selector_cost G R (by omega) present)
  · simp only [parameters,empty,ite_false,allValues]
    constructor
    · intro h
      obtain ⟨T,ok⟩ := (check_iff _ _ (supported G) ..).mp h
      have pass : T.card≤0 ∧ cost (mask G) (Equiv.refl _) T≤0 := of_decide_eq_true ok
      have pos := positive _ _ (supported G) T
      omega
    · rintro ⟨P,_,span⟩
      exact False.elim (allValues ((coord_coverage G).mpr (by
        intro a i; obtain ⟨h,_,eq⟩ := span a i; exact ⟨h,eq⟩)))

/-- In the nontrivial reduction branch, feasibility is equivalent to achieving strictly less
    than three halves of the encoded threshold, even with arbitrary row and column choices. -/
theorem gap_reduction (G : Input t q) (ht : 0 < t) (hq : q ≤ 4*t) (present : uncovered G univ=0) :
    (∃ T : Finset (Vertex (size t)), T.card≤4*t-q ∧
      2*cost (mask G) (Equiv.refl _) T < 3*2^(12*t+1-(4*t-q))) ↔ ∃ P, matching G P := by
  let k := 4*t-q
  let b := 12*t+1-k
  let C := cost (mask G) (Equiv.refl _)
  have scale : C ∅=2^k*2^b := by
    have h := selector_cost G univ ht present
    have kb : k≤12*t+1 := by dsimp [k]; omega
    rw [←pow_add,show k+b=12*t+1 from Nat.add_sub_of_le kb]
    simpa [C,pinned,Slot,Fintype.card_prod,Nat.mul_comm,present] using h
  have cap (v) : ExactOneSingleVertexChoice.degree (mask G) v≤4 := by
    rcases degree_cases G v with low|⟨s,rfl⟩
    · omega
    · rw [selector_degree]
  have equiv := threshold_of_score G hq present (fun R => selector_cost G R ht present)
  rw [check_iff _ _ (supported G)] at equiv
  rw [←equiv]
  constructor
  · rintro ⟨T,fit,near⟩
    have gap := ExactOneQuarticGap.gap _ _ (supported G) cap T k b fit scale
    have exactCost := gap.resolve_right (not_le.mpr near)
    exact ⟨T,decide_eq_true ⟨fit,exactCost.le⟩⟩
  · rintro ⟨T,ok⟩
    have pass : T.card≤k ∧ C T≤2^b := of_decide_eq_true ok
    refine ⟨T,pass.1,?_⟩
    have pos : 0 < 2^b := by positivity
    change 2*C T < 3*2^b
    omega

end D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleRank
