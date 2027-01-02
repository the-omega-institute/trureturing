/- GID: D5/S3/Combinatorics/Probability/Topology/CheckerboardTriangleFlagCarrier
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CheckerboardTriangleFlagCarrier
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual checkerboard triangular surface flags, oriented face-corner equivalence and exact rank-label incidence palette. -/
import D5.S3.Combinatorics.Probability.Topology.LiteralFlagBlockMarginal
import Mathlib.Tactic.FinCases

open scoped BigOperators
open Finset Equiv
namespace D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagCarrier
open D5.S3.Combinatorics.Probability.Topology.LiteralFacetChainMask
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
noncomputable section
set_option autoImplicit false
variable {V F:Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]

structure SurfaceData (V F:Type*) [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F] where
  corner : F→Fin 3→V
  corner_injective : ∀ f,Function.Injective (corner f)
  triangle_injective : Function.Injective (fun f=>univ.image (corner f))
  mate : F×Fin 3→F×Fin 3
  mate_involutive : Function.Involutive mate
  mate_face_ne : ∀ p,(mate p).1≠p.1
  mate_first : ∀ p,corner (mate p).1 (mate p).2=corner p.1 (p.2+1)
  mate_second : ∀ p,corner (mate p).1 ((mate p).2+1)=corner p.1 p.2
  mate_unique : ∀ p q,({corner p.1 p.2,corner p.1 (p.2+1)}:Finset V)=
    {corner q.1 q.2,corner q.1 (q.2+1)}→q=p ∨ q=mate p
  checker : F→Bool
  mate_checker : ∀ p,checker (mate p).1≠checker p.1
  face_connected : ∀ f g, Relation.ReflTransGen (fun f g=>∃ i,(mate (f,i)).1=g) f g

variable (S:SurfaceData V F)

def triSet (f:F) : Finset V := univ.image (S.corner f)

def edgeSet (f:F) (i:Fin 3) : Finset V := {S.corner f i,S.corner f (i+1)}

def faceComplex : Finset (Finset V) := univ.biUnion fun f:F=>(triSet S f).powerset

abbrev SX := ColoredFace (n:=3) (faceComplex S)
abbrev SC := Cell (SX S)
abbrev SR := faceInclusion (n:=3) (faceComplex S)

abbrev FlagWord (F:Type*) := F×Fin 3×Bool

theorem corner_succ_ne (i:Fin 3) : i+1≠i := by fin_cases i <;> decide

theorem corner_pred_ne (i:Fin 3) : i+2≠i := by fin_cases i <;> decide

theorem pred_succ (i:Fin 3) : i+2+1=i := by fin_cases i <;> decide

theorem succ_pred (i:Fin 3) : i+1+2=i := by fin_cases i <;> decide

theorem corner_other (i j:Fin 3) (h:i≠j) : j=i+1 ∨ j=i+2 := by
  fin_cases i <;> fin_cases j <;> simp_all

theorem tri_card (f:F) : (triSet S f).card=3 := by
  rw [triSet,Finset.card_image_of_injective _ (S.corner_injective f),Finset.card_univ,Fintype.card_fin]

theorem edge_card (f:F) (i:Fin 3) : (edgeSet S f i).card=2 := by
  unfold edgeSet
  rw [Finset.card_insert_of_notMem,Finset.card_singleton]
  simp only [Finset.mem_singleton]
  intro h
  exact corner_succ_ne i (S.corner_injective f h).symm

theorem corner_mem_tri (f:F) (i:Fin 3) : S.corner f i∈triSet S f :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem edge_subset_tri (f:F) (i:Fin 3) : edgeSet S f i⊆triSet S f := by
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact corner_mem_tri S f i
  · rw [Finset.mem_singleton] at hv
    subst v
    exact corner_mem_tri S f (i+1)

theorem edge_injective (f:F) : Function.Injective (edgeSet S f) := by
  intro i j h
  have hm:S.corner f i∈edgeSet S f j := h ▸ (Finset.mem_insert_self _ _)
  rw [edgeSet,Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with hm|hm
  · exact S.corner_injective f hm
  · have hi:=S.corner_injective f hm
    have hn:S.corner f (i+1)∈edgeSet S f j := h ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [edgeSet,Finset.mem_insert,Finset.mem_singleton] at hn
    rcases hn with hn|hn
    · have hh:=S.corner_injective f hn
      rw [hi] at hh
      simp [add_assoc,show (1:Fin 3)+1=2 by decide] at hh
    · exact False.elim (corner_succ_ne i ((S.corner_injective f hn).trans hi.symm))

theorem mate_edge (p:F×Fin 3) : edgeSet S (S.mate p).1 (S.mate p).2=edgeSet S p.1 p.2 := by
  unfold edgeSet
  rw [S.mate_first,S.mate_second,Finset.pair_comm]

theorem face_complex_mem (U:Finset V) : U∈faceComplex S↔∃ f:F,U⊆triSet S f := by
  simp [faceComplex]

def flagVertex (w:FlagWord F) : V := S.corner w.1 w.2.1

def flagEdgeIndex (w:FlagWord F) : Fin 3 := if w.2.2 then w.2.1+2 else w.2.1

def flagSet (w:FlagWord F) (k:Fin 3) : Finset V :=
  ![{flagVertex S w},edgeSet S w.1 (flagEdgeIndex w),triSet S w.1] k

theorem vertex_mem_flag_edge (w:FlagWord F) :
    flagVertex S w∈edgeSet S w.1 (flagEdgeIndex w) := by
  unfold flagVertex flagEdgeIndex edgeSet
  cases h:w.2.2
  · simp
  · simp [pred_succ]

theorem flag_set_card (w:FlagWord F) (i:Fin 3) : (flagSet S w i).card=i.val+1 := by
  fin_cases i
  · rfl
  · exact edge_card S _ _
  · exact tri_card S _

theorem flag_set_membership (w:FlagWord F) (i:Fin 3) : flagSet S w i∈faceComplex S := by
  apply (face_complex_mem S _).2
  refine ⟨w.1,?_⟩
  fin_cases i
  · change {flagVertex S w}⊆triSet S w.1
    exact Finset.singleton_subset_iff.mpr (corner_mem_tri S _ _)
  · exact edge_subset_tri S _ _
  · rfl

def wordCell (w:FlagWord F) : SC S :=
  fun i=>⟨flagSet S w i,flag_set_membership S w i,flag_set_card S w i⟩

theorem wordCell_chain (w:FlagWord F) : Chain (SR S) (wordCell S w) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp at h
  · exact Finset.singleton_subset_iff.mpr (vertex_mem_flag_edge S w)
  · exact Finset.singleton_subset_iff.mpr (corner_mem_tri S _ _)
  · exact edge_subset_tri S _ _

theorem rank_zero_singleton (x:SC S) : ∃ v:V,(x 0).val={v} :=
  Finset.card_eq_one.mp (x 0).property.2

theorem rank_two_triangle (x:SC S) : ∃ f:F,(x 2).val=triSet S f := by
  obtain ⟨f,hf⟩:=(face_complex_mem S _).1 (x 2).property.1
  refine ⟨f,Finset.eq_of_subset_of_card_le hf ?_⟩
  rw [tri_card,(x 2).property.2]
  decide

theorem edge_containing_corner (f:F) (i:Fin 3) (e:Finset V) (hc:e.card=2)
    (he:e⊆triSet S f) (hv:S.corner f i∈e) :
    e=edgeSet S f i ∨ e=edgeSet S f (i+2) := by
  have hd:(e.erase (S.corner f i)).card=1 := by rw [Finset.card_erase_of_mem hv,hc]
  obtain ⟨v,hv'⟩:=Finset.card_eq_one.mp hd
  have hmem:v∈e.erase (S.corner f i) := by rw [hv']; simp
  have hne:v≠S.corner f i := (Finset.mem_erase.mp hmem).1
  have hm:v∈e := (Finset.mem_erase.mp hmem).2
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (he hm)
  have hn:i≠j := fun h=>hne (congrArg (S.corner f) h.symm)
  have heq:e={S.corner f i,S.corner f j} := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hvv
      by_cases hh:v=S.corner f i
      · simp [hh]
      · have he':v∈e.erase (S.corner f i) := Finset.mem_erase.mpr ⟨hh,hvv⟩
        rw [hv',Finset.mem_singleton] at he'
        simp [he']
    · rw [Finset.card_insert_of_notMem,Finset.card_singleton,hc]
      simp [Ne.symm hne]
  rcases corner_other i j hn with h|h
  · left; rwa [h] at heq
  · right
    rw [heq,h,edgeSet,pred_succ,Finset.pair_comm]

theorem every_flag_word (x:SC S) (hx:Chain (SR S) x) :
    ∃ w:FlagWord F,wordCell S w=x := by
  obtain ⟨v,hv⟩:=rank_zero_singleton S x
  obtain ⟨f,hf⟩:=rank_two_triangle S x
  have h02:(x 0).val⊆(x 2).val := hx 0 2 (by decide)
  rw [hv,hf] at h02
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (Finset.singleton_subset_iff.mp h02)
  have h01:(x 0).val⊆(x 1).val := hx 0 1 (by decide)
  rw [hv] at h01
  have h12:(x 1).val⊆triSet S f := by rw [←hf]; exact hx 1 2 (by decide)
  have h1:(x 1).val.card=2 := (x 1).property.2
  rcases edge_containing_corner S f i (x 1).val h1 h12 (Finset.singleton_subset_iff.mp h01) with he|he
  · refine ⟨(f,i,false),?_⟩
    funext k; apply Subtype.ext
    fin_cases k
    · exact hv.symm
    · exact he.symm
    · exact hf.symm
  · refine ⟨(f,i,true),?_⟩
    funext k; apply Subtype.ext
    fin_cases k
    · exact hv.symm
    · exact he.symm
    · exact hf.symm

theorem word_at_zero (w:FlagWord F) : (wordCell S w 0).val={flagVertex S w} := rfl
theorem word_at_one (w:FlagWord F) : (wordCell S w 1).val=edgeSet S w.1 (flagEdgeIndex w) := rfl
theorem word_at_two (w:FlagWord F) : (wordCell S w 2).val=triSet S w.1 := rfl

theorem wordCell_injective : Function.Injective (wordCell S) := by
  intro w z h
  rcases w with ⟨f,i,b⟩
  rcases z with ⟨g,j,c⟩
  have hF:=congrArg (fun x:SC S=>(x 2).val) h
  change triSet S f=triSet S g at hF
  have hf:f=g := S.triangle_injective hF
  subst g
  have hV:=congrArg (fun x:SC S=>(x 0).val) h
  change {S.corner f i}=({S.corner f j}:Finset V) at hV
  have hi:i=j := S.corner_injective f (Finset.singleton_inj.mp hV)
  subst j
  have hE:=congrArg (fun x:SC S=>(x 1).val) h
  change edgeSet S f (if b then i+2 else i)=edgeSet S f (if c then i+2 else i) at hE
  have he:=edge_injective S f hE
  have hb:b=c := by
    cases b <;> cases c <;> simp_all
  subst c
  rfl

def flagEquiv : FlagWord F≃TopCell (SR S) :=
  Equiv.ofBijective (fun w=>⟨wordCell S w,wordCell_chain S w⟩)
    ⟨fun w z h=>wordCell_injective S (congrArg Subtype.val h),
      fun x=>by obtain ⟨w,h⟩:=every_flag_word S x.val x.property; exact ⟨w,Subtype.ext h⟩⟩

def orientationMate (S:SurfaceData V F) (w:FlagWord F) (j:Fin 3) : FlagWord F :=
  if j=0 then (w.1,if w.2.2 then w.2.1+2 else w.2.1+1,!w.2.2)
  else if j=1 then (w.1,w.2.1,!w.2.2)
  else let p:=S.mate (w.1,flagEdgeIndex w)
       (p.1,if w.2.2 then p.2 else p.2+1,!w.2.2)

theorem mate_sign (w:FlagWord F) (j:Fin 3) :
    (orientationMate S w j).2.2= !w.2.2 := by
  unfold orientationMate
  split_ifs <;> rfl

theorem orientation_mate_ne (w:FlagWord F) (j:Fin 3) : orientationMate S w j≠w := by
  intro h
  have he:=mate_sign S w j
  rw [h] at he
  cases h':w.2.2 <;> simp_all

theorem mate_zero_face (w:FlagWord F) : (orientationMate S w 0).1=w.1 := by simp [orientationMate]

theorem mate_zero_edge (w:FlagWord F) : flagEdgeIndex (orientationMate S w 0)=flagEdgeIndex w := by
  cases h:w.2.2 <;> simp [orientationMate,flagEdgeIndex,h,succ_pred]

theorem mate_one_face (w:FlagWord F) : (orientationMate S w 1).1=w.1 := by simp [orientationMate]

theorem mate_one_vertex (w:FlagWord F) : flagVertex S (orientationMate S w 1)=flagVertex S w := by
  simp [orientationMate,flagVertex]

theorem mate_two_pair (w:FlagWord F) :
    ((orientationMate S w 2).1,flagEdgeIndex (orientationMate S w 2))=
      S.mate (w.1,flagEdgeIndex w) := by
  cases h:w.2.2 <;> simp [orientationMate,flagEdgeIndex,h,succ_pred]

theorem mate_two_vertex (w:FlagWord F) : flagVertex S (orientationMate S w 2)=flagVertex S w := by
  cases h:w.2.2
  · simp [orientationMate,flagVertex,h,S.mate_second,flagEdgeIndex]
  · simp [orientationMate,flagVertex,h,S.mate_first,flagEdgeIndex,pred_succ]

theorem mate_two_edge (w:FlagWord F) :
    edgeSet S (orientationMate S w 2).1 (flagEdgeIndex (orientationMate S w 2))=
      edgeSet S w.1 (flagEdgeIndex w) := by
  have h:=congrArg (fun p:F×Fin 3=>edgeSet S p.1 p.2) (mate_two_pair S w)
  exact h.trans (mate_edge S (w.1,flagEdgeIndex w))

theorem mate_delete_eq (w:FlagWord F) (j:Fin 3) :
    delete j (wordCell S (orientationMate S w j))=delete j (wordCell S w) := by
  funext i
  apply Subtype.ext
  rcases i with ⟨i,hi⟩
  fin_cases j <;> fin_cases i <;> try contradiction
  · exact congrArg₂ (edgeSet S) (mate_zero_face S w) (mate_zero_edge S w)
  · exact congrArg (triSet S) (mate_zero_face S w)
  · exact congrArg (fun v:V=>({v}:Finset V)) (mate_one_vertex S w)
  · exact congrArg (triSet S) (mate_one_face S w)
  · exact congrArg (fun v:V=>({v}:Finset V)) (mate_two_vertex S w)
  · exact mate_two_edge S w

theorem same_face_vertex_sign (w z:FlagWord F) (hf:w.1=z.1)
    (hv:flagVertex S w=flagVertex S z) (hb:w.2.2=z.2.2) : w=z := by
  rcases w with ⟨f,i,b⟩
  rcases z with ⟨g,j,c⟩
  dsimp at hf hb
  subst g;subst c
  have hi:i=j := S.corner_injective f hv
  subst j
  rfl

omit [Fintype F] [DecidableEq F] in
theorem same_face_edge_sign (w z:FlagWord F) (hf:w.1=z.1)
    (he:flagEdgeIndex w=flagEdgeIndex z) (hb:w.2.2=z.2.2) : w=z := by
  rcases w with ⟨f,i,b⟩
  rcases z with ⟨g,j,c⟩
  dsimp at hf hb
  subst g;subst c
  have hi:i=j := by
    cases b
    · exact he
    · exact add_right_cancel (show i+2=j+2 from he)
  subst j
  rfl

theorem delete_eq_away (w z:FlagWord F) (j i:Fin 3) (hi:i≠j)
    (h:delete j (wordCell S w)=delete j (wordCell S z)) :
    flagSet S w i=flagSet S z i := congrArg Subtype.val (congrFun h ⟨i,hi⟩)

theorem flag_edge_vertex (w:FlagWord F) :
    flagVertex S w=if w.2.2 then S.corner w.1 (flagEdgeIndex w+1)
                  else S.corner w.1 (flagEdgeIndex w) := by
  cases h:w.2.2 <;> simp [flagVertex,flagEdgeIndex,h,pred_succ]

theorem same_edge_vertex_sign (w z:FlagWord F) (hf:w.1=z.1)
    (hi:flagEdgeIndex w=flagEdgeIndex z) (hv:flagVertex S w=flagVertex S z) : w.2.2=z.2.2 := by
  rw [flag_edge_vertex S w,flag_edge_vertex S z,hf,hi] at hv
  cases hw:w.2.2 <;> cases hz:z.2.2
  · rfl
  · simp [hw,hz] at hv
    exact False.elim (corner_succ_ne _ (S.corner_injective z.1 hv).symm)
  · simp [hw,hz] at hv
    exact False.elim (corner_succ_ne _ (S.corner_injective z.1 hv))
  · rfl

theorem delete_row_two (w z:FlagWord F) (j:Fin 3) :
    delete j (wordCell S z)=delete j (wordCell S w) ↔ z=w ∨ z=orientationMate S w j := by
  constructor
  · intro h
    fin_cases j
    · have hf:z.1=w.1 := S.triangle_injective (delete_eq_away S z w 0 2 (by decide) h)
      have he:edgeSet S z.1 (flagEdgeIndex z)=edgeSet S w.1 (flagEdgeIndex w) :=
        delete_eq_away S z w 0 1 (by decide) h
      rw [hf] at he
      have hi:=edge_injective S w.1 he
      by_cases hb:z.2.2=w.2.2
      · exact Or.inl (same_face_edge_sign z w hf hi hb)
      · right
        apply same_face_edge_sign
        · exact hf.trans (mate_zero_face S w).symm
        · exact hi.trans (mate_zero_edge S w).symm
        · rw [mate_sign]; cases hw:w.2.2 <;> cases hz:z.2.2 <;> simp_all
    · have hf:z.1=w.1 := S.triangle_injective (delete_eq_away S z w 1 2 (by decide) h)
      have hv:flagVertex S z=flagVertex S w :=
        Finset.singleton_inj.mp (delete_eq_away S z w 1 0 (by decide) h)
      by_cases hb:z.2.2=w.2.2
      · exact Or.inl (same_face_vertex_sign S z w hf hv hb)
      · right
        apply same_face_vertex_sign S
        · exact hf.trans (mate_one_face S w).symm
        · exact hv.trans (mate_one_vertex S w).symm
        · rw [mate_sign]; cases hw:w.2.2 <;> cases hz:z.2.2 <;> simp_all
    · have hv:flagVertex S z=flagVertex S w :=
        Finset.singleton_inj.mp (delete_eq_away S z w 2 0 (by decide) h)
      have he:edgeSet S w.1 (flagEdgeIndex w)=edgeSet S z.1 (flagEdgeIndex z) :=
        (delete_eq_away S z w 2 1 (by decide) h).symm
      rcases S.mate_unique (w.1,flagEdgeIndex w) (z.1,flagEdgeIndex z) he with hh|hh
      · have hf:=congrArg Prod.fst hh
        have hi:=congrArg Prod.snd hh
        have hb:z.2.2=w.2.2 := same_edge_vertex_sign S z w hf hi hv
        exact Or.inl (same_face_edge_sign z w hf hi hb)
      · right
        have hp: (z.1,flagEdgeIndex z)=((orientationMate S w 2).1,flagEdgeIndex (orientationMate S w 2)) :=
          hh.trans (mate_two_pair S w).symm
        have hf:=congrArg Prod.fst hp
        have hi:=congrArg Prod.snd hp
        have hv':flagVertex S z=flagVertex S (orientationMate S w 2) := hv.trans (mate_two_vertex S w).symm
        have hb:z.2.2=(orientationMate S w 2).2.2 := same_edge_vertex_sign S z _ hf hi hv'
        exact same_face_edge_sign z _ hf hi hb
  · rintro (rfl|rfl)
    · rfl
    · exact mate_delete_eq S w j


theorem word_from_nested (v:V) (e:Finset V) (f:F) (hc:e.card=2)
    (hs:e⊆triSet S f) (hv:v∈e) :
    ∃ w:FlagWord F, flagVertex S w=v ∧ edgeSet S w.1 (flagEdgeIndex w)=e ∧ w.1=f := by
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (hs hv)
  rcases edge_containing_corner S f i e hc hs hv with h|h
  · exact ⟨(f,i,false),rfl,h.symm,rfl⟩
  · exact ⟨(f,i,true),rfl,h.symm,rfl⟩

theorem valid_partial_completion (j:Fin 3) (y:Facet (SX S) j)
    (hy:FacetChain (SR S) j y) : ∃ w:FlagWord F,delete j (wordCell S w)=y := by
  fin_cases j
  · let e:Finset V:=(y ⟨1,by decide⟩).val
    let t:Finset V:=(y ⟨2,by decide⟩).val
    have hc:e.card=2 := (y ⟨1,by decide⟩).property.2
    have ht:t.card=3 := (y ⟨2,by decide⟩).property.2
    obtain ⟨f,hf⟩:=(face_complex_mem S t).1 (y ⟨2,by decide⟩).property.1
    have htf:t=triSet S f := Finset.eq_of_subset_of_card_le hf (by rw [tri_card,ht])
    have hs:e⊆triSet S f := (hy ⟨1,by decide⟩ ⟨2,by decide⟩ (by decide)).trans htf.subset
    obtain ⟨v,hv⟩:=Finset.card_pos.mp (show 0<e.card by omega)
    obtain ⟨w,_,he,hw⟩:=word_from_nested S v e f hc hs hv
    refine ⟨w,?_⟩
    funext i; apply Subtype.ext
    rcases i with ⟨i,hi⟩
    fin_cases i <;> try contradiction
    · exact he
    · exact (congrArg (triSet S) hw).trans htf.symm
  · let u:Finset V:=(y ⟨0,by decide⟩).val
    let t:Finset V:=(y ⟨2,by decide⟩).val
    obtain ⟨v,hv⟩:=Finset.card_eq_one.mp (y ⟨0,by decide⟩).property.2
    have ht:t.card=3 := (y ⟨2,by decide⟩).property.2
    obtain ⟨f,hf⟩:=(face_complex_mem S t).1 (y ⟨2,by decide⟩).property.1
    have htf:t=triSet S f := Finset.eq_of_subset_of_card_le hf (by rw [tri_card,ht])
    have hs:u⊆triSet S f := (hy ⟨0,by decide⟩ ⟨2,by decide⟩ (by decide)).trans htf.subset
    change u={v} at hv
    rw [hv] at hs
    obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (Finset.singleton_subset_iff.mp hs)
    refine ⟨(f,i,false),?_⟩
    funext i'; apply Subtype.ext
    rcases i' with ⟨i',hh⟩
    fin_cases i' <;> try contradiction
    · change {S.corner f i}=u
      rw [hi,←hv]
    · exact htf.symm
  · let u:Finset V:=(y ⟨0,by decide⟩).val
    let e:Finset V:=(y ⟨1,by decide⟩).val
    obtain ⟨v,hv⟩:=Finset.card_eq_one.mp (y ⟨0,by decide⟩).property.2
    have hc:e.card=2 := (y ⟨1,by decide⟩).property.2
    obtain ⟨f,hf⟩:=(face_complex_mem S e).1 (y ⟨1,by decide⟩).property.1
    have hs:u⊆e := hy ⟨0,by decide⟩ ⟨1,by decide⟩ (by decide)
    change u={v} at hv
    rw [hv] at hs
    obtain ⟨w,hw,he,_⟩:=word_from_nested S v e f hc hf (Finset.singleton_subset_iff.mp hs)
    refine ⟨w,?_⟩
    funext i; apply Subtype.ext
    rcases i with ⟨i,hi⟩
    fin_cases i <;> try contradiction
    · change {flagVertex S w}=u
      rw [hw,←hv]
    · exact he


def orientationValue {Q:Type*} (T:Matrix Q Q ℂ) (f:FlagWord F→Matrix Q Q ℂ)
    (w:FlagWord F) : Matrix Q Q ℂ := if w.2.2 then T-f w else f w

theorem orient_value_mate {Q:Type*} (T:Matrix Q Q ℂ) (f:FlagWord F→Matrix Q Q ℂ)
    (h:∀ w j,f w+f (orientationMate S w j)=T) (w:FlagWord F) (j:Fin 3) :
    orientationValue T f (orientationMate S w j)=orientationValue T f w := by
  unfold orientationValue
  rw [mate_sign]
  have he:f (orientationMate S w j)=T-f w := eq_sub_of_add_eq' (h w j)
  cases hb:w.2.2 <;> simp [he]

theorem orient_value_advance {Q:Type*} (T:Matrix Q Q ℂ) (f:FlagWord F→Matrix Q Q ℂ)
    (h:∀ w j,f w+f (orientationMate S w j)=T) (a:F) (i:Fin 3) :
    orientationValue T f (a,i+1,false)=orientationValue T f (a,i,false) := by
  have h0:orientationMate S (a,i,false) 0=(a,i+1,true) := rfl
  have h1:orientationMate S (a,i+1,true) 1=(a,i+1,false) := rfl
  have he0:=orient_value_mate S T f h (a,i,false) 0
  have he1:=orient_value_mate S T f h (a,i+1,true) 1
  rw [h0] at he0;rw [h1] at he1
  exact he1.trans he0

theorem orient_value_face {Q:Type*} (T:Matrix Q Q ℂ) (f:FlagWord F→Matrix Q Q ℂ)
    (h:∀ w j,f w+f (orientationMate S w j)=T) (w:FlagWord F) :
    orientationValue T f w=orientationValue T f (w.1,0,false) := by
  rcases w with ⟨a,i,b⟩
  have he:orientationValue T f (a,i,b)=orientationValue T f (a,i,false) := by
    cases b
    · rfl
    · exact (orient_value_mate S T f h (a,i,true) 1).symm
  rw [he]
  fin_cases i
  · rfl
  · exact orient_value_advance S T f h a 0
  · exact (orient_value_advance S T f h a 1).trans (orient_value_advance S T f h a 0)

theorem orient_value_connected {Q:Type*} (T:Matrix Q Q ℂ) (f:FlagWord F→Matrix Q Q ℂ)
    (h:∀ w j,f w+f (orientationMate S w j)=T) (a b:F) :
    orientationValue T f (b,0,false)=orientationValue T f (a,0,false) := by
  have hc:=S.face_connected a b
  induction hc with
  | refl => rfl
  | @tail x y _ he ih =>
    obtain ⟨i,hi⟩:=he
    let w:FlagWord F:=(x,i,false)
    have hm:(orientationMate S w 2).1=y := hi
    have h0:=orient_value_face S T f h w
    have h1:=orient_value_face S T f h (orientationMate S w 2)
    rw [hm] at h1
    exact h1.symm.trans ((orient_value_mate S T f h w 2).trans (h0.trans ih))

theorem signed_propagation {Q:Type*} (T:Matrix Q Q ℂ) (f:FlagWord F→Matrix Q Q ℂ)
    (h:∀ w j,f w+f (orientationMate S w j)=T) (a:F) (w:FlagWord F) :
    f w=if w.2.2 then T-f (a,0,false) else f (a,0,false) := by
  have he:orientationValue T f w=orientationValue T f (a,0,false) :=
    (orient_value_face S T f h w).trans (orient_value_connected S T f h a w.1)
  unfold orientationValue at he
  cases hb:w.2.2
  · simpa [hb] using he
  · simp [hb] at he ⊢
    rw [←he,sub_sub_cancel]


end
end D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagCarrier
