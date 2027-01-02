/- GID: D5/S3/Combinatorics/Probability/Topology/CheckerboardTriangleFlagColoring
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/Topology/CheckerboardTriangleFlagColoring
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact checkerboard surface incidence coloring, valence balance and simultaneous actual vertex cliques. -/
import D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagCarrier
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.FiniteBipartiteIncidenceColoring
import Mathlib.Tactic.FinCases

open scoped BigOperators
open Finset Equiv
namespace D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagColoring
open D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagCarrier
open D5.S3.Combinatorics.Probability.Topology.LiteralFlagQuantumMarginal
open D5.S3.Combinatorics.Graph.ModularEdgeColoring.FiniteBipartiteIncidenceColoring
noncomputable section
set_option autoImplicit false
variable {V F:Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
variable (S:SurfaceData V F)

def coloredIncidence (b:Bool) : Finset (V×F) :=
  univ.filter fun p=>p.1∈triSet S p.2 ∧ S.checker p.2=b

def vertexDegree (v:V) : ℕ := (univ.filter fun f:F=>v∈triSet S f).card

abbrev IncidentFaces (v:V) (b:Bool) := {f:F//v∈triSet S f ∧ S.checker f=b}
abbrev IncidentCorners (v:V) (b:Bool) := {p:F×Fin 3//S.corner p.1 p.2=v ∧ S.checker p.1=b}

def incidenceCornerEquiv (v:V) (b:Bool) : IncidentFaces S v b≃IncidentCorners S v b where
  toFun f:=⟨(f.val,Classical.choose (Finset.mem_image.mp f.property.1)),
    (Classical.choose_spec (Finset.mem_image.mp f.property.1)).2,f.property.2⟩
  invFun p:=⟨p.val.1,Finset.mem_image.mpr ⟨p.val.2,Finset.mem_univ _,p.property.1⟩,p.property.2⟩
  left_inv _:=rfl
  right_inv p:=by
    apply Subtype.ext
    change (p.val.1,Classical.choose (Finset.mem_image.mp (Finset.mem_image.mpr ⟨p.val.2,Finset.mem_univ _,p.property.1⟩)))=p.val
    apply Prod.ext
    · rfl
    · apply S.corner_injective p.val.1
      exact ((Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨p.val.2,Finset.mem_univ _,p.property.1⟩))).2).trans p.property.1.symm

theorem mate_color_flip (p:F×Fin 3) : S.checker (S.mate p).1= !(S.checker p.1) := by
  have hn:=S.mate_checker p
  cases h:S.checker p.1 <;> cases h':S.checker (S.mate p).1 <;> simp_all

def cornerColorEquiv (v:V) (b:Bool) : IncidentCorners S v b≃IncidentCorners S v (!b) where
  toFun p:=⟨((S.mate p.val).1,(S.mate p.val).2+1),
    (S.mate_second p.val).trans p.property.1,by rw [mate_color_flip S,p.property.2]⟩
  invFun p:=⟨S.mate (p.val.1,p.val.2+2),by
    constructor
    · rw [S.mate_first,pred_succ]
      exact p.property.1
    · rw [mate_color_flip S,p.property.2,Bool.not_not]⟩
  left_inv p:=by
    apply Subtype.ext
    change S.mate ((S.mate p.val).1,((S.mate p.val).2+1)+2)=p.val
    rw [succ_pred,Prod.mk.eta,S.mate_involutive]
  right_inv p:=by
    apply Subtype.ext
    change ((S.mate (S.mate (p.val.1,p.val.2+2))).1,
      (S.mate (S.mate (p.val.1,p.val.2+2))).2+1)=p.val
    rw [S.mate_involutive]
    exact Prod.ext rfl (pred_succ p.val.2)

theorem colored_row_card (v:V) (b:Bool) :
    rowDegree (coloredIncidence S b) v=Fintype.card (IncidentFaces S v b) := by
  rw [rowDegree,Fintype.card_subtype]
  congr 1
  ext f
  simp [coloredIncidence]

theorem checker_row_balance (v:V) :
    rowDegree (coloredIncidence S false) v=rowDegree (coloredIncidence S true) v := by
  rw [colored_row_card,colored_row_card]
  exact Fintype.card_congr ((incidenceCornerEquiv S v false).trans
    ((cornerColorEquiv S v false).trans (incidenceCornerEquiv S v true).symm))

theorem checker_row_sum (v:V) :
    rowDegree (coloredIncidence S false) v+rowDegree (coloredIncidence S true) v=vertexDegree S v := by
  have he:=Finset.card_filter_add_card_filter_not (s:=univ.filter fun f:F=>v∈triSet S f) (fun f=>S.checker f=false)
  have hh (b:Bool) : rowDegree (coloredIncidence S b) v=
      (univ.filter fun f:F=>v∈triSet S f ∧ S.checker f=b).card := by
    unfold rowDegree
    congr 1
    ext f
    simp [coloredIncidence]
  rw [hh,hh,vertexDegree]
  simpa [Finset.filter_filter,Bool.not_eq_false] using he

theorem checker_column_cap (f:F) (b:Bool) : colDegree (coloredIncidence S b) f≤3 := by
  unfold colDegree
  have h:(univ.filter fun v:V=>(v,f)∈coloredIncidence S b)⊆triSet S f := by
    intro v hv
    exact ((Finset.mem_filter.mp ((Finset.mem_filter.mp hv).2)).2).1
  exact (Finset.card_le_card h).trans (le_of_eq (tri_card S f))

theorem checker_row_cap (k:ℕ) (h:∀ v,vertexDegree S v≤2*k) (v:V) (b:Bool) :
    rowDegree (coloredIncidence S b) v≤k := by
  have he:=checker_row_balance S v
  have hs:=checker_row_sum S v
  have hv:=h v
  cases b <;> omega

theorem same_sign_same_incidence (w z:FlagWord F) (hs:w.2.2=z.2.2)
    (hf:w.1=z.1) (hv:flagVertex S w=flagVertex S z) : w=z := by
  rcases w with ⟨f,i,s⟩
  rcases z with ⟨g,j,t⟩
  dsimp at hf hs
  subst g;subst t
  have hi:i=j := S.corner_injective f hv
  subst j
  rfl

theorem same_sign_same_edge_face (w z:FlagWord F) (hs:w.2.2=z.2.2)
    (hf:w.1=z.1) (he:edgeSet S w.1 (flagEdgeIndex w)=edgeSet S z.1 (flagEdgeIndex z)) : w=z := by
  rcases w with ⟨f,i,s⟩
  rcases z with ⟨g,j,t⟩
  dsimp at hf hs
  subst g;subst t
  have h:=edge_injective S f he
  dsimp [flagEdgeIndex] at h
  have hi:i=j := by
    cases s
    · exact h
    · have he':i+2=j+2 := h
      exact add_right_cancel he'
  subst j
  rfl

theorem same_sign_shared_checker (w z:FlagWord F)
    (hc:S.checker w.1=S.checker z.1) (h:Shares (wordCell S w) (wordCell S z)) :
    flagVertex S w=flagVertex S z ∨ w.1=z.1 := by
  obtain ⟨j,hj⟩:=h
  have he:=congrArg Subtype.val hj
  fin_cases j
  · left
    exact Finset.singleton_inj.mp he
  · change edgeSet S w.1 (flagEdgeIndex w)=edgeSet S z.1 (flagEdgeIndex z) at he
    rcases S.mate_unique (w.1,flagEdgeIndex w) (z.1,flagEdgeIndex z) he with h|h
    · right; exact (congrArg Prod.fst h).symm
    · have hm:=congrArg Prod.fst h
      exact False.elim (S.mate_checker _ ((congrArg S.checker hm.symm).trans hc.symm))
  · right
    exact S.triangle_injective he

def wordIncidence (w:FlagWord F) (b:Bool) (h:S.checker w.1=b) : {p:V×F//p∈coloredIncidence S b} :=
  ⟨(flagVertex S w,w.1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,corner_mem_tri S _ _,h⟩⟩

theorem checkerboard_flag_coloring (k:ℕ) (hk:3≤k) (hcap:∀ v,vertexDegree S v≤2*k) :
    ∃ c:FlagWord F→Fin (2*k),∀ w z,w.2.2=z.2.2→w≠z→
       Shares (wordCell S w) (wordCell S z)→c w≠c z := by
  obtain ⟨c0,h0⟩:=finite_bipartite_incidence_coloring (coloredIncidence S false) k (by omega)
    (fun v=>checker_row_cap S k hcap v false) (fun f=>(checker_column_cap S f false).trans hk)
  obtain ⟨c1,h1⟩:=finite_bipartite_incidence_coloring (coloredIncidence S true) k (by omega)
    (fun v=>checker_row_cap S k hcap v true) (fun f=>(checker_column_cap S f true).trans hk)
  let D : Fin k⊕Fin k≃Fin (2*k) := Fintype.equivFinOfCardEq (by simp [two_mul])
  let c (w:FlagWord F) : Fin k⊕Fin k :=
    if h:S.checker w.1=false then Sum.inl (c0 (wordIncidence S w false h))
    else Sum.inr (c1 (wordIncidence S w true (Bool.eq_true_of_not_eq_false h)))
  refine ⟨fun w=>D (c w),?_⟩
  intro w z hs hne hshare he
  have hh:=D.injective he
  by_cases hw:S.checker w.1=false <;> by_cases hz:S.checker z.1=false
  · have hc:S.checker w.1=S.checker z.1 := hw.trans hz.symm
    have hsh:=same_sign_shared_checker S w z hc hshare
    have he':c0 (wordIncidence S w false hw)=c0 (wordIncidence S z false hz) := by simpa [c,hw,hz] using hh
    apply h0 _ _ _ _ he'
    · intro h
      have hh:=congrArg Subtype.val h
      change (flagVertex S w,w.1)=(flagVertex S z,z.1) at hh
      exact hne (same_sign_same_incidence S w z hs (congrArg Prod.snd hh) (congrArg Prod.fst hh))
    · exact hsh
  · simp [c,hw,hz] at hh
  · simp [c,hw,hz] at hh
  · have hw':S.checker w.1=true:=Bool.eq_true_of_not_eq_false hw
    have hz':S.checker z.1=true:=Bool.eq_true_of_not_eq_false hz
    have hc:S.checker w.1=S.checker z.1:=hw'.trans hz'.symm
    have hsh:=same_sign_shared_checker S w z hc hshare
    have he':c1 (wordIncidence S w true hw')=c1 (wordIncidence S z true hz') := by simpa [c,hw,hz] using hh
    apply h1 _ _ _ _ he'
    · intro h
      have hh:=congrArg Subtype.val h
      change (flagVertex S w,w.1)=(flagVertex S z,z.1) at hh
      exact hne (same_sign_same_incidence S w z hs (congrArg Prod.snd hh) (congrArg Prod.fst hh))
    · exact hsh

abbrev VertexFaces (v:V) := {f:F//v∈triSet S f}

def cliqueWord (v:V) (b:Bool) (p:VertexFaces S v) : FlagWord F :=
  (p.val,Classical.choose (Finset.mem_image.mp p.property),b)

theorem clique_vertex (v:V) (b:Bool) (p:VertexFaces S v) : flagVertex S (cliqueWord S v b p)=v :=
  (Classical.choose_spec (Finset.mem_image.mp p.property)).2

theorem clique_sign (v:V) (b:Bool) (p:VertexFaces S v) : (cliqueWord S v b p).2.2=b := rfl

theorem clique_word_injective (v:V) (b:Bool) : Function.Injective (cliqueWord S v b) := by
  intro p q h
  exact Subtype.ext (congrArg Prod.fst h)

theorem clique_card (v:V) : Fintype.card (VertexFaces S v)=vertexDegree S v := by
  rw [Fintype.card_subtype,vertexDegree]

theorem clique_shared (v:V) (a b:Bool) (p q:VertexFaces S v) :
    Shares (wordCell S (cliqueWord S v a p)) (wordCell S (cliqueWord S v b q)) := by
  refine ⟨0,Subtype.ext ?_⟩
  rw [word_at_zero,word_at_zero,clique_vertex,clique_vertex]


end
end D5.S3.Combinatorics.Probability.Topology.CheckerboardTriangleFlagColoring
