import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Combinatorics.SimpleGraph.Star
import D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph

namespace Reg.D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph

open LeanInformationAudit SimpleGraph
open _root_.D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

private abbrev Params := Σ (V : Type u) (G : SimpleGraph V), G.Subgraph

private abbrev signature : Signature.{u + 1,u,0,u,0} :=
  Reg.Support.UniverseSingleReadout.signature Params (fun p => SimpleGraph p.2.2.verts)
    (fun p => p.2.2.verts → Prop)

noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ _ K => Medico K)
    (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

def arena : Arena.{u + 1,u,0,u,0} where
  signature := signature
  Law R := ∀ {V : Type u} {G : SimpleGraph V}, G.Connected →
    ∀ {μ : V}, Medico G μ → ∀ {H : G.Subgraph}, GeodesicallyConvex H →
      H.verts.Nonempty → H.coe.Connected ∧
        ∃ v : H.verts, R.readout () ⟨V, G, H⟩ H.coe v

private abbrev Tiny := ULift.{u} Unit

private theorem tiny_medico {G : SimpleGraph Tiny.{u}} (v : Tiny.{u}) : Medico G v :=
  fun _ _ h _ _ => (h (Subsingleton.elim _ _)).elim

private theorem tiny_top_convex {G : SimpleGraph Tiny.{u}} :
    GeodesicallyConvex (⊤ : G.Subgraph) := fun _ _ _ _ _ _ => le_top

private theorem tiny_top_nonempty {G : SimpleGraph Tiny.{u}} :
    (⊤ : G.Subgraph).verts.Nonempty := ⟨ULift.up (), Set.mem_univ _⟩

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, v, hv⟩ :=
    @h Tiny ⊤ connected_top (ULift.up ()) (tiny_medico _) ⊤ tiny_top_convex tiny_top_nonempty
  exact hv

private theorem star_medico {V : Type u} (c : V) : Medico (starGraph c) c := by
  intro x y hcx hcy hxy
  have hcx' := starGraph_center_adj hcx
  have hcy' := starGraph_center_adj hcy
  have hxc : (starGraph c).dist x c = 1 := dist_eq_one_iff_adj.mpr hcx'.symm
  have hcy1 : (starGraph c).dist c y = 1 := dist_eq_one_iff_adj.mpr hcy'
  have hxy2 : (starGraph c).dist x y = 2 := by
    have he := (edist_eq_two_iff (G := starGraph c)).mpr
      ⟨hxy, by simp [hcx.symm, hcy.symm], c, (by exact ⟨hcx'.symm, hcy'.symm⟩)⟩
    change ((starGraph c).edist x y).toNat = 2
    rw [he]
    rfl
  refine ⟨c, ⟨by simp [Between], by simp [Between], by simp [Between, hxc, hcy1, hxy2]⟩, ?_⟩
  intro z hz
  by_contra hzc
  have hcz := dist_eq_one_iff_adj.mpr (starGraph_center_adj (Ne.symm hzc))
  have hcx1 := dist_eq_one_iff_adj.mpr hcx'
  have hx : Between (starGraph c) c z x := hz.1
  have hy : Between (starGraph c) c z y := hz.2.1
  unfold Between at hx hy
  have hzx := (connected_starGraph c).dist_eq_zero_iff.mp (by omega : (starGraph c).dist z x = 0)
  have hzy := (connected_starGraph c).dist_eq_zero_iff.mp (by omega : (starGraph c).dist z y = 0)
  exact hxy (hzx.symm.trans hzy)

private abbrev Three := ULift.{u} (Fin 3)
private abbrev whole : (⊤ : SimpleGraph Three.{u}).Subgraph := ⊤
private def vert (n : Fin 3) : whole.{u}.verts := ⟨ULift.up n, Set.mem_univ _⟩

private theorem bot_not_medico : ¬ Medico (⊥ : SimpleGraph whole.{u}.verts) (vert 0) := by
  intro h
  have ne {i j : Fin 3} (hij : i ≠ j) : vert i ≠ vert j :=
    fun e => hij (congrArg (fun v => v.val.down) e)
  obtain ⟨z, _, unique⟩ := h (ne (by decide : (0 : Fin 3) ≠ 1))
    (ne (by decide : (0 : Fin 3) ≠ 2)) (ne (by decide : (1 : Fin 3) ≠ 2))
  have median (w : whole.{u}.verts) :
      Median (⊥ : SimpleGraph whole.{u}.verts) (vert 0) (vert 1) (vert 2) w := by
    simp [Median, Between, dist_bot]
  exact ne (by decide : (0 : Fin 3) ≠ 1)
    ((unique _ (median (vert 0))).trans (unique _ (median (vert 1))).symm)

noncomputable def evidence :
    Registration arena.{u} (type_of% (@convex_subgraph_has_medico.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@convex_subgraph_has_medico.{u}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨⟨Three, ⊤, whole⟩, starGraph (vert 0),
      (⊥ : SimpleGraph whole.verts), ?_⟩
    intro heq
    have h := congrFun heq (vert 0)
    exact bot_not_medico (Eq.mp h (star_medico (vert 0)))

set_option linter.style.longLine false in
noncomputable def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, u, 0, 0}
    (@convex_subgraph_has_medico.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph.convex_subgraph_has_medico.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ K => Medico K)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "body", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

#print axioms registration

end Reg.D5.S3.Combinatorics.Graph.Distances.MedicoConvexSubgraph
