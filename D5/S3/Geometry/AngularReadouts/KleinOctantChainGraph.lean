/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantChainGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantChainGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A chain using only ternary vertex rows, full same-color edges and specified saturated colors is in bijection with the 83-row chain. It has the same grid spectrum and needs no slack-coordinate inputs. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFoldedGraph

namespace D5.S3.Geometry.AngularReadouts.KleinOctantChainGraph
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedInterval KleinOctantFoldedChain KleinOctantFoldedGraph
open ColorSameLayerWire ColorFullEdgeWire
open ColorSameLayerExpansion (grid grid_comp)
open ColorSumEdgeBridge (Aux assemble link locally)
abbrev Network (m : ℕ) := (Fin (m+1) → Chart) × (Fin m → Aux)
def legal {m : ℕ} (g : Network m) := (∀ i, graph (g.1 i)) ∧
  (∀ j : Fin m, link (g.1 j.castSucc 4) (g.1 j.castSucc 9) (g.1 j.succ 0) (g.2 j)) ∧
  fullEdge (g.1 (Fin.last m) 0) (g.1 (Fin.last m) 4)
def gridLegal {m : ℕ} (D : ℕ) (g : Network m) := (∀ i v k, grid D (g.1 i v k)) ∧
  ∀ j, locally (grid D) (g.2 j)

def expand {m : ℕ} (f : Chain m) : Network m := (fun i => read (f i),fun j =>
  assemble (read (f j.castSucc) 4) (read (f j.castSucc) 9) (read (f j.succ) 0))
def contract {m : ℕ} (g : Network m) : Chain m := fun i => restore (g.1 i)

private theorem glue {f : Block} (h : model f) (s : Row) :
    f (slack 47)+s 2=1 ↔ read f 4 2+read f 9 2=s 2 := by
  have e : f (slack 47)=1-read f 4 2-read f 9 2 := edge_value h 47
  constructor <;> intro eq <;> linear_combination e-eq
theorem expand_ok {m : ℕ} {f : Chain m} (h : fits f) : legal (expand f) := by
  refine ⟨fun i => forget (h.1 i),?_,(tip_iff (h.1 _)).mpr h.2.2⟩
  intro j
  apply (ColorSumEdgeBridge.characterize _ _ _ ((forget (h.1 _)).1 4)
    ((forget (h.1 _)).1 9) ((forget (h.1 _)).1 0) _).mpr
  exact ⟨(glue (h.1 _) _).mp (h.2.1 j),rfl⟩

private theorem links {m : ℕ} {g : Network m} (h : legal g) (j : Fin m) :
    g.1 j.castSucc 4 2+g.1 j.castSucc 9 2=g.1 j.succ 0 2 ∧
    g.2 j=assemble (g.1 j.castSucc 4) (g.1 j.castSucc 9) (g.1 j.succ 0) :=
  (ColorSumEdgeBridge.characterize _ _ _ ((h.1 _).1 _) ((h.1 _).1 _) ((h.1 _).1 _) _).mp (h.2.1 j)

theorem contract_ok {m : ℕ} {g : Network m} (h : legal g) : fits (contract g) := by
  have blocks (i) := restore_ok (h.1 i)
  refine ⟨blocks,?_,(tip_iff (blocks _)).mp (by simpa only [read_restore] using h.2.2)⟩
  intro j
  change restore (g.1 j.castSucc) (slack 47)+read (restore (g.1 j.succ)) 0 2=1
  rw [read_restore]
  apply (glue (blocks _) _).mpr
  simpa only [read_restore] using (links h j).1

def assignments (m : ℕ) : {g : Network m // legal g} ≃ {f : Chain m // fits f} where
  toFun g := ⟨contract g.val,contract_ok g.property⟩
  invFun f := ⟨expand f.val,expand_ok f.property⟩
  left_inv g := by
    apply Subtype.ext; apply Prod.ext
    · funext i; exact read_restore _
    · funext j; simp only [expand,contract,read_restore]; exact (links g.property j).2.symm
  right_inv f := by apply Subtype.ext; funext i; exact restore_read (f.property.1 i)

theorem expand_grid {m D : ℕ} {f : Chain m} (h : onGrid D f) : gridLegal D (expand f) :=
  ⟨fun i v k => h i (coord v k),fun j => ColorSumEdgeBridge.inherited_values
    (by exact ⟨0,by simp⟩) (grid_comp D) (h j.castSucc (coord 4 2))
      (h j.castSucc (coord 9 2)) (h j.succ (coord 0 2))⟩

theorem contract_grid {m D : ℕ} {g : Network m} (h : gridLegal D g) : onGrid D (contract g) := by
  intro v i
  obtain ⟨j|e,rfl⟩ := (@finSumFinEquiv 36 71).surjective i
  · obtain ⟨⟨x,k⟩,rfl⟩ := (@finProdFinEquiv 12 3).surjective j
    change grid D (restore (g.1 v) (coord x k)); simpa [restore] using h.1 v x k
  · change grid D (restore (g.1 v) (slack e))
    rw [restore,read_slack]
    obtain ⟨a,ha⟩ := h.1 v (forbid e).1 (forbid e).2.2
    obtain ⟨b,hb⟩ := h.1 v (forbid e).2.1 (forbid e).2.2
    refine ⟨(D:ℤ)-a-b,?_⟩
    change (D:ℚ)*(1-(g.1 v _ _).1-(g.1 v _ _).1)=_
    push_cast; linarith only [ha,hb]

theorem spectrum (m D : ℕ) (hD : 0<D) :
    (∃ g : Network m, legal g ∧ gridLegal D g) ↔ (2:ℤ)*4^m*(3-(D:ℤ)%3)<D := by
  rw [←KleinOctantChainSpectrum.residue m D hD]
  exact ⟨fun ⟨_,h,d⟩ => ⟨_,contract_ok h,contract_grid d⟩,fun ⟨_,h,d⟩ => ⟨_,expand_ok h,expand_grid d⟩⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantChainGraph
