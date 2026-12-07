/- GID: D5/S3/Geometry/AngularReadouts/SplitPathWallLabels
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SplitPathWallLabels
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The selected wall values of the explicit cubic graph are exactly the incidence bits that agree across each edge. -/
import D5.S3.Geometry.AngularReadouts.SplitPathGraph

namespace D5.S3.Geometry.AngularReadouts.SplitPathWallLabels
open BrightCapMatching SplitPathGraph
set_option autoImplicit false
open scoped Classical

variable {m : ℕ}

noncomputable def wall (v : Vertex m) (i : Fin 3) : (graph m).edgeSet := incidence (layout m) v i

private theorem wall_surjective (e : (graph m).edgeSet) : ∃ v i, wall v i = e := by
  obtain ⟨⟨v,w⟩,h⟩ := e
  obtain ⟨i,eq⟩ := h
  exact ⟨v,i,Subtype.ext (congrArg (fun u => s(v,u)) eq)⟩

private theorem wall_back (v : Vertex m) (i : Fin 3) : wall (neighbor v i) i = wall v i := by
  apply Subtype.ext
  change s(neighbor v i,neighbor (neighbor v i) i) = s(v,neighbor v i)
  rw [neighbor_back,Sym2.eq_swap]

/-- Read a selected-wall bit at each endpoint. -/
noncomputable def readBits (a : Label (graph m)) (v : Vertex m) (i : Fin 3) : Bool :=
  toggle (layout m) a (wall v i)

/-- Both endpoints of the same numbered wall read one value. -/
def Coherent (x : Vertex m → Fin 3 → Bool) : Prop := ∀ v i, x (neighbor v i) i = x v i

theorem read_coherent (a : Label (graph m)) : Coherent (readBits a) := by
  intro v i
  simp only [readBits, wall_back]

private theorem consistent {x : Vertex m → Fin 3 → Bool} (h : Coherent x)
    {v w : Vertex m} {i j : Fin 3} (eq : wall v i = wall w j) : x v i = x w j := by
  have pair := congrArg Subtype.val eq
  change s(v,neighbor v i) = s(w,neighbor w j) at pair
  rcases Sym2.eq_iff.mp pair with ⟨rfl,same⟩ | ⟨rev,back⟩
  · exact congrArg (x v) (neighbor_injective v same)
  · subst w
    have idx : j = i := neighbor_injective _ (rev.symm.trans (neighbor_back v i).symm)
    subst j
    exact (h v i).symm

private noncomputable def selectedBit (x : Vertex m → Fin 3 → Bool) (e : (graph m).edgeSet) :=
  decide (∃ v i, wall v i = e ∧ x v i = true)

private theorem selectedBit_wall {x : Vertex m → Fin 3 → Bool} (h : Coherent x)
    (v : Vertex m) (i : Fin 3) : selectedBit x (wall v i) = x v i := by
  apply Bool.eq_iff_iff.mpr
  change decide _ = true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨fun ⟨w,j,eq,on⟩ => (consistent h eq).symm.trans on,fun on => ⟨v,i,rfl,on⟩⟩

noncomputable def edgeEquiv (m : ℕ) :
    Label (graph m) ≃ {x : Vertex m → Fin 3 → Bool // Coherent x} where
  toFun a := ⟨readBits a,read_coherent a⟩
  invFun x := toggle (layout m) (selectedBit x.val)
  left_inv a := by
    have eq : selectedBit (readBits a) = toggle (layout m) a := by
      funext e
      obtain ⟨v,i,rfl⟩ := wall_surjective e
      exact selectedBit_wall (read_coherent a) v i
    change toggle (layout m) (selectedBit (readBits a)) = a
    rw [eq,toggle_twice]
  right_inv x := by
    apply Subtype.ext
    funext v i
    change toggle (layout m) (toggle (layout m) (selectedBit x.val)) (wall v i) = _
    rw [toggle_twice]
    exact selectedBit_wall x.property v i

/-- Validity is the exact-one condition on the three selected incidences. -/
theorem valid_iff_once (a : Label (graph m)) :
    valid (layout m) a ↔ ∀ v, ∃! i, readBits a v i = true :=
  valid_iff_one (layout m) a

/-- Completion edges carry raw wall pins. An opposite gap wall is false;
    the two boundary leg walls are true. -/
def Pinned (a : Label (graph m)) : Prop :=
  (∀ b i k, a (wall (b,i,Sum.inr k) 2) = false) ∧
  (∀ b i, a (wall (b,i,Sum.inl 0) 0) = true) ∧
  ∀ b i, a (wall (b,i,Sum.inl (Fin.last (m+1))) 1) = true

def Avoids (x : Vertex m → Fin 3 → Bool) : Prop :=
  (∀ b i k, x (b,i,Sum.inr k) 2 = false) ∧
  (∀ b i, x (b,i,Sum.inl 0) 0 = false) ∧
  ∀ b i, x (b,i,Sum.inl (Fin.last (m+1))) 1 = false

theorem read_at (a : Label (graph m)) (v : Vertex m) (i : Fin 3) :
    readBits a v i = if i = 2 then a (wall v i) else !(a (wall v i)) := by
  change (if (layout m).low (wall v i) then _ else _) = _
  have role : (layout m).low (wall v i) = decide (i = 2) := (layout m).role v i
  rw [role]
  by_cases h : i = 2 <;> simp [h]

theorem pinned_iff (a : Label (graph m)) : Pinned a ↔ Avoids (readBits a) := by
  simp [Pinned, Avoids, read_at]

end D5.S3.Geometry.AngularReadouts.SplitPathWallLabels
