/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisColorReduction
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisColorReduction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A total reduction on binary incidence files maps graph three-colourability to three-axis face certificates. Even malformed or looped inputs produce well-formed two-public-site complexes. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisTableWords
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisExposedPrefix

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisColorReduction
open Complexity.SAT KleinOctantSATSharedAxisFaces KleinOctantSATAxisTableWords
  KleinOctantSATAxisRootCycles KleinOctantSATAxisExposedPrefix KleinOctantSATAxisFacePropagation
set_option autoImplicit false

def endpoints (G : Table 2) (i : Fin G.rows) := (G.atIndex i 0,G.atIndex i 1)
def SimpleRows (G : Table 2) := ∀ i, G.atIndex i 0 ≠ G.atIndex i 1
instance (G : Table 2) : Decidable (SimpleRows G) := by unfold SimpleRows; infer_instance

def Colorable (G : Table 2) := ∃ a, Proper (endpoints G) a
def Source (w : Word) := ∃ G : Table 2, parse 2 w=some G ∧ Colorable G

private abbrev Site (G : Table 2) := Fin G.vertices ⊕ (Fin G.vertices × Bool)
private abbrev Edge (G : Table 2) := Fin G.rows ⊕ (Fin G.vertices × Axis)
private def decorated (G : Table 2) : Edge G → Site G × Site G := augment (endpoints G) id

private def siteIndex (G : Table 2) : Site G ≃ Fin (G.vertices+G.vertices*2) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv)).trans finSumFinEquiv
private def edgeIndex (G : Table 2) : Edge G ≃ Fin (G.rows+G.vertices*3) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
private def vertexIndex (G : Table 2) : Site G ⊕ Edge G ≃ Fin ((G.vertices+G.vertices*2)+(G.rows+G.vertices*3)) :=
  (Equiv.sumCongr (siteIndex G) (edgeIndex G)).trans finSumFinEquiv

def compile (G : Table 2) : Table 3 where
  vertices := (G.vertices+G.vertices*2)+(G.rows+G.vertices*3)
  rows := G.rows+G.vertices*3
  atIndex i j := vertexIndex G (triangle (decorated G) ((edgeIndex G).symm i) j)

/-- The third corner of a compiled triangle belongs to that row alone. -/
theorem private_corner (G : Table 2) (s t : Fin (compile G).rows) (j : Fin 3)
    (same : (compile G).atIndex t j=(compile G).atIndex s 2) : t=s ∧ j=2 := by
  have eq := (vertexIndex G).injective same
  fin_cases j
  · simp [triangle] at eq
  · simp [triangle] at eq
  · exact ⟨(edgeIndex G).symm.injective (Sum.inr.inj eq),rfl⟩

theorem original_indices (G : Table 2) (e : Fin G.rows) :
    (fun j => ((compile G).atIndex (Fin.castAdd (G.vertices*3) e) j).val)=
      ![(G.atIndex e 0).val,(G.atIndex e 1).val,3*G.vertices+e.val] := by
  funext j
  fin_cases j <;> simp [compile,triangle,decorated,augment,endpoints,vertexIndex,siteIndex,edgeIndex]
  omega

/-- The three faces added for graph vertex i use consecutive private vertex numbers. -/
theorem cycle_indices (G : Table 2) (i : Fin G.vertices) (a : Axis) :
    (fun j => ((compile G).atIndex (Fin.natAdd G.rows (finProdFinEquiv (i,a))) j).val) =
      let x := i.val
      let y := G.vertices+2*x
      let z := y+1
      ![![x,y,3*G.vertices+G.rows+3*x],![y,z,3*G.vertices+G.rows+3*x+1],
        ![z,x,3*G.vertices+G.rows+3*x+2]] a := by
  have h : (edgeIndex G).symm (Fin.natAdd G.rows (finProdFinEquiv (i,a)))=Sum.inr (i,a) :=
    (edgeIndex G).symm_apply_apply (.inr (i,a))
  funext j
  simp only [compile,h]
  fin_cases a <;> fin_cases j <;>
    simp [triangle,decorated,augment,vertexIndex,siteIndex,edgeIndex,finProdFinEquiv,finTwoEquiv] <;> omega

theorem compile_sizes (G : Table 2) : (compile G).vertices=G.rows+6*G.vertices ∧
    (compile G).rows=G.rows+3*G.vertices := by
  dsimp [compile]
  omega

theorem compile_correct (G : Table 2) : (∃ a,∀ i,Legal ((compile G).atIndex i) a) ↔ Colorable G := by
  rw [show Colorable G ↔ ∃ a,∀ i,Legal (triangle (decorated G) i) a from
    ((feasible_iff _ id).trans (KleinOctantSATSharedAxisFaces.feasible _)).symm]
  constructor
  · rintro ⟨a,ok⟩
    refine ⟨a ∘ vertexIndex G,fun i => ?_⟩
    intro u v huv
    apply ok (edgeIndex G i)
    change a (vertexIndex G (triangle (decorated G) ((edgeIndex G).symm (edgeIndex G i)) u)) =
      a (vertexIndex G (triangle (decorated G) ((edgeIndex G).symm (edgeIndex G i)) v))
    rw [Equiv.symm_apply_apply]
    exact huv
  · rintro ⟨a,ok⟩
    refine ⟨a ∘ (vertexIndex G).symm,fun i => ?_⟩
    simpa [compile,Legal,Function.comp_def] using ok ((edgeIndex G).symm i)

private def siteColors (G : Table 2) (a : Fin G.vertices → Axis) : Site G → Axis :=
  Sum.elim a (fun ⟨v,b⟩ => a v + if b then 2 else 1)

def certificate (G : Table 2) (a : Fin G.vertices → Axis) : Word :=
  emit axisBits (extend (decorated G) (siteColors G a) ∘ (vertexIndex G).symm)

theorem certificate_correct (G : Table 2) (a : Fin G.vertices → Axis) :
    verify (file (compile G)) (certificate G a)=true ↔ Proper (endpoints G) a := by
  let f := extend (decorated G) (siteColors G a) ∘ (vertexIndex G).symm
  have check : verify (file (compile G)) (certificate G a)=checked (compile G) f := by
    exact verify_encoded (compile G) f
  rw [check]
  have physical := checked_iff (compile G) f
  rw [physical]
  have localEq (e : Edge G) : Legal ((compile G).atIndex (edgeIndex G e)) f ↔
      Legal (triangle (decorated G) e) (extend (decorated G) (siteColors G a)) := by
    simp [compile,f,Legal,Function.comp_def]
  constructor
  · intro ok i
    exact ((local_rule ..).mp ((localEq (.inl i)).mp (ok _))).1
  · intro ok i
    have all : Proper (decorated G) (siteColors G a) := by
      apply (proper_augment ..).mpr
      exact ⟨ok,fun k => (by decide : ∀ x : Axis, fits x (fun b => x + if b then 2 else 1)) (a k)⟩
    obtain ⟨e,rfl⟩ := (edgeIndex G).surjective i
    exact (localEq e).mpr ((local_rule ..).mpr ⟨all e,rfl⟩)

/-- Six unordered edges on four vertices, used as a well-formed negative instance. -/
def clique : Table 2 := ⟨4,6,![![0,1],![0,2],![0,3],![1,2],![1,3],![2,3]]⟩
theorem clique_simple : SimpleRows clique := by decide
theorem clique_no : ¬ Colorable clique := by
  unfold Colorable Proper
  decide +kernel

def selectGraph (w : Word) : Table 2 :=
  match parse 2 w with
  | none => clique
  | some G => if SimpleRows G then G else clique

theorem select_simple (w : Word) : SimpleRows (selectGraph w) := by
  unfold selectGraph
  split
  · exact clique_simple
  · split
    · assumption
    · exact clique_simple

theorem select_correct (w : Word) : Colorable (selectGraph w) ↔ Source w := by
  unfold selectGraph Source
  cases p : parse 2 w with
  | none => simp [clique_no]
  | some G =>
    by_cases s : SimpleRows G
    · simp [s]
    · have no : ¬ Colorable G := fun ⟨a,ok⟩ => s (fun i eq => ok i (congrArg a eq))
      simp [s,no,clique_no]

def reduce (w : Word) := file (compile (selectGraph w))

theorem word_reduction (w : Word) : (∃ cert, verify (reduce w) cert=true) ↔ Source w := by
  rw [←select_correct,←compile_correct]
  let T := compile (selectGraph w)
  constructor
  · rintro ⟨cert,ok⟩
    obtain ⟨U,a,h,_,legal⟩ := (verify_iff ..).mp ok
    have pu := (parse_iff _ U).mpr h
    have pt := (parse_iff _ T).mpr (show reduce w=file T from rfl)
    rw [pt] at pu
    cases pu
    exact ⟨a,legal⟩
  · rintro ⟨a,ok⟩
    exact ⟨_,(verify_iff ..).mpr ⟨T,a,rfl,rfl,ok⟩⟩

/-- The first two sites of a row each occur in two different edge-connected face clusters. -/
def Shared (T : Table 3) (v : Fin T.vertices) :=
  ∃ e f i j, T.atIndex e i=v ∧ T.atIndex f j=v ∧ ¬ Relation.ReflTransGen (Touch T.atIndex) e f

private theorem two (G : Table 2) (v : Site G) : Two (decorated G) v := by
  rcases v with v|⟨v,b⟩
  · exact root_two _ id v
  · exact fresh_two _ id v b

private theorem no_loop {G : Table 2} (s : SimpleRows G) (e : Edge G) :
    ((decorated G) e).1 ≠ ((decorated G) e).2 := by
  rcases e with i|⟨v,j⟩
  · simpa [decorated,augment,endpoints] using s i
  · fin_cases j <;> simp [decorated,augment]

private theorem shared_site {G : Table 2} (s : SimpleRows G) (v : Site G) :
    Shared (compile G) (vertexIndex G (.inl v)) := by
  obtain ⟨e,f,i,j,he,hf,apart⟩ := public_of_two (no_loop s) (two G v)
  refine ⟨edgeIndex G e,edgeIndex G f,i,j,by simpa [compile] using congrArg (vertexIndex G) he,
    by simpa [compile] using congrArg (vertexIndex G) hf,fun path => apart ?_⟩
  have back {a b : Fin (compile G).rows} (h : Relation.ReflTransGen (Touch (compile G).atIndex) a b) :
      Cluster (decorated G) ((edgeIndex G).symm a) ((edgeIndex G).symm b) := by
    induction h with
    | refl => exact .refl
    | tail _ touch ih =>
      obtain ⟨i,j,k,l,kl,hi,hj⟩ := touch
      exact ih.tail ⟨i,j,k,l,kl,(vertexIndex G).injective hi,(vertexIndex G).injective hj⟩
  simpa using back path

theorem output_exposed (w : Word) : ∃ T : Table 3, parse 3 (reduce w)=some T ∧
    ∀ i, Shared T (T.atIndex i 0) ∧ Shared T (T.atIndex i 1) ∧ T.atIndex i 0 ≠ T.atIndex i 1 := by
  let G := selectGraph w
  have simple : SimpleRows G := select_simple w
  refine ⟨compile G,(parse_iff ..).mpr rfl,fun i => ?_⟩
  let e := (edgeIndex G).symm i
  exact ⟨shared_site simple ((decorated G) e).1,shared_site simple ((decorated G) e).2,
    (vertexIndex G).injective.ne (Sum.inl_injective.ne (no_loop simple e))⟩

theorem output_bounds (w : Word) : (reduce w).length ≤ 2000*(w.length+1)^2 ∧
    ∀ cert, verify (reduce w) cert=true → cert.length ≤ 60*(w.length+1) := by
  let G := selectGraph w
  let T := compile G
  have branch : (G.vertices+G.rows ≤ w.length) ∨ G=clique := by
    dsimp only [G,selectGraph]
    cases p : parse 2 w with
    | none => exact Or.inr rfl
    | some U =>
      by_cases s : SimpleRows U
      · left
        simp only [s,ite_true]
        rw [(parse_iff ..).mp p]
        have := (file_bounds U).1
        omega
      · exact Or.inr (by simp [s])
  obtain ⟨nv,nr⟩ := compile_sizes G
  have hv : T.vertices ≤ 30*(w.length+1) := by
    rcases branch with h|h
    · change (compile G).vertices ≤ _
      omega
    · change (compile G).vertices ≤ _
      rw [h]
      change 30 ≤ _
      omega
  have hr : T.rows ≤ 18*(w.length+1) := by
    rcases branch with h|h
    · change (compile G).rows ≤ _
      omega
    · change (compile G).rows ≤ _
      rw [h]
      change 18 ≤ _
      omega
  constructor
  · change (file T).length ≤ _
    have bound := (file_bounds T).2
    have prod := Nat.mul_le_mul hr (Nat.mul_le_mul_left 3 hv)
    nlinarith [Nat.zero_le w.length]
  · intro cert ok
    obtain ⟨U,a,h,eq,_⟩ := (verify_iff ..).mp ok
    have same := (parse_iff _ U).mpr h
    rw [(parse_iff _ T).mpr (show reduce w=file T from rfl)] at same
    cases same
    rw [eq,certificate_length]
    omega

private theorem emit_lower {A : Type} {n : ℕ} (put : A → Word) (a : Fin n → A) (b : ℕ)
    (h : ∀ i, b ≤ (put (a i)).length) : n*b ≤ (emit put a).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show emit put a=put (a 0)++emit put (Fin.tail a) by simp [emit,List.ofFn_succ,Fin.tail_def]]
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h 0) (ih (Fin.tail a) (fun i => h i.succ))

def isolated (v : ℕ) : Table 2 := ⟨v,0,Fin.elim0⟩

/-- The unary numbering really incurs quadratic output length, already on edgeless inputs. -/
theorem quadratic_family (v : ℕ) : (file (isolated v)).length=v+2 ∧
    9*v^2 ≤ (reduce (file (isolated v))).length := by
  let G := isolated v
  let T := compile G
  have simple : SimpleRows G := fun i => Fin.elim0 i
  have chosen : selectGraph (file G)=G := by simp [selectGraph,(parse_iff _ G).mpr rfl,simple]
  have row (i : Fin T.rows) : 3*v ≤ (emit (fun x : Fin T.vertices => writeNat x.val) (T.atIndex i)).length := by
    have third : (T.atIndex i 2).val=v+v*2+i.val := by
      change v+v*2+((edgeIndex G) ((edgeIndex G).symm i)).val=_
      exact congrArg (fun j : Fin (G.rows+G.vertices*3) => v+v*2+j.val) ((edgeIndex G).apply_symm_apply i)
    change (T.atIndex i ((0 : Fin 1).succ.succ)).val=_ at third
    simp only [emit,List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,
      List.length_append,Complexity.SATBounds.writeNat_length,List.length_nil]
    omega
  have lower := emit_lower _ T.atIndex (3*v) row
  have count : T.rows=3*v := by change 0+v*3=3*v; omega
  have lower' := le_trans (le_of_eq (congrArg (· * (3*v)) count.symm)) lower
  constructor
  · simp [file,emit,isolated]
  · change 9*v^2 ≤ (file (compile (selectGraph (file G)))).length
    rw [chosen]
    change 9*v^2 ≤ (file T).length
    simp only [file,List.length_append,Complexity.SATBounds.writeNat_length]
    nlinarith

/-- Any single-tape machine producing this particular serialization must spend quadratic fuel. -/
theorem writer_lower (M : Complexity.Machine) (v t : ℕ) (result : Bool × Complexity.Tape)
    (run : Complexity.runInput M t (file (isolated v))=some result)
    (writes : result.2.output=reduce (file (isolated v))) : 9*v^2 ≤ v+2+2*t := by
  obtain ⟨input,output⟩ := quadratic_family v
  have h := Complexity.runInput_output_length_le _ _ _ _ run
  rw [writes,input] at h
  exact output.trans h

theorem no_linear_writer (M : Complexity.Machine) (c : ℕ) :
    ¬ ∀ w : Word, ∃ t tape, t ≤ c*(w.length+1) ∧
      Complexity.runInput M t w=some (true,tape) ∧ tape.output=reduce w := by
  intro computes
  let v := c+2
  obtain ⟨t,tape,bound,run,writes⟩ := computes (file (isolated v))
  rw [(quadratic_family v).1] at bound
  have lower := writer_lower M v t (true,tape) run writes
  dsimp only [v] at bound lower
  nlinarith

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisColorReduction
