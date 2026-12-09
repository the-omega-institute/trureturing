/- GID: D5/S3/Geometry/AngularReadouts/ExactOneJointChordDecoder
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneJointChordDecoder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Local incident matching choices and residual chord bits form an executable partial inverse for arbitrary, overlapping or repeated vertex observations. -/
import D5.S3.Geometry.AngularReadouts.ExactOneJointChordDensity
import D5.S3.Geometry.AngularReadouts.ExactOneResidualDecoder

namespace D5.S3.Geometry.AngularReadouts.ExactOneJointChordDecoder
open ExactOneMatchingSupport ExactOneMatchingChordCode ExactOneChordEquality ExactOneChordParity
open ExactOneJointChordDensity ExactOneChordRestriction ExactOneChordTrace SignedMatchingIsolation Finset
set_option autoImplicit false
variable {n : ℕ} {J : Type*} [Fintype J]

def marked (heads : J → Cell n) (e : Cell n) := decide (∃ j, heads j=e)

theorem entry (q : Perm n) (v : Vertex n) (e : Cell n) :
    e=cellAt q v ↔ incident v e=true ∧ q e.2=e.1 := by
  obtain ⟨i,j⟩ := e
  cases v with
  | inl a => simp [cellAt,incident,src,dst,Equiv.eq_symm_apply]; grind
  | inr b => simp [cellAt,incident,src,dst]; grind

private theorem marked_agrees (E : Edges n) (p q : Perm n) (v : J → Vertex n) :
    ExactOneResidualDecoder.agrees (removed (cell E p v)) (marked (fun j => cellAt q (v j))) q := by
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨j,eq⟩
    exact ((entry q (v j) _).mp eq.symm).2
  · intro yes
    have inc := (mem_filter.mp (mem_of_mem_erase i.2.property)).2
    exact ⟨i.1,((entry q (v i.1) _).mpr ⟨inc,yes⟩).symm⟩

/-- The raw heads are checked for incidence as well as membership in the recovered matching. -/
def decode (E : Edges n) (p : Perm n) (v : J → Vertex n) (heads : J → Cell n)
    (b : Code (residual E p v)) : Option (Fin n → Fin n) :=
  let S := removed (cell E p v)
  (ExactOneResidualDecoder.decode E S (marked heads) b).filter
    (fun f => decide (∀ j, incident (v j) (heads j)=true ∧ f (heads j).2=(heads j).1))

theorem decode_iff (E : Edges n) (p : Perm n) (v : J → Vertex n) (heads : J → Cell n)
    (b : Code (residual E p v)) (f : Fin n → Fin n) :
    decode E p v heads b=some f ↔ ∃ q : Perm n, Supported E q ∧ (q : Fin n → Fin n)=f ∧
      (∀ j, heads j=cellAt q (v j)) ∧ encode (residual E p v) q=b := by
  rw [decode,Option.filter_eq_some_iff,ExactOneResidualDecoder.decode_iff E (removed (cell E p v)) (marked heads) b f,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨q,hq,rfl,_,bits⟩,check⟩
    exact ⟨q,hq,rfl,fun j => (entry q (v j) _).mpr (check j),bits⟩
  · rintro ⟨q,hq,rfl,claim,bits⟩
    have same : heads=fun j => cellAt q (v j) := funext claim
    exact ⟨⟨q,hq,rfl,same ▸ marked_agrees E p q v,bits⟩,fun j => (entry q (v j) _).mp (claim j)⟩

theorem roundtrip (E : Edges n) (p q : Perm n) (hq : Supported E q) (v : J → Vertex n) :
    decode E p v (fun j => cellAt q (v j)) (encode (residual E p v) q)=some (q : Fin n → Fin n) :=
  (decode_iff ..).mpr ⟨q,hq,rfl,fun _ => rfl,rfl⟩

end D5.S3.Geometry.AngularReadouts.ExactOneJointChordDecoder
