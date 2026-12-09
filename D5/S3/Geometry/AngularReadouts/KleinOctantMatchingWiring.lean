/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantMatchingWiring
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantMatchingWiring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Assign each allowed cell a distinct port at both ends in increasing neighbor order. Admissible signals on the compiled seams are in bijection with supported perfect matchings. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantPortNetwork
import D5.S3.Geometry.AngularReadouts.ExactOneOrientedTripleCover

namespace D5.S3.Geometry.AngularReadouts.KleinOctantMatchingWiring
open Finset Equiv ExactOneSingleVertexChoice
open ExactOneMatchingSupport (Edges Supported)
open KleinOctantPortNetwork KleinOctantExactOne
set_option autoImplicit false
variable {n : ℕ}

def bounded (E : Edges n) := ∀ v, degree E v≤4

private def site : Fin 4 ↪ Site :=
  ⟨![ (false,false),(false,true),(true,false),(true,true) ],by decide +kernel⟩

private def port (p : Fin n → Bool) (bound : (univ.filter (fun j => p j=true)).card≤4) :
    {j // p j=true} ↪ Site :=
  let s := univ.filter (fun j => p j=true)
  let e : {j // p j=true} ↪ s := ⟨fun j => ⟨j.val,mem_filter.mpr ⟨mem_univ _,j.property⟩⟩,
    fun _ _ h => Subtype.ext (congrArg (fun a : s => a.val) h)⟩
  ((e.trans (s.orderIsoOfFin rfl).symm.toEquiv.toEmbedding).trans (Fin.castLEEmb bound)).trans site

abbrev row (E : Edges n) (d : bounded E) (i : Fin n) := port (E i) (d (.inl i))
abbrev col (E : Edges n) (d : bounded E) (j : Fin n) := port (fun i => E i j) (d (.inr j))

def compile (E : Edges n) (d : bounded E) : Wiring (Fin n) (Fin n) where
  seam u v := ∃ h : E u.1 v.1=true, row E d u.1 ⟨v.1,h⟩=u.2 ∧ col E d v.1 ⟨u.1,h⟩=v.2
  pinLeft u := ∀ k, row E d u.1 k≠u.2
  pinRight v := ∀ k, col E d v.1 k≠v.2

theorem right_unique {E : Edges n} {d : bounded E} {u v z} (h : (compile E d).seam u v)
    (k : (compile E d).seam u z) : v=z := by
  rcases u with ⟨i,s⟩
  rcases v with ⟨j,t⟩
  rcases z with ⟨k',r⟩
  obtain ⟨a,ra,ca⟩ := h
  obtain ⟨b,rb,cb⟩ := k
  obtain rfl : j=k' := congrArg Subtype.val ((row E d i).injective (ra.trans rb.symm))
  exact Prod.ext rfl (ca.symm.trans cb)

theorem left_unique {E : Edges n} {d : bounded E} {u v z} (h : (compile E d).seam u v)
    (k : (compile E d).seam z v) : u=z := by
  rcases u with ⟨i,s⟩
  rcases v with ⟨j,t⟩
  rcases z with ⟨k',r⟩
  obtain ⟨a,ra,ca⟩ := h
  obtain ⟨b,rb,cb⟩ := k
  obtain rfl : i=k' := congrArg Subtype.val ((col E d j).injective (ca.trans cb.symm))
  exact Prod.ext rfl (ra.symm.trans rb)

private theorem one_iff (b : Site → Bool) : count b=1 ↔ ∃! t, b t=true := by
  simp [count,card_eq_one_iff_existsUnique]

private def one (s : Site) (t : Site) := decide (t=s)
private theorem one_count (s : Site) : count (one s)=1 := (one_iff _).mpr ⟨s,by simp [one],fun t h => of_decide_eq_true h⟩

abbrev Matching (E : Edges n) := {p : Perm (Fin n) // Supported E p}

private theorem inverse_live {E : Edges n} (p : Matching E) (i : Fin n) : E i (p.val.symm i)=true := by
  simpa only [apply_symm_apply] using p.property (p.val.symm i)

def encode (E : Edges n) (d : bounded E) (p : Matching E) : Bits (Fin n) (Fin n) :=
  (fun i => one (row E d i ⟨p.val.symm i,inverse_live p i⟩),
   fun j => one (col E d j ⟨p.val j,p.property j⟩))

theorem live_col (E : Edges n) (d : bounded E) (p : Matching E) (i j) (h : E i j=true) :
    (encode E d p).2 j (col E d j ⟨i,h⟩)=true ↔ i=p.val j := by
  simp [encode,one,Subtype.ext_iff]

private theorem live_row (E : Edges n) (d : bounded E) (p : Matching E) (i j) (h : E i j=true) :
    (encode E d p).1 i (row E d i ⟨j,h⟩)=true ↔ i=p.val j := by
  change decide (_=_)=true ↔ _
  rw [decide_eq_true_eq,EmbeddingLike.apply_eq_iff_eq,Subtype.ext_iff]
  exact p.val.eq_symm_apply.trans eq_comm

theorem admissible (E : Edges n) (d : bounded E) (p : Matching E) : Admits (compile E d) (encode E d p) := by
  refine ⟨fun _ => one_count _,fun _ => one_count _,?_,?_,?_⟩
  · rintro ⟨i,s⟩ ⟨j,t⟩ ⟨h,hs,ht⟩
    change row E d i ⟨j,h⟩=s at hs
    change col E d j ⟨i,h⟩=t at ht
    change (encode E d p).1 i s=(encode E d p).2 j t
    rw [←hs,←ht]
    exact Bool.eq_iff_iff.mpr ((live_row E d p i j h).trans (live_col E d p i j h).symm)
  · intro u pin
    exact decide_eq_false (Ne.symm (pin ⟨_,inverse_live p u.1⟩))
  · intro v pin
    exact decide_eq_false (Ne.symm (pin ⟨_,p.property v.1⟩))

private theorem occupied (p : Fin n → Bool) (emb : {j // p j=true} ↪ Site) (b : Site → Bool)
    (h : count b=1) (pin : ∀ s, (∀ k, emb k≠s) → b s=false) : ∃! k, b (emb k)=true := by
  obtain ⟨s,hit,uniq⟩ := (one_iff b).mp h
  have covered : ∃ k, emb k=s := by
    by_contra! missing
    simp [pin s missing] at hit
  obtain ⟨k,rfl⟩ := covered
  exact ⟨k,hit,fun k' hk => emb.injective (uniq _ hk)⟩

private theorem one_at {b : Site → Bool} (h : count b=1) {s : Site} (on : b s=true) : one s=b := by
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [one,decide_eq_true_eq]
  exact ⟨fun ht => ht ▸ on,fun ht => ((one_iff b).mp h).unique ht on⟩

theorem represented (E : Edges n) (d : bounded E) (b : Bits (Fin n) (Fin n)) (h : Admits (compile E d) b) :
    ∃ p : Matching E, encode E d p=b := by
  classical
  obtain ⟨ol,orr,links,pl,pr⟩ := h
  have selectedCol (j) := occupied (fun i => E i j) (col E d j) (b.2 j) (orr j) (fun s => pr (j,s))
  have selectedRow (i) := occupied (E i) (row E d i) (b.1 i) (ol i) (fun s => pl (i,s))
  let c (j) := (selectedCol j).exists.choose
  have hc (j) := (selectedCol j).exists.choose_spec
  let r (i) := (selectedRow i).exists.choose
  have hr (i) := (selectedRow i).exists.choose_spec
  have join (i j) (e : E i j=true) : b.1 i (row E d i ⟨j,e⟩)=b.2 j (col E d j ⟨i,e⟩) :=
    links (i,_) (j,_) ⟨e,rfl,rfl⟩
  have rc (j) : (r (c j).val).val=j := by
    have on := (join (c j).val j (c j).property).trans (hc j)
    exact congrArg Subtype.val ((selectedRow (c j).val).unique (hr _) on)
  have cr (i) : (c (r i).val).val=i := by
    have on := (join i (r i).val (r i).property).symm.trans (hr i)
    exact congrArg Subtype.val ((selectedCol (r i).val).unique (hc _) on)
  let p : Perm (Fin n) := ⟨fun j => (c j).val,fun i => (r i).val,rc,cr⟩
  exact ⟨⟨p,fun j => (c j).property⟩,Prod.ext (funext (fun i => one_at (ol i) (hr i)))
    (funext (fun j => one_at (orr j) (hc j)))⟩

def matchingSignals (E : Edges n) (d : bounded E) (p : Matching E) :
    {b : Bits (Fin n) (Fin n) // Admits (compile E d) b} := ⟨encode E d p,admissible E d p⟩

noncomputable def signalsEquiv (E : Edges n) (d : bounded E) :
    Matching E ≃ {b : Bits (Fin n) (Fin n) // Admits (compile E d) b} :=
  Equiv.ofBijective (matchingSignals E d) ⟨by
    intro p r eq
    apply Subtype.ext
    apply Equiv.ext
    intro j
    apply (live_col E d r _ _ (p.property j)).mp
    have same := congrArg (fun x => x.val.2 j (col E d j ⟨p.val j,p.property j⟩)) eq
    exact same ▸ (live_col E d p _ _ (p.property j)).mpr rfl,by
    intro b
    obtain ⟨p,h⟩ := represented E d b.val b.property
    exact ⟨p,Subtype.ext h⟩⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantMatchingWiring
