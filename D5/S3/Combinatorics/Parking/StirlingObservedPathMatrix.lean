/- GID: D5/S3/Combinatorics/Parking/StirlingObservedPathMatrix
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingObservedPathMatrix
   mirror-E: none(waiver:exact-finite-layer-flow)
   anchors: []
   utility: none
   digest: Literal Stirling parking observed paths, exact integral matrix fibres and indispensable signed move degree. -/
import D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
import D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport
import D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport
open scoped BigOperators

/-- A state is the finite preference count vector together with actual occupied
spots. The layer is attached to each edge rather than the state. -/
abbrev State := List ℕ × Finset ℕ

structure Edge where
  layer : ℕ
  src : State
  dst : State
  preference : Option ℕ
  readout : Option ℕ
  deriving DecidableEq

/-- The actual layer edge of a bounded preference word. -/
def wordEdge (n : ℕ) (w : List ℕ) (t : ℕ) : Edge :=
  ⟨t,PrefixState n w t,PrefixState n w (t+1),w[t]?,(dis w)[t]?⟩

private theorem bounded_pref {n : ℕ} {w : List ℕ} (hw : IsStirling n w)
    {x : ℕ} (hx : x∈w) : 1≤x ∧ x≤n := by
  have hc := List.count_pos_iff.mpr hx
  rw [hw.2.1] at hc
  by_contra hh
  simp [hh] at hc

/-- All words with the actual required ordered length and label bound, then
filtered by the actual Stirling predicate. -/
noncomputable def stirlingWords (n : ℕ) : Finset (List ℕ) := by
  classical
  exact ((Finset.univ : Finset (Fin (2*n) → Fin (n+1))).image
    (fun f => List.ofFn (fun t => (f t).val))).filter (IsStirling n)

/-- The finite enumeration is exactly all actual order-n Stirling words. -/
theorem stirlingWords_mem (n : ℕ) (w : List ℕ) :
    w∈stirlingWords n ↔ IsStirling n w := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro hw
    unfold stirlingWords
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨?f,Finset.mem_univ _,?_⟩,hw⟩
    · intro t
      let i : Fin w.length := ⟨t.val,by rw [hw.1]; exact t.isLt⟩
      exact ⟨w.get i,by
        have := bounded_pref hw (List.get_mem w i)
        omega⟩
    · apply List.ext_getElem?
      intro t
      by_cases ht : t<2*n
      · simp only [List.getElem?_ofFn,dif_pos ht]
        exact (List.getElem?_eq_some_iff.mpr ⟨by rwa [hw.1],rfl⟩).symm
      · have ht' : ¬ t<w.length := by simpa [hw.1] using ht
        simp [List.getElem?_ofFn,ht,ht']

/-- All literal edges of all actual order-n words, without conditioning on a
particular displacement vector. -/
noncomputable def allEdges (n : ℕ) : Finset Edge := by
  classical
  exact (stirlingWords n).biUnion (fun w => (Finset.range (2*n)).image (wordEdge n w))

/-- An edge belongs to the finite actual graph iff it occurs in an actual Stirling word. -/
theorem allEdges_mem (n : ℕ) (e : Edge) :
    e∈allEdges n ↔ ∃ w t, IsStirling n w ∧ t<2*n ∧ wordEdge n w t=e := by
  classical
  unfold allEdges
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_range,stirlingWords_mem]
  constructor
  · rintro ⟨w,hw,t,ht,he⟩
    exact ⟨w,t,hw,ht,he⟩
  · rintro ⟨w,t,hw,ht,he⟩
    exact ⟨w,hw,t,ht,he⟩

/-- The actual finite layered graph, not merely the union of two chosen paths. -/
noncomputable def actualGraph (n : ℕ) : LayeredGraph Edge State (Option ℕ) :=
  ⟨allEdges n,2*n,Edge.layer,Edge.src,Edge.dst,Edge.readout,by
    intro e he
    obtain ⟨w,t,hw,ht,rfl⟩ := (allEdges_mem n e).mp he
    exact ht⟩

def wordPath (n : ℕ) (w : List ℕ) (t : Fin (actualGraph n).layers) : Edge :=
  wordEdge n w t.val

def wordObservation (w : List ℕ) (t : ℕ) : Option ℕ := (dis w)[t]?

/-- Every actual Stirling word gives its literal accepted path for its readout. -/
theorem wordPath_accepted (n : ℕ) (w : List ℕ) (hw : IsStirling n w) :
    AcceptedPath (actualGraph n) (wordObservation w) (wordPath n w) := by
  constructor
  · intro t
    exact ⟨(allEdges_mem n _).mpr ⟨w,t.val,hw,t.isLt,rfl⟩,rfl,rfl⟩
  · intro t ht
    rfl

end D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix

namespace D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport

private theorem state_count_eq {n : ℕ} {u v : List ℕ} {t p : ℕ}
    (hp : p∈List.range' 1 n)
    (h : PrefixState n u t=PrefixState n v t) :
    (u.take t).count p=(v.take t).count p := by
  have he := congrArg Prod.fst h
  change (List.range' 1 n).map (fun p => (u.take t).count p) =
    (List.range' 1 n).map (fun p => (v.take t).count p) at he
  exact List.map_inj_left.mp he p hp

private theorem state_occ_eq {n : ℕ} {u v : List ℕ} {t : ℕ}
    (h : PrefixState n u t=PrefixState n v t) :
    ∀ s,s∈afterParking (u.take t) [] ↔ s∈afterParking (v.take t) [] := by
  have he := congrArg Prod.snd h
  change (afterParking (u.take t) []).toFinset=(afterParking (v.take t) []).toFinset at he
  intro s
  rw [← List.mem_toFinset,he,List.mem_toFinset]

private theorem after_append (u v occ : List ℕ) :
    afterParking (u++v) occ=afterParking v (afterParking u occ) := by
  induction u generalizing occ with
  | nil => rfl
  | cons p ps ih => simp [afterParking,ih]

/-- Prefix count/occupation state and current preference determine the exact
next state, independently of the history leading to it. -/
theorem state_next_eq {n : ℕ} {u v : List ℕ} {t : ℕ}
    (hu : t<u.length) (hv : t<v.length)
    (hs : PrefixState n u t=PrefixState n v t)
    (hp : u[t]=v[t]) :
    PrefixState n u (t+1)=PrefixState n v (t+1) := by
  unfold PrefixState
  rw [List.take_succ_eq_append_getElem hu,List.take_succ_eq_append_getElem hv]
  apply Prod.ext
  · apply List.map_congr_left
    intro a ha
    rw [List.count_append,List.count_append,state_count_eq ha hs,hp]
  · apply Finset.ext
    intro s
    simp only [List.mem_toFinset,after_append,afterParking]
    have he := firstFree_mem_congr (afterParking (u.take t) []) (afterParking (v.take t) [])
      u[t] (state_occ_eq hs)
    rw [he,hp]
    simp [state_occ_eq hs s]

private theorem dis_getElem (w : List ℕ) (t : ℕ) (ht : t<w.length) :
    (dis w)[t]?=some (firstFree (afterParking (w.take t) []) w[t]-w[t]) := by
  rw [← disAux_empty]
  have hs : w.take t++w.drop t=w := List.take_append_drop t w
  have he : disAux w [] =
      disAux (w.take t) [] ++ disAux (w.drop t) (afterParking (w.take t) []) := by
    rw [← disAux_append,hs]
  rw [he,List.getElem?_append,disAux_length,List.length_take,min_eq_left (by omega)]
  rw [ite_eq_right (by omega : ¬t<t)]
  simp only [Nat.sub_self,List.drop_eq_getElem_cons ht,disAux,List.getElem?_cons_zero]

/-- The current literal displacement is also determined by the same state
and current preference, rather than by the earlier history. -/
theorem state_dis_eq {n : ℕ} {u v : List ℕ} {t : ℕ}
    (hu : t<u.length) (hv : t<v.length)
    (hs : PrefixState n u t=PrefixState n v t) (hp : u[t]=v[t]) :
    (dis u)[t]?=(dis v)[t]? := by
  rw [dis_getElem u t hu,dis_getElem v t hv,
    firstFree_mem_congr _ _ _ (state_occ_eq hs),hp]

/-- The preference word read from an accepted path's chosen arc preferences. -/
noncomputable def pathWord (n : ℕ) (f : Fin (actualGraph n).layers → Edge) : List ℕ :=
  List.ofFn (fun t => (f t).preference.getD 0)

private theorem path_edge_witness {n : ℕ} {obs : ℕ → Option ℕ}
    {f : Fin (actualGraph n).layers → Edge}
    (hf : AcceptedPath (actualGraph n) obs f) (t : Fin (actualGraph n).layers) :
    ∃ w, IsStirling n w ∧ wordEdge n w t.val=f t := by
  obtain ⟨w,k,hw,hk,he⟩ := (allEdges_mem n _).mp (hf.1 t).1
  have hkt : k=t.val := (congrArg Edge.layer he).trans (hf.1 t).2.1
  subst k
  exact ⟨w,hw,he⟩

private theorem pathWord_length (n : ℕ) (f : Fin (actualGraph n).layers → Edge) :
    (pathWord n f).length=2*n := by simp [pathWord,actualGraph]

private theorem pathWord_get {n : ℕ} {obs : ℕ → Option ℕ}
    {f : Fin (actualGraph n).layers → Edge}
    (hf : AcceptedPath (actualGraph n) obs f) (t : Fin (actualGraph n).layers)
    {w : List ℕ} (hw : IsStirling n w) (he : wordEdge n w t.val=f t) :
    (pathWord n f)[t.val]?=w[t.val]? := by
  have ht : t.val<w.length := by rw [hw.1]; exact t.isLt
  have hPref := congrArg Edge.preference he
  change w[t.val]?=(f t).preference at hPref
  have hp : w[t.val]?=some w[t.val] := List.getElem?_eq_some_iff.mpr ⟨ht,rfl⟩
  unfold pathWord
  rw [List.getElem?_ofFn,dif_pos t.isLt,← hPref,hp]
  rfl

/-- Every layer's actual count/occupation state is reproduced by the stitched
preference word, for any accepted path in the full literal arc graph. -/
theorem pathWord_state {n : ℕ} {obs : ℕ → Option ℕ}
    {f : Fin (actualGraph n).layers → Edge}
    (hf : AcceptedPath (actualGraph n) obs f) :
    ∀ t : Fin (actualGraph n).layers,
      PrefixState n (pathWord n f) t.val=(f t).src := by
  intro t
  let k := t.val
  have ht : k<(actualGraph n).layers := t.isLt
  have hh : ∀ j (hj : j<(actualGraph n).layers),
      PrefixState n (pathWord n f) j=(f ⟨j,hj⟩).src := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨w,hw,he⟩ := path_edge_witness hf ⟨0,hj⟩
      rw [← he]
      simp [wordEdge,PrefixState]
    | succ j ih =>
      intro hj
      have hj' : j<(actualGraph n).layers := by omega
      let s : Fin (actualGraph n).layers := ⟨j,hj'⟩
      obtain ⟨w,hw,he⟩ := path_edge_witness hf s
      have hs : PrefixState n (pathWord n f) j=PrefixState n w j := by
        rw [ih hj',← he]
        rfl
      have hu : j<(pathWord n f).length := by rw [pathWord_length]; exact hj'
      have hv : j<w.length := by rw [hw.1]; exact hj'
      have hp' := pathWord_get hf s hw he
      have hp : (pathWord n f)[j]=w[j] := by
        have hl : (pathWord n f)[j]?=some (pathWord n f)[j] := List.getElem?_eq_some_iff.mpr ⟨hu,rfl⟩
        have hr : w[j]?=some w[j] := List.getElem?_eq_some_iff.mpr ⟨hv,rfl⟩
        change (pathWord n f)[j]?=w[j]? at hp'
        rw [hl,hr] at hp'
        exact Option.some.inj hp'
      calc
        PrefixState n (pathWord n f) (j+1)=PrefixState n w (j+1) := state_next_eq hu hv hs hp
        _=(f s).dst := by rw [← he]; rfl
        _=(f ⟨j+1,hj⟩).src := hf.2 s hj
  exact hh k ht

/-- Every accepted graph path has the literal readout of its stitched word. -/
theorem pathWord_readout {n : ℕ} {obs : ℕ → Option ℕ}
    {f : Fin (actualGraph n).layers → Edge}
    (hf : AcceptedPath (actualGraph n) obs f) :
    ∀ t : Fin (actualGraph n).layers,(dis (pathWord n f))[t.val]?=obs t.val := by
  intro t
  obtain ⟨w,hw,he⟩ := path_edge_witness hf t
  have hs := pathWord_state hf t
  rw [← he] at hs
  change PrefixState n (pathWord n f) t.val=PrefixState n w t.val at hs
  have hu : t.val<(pathWord n f).length := by rw [pathWord_length]; exact t.isLt
  have hv : t.val<w.length := by rw [hw.1]; exact t.isLt
  have hp' := pathWord_get hf t hw he
  have hp : (pathWord n f)[t.val]=w[t.val] := by
    rw [List.getElem?_eq_some_iff.mpr ⟨hu,rfl⟩,List.getElem?_eq_some_iff.mpr ⟨hv,rfl⟩] at hp'
    exact Option.some.inj hp'
  calc
    (dis (pathWord n f))[t.val]?=(dis w)[t.val]? := state_dis_eq hu hv hs hp
    _=(f t).readout := congrArg Edge.readout he
    _=obs t.val := (hf.1 t).2.2

/-- The stitched word regenerates every source state and actual chosen edge. -/
theorem pathWord_edge {n : ℕ} {obs : ℕ → Option ℕ}
    {f : Fin (actualGraph n).layers → Edge}
    (hf : AcceptedPath (actualGraph n) obs f) :
    wordPath n (pathWord n f)=f := by
  funext t
  obtain ⟨w,hw,he⟩ := path_edge_witness hf t
  have hs := pathWord_state hf t
  rw [← he] at hs
  change PrefixState n (pathWord n f) t.val=PrefixState n w t.val at hs
  have hu : t.val<(pathWord n f).length := by rw [pathWord_length]; exact t.isLt
  have hv : t.val<w.length := by rw [hw.1]; exact t.isLt
  have hp' := pathWord_get hf t hw he
  have hp : (pathWord n f)[t.val]=w[t.val] := by
    rw [List.getElem?_eq_some_iff.mpr ⟨hu,rfl⟩,List.getElem?_eq_some_iff.mpr ⟨hv,rfl⟩] at hp'
    exact Option.some.inj hp'
  rw [← he]
  unfold wordPath wordEdge
  rw [hs,state_next_eq hu hv hs hp,hp',state_dis_eq hu hv hs hp]

end D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix

namespace D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport

private theorem pathWord_bounded {n : ℕ} {obs : ℕ → Option ℕ}
    {f : Fin (actualGraph n).layers → Edge}
    (hf : AcceptedPath (actualGraph n) obs f) {p : ℕ} (hp : p∈pathWord n f) :
    1≤p ∧ p≤n := by
  obtain ⟨t,ht⟩ := List.mem_ofFn.mp hp
  obtain ⟨w,hw,he⟩ := path_edge_witness hf t
  have ht' : t.val<w.length := by rw [hw.1]; exact t.isLt
  have hPref := congrArg Edge.preference he
  change w[t.val]?=(f t).preference at hPref
  have hs : w[t.val]?=some w[t.val] := List.getElem?_eq_some_iff.mpr ⟨ht',rfl⟩
  rw [← hPref,hs] at ht
  change w[t.val]=p at ht
  rw [← ht]
  exact bounded_pref hw (List.getElem_mem _)

private theorem pathWord_count {n : ℕ} {obs : ℕ → Option ℕ}
    {f : Fin (actualGraph n).layers → Edge}
    (hf : AcceptedPath (actualGraph n) obs f) (p : ℕ) :
    (pathWord n f).count p=if 1≤p ∧ p≤n then 2 else 0 := by
  by_cases hp : 1≤p ∧ p≤n
  · have hn : 0<n := by omega
    let t : Fin (actualGraph n).layers := ⟨2*n-1,by change 2*n-1<2*n; omega⟩
    obtain ⟨w,hw,he⟩ := path_edge_witness hf t
    have hpath := congrFun (pathWord_edge hf) t
    have hs := congrArg Edge.dst (hpath.trans he.symm)
    change PrefixState n (pathWord n f) (t.val+1)=PrefixState n w (t.val+1) at hs
    have ht : t.val+1=2*n := by dsimp [t]; omega
    rw [ht] at hs
    have hm : p∈List.range' 1 n := List.mem_range'.mpr ⟨p-1,by omega,by omega⟩
    have hc := state_count_eq hm hs
    rw [List.take_of_length_le (by rw [pathWord_length]),List.take_of_length_le (by rw [hw.1])] at hc
    rw [hc,hw.2.1]
  · rw [ite_eq_right hp,List.count_eq_zero]
    exact fun h => hp (pathWord_bounded hf h)

private theorem sublist_head_split {a : ℕ} {l w : List ℕ}
    (h : (a::l).Sublist w) : ∃ pre tail,w=pre++a::tail ∧ l.Sublist tail := by
  induction w with
  | nil => have := h.length_le; simp at this
  | cons b bs ih =>
    rcases List.sublist_cons_iff.mp h with h|⟨r,he,hr⟩
    · obtain ⟨pre,tail,rfl,hs⟩ := ih h
      exact ⟨b::pre,tail,rfl,hs⟩
    · have hh := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := hh
      exact ⟨[],bs,rfl,hr⟩

/-- In a complete Stirling word, a label open across the next distinct
preference must be smaller than that preference. -/
theorem open_label_less (n : ℕ) (pre tail : List ℕ) (a b : ℕ)
    (hw : IsStirling n (pre++b::tail)) (ha : pre.count a=1) (hab : a≠b) : a<b := by
  have hpre : a∈pre := List.count_pos_iff.mp (by omega)
  have hb := bounded_pref hw (x:=a) (by simp [hpre])
  have hc := hw.2.1 a
  rw [ite_eq_left hb] at hc
  have htail : a∈tail := List.count_pos_iff.mp (by
    simp [List.count_append,ha,Ne.symm hab] at hc
    omega)
  have hsub := (List.singleton_sublist.mpr hpre).append
    ((List.singleton_sublist.mpr htail).cons_cons b)
  by_contra! h
  exact hw.2.2 a b h hsub

/-- At any actual word edge, a label whose prefix multiplicity is exactly one
and differs from the chosen preference is strictly smaller than it. -/
theorem wordEdge_open_less (n : ℕ) (w : List ℕ) (t a b : ℕ)
    (hw : IsStirling n w) (ht : t<w.length)
    (hpref : w[t]?=some b) (ha : (w.take t).count a=1) (hab : a≠b) :
    a<b := by
  have he : w[t]=b := by
    obtain ⟨h,hh⟩ := List.getElem?_eq_some_iff.mp hpref
    exact hh
  have hsplit : w=w.take t++b::w.drop (t+1) := by
    calc
      w=w.take t++w.drop t := (List.take_append_drop t w).symm
      _=_ := by rw [List.drop_eq_getElem_cons ht,he]
  apply open_label_less n (w.take t) (w.drop (t+1)) a b
  · rw [← hsplit]; exact hw
  · exact ha
  · exact hab

/-- Every accepted path in the full finite literal graph is an actual Stirling
word, not an accidental recombination of arcs. The prefix-count state enforces
the exact forbidden-subsequence condition at every step. -/
theorem pathWord_stirling {n : ℕ} {obs : ℕ → Option ℕ}
    {f : Fin (actualGraph n).layers → Edge}
    (hf : AcceptedPath (actualGraph n) obs f) :
    IsStirling n (pathWord n f) := by
  refine ⟨pathWord_length n f,pathWord_count hf,?_⟩
  intro a b hba hsub
  let w := pathWord n f
  change [a,b,a].Sublist w at hsub
  obtain ⟨pre,tail,h1,hsub'⟩ := sublist_head_split hsub
  obtain ⟨mid,rest,h2,hsub''⟩ := sublist_head_split hsub'
  have hrest : a∈rest := List.singleton_sublist.mp hsub''
  let preB := pre++a::mid
  have hs : w=preB++b::rest := by simp [preB,h1,h2,List.append_assoc]
  have hpreB : a∈preB := by simp [preB]
  have hpos := List.count_pos_iff.mpr hpreB
  have hpos' := List.count_pos_iff.mpr hrest
  have hbound := pathWord_bounded hf (p:=a) (by change a∈w; rw [hs]; simp [hrest])
  have hc := pathWord_count hf a
  rw [ite_eq_left hbound] at hc
  change w.count a=2 at hc
  rw [hs,List.count_append,List.count_cons] at hc
  have hab : a≠b := by
    intro he
    subst b
    simp at hc
    omega
  have hpreOne : preB.count a=1 := by
    simp [Ne.symm hab] at hc
    omega
  let t : Fin (actualGraph n).layers := ⟨preB.length,by
    change preB.length<2*n
    have hh := pathWord_length n f
    change w.length=2*n at hh
    rw [hs] at hh
    simp at hh
    omega⟩
  have htake : w.take t.val=preB := by
    change w.take preB.length=preB
    rw [hs,List.take_left]
  have hget : w[t.val]?=some b := by
    change w[preB.length]?=some b
    rw [hs,List.getElem?_append,ite_eq_right (by omega : ¬preB.length<preB.length)]
    simp
  obtain ⟨u,hu,he⟩ := path_edge_witness hf t
  have hstate := pathWord_state hf t
  rw [← he] at hstate
  change PrefixState n w t.val=PrefixState n u t.val at hstate
  have haR : a∈List.range' 1 n := List.mem_range'.mpr ⟨a-1,by omega,by omega⟩
  have hOne := state_count_eq haR hstate
  rw [htake,hpreOne] at hOne
  have hPref := pathWord_get hf t hu he
  change w[t.val]?=u[t.val]? at hPref
  rw [hget] at hPref
  have hlt : t.val<u.length := by rw [hu.1]; exact t.isLt
  exact (Nat.not_lt_of_ge hba)
    (wordEdge_open_less n u t.val a b hu hlt hPref.symm hOne.symm hab)

/-- Exact accepted paths in the full actual graph correspond to actual Stirling
words with the prescribed displacement observation. -/
theorem acceptedPath_iff_word (n : ℕ) (obs : ℕ → Option ℕ)
    (f : Fin (actualGraph n).layers → Edge) :
    AcceptedPath (actualGraph n) obs f ↔
      ∃ w, IsStirling n w ∧ (∀ t : Fin (actualGraph n).layers, (dis w)[t.val]?=obs t.val) ∧
        wordPath n w=f := by
  constructor
  · intro hf
    exact ⟨pathWord n f,pathWord_stirling hf,pathWord_readout hf,pathWord_edge hf⟩
  · rintro ⟨w,hw,hobs,rfl⟩
    have hp := wordPath_accepted n w hw
    exact ⟨fun t => ⟨(hp.1 t).1,(hp.1 t).2.1,hobs t⟩,hp.2⟩

end D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix

namespace D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum
open D5.S3.Combinatorics.Parking.StirlingOrbitSeed
open D5.S3.Combinatorics.Parking.StirlingForcedShell
open D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanArcSupport
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanInverse
open scoped BigOperators

/-- Literal word path as a nonnegative integer vector on the actual graph. -/
noncomputable def wordIndicator (n : ℕ) (w : List ℕ) : Edge → ℕ :=
  pathIndicator (actualGraph n) (wordPath n w)

def spanObservation (m : ℕ) (t : ℕ) : Option ℕ := (spanDis m)[t]?

/-- The genuine full actual graph nonnegative matrix fibre at the displayed
readout contains exactly the two literal unit path vectors. -/
theorem actual_matrix_fibre_exact (m : ℕ) (hm : 2≤m) (x : Edge → ℕ) :
    NonnegativeMatrixFiber (actualGraph (3*m)) (spanObservation m) x ↔
      x=wordIndicator (3*m) (wordA m) ∨ x=wordIndicator (3*m) (wordB m) := by
  rw [matrixFiber_iff_path]
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨w,hw,hobs,rfl⟩ := (acceptedPath_iff_word (3*m) (spanObservation m) f).mp hf
    have hdis : dis w=spanDis m := by
      apply List.ext_getElem?
      intro t
      by_cases ht : t<2*(3*m)
      · exact hobs ⟨t,ht⟩
      · have hwlen : (dis w).length=2*(3*m) := by rw [dis_length,hw.1]
        have hDlen : (spanDis m).length=2*(3*m) := by
          rw [← wordA_dis m hm,dis_length,(wordA_stirling m hm).1]
        have h1 : (dis w)[t]?=none := List.getElem?_eq_none (by omega)
        have h2 : (spanDis m)[t]?=none := List.getElem?_eq_none (by omega)
        rw [h1,h2]
    rcases (span_fibre_exact m hm w).mp ⟨hw,hdis⟩ with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · refine ⟨wordPath (3*m) (wordA m),?_,rfl⟩
      have hp := wordPath_accepted (3*m) (wordA m) (wordA_stirling m hm)
      exact ⟨fun t => ⟨(hp.1 t).1,(hp.1 t).2.1,by
        change (dis (wordA m))[t.val]?=(spanDis m)[t.val]?
        rw [wordA_dis m hm]⟩,hp.2⟩
    · refine ⟨wordPath (3*m) (wordB m),?_,rfl⟩
      have hp := wordPath_accepted (3*m) (wordB m) (wordB_stirling m hm)
      exact ⟨fun t => ⟨(hp.1 t).1,(hp.1 t).2.1,by
        change (dis (wordB m))[t.val]?=(spanDis m)[t.val]?
        rw [wordB_dis m hm]⟩,hp.2⟩

/-- The full actual-edge support of a literal word path. -/
def edgeSupport (n : ℕ) (w : List ℕ) : Finset Edge :=
  (Finset.range (2*n)).image (wordEdge n w)

private theorem support_on_graph (n : ℕ) (w : List ℕ) (hw : IsStirling n w) :
    edgeSupport n w⊆(actualGraph n).edges := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  exact (allEdges_mem n _).mpr ⟨w,t,hw,Finset.mem_range.mp ht,rfl⟩

private theorem indicator_support (n : ℕ) (w : List ℕ) (e : Edge) :
    wordIndicator n w e = if e∈edgeSupport n w then 1 else 0 := by
  unfold wordIndicator pathIndicator
  have he : e∈Finset.univ.image (wordPath n w) ↔ e∈edgeSupport n w := by
    simp only [edgeSupport,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_range]
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t.val,t.isLt,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
  simp [he]

private theorem edge_injective (n : ℕ) (w : List ℕ) : Function.Injective (wordEdge n w) :=
  fun _ _ h => congrArg Edge.layer h

private theorem early_edge_ne (m t : ℕ) (hm : 2≤m) (ht : t<4*m) :
    wordEdge (3*m) (wordA m) t≠wordEdge (3*m) (wordB m) t := by
  intro he
  have h := congrArg (fun e : Edge => (e.layer,e.src,e.preference,e.readout)) he
  exact early_arc_ne m t hm ht h

private theorem late_edge_eq (m t : ℕ) (hm : 2≤m) (ht : 4*m≤t) :
    wordEdge (3*m) (wordA m) t=wordEdge (3*m) (wordB m) t := by
  have h := late_arc_eq m t hm ht
  have hp := congrArg (fun e : Arc => e.2.2.1) h
  have hd := congrArg (fun e : Arc => e.2.2.2) h
  change (wordA m)[t]?=(wordB m)[t]? at hp
  change (dis (wordA m))[t]?=(dis (wordB m))[t]? at hd
  unfold wordEdge
  rw [late_state_eq m t ht,late_state_eq m (t+1) (by omega),hp,hd]

/-- Positive edge support of the actual matrix move is literally its first four-m arcs. -/
theorem actual_positive_support (m : ℕ) (hm : 2≤m) :
    edgeSupport (3*m) (wordA m) \ edgeSupport (3*m) (wordB m) =
      (Finset.range (4*m)).image (wordEdge (3*m) (wordA m)) := by
  ext e
  simp only [edgeSupport,Finset.mem_sdiff,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,?_,rfl⟩
    by_contra! h
    exact hn ⟨t,ht,(late_edge_eq m t hm h).symm⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,by omega,rfl⟩,?_⟩
    rintro ⟨s,hs,he⟩
    have he' : s=t := congrArg Edge.layer he
    subst s
    exact early_edge_ne m t hm ht he.symm

/-- Negative edge support is the other first four-m arcs. -/
theorem actual_negative_support (m : ℕ) (hm : 2≤m) :
    edgeSupport (3*m) (wordB m) \ edgeSupport (3*m) (wordA m) =
      (Finset.range (4*m)).image (wordEdge (3*m) (wordB m)) := by
  ext e
  simp only [edgeSupport,Finset.mem_sdiff,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,hn⟩
    refine ⟨t,?_,rfl⟩
    by_contra! h
    exact hn ⟨t,ht,late_edge_eq m t hm h⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨t,by omega,rfl⟩,?_⟩
    rintro ⟨s,hs,he⟩
    have he' : s=t := congrArg Edge.layer he
    subst s
    exact early_edge_ne m t hm ht he

/-- Signed difference of the two actual nonnegative integer path vectors. -/
noncomputable def spanMove (m : ℕ) (e : Edge) : ℤ :=
  (wordIndicator (3*m) (wordA m) e : ℤ) - (wordIndicator (3*m) (wordB m) e : ℤ)

/-- Positive and negative mass are measured in the finite actual graph's edge
variables (not in a hypothetical whole-word column space). -/
noncomputable def positiveDegree (n : ℕ) (z : Edge → ℤ) : ℕ :=
  ∑ e∈(actualGraph n).edges,(z e).toNat

noncomputable def negativeDegree (n : ℕ) (z : Edge → ℤ) : ℕ :=
  ∑ e∈(actualGraph n).edges,(-z e).toNat

private theorem positive_point (m : ℕ) (e : Edge) :
    (spanMove m e).toNat =
      if e∈edgeSupport (3*m) (wordA m) \ edgeSupport (3*m) (wordB m) then 1 else 0 := by
  unfold spanMove
  rw [indicator_support,indicator_support]
  simp only [Finset.mem_sdiff]
  split_ifs <;> simp_all

private theorem negative_point (m : ℕ) (e : Edge) :
    (-spanMove m e).toNat =
      if e∈edgeSupport (3*m) (wordB m) \ edgeSupport (3*m) (wordA m) then 1 else 0 := by
  unfold spanMove
  rw [indicator_support,indicator_support]
  simp only [Finset.mem_sdiff]
  split_ifs <;> simp_all

/-- The actual finite matrix move has exactly degree four-m on both sides. -/
theorem spanMove_degrees (m : ℕ) (hm : 2≤m) :
    positiveDegree (3*m) (spanMove m)=4*m ∧ negativeDegree (3*m) (spanMove m)=4*m := by
  constructor
  · unfold positiveDegree
    simp_rw [positive_point]
    rw [← Finset.sum_filter]
    have hf : (actualGraph (3*m)).edges.filter
        (fun e => e∈edgeSupport (3*m) (wordA m) \ edgeSupport (3*m) (wordB m)) =
        edgeSupport (3*m) (wordA m) \ edgeSupport (3*m) (wordB m) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_sdiff]
      constructor
      · rintro ⟨_,h⟩; exact h
      · intro h
        exact ⟨support_on_graph _ _ (wordA_stirling m hm) h.1,h⟩
    rw [hf,Finset.sum_const,actual_positive_support m hm,
      Finset.card_image_of_injective _ (edge_injective _ _),Finset.card_range]
    simp
  · unfold negativeDegree
    simp_rw [negative_point]
    rw [← Finset.sum_filter]
    have hf : (actualGraph (3*m)).edges.filter
        (fun e => e∈edgeSupport (3*m) (wordB m) \ edgeSupport (3*m) (wordA m)) =
        edgeSupport (3*m) (wordB m) \ edgeSupport (3*m) (wordA m) := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_sdiff]
      constructor
      · rintro ⟨_,h⟩; exact h
      · intro h
        exact ⟨support_on_graph _ _ (wordB_stirling m hm) h.1,h⟩
    rw [hf,Finset.sum_const,actual_negative_support m hm,
      Finset.card_image_of_injective _ (edge_injective _ _),Finset.card_range]
    simp

end D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix

namespace D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
open scoped BigOperators

/-- A permitted lattice move, in either orientation, between actual integral
points of the specified nonnegative matrix fibre. -/
def MarkovStep (m : ℕ) (moves : Set (Edge → ℤ)) (x y : Edge → ℕ) : Prop :=
  NonnegativeMatrixFiber (actualGraph (3*m)) (spanObservation m) x ∧
  NonnegativeMatrixFiber (actualGraph (3*m)) (spanObservation m) y ∧
  ((fun e => (x e : ℤ)-(y e : ℤ))∈moves ∨
    (fun e => (y e : ℤ)-(x e : ℤ))∈moves)

private theorem indicators_ne (m : ℕ) (hm : 2≤m) :
    wordIndicator (3*m) (wordA m)≠wordIndicator (3*m) (wordB m) := by
  intro he
  have hz : spanMove m=fun _ => 0 := by
    funext e
    simp [spanMove,he]
  have hh := (spanMove_degrees m hm).1
  rw [hz] at hh
  simp [positiveDegree] at hh
  omega

/-- Any move set connecting the actual nonnegative integral matrix fibre must
contain the exact signed arc move or its negative. This is indispensability
for lattice Markov moves, not merely for local word rewrites. -/
theorem indispensable_actual_move (m : ℕ) (hm : 2≤m) (moves : Set (Edge → ℤ))
    (h : Relation.ReflTransGen (MarkovStep m moves)
      (wordIndicator (3*m) (wordA m)) (wordIndicator (3*m) (wordB m))) :
    spanMove m∈moves ∨ (fun e => -spanMove m e)∈moves := by
  by_contra! hn
  have hrigid {x y : Edge → ℕ} (hxy : MarkovStep m moves x y) : x=y := by
    obtain ⟨hx,hy,hmove⟩ := hxy
    rcases (actual_matrix_fibre_exact m hm x).mp hx with rfl|rfl <;>
      rcases (actual_matrix_fibre_exact m hm y).mp hy with rfl|rfl
    · rfl
    · rcases hmove with hmove|hmove
      · exact False.elim (hn.1 hmove)
      · apply False.elim
        apply hn.2
        convert hmove using 1
        funext e
        simp [spanMove]
    · rcases hmove with hmove|hmove
      · apply False.elim
        apply hn.2
        convert hmove using 1
        funext e
        simp [spanMove]
      · exact False.elim (hn.1 hmove)
    · rfl
  have hsame : ∀ {x y : Edge→ℕ}, Relation.ReflTransGen (MarkovStep m moves) x y → x=y := by
    intro x y hp
    induction hp with
    | refl => rfl
    | tail _ hxy ih => exact ih.trans (hrigid hxy)
  exact indicators_ne m hm (hsame h)

/-- Consequently every connecting lattice move set contains a move of positive
and negative mass four-m on the actual finite matrix's columns. -/
theorem indispensable_degree (m : ℕ) (hm : 2≤m) (moves : Set (Edge→ℤ))
    (h : Relation.ReflTransGen (MarkovStep m moves)
      (wordIndicator (3*m) (wordA m)) (wordIndicator (3*m) (wordB m))) :
    ∃ z∈moves, positiveDegree (3*m) z=4*m ∧ negativeDegree (3*m) z=4*m := by
  obtain ⟨hp,hn⟩ := spanMove_degrees m hm
  rcases indispensable_actual_move m hm moves h with hz|hz
  · exact ⟨spanMove m,hz,hp,hn⟩
  · refine ⟨fun e => -spanMove m e,hz,hn,?_⟩
    simpa [negativeDegree,positiveDegree] using hp

end D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
