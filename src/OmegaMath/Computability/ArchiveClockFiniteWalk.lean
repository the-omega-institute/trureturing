module
prelude
public import OmegaMath.Computability.ArchiveClockWeightedWalk
public import OmegaMath.Computability.ArchiveClockSearch
public import OmegaMath.Arithmetic.Euclidean.Division

/-! Omega original.

A finite witness bound for signed replay discrepancies. The finite cover
lists reachable ordered state pairs. Zero-weight returns are removable.
-/

@[expose] public section

namespace Omega.Computability
open Omega

universe u v w
variable {X : Type u} {V : Type v}
private def Walk (E : X → X → Prop) (s t : X) : Prop :=
  ∀ P : X → Prop, P s → (∀ {x y}, P x → E x y → P y) → P t
private theorem stay {E : X → X → Prop} {s : X} : Walk E s s := fun _ h _ => h
private theorem extend {E : X → X → Prop} {s x y} (w : Walk E s x) (e : E x y) :
    Walk E s y := fun P h f => f (w P h f) e

variable (key : X → V)
private def OnPath (v : V) (xs : List X) : Prop :=
  List.rec False (fun x _ rest => Or (Eq v (key x)) rest) xs
private def Fresh (y : X) (xs : List X) := Not (OnPath key (key y) xs)
private def Simple (E : X → X → Prop) (s : X) (vs : List X) : X → Prop :=
  List.rec (motive := fun _ => X → Prop) (Eq s)
    (fun x xs prev y => And (prev x) (And (E x y) (Fresh key y (.cons x xs)))) vs

private abbrev InPool (v : V) (xs : List V) := OnPath (fun w => w) v xs
private def Cut (v : V) (xs : List V) := Exists (fun ys : List V => And (Eq xs.length ys.length.succ)
  (∀ w, InPool w xs → Or (Eq w v) (InPool w ys)))
private theorem remove (v : V) (xs : List V) (h : InPool v xs) : Cut v xs :=
  List.rec (motive := fun xs => InPool v xs → Cut v xs) (fun no => False.elim no)
    (fun a rest ih hit => hit.elim
      (fun eq => Exists.intro rest (And.intro rfl (fun _ occurs =>
        occurs.elim (fun same => Or.inl (same.trans eq.symm)) Or.inr)))
      (fun tail => (ih tail).elim (fun ys cut => Exists.intro (.cons a ys)
        (And.intro (congrArg Nat.succ cut.left) (fun w occurs =>
          occurs.elim (fun here => Or.inr (Or.inl here))
            (fun inRest => (cut.right w inRest).elim Or.inl (fun remaining => Or.inr (Or.inr remaining)))))))) xs h

variable {S : Type u} {A : Type v} {O : Type w}
variable (step : S → A → Option (PProd S O)) (cost : S → A → Int)
private abbrev Pair (S : Type u) := PProd S S
private abbrev Cfg (S : Type u) := PProd (Pair S) Int
private noncomputable abbrev proj {S : Type u} (x : Cfg S) := x.fst
private def Edge (x y : Cfg S) : Prop := Exists (fun a => Exists (fun r =>
  And (Eq (step x.fst.fst a) (.some ⟨y.fst.fst, r⟩))
    (And (Eq (step x.fst.snd a) (.some ⟨y.fst.snd, r⟩))
      (Eq y.snd (x.snd.add ((cost x.fst.fst a).sub (cost x.fst.snd a)))))))
private theorem orderedPairBound (edgeRel : Cfg S → Cfg S → Prop) (initial : PProd S S) {t : Cfg S}
    (cmp : ∀ u v : Pair S, Or (Eq u v) (Not (Eq u v)))
    (zero : ∀ {x y}, Walk edgeRel ⟨initial, Int.zero⟩ x →
      Walk edgeRel x y → Eq (proj y) (proj x) → Eq x.snd y.snd)
    (pool : List (Pair S)) (cover : ∀ {x}, Walk edgeRel ⟨initial, Int.zero⟩ x → InPool (proj x) pool)
    (path : Walk edgeRel ⟨initial, Int.zero⟩ t) :
    Exists (fun vs => And (Simple proj edgeRel ⟨initial, Int.zero⟩ vs t)
      (Nat.lt vs.length pool.length)) :=
  let origin : Cfg S := ⟨initial, Int.zero⟩
  let result := fun y => Exists (fun vs => Simple proj edgeRel origin vs y)
  have base : Simple proj edgeRel origin .nil origin := rfl
  let covered := fun (xs : List (Cfg S)) => ∀ v, OnPath proj v xs → InPool v pool
  let Tracked := fun x vs => And (Walk edgeRel origin x) (covered (.cons x vs))
  have track (vs : List (Cfg S)) : ∀ x, Simple proj edgeRel origin vs x → Tracked x vs :=
    let add {x xs} (w : Walk edgeRel origin x) (tail : covered xs) : Tracked x xs := And.intro w
      (fun _ hit => hit.elim (fun eq => Eq.subst (motive := fun v => InPool v pool) eq.symm (cover w)) (tail _))
    List.rec (motive := fun xs => ∀ x, Simple proj edgeRel origin xs x → Tracked x xs)
      (fun _ p => add (Eq.subst (motive := Walk edgeRel origin) p stay) (fun _ no => False.elim no))
      (fun x _ ih _ p => let earlier := ih x p.left
                         add (extend earlier.left p.right.left) earlier.right) vs
  let finish {x y vs} (p : Simple proj edgeRel origin vs x) (tail : Walk edgeRel x y)
      (repeatKey : Eq (proj y) (proj x)) : result y :=
    Exists.intro vs (Eq.subst (motive := Simple proj edgeRel origin vs)
      (Eq.map₂ PProd.mk repeatKey.symm (zero (track vs x p).left tail repeatKey)) p)
  let Seek := fun (vs : List (Cfg S)) => ∀ x, Simple proj edgeRel origin vs x → ∀ y,
    (∀ {b}, Walk edgeRel b x → Walk edgeRel b y) → Or (Fresh proj y (.cons x vs)) (result y)
  have seek (vs : List (Cfg S)) : Seek vs :=
    List.rec (motive := Seek)
      (fun x p y ext => (cmp (proj y) (proj x)).elim
        (fun h => .inr (finish p (ext stay) h))
        (fun h => .inl (fun hit => hit.elim h (fun f => f))))
      (fun prev _ ih x p y ext => (cmp (proj y) (proj x)).elim
        (fun h => .inr (finish p (ext stay) h))
        (fun h => (ih prev p.left y (fun q => ext (extend q p.right.left))).elim
          (fun rest => .inl (fun hit => hit.elim h rest)) .inr)) vs
  have bounded (vs : List (Cfg S)) : ∀ y, Simple proj edgeRel origin vs y → ∀ ps : List (Pair S),
      (∀ v, OnPath proj v (.cons y vs) → InPool v ps) → Nat.lt vs.length ps.length :=
    let B := fun xs : List (Cfg S) => ∀ y, Simple proj edgeRel origin xs y → ∀ ps : List (Pair S),
      (∀ v, OnPath proj v (.cons y xs) → InPool v ps) → Nat.lt xs.length ps.length
    List.rec (motive := B)
      (fun y _ ps all => (remove (proj y) ps (all _ (.inl rfl))).elim (fun rest cut =>
        Eq.subst (motive := Nat.lt Nat.zero) cut.left.symm (Nat.succ_le_succ (Nat.zero_le rest.length))))
      (fun prev xs ih y p ps all => (remove (proj y) ps (all _ (.inl rfl))).elim (fun rest cut =>
        have smaller := ih prev p.left rest (fun v hit => (cut.right v (all v (.inr hit))).elim
          (fun eq => False.elim (p.right.right (Eq.subst (motive := fun u => OnPath proj u (.cons prev xs)) eq hit)))
          (fun remains => remains))
        Eq.subst (motive := Nat.lt (List.cons prev xs).length) cut.left.symm
          (Nat.succ_le_succ smaller))) vs
  have simple := path result (Exists.intro .nil base) (fun {x y} ih edge =>
      ih.elim (fun vs p => (seek vs x p y (fun q => extend q edge)).elim
        (fun fresh => Exists.intro (.cons x vs) (And.intro p (And.intro edge fresh)))
        (fun found => found)))
  simple.elim (fun vs p => Exists.intro vs (And.intro p (bounded vs t p pool (track vs t p).right)))

variable {S : Type u} {A : Type v} {R : Type w}
variable (step : S → A → Option (PProd S R)) (cost : S → A → Int)

private theorem empty_weighted (pair : Pair S) : archiveWeightedWalk step cost .nil pair pair Int.zero :=
  Exists.intro Int.zero (Exists.intro Int.zero
    (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl) (Int.sub_self Int.zero))))

private theorem length_append_entry (record : List (PProd A R)) (entry : PProd A R) :
    Eq (record.append (.cons entry .nil)).length record.length.succ :=
  List.rec (motive := fun xs => Eq (xs.append (.cons entry .nil)).length xs.length.succ)
    rfl (fun _ _ ih => congrArg Nat.succ ih) record

private def EdgeArchive (x y : Cfg S) (entry : PProd A R) (gap : Int) : Prop :=
  And (archiveWeightedWalk step cost (.cons entry .nil) x.fst y.fst gap) (Eq y.snd (x.snd.add gap))

private theorem edge_archive {x y : Cfg S} (edge : Edge step cost x y) :
    Exists (fun entry => Exists (fun gap => EdgeArchive step cost x y entry gap)) :=
  edge.elim fun action rest => rest.elim fun reading lines =>
    let gap := (cost x.fst.fst action).sub (cost x.fst.snd action)
    let left := archiveEnds_single step cost x.fst.fst y.fst.fst action reading lines.left
    let right := archiveEnds_single step cost x.fst.snd y.fst.snd action reading lines.right.left
    Exists.intro ⟨action, reading⟩ (Exists.intro gap
      (And.intro (Exists.intro _ (Exists.intro _ (And.intro left (And.intro right rfl)))) lines.right.right))

private def Realized (x y : Cfg S) (record : List (PProd A R)) (gap : Int) : Prop :=
  And (archiveWeightedWalk step cost record x.fst y.fst gap) (Eq y.snd (x.snd.add gap))

private theorem realized_empty (x : Cfg S) : Realized step cost x x .nil Int.zero :=
  And.intro (empty_weighted step cost x.fst) (Int.add_zero x.snd).symm

private theorem extend_realization {x y z : Cfg S} {record : List (PProd A R)} {entry : PProd A R}
    {g h : Int} (front : Realized step cost x y record g) (last : EdgeArchive step cost y z entry h) :
    Realized step cost x z (record.append (.cons entry .nil)) (g.add h) :=
  And.intro (append_weighted_archive_walk step cost front.left last.left)
    (last.right.trans ((congrArg (fun total : Int => total.add h) front.right).trans (Int.add_assoc x.snd g h)))

private theorem graph_has_archive {x y : Cfg S} (walk : Walk (Edge step cost) x y) :
    Exists (fun record => Exists (fun gap => Realized step cost x y record gap)) :=
  walk (fun endpoint => Exists (fun record => Exists (fun gap => Realized step cost x endpoint record gap)))
    (Exists.intro .nil (Exists.intro Int.zero (realized_empty step cost x)))
    (fun earlier edge => earlier.elim fun record rest => rest.elim fun g front =>
      (edge_archive step cost edge).elim fun entry remaining => remaining.elim fun h last =>
      Exists.intro (record.append (.cons entry .nil)) (Exists.intro (g.add h)
        (extend_realization step cost front last)))

private theorem simple_has_archive {edgeRel : Cfg S → Cfg S → Prop}
    (underlying : ∀ {x y}, edgeRel x y → Edge step cost x y) {x y : Cfg S} (path : List (Cfg S))
    (simple : Simple proj edgeRel x path y) :
    Exists (fun record => Exists (fun gap =>
      And (Eq (List.length record) path.length) (Realized step cost x y record gap))) :=
  List.rec (motive := fun p => ∀ y, Simple proj edgeRel x p y →
    Exists (fun record => Exists (fun gap =>
      And (Eq (List.length record) p.length) (Realized step cost x y record gap))))
    (fun _ equal => Exists.intro .nil (Exists.intro Int.zero (And.intro rfl
      (Eq.subst (motive := fun z => Realized step cost x z .nil Int.zero) equal (realized_empty step cost x)))))
    (fun prev _ ih _ s => (ih prev s.left).elim fun record rest => rest.elim fun g front =>
      (edge_archive step cost (underlying s.right.left)).elim fun entry remaining => remaining.elim fun h last =>
      have len := (length_append_entry record entry).trans (congrArg Nat.succ front.left)
      Exists.intro (record.append (.cons entry .nil)) (Exists.intro (g.add h)
        (And.intro len (extend_realization step cost front.right last)))) path y simple

private theorem singleton_replay (entry : PProd A R) (origin finish : S) (total : Int)
    (replay : archiveEnds step cost (.cons entry .nil) origin finish total) :
    And (Eq (step origin entry.fst) (.some ⟨finish, entry.snd⟩)) (Eq total (cost origin entry.fst)) :=
  replay.elim fun _ seen => seen.right.right.elim fun _ tail =>
    have terminal := Eq.map₂ PProd.mk tail.left.left seen.right.left
    And.intro (seen.left.trans (congrArg Option.some terminal))
      (tail.right.trans ((congrArg (cost origin entry.fst).add tail.left.right).trans (Int.add_zero _)))

private theorem singleton_edge {entry : PProd A R} {origin finish : Pair S} {gap : Int}
    (recorded : archiveWeightedWalk step cost (.cons entry .nil) origin finish gap) (offset : Int) :
    Edge step cost ⟨origin, offset⟩ ⟨finish, offset.add gap⟩ :=
  recorded.elim fun left rest => rest.elim fun right witnesses =>
    let l := singleton_replay step cost entry origin.fst finish.fst left witnesses.left
    let r := singleton_replay step cost entry origin.snd finish.snd right witnesses.right.left
    have discrepancy := witnesses.right.right.symm.trans (Eq.map₂ Int.sub l.right r.right)
    Exists.intro entry.fst (Exists.intro entry.snd
      (And.intro l.left (And.intro r.left (congrArg offset.add discrepancy))))

private theorem empty_endpoints {start finish : Pair S} {gap : Int}
    (recorded : archiveWeightedWalk step cost .nil start finish gap) : And (Eq start finish) (Eq gap Int.zero) :=
  recorded.elim fun _ rest => rest.elim fun _ witnesses =>
    And.intro (Eq.map₂ PProd.mk witnesses.left.left witnesses.right.left.left)
      (witnesses.right.right.symm.trans ((Eq.map₂ Int.sub witnesses.left.right witnesses.right.left.right).trans
        (Int.sub_self Int.zero)))

private theorem archive_has_graph (record : List (PProd A R)) {start finish : Pair S} {gap : Int}
    (recorded : archiveWeightedWalk step cost record start finish gap) (offset : Int) :
    Walk (Edge step cost) ⟨start, offset⟩ ⟨finish, offset.add gap⟩ :=
  List.rec (motive := fun record => ∀ start finish gap, archiveWeightedWalk step cost record start finish gap →
      ∀ offset, Walk (Edge step cost) ⟨start, offset⟩ ⟨finish, offset.add gap⟩)
    (fun x y d empty offset =>
      let eq := empty_endpoints step cost empty
      have terminal : Eq (PProd.mk x offset) (PProd.mk y (offset.add d)) :=
        Eq.map₂ PProd.mk eq.left (((congrArg offset.add eq.right).trans (Int.add_zero _)).symm)
      Eq.subst (motive := Walk (Edge step cost) ⟨x, offset⟩) terminal stay)
    (fun entry _ ih x y d entire offset =>
      (split_weighted_archive_walk step cost (front := .cons entry .nil) entire).elim fun mid costs =>
        costs.elim fun h rest => rest.elim fun t parts =>
        let one := singleton_edge step cost parts.left offset
        let tail := ih mid y t parts.right.left (offset.add h)
        have total : Eq ((offset.add h).add t) (offset.add d) :=
          (Int.add_assoc offset h t).trans (congrArg offset.add parts.right.right.symm)
        have combined := fun P base advance => tail P (advance base one) advance
        Eq.subst (motive := fun v => Walk (Edge step cost) ⟨x, offset⟩ ⟨y, v⟩) total combined)
    record start finish gap recorded offset

private theorem indexed_in_pool (pool : List (PProd S S)) (pair : PProd S S) (index : Nat)
    (found : Eq (archiveStartAt pool index) (.some pair)) : InPool pair pool :=
  List.rec (motive := fun pool => ∀ i, Eq (archiveStartAt pool i) (.some pair) → InPool pair pool)
    (fun _ impossible => False.elim (Eq.subst (motive := fun value : Option (PProd S S) =>
      Option.casesOn (motive := fun _ => Prop) value True (fun _ => False)) impossible True.intro))
    (fun head entries tail i =>
      Nat.rec (motive := fun n => Eq (archiveStartAt (.cons head entries) n) (.some pair) → InPool pair (.cons head entries))
        (fun eq => Or.inl (congrArg (fun o : Option (PProd S S) => o.getD head) eq.symm))
        (fun _ _ eq => Or.inr (tail _ eq)) i) pool index found

/-- A finite list covering the reachable ordered pairs gives a finite horizon
    for signed replay discrepancies when every reachable return has weight zero. -/
theorem archive_discrepancy_has_short_witness (start : PProd S S)
    (compare : ∀ x y : PProd S S, Or (Eq x y) (Not (Eq x y))) (pool : List (PProd S S))
    (covers : ∀ {record finish weight}, archiveWeightedWalk step cost record start finish weight →
      Exists (fun i => Eq (archiveStartAt pool i) (.some finish)))
    (zero : ∀ {initial segment atPair offset weight},
      archiveWeightedWalk step cost initial start atPair offset →
      archiveWeightedWalk step cost segment atPair atPair weight → Eq weight Int.zero)
    {record finish weight} (walk : archiveWeightedWalk step cost record start finish weight) :
    Exists (fun short => And (Nat.lt (List.length short) pool.length)
      (archiveWeightedWalk step cost short start finish weight)) :=
  let root := PProd.mk start Int.zero
  let dest := PProd.mk finish weight
  have graph : Walk (Edge step cost) root dest :=
    Eq.subst (motive := fun d => Walk (Edge step cost) root ⟨finish, d⟩)
      (Int.zero_add weight) (archive_has_graph step cost record walk Int.zero)
  have reachable : ∀ {x}, Walk (Edge step cost) root x → InPool (proj x) pool :=
    fun reaches => (graph_has_archive step cost reaches).elim fun _ tail => tail.elim fun _ run =>
      (covers run.left).elim fun i found => indexed_in_pool pool _ i found
  have closes : ∀ {x y}, Walk (Edge step cost) root x → Walk (Edge step cost) x y →
      Eq (proj y) (proj x) → Eq x.snd y.snd :=
    fun reaches returns eq =>
      (graph_has_archive step cost reaches).elim fun _ rest => rest.elim fun _ prefixRun =>
      (graph_has_archive step cost returns).elim fun segment rest => rest.elim fun gap segmentRun =>
      have loop := Eq.subst (motive := fun p => archiveWeightedWalk step cost segment _ p gap)
        eq segmentRun.left
      have gapZero := zero prefixRun.left loop
      ((segmentRun.right.trans (congrArg _ gapZero)).trans (Int.add_zero _)).symm
  (orderedPairBound (Edge step cost) start compare closes pool reachable graph).elim fun path certificate =>
    (simple_has_archive step cost (fun h => h) path certificate.left).elim fun short rest => rest.elim fun gap realized =>
    have len := Eq.subst (motive := fun n => Nat.lt n pool.length) realized.left.symm certificate.right
    have exactGap := (realized.right.right.trans (Int.zero_add gap)).symm
    let valid := Eq.subst (motive := archiveWeightedWalk step cost short start finish) exactGap realized.right.left
    Exists.intro short (And.intro len valid)


/-- A fixed pair of starts admits the prescribed replay gap bound precisely
    when returns weigh zero and the bound holds on the finite horizon. -/
theorem archive_replay_gap_bound_iff_closed_zero_and_short (sameReading : R → R → Bool)
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y)) (start : PProd S S) (limit : Int)
    (compare : ∀ x y : PProd S S, Or (Eq x y) (Not (Eq x y))) (pool : List (PProd S S))
    (covers : ∀ {record finish weight}, archiveWeightedWalk step cost record start finish weight →
      Exists (fun i => Eq (archiveStartAt pool i) (.some finish))) :
    let within (record : List (PProd A R)) := ∀ left right,
      Eq (replayArchiveClock step cost sameReading record start.fst) (Option.some left) →
      Eq (replayArchiveClock step cost sameReading record start.snd) (Option.some right) →
      And ((left.sub right).le limit) ((right.sub left).le limit)
    Iff (∀ record, within record)
      (And (∀ {initial segment atPair offset weight},
        archiveWeightedWalk step cost initial start atPair offset →
        archiveWeightedWalk step cost segment atPair atPair weight → Eq weight Int.zero)
        (∀ record, Nat.lt (List.length record) pool.length → within record)) :=
  Iff.intro
    (fun bounds => And.intro
      (fun reaches closed => bounded_replays_force_closed_archive_zero step cost sameReading correct
        reaches closed limit bounds)
      (fun record _ => bounds record))
    (fun evidence record left right runL runR =>
      let run := matching_replays_form_weighted_walk step cost sameReading correct record
        start.fst start.snd left right runL runR
      run.elim fun _ path =>
        (archive_discrepancy_has_short_witness step cost start compare pool covers evidence.left path).elim
          fun shorter found =>
        (weighted_walk_has_matching_replays step cost sameReading correct found.right).elim fun lo rest =>
          rest.elim fun hi compatible =>
        have fits := evidence.right shorter found.left lo hi compatible.left compatible.right.left
        have gap := compatible.right.right
        have opposite := (Int.neg_sub lo hi).symm.trans
          ((congrArg Int.neg gap).trans (Int.neg_sub left right))
        And.intro (Eq.subst (motive := fun d : Int => d.le limit) gap fits.left)
          (Eq.subst (motive := fun d : Int => d.le limit) opposite fits.right))


private def Diagonal (pair : Pair S) : Prop := Eq pair.fst pair.snd

private def StopsAt (terminal : Pair S) (x y : Cfg S) : Prop :=
  And (Edge step cost x y) (And (Not (Diagonal x.fst)) (Diagonal y.fst → Eq y.fst terminal))

private theorem archive_stops_at_first_diagonal (record : List (PProd A R))
    (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y))) {start finish : Pair S} {gap : Int}
    (recorded : archiveWeightedWalk step cost record start finish gap) (offset : Int) :
    Exists (fun terminal => And (Diagonal start → Eq start terminal)
      (Walk (StopsAt step cost terminal) ⟨start, offset⟩ ⟨terminal, offset.add gap⟩)) :=
  let shorten start gap offset := Exists (fun terminal => And (Diagonal start → Eq start terminal)
    (Walk (StopsAt step cost terminal) ⟨start, offset⟩ ⟨terminal, offset.add gap⟩))
  have halt (start : Pair S) (gap offset : Int) (noDifference : Eq gap Int.zero) : shorten start gap offset :=
    have charges := ((congrArg offset.add noDifference).trans (Int.add_zero offset)).symm
    have stopped := Eq.subst (motive := fun d => Walk (StopsAt step cost start) ⟨start, offset⟩ ⟨start, d⟩)
      charges stay
    Exists.intro start (And.intro (fun _ => rfl) stopped)
  List.rec (motive := fun xs => ∀ start finish gap, archiveWeightedWalk step cost xs start finish gap →
    ∀ offset, shorten start gap offset)
    (fun start _ gap walk offset => halt start gap offset (empty_endpoints step cost walk).right)
    (fun entry _ ih start finish gap walk offset => (compare start.fst start.snd).elim
      (fun same => halt start gap offset (archive_weighted_walk_from_same_state step cost same walk).right)
      (fun distinct => (split_weighted_archive_walk step cost (front := .cons entry .nil) walk).elim
        fun mid weights => weights.elim fun h rest => rest.elim fun t pieces =>
        (ih mid finish t pieces.right.left (offset.add h)).elim fun terminal clipped =>
        have one := And.intro (singleton_edge step cost pieces.left offset) (And.intro distinct clipped.left)
        have charges := (Int.add_assoc offset h t).trans (congrArg offset.add pieces.right.right.symm)
        have path := fun P base advance => clipped.right P (advance base one) advance
        Exists.intro terminal (And.intro (fun merged => False.elim (distinct merged))
          (Eq.subst (motive := fun d => Walk (StopsAt step cost terminal) ⟨start, offset⟩ ⟨terminal, d⟩)
            charges path)))) record start finish gap recorded offset

private theorem forget_stops_at {terminal : Pair S} {x y : Cfg S}
    (path : Walk (StopsAt step cost terminal) x y) : Walk (Edge step cost) x y :=
  fun P starts advance => path P starts (fun earlier edge => advance earlier edge.left)

/-- It suffices to count distinct reachable ordered pairs whose coordinates
    differ. Once the executions meet, the remaining archive adds zero gap. -/
theorem archive_discrepancy_has_off_diagonal_witness (start : PProd S S)
    (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y))) (pool : List (PProd S S))
    (covers : ∀ {record finish weight}, Not (Eq finish.fst finish.snd) →
      archiveWeightedWalk step cost record start finish weight →
      Exists (fun i => Eq (archiveStartAt pool i) (.some finish)))
    (zero : ∀ {initial segment atPair offset weight},
      archiveWeightedWalk step cost initial start atPair offset →
      archiveWeightedWalk step cost segment atPair atPair weight → Eq weight Int.zero)
    {record finish weight} (walk : archiveWeightedWalk step cost record start finish weight) :
    Exists (fun short => Exists (fun terminal => And (Nat.le (List.length short) pool.length)
      (archiveWeightedWalk step cost short start terminal weight))) :=
  (archive_stops_at_first_diagonal step cost record compare walk Int.zero).elim fun terminal reaches =>
  let root := PProd.mk start Int.zero
  let target := PProd.mk terminal weight
  let edge := StopsAt step cost terminal
  have clipped : Walk edge root target := Eq.subst (motive := fun t => Walk edge root ⟨terminal, t⟩)
    (Int.zero_add weight) reaches.right
  have comparePairs (x y : Pair S) : Or (Eq x y) (Not (Eq x y)) :=
    (compare x.fst y.fst).elim
      (fun first => (compare x.snd y.snd).elim (fun second => Or.inl (Eq.map₂ PProd.mk first second))
        (fun other => Or.inr (fun eq => other (congrArg PProd.snd eq))))
      (fun other => Or.inr (fun eq => other (congrArg PProd.fst eq)))
  let covered := List.cons terminal pool
  have cover : ∀ {x}, Walk edge root x → InPool (proj x) covered := fun {x} valid =>
    (compare x.fst.fst x.fst.snd).elim
      (fun same => Or.inl ((valid (fun state => Diagonal state.fst → Eq state.fst terminal)
        reaches.left (fun _ transition => transition.right.right)) same))
      (fun different => Or.inr ((graph_has_archive step cost (forget_stops_at step cost valid)).elim
        fun _ rest => rest.elim fun _ run => (covers different run.left).elim fun i found =>
          indexed_in_pool pool x.fst i found))
  have closes : ∀ {x y}, Walk edge root x → Walk edge x y → Eq (proj y) (proj x) → Eq x.snd y.snd :=
    fun prefixPath loopPath eq =>
      (graph_has_archive step cost (forget_stops_at step cost prefixPath)).elim fun _ rest =>
        rest.elim fun _ front =>
      (graph_has_archive step cost (forget_stops_at step cost loopPath)).elim fun segment rest =>
        rest.elim fun gap returns =>
      have loop := Eq.subst (motive := fun p => archiveWeightedWalk step cost segment _ p gap) eq returns.left
      have gapZero := zero front.left loop
      ((returns.right.trans (congrArg _ gapZero)).trans (Int.add_zero _)).symm
  (orderedPairBound edge start comparePairs closes covered cover clipped).elim fun path witness =>
    (simple_has_archive step cost (fun h => h.left) path witness.left).elim fun short rest =>
      rest.elim fun gap realized =>
    have lengthBound := Eq.subst (motive := fun n => Nat.lt n covered.length) realized.left.symm witness.right
    have equalGap := (realized.right.right.trans (Int.zero_add gap)).symm
    have proof := Eq.subst (motive := archiveWeightedWalk step cost short start terminal) equalGap realized.right.left
    Exists.intro short (Exists.intro terminal (And.intro (Nat.le_of_succ_le_succ lengthBound) proof))

/-- With `n` listed states, zero-weight reachable returns give a signed
    discrepancy witness of length at most `n * pred n`. -/
theorem archive_discrepancy_has_state_horizon (start : PProd S S)
    (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y))) (states : List S)
    (listsStates : ∀ x, Exists (fun j => Eq (archiveStartAt states j) (.some x)))
    (zero : ∀ {initial segment atPair offset weight},
      archiveWeightedWalk step cost initial start atPair offset →
      archiveWeightedWalk step cost segment atPair atPair weight → Eq weight Int.zero)
    {record finish weight} (walk : archiveWeightedWalk step cost record start finish weight) :
    Exists (fun short => Exists (fun terminal => And
      (Nat.le (List.length short) (states.length.mul states.length.pred))
      (archiveWeightedWalk step cost short start terminal weight))) :=
  let pool := archiveOrderedStatePairs states
  have covers : ∀ {record finish weight}, Not (Eq finish.fst finish.snd) →
      archiveWeightedWalk step cost record start finish weight →
      Exists (fun i => Eq (archiveStartAt pool i) (.some finish)) :=
    fun different _ => archiveOrderedStatePairs_covers states _ (listsStates _) (listsStates _) different
  (archive_discrepancy_has_off_diagonal_witness step cost start compare pool covers zero walk).elim
    fun short rest => rest.elim fun terminal found =>
    let size := Eq.subst (motive := Nat.le (List.length short)) (archiveOrderedStatePairs_length states) found.left
    Exists.intro short (Exists.intro terminal (And.intro size found.right))

/-- A finite state enumeration determines how far to check replay gaps once
    reachable closed segments have zero weight. -/
theorem archive_replay_gap_bound_iff_state_horizon (sameReading : R → R → Bool)
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y)) (start : PProd S S) (limit : Int)
    (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y))) (states : List S)
    (listsStates : ∀ x, Exists (fun j => Eq (archiveStartAt states j) (.some x))) :
    let within (record : List (PProd A R)) := ∀ left right,
      Eq (replayArchiveClock step cost sameReading record start.fst) (Option.some left) →
      Eq (replayArchiveClock step cost sameReading record start.snd) (Option.some right) →
      And ((left.sub right).le limit) ((right.sub left).le limit)
    Iff (∀ record, within record)
      (And (∀ {initial segment atPair offset weight},
        archiveWeightedWalk step cost initial start atPair offset →
        archiveWeightedWalk step cost segment atPair atPair weight → Eq weight Int.zero)
        (∀ record, Nat.le (List.length record) (states.length.mul states.length.pred) → within record)) :=
  Iff.intro
    (fun bounds => And.intro
      (fun reaches closed => bounded_replays_force_closed_archive_zero step cost sameReading correct
        reaches closed limit bounds)
      (fun record _ => bounds record))
    (fun evidence record left right runL runR =>
      let run := matching_replays_form_weighted_walk step cost sameReading correct record
        start.fst start.snd left right runL runR
      run.elim fun _ path =>
        (archive_discrepancy_has_state_horizon step cost start compare states listsStates evidence.left path).elim
          fun shorter rest => rest.elim fun _ found =>
        (weighted_walk_has_matching_replays step cost sameReading correct found.right).elim fun lo remaining =>
          remaining.elim fun hi compatible =>
        have fits := evidence.right shorter found.left lo hi compatible.left compatible.right.left
        have gap := compatible.right.right
        have opposite := (Int.neg_sub lo hi).symm.trans
          ((congrArg Int.neg gap).trans (Int.neg_sub left right))
        And.intro (Eq.subst (motive := fun d : Int => d.le limit) gap fits.left)
          (Eq.subst (motive := fun d : Int => d.le limit) opposite fits.right))

private def ReplayCuts (w : List (PProd A R)) (x z : PProd S S) (d : Int)
    (P : PProd S S → List (PProd A R) → List (PProd A R) → Int → Int → Prop) :=
  ∀ y p q a b, Eq w (p.append q) → archiveWeightedWalk step cost p x y a → archiveWeightedWalk step cost q y z b →
    Eq d (a.add b) → P y p q a b
private theorem atOrigin {w x z d P} (h : archiveWeightedWalk step cost w x z d) (use : ReplayCuts step cost w x z d P) :
    P x List.nil w Int.zero d :=
  have idle : archiveWeightedWalk step cost List.nil x x Int.zero := Exists.intro Int.zero (Exists.intro Int.zero
    (And.intro (And.intro rfl rfl) (And.intro (And.intro rfl rfl) (Int.sub_self _))))
  use x List.nil w Int.zero d rfl idle h (Int.zero_add d).symm
private theorem advance {e w x m z d l r P} (h : archiveWeightedWalk step cost (List.cons e List.nil) x m l)
    (eq : Eq d (l.add r)) (use : ReplayCuts step cost (List.cons e w) x z d P) :
    ReplayCuts step cost w m z r (fun y p q a b => P y (List.cons e p) q (l.add a) b) :=
  fun y p q a b words first last sum => use y (List.cons e p) q (l.add a) b
    (congrArg (List.cons e) words) (append_weighted_archive_walk step cost h first)
    last ((eq.trans (congrArg l.add sum)).trans (Int.add_assoc _ _ _).symm)
private def UseClosedSegment {w x z d} (k : Nat) (G : Prop) :=
  ReplayCuts step cost w x z d (fun y p q _ b => ReplayCuts step cost q y z b (fun t loop _ _ _ =>
    Eq t y → Nat.lt Nat.zero loop.length → Nat.le (p.length.add loop.length) k → G))
private def BoundaryScan (G : Prop) (w : List (PProd A R)) :=
  ∀ x z d (ks : List (PProd S S)), archiveWeightedWalk step cost w x z d → Nat.le ks.length w.length →
    ReplayCuts step cost w x z d (fun y p _ _ _ => Nat.le p.length ks.length → Or G (InPool y ks)) →
    UseClosedSegment step cost (w := w) (x := x) (z := z) (d := d) ks.length G → G
private theorem scanBoundaryPairs (G : Prop) (w : List (PProd A R)) : BoundaryScan step cost G w :=
  List.rec (motive := BoundaryScan step cost G)
    (fun _ _ _ _ h fit cover _ => (atOrigin step cost h cover (Nat.zero_le _)).elim (fun g => g)
      (fun hit => (remove _ _ hit).elim fun _ rm => False.elim (Nat.not_succ_le_zero _
        (Eq.subst (motive := fun n => Nat.le n Nat.zero) rm.left fit))))
    (fun e tail ih _ z _ ks h fit cover done => (atOrigin step cost h cover (Nat.zero_le _)).elim
      (fun g => g) (fun hit => (remove _ _ hit).elim fun rest rm =>
        let sized := Eq.subst (motive := fun n => Nat.le n (List.cons e tail).length) rm.left fit
        have lift {i : Nat} (u : Nat.le i rest.length) : Nat.le i.succ ks.length :=
          Eq.subst (motive := Nat.le i.succ) rm.left.symm (Nat.succ_le_succ u)
        (split_weighted_archive_walk step cost (front := List.cons e List.nil) (back := tail) h).elim
          fun m h1 => h1.elim fun _ h2 => h2.elim fun r legs =>
          let next {P} := advance step cost (P := P) legs.left legs.right.right
          let revisit := next (atOrigin step cost h done)
          ih m z r rest legs.right.left (Nat.le_of_succ_le_succ sized)
            (fun y p q a b eq hp hq wt bound =>
              (next cover y p q a b eq hp hq wt (lift bound)).elim Or.inl (fun mem =>
                (rm.right y mem).elim (fun same => Or.inl (revisit y p q a b eq hp hq wt same
                  (Nat.succ_le_succ (Nat.zero_le _)) (Eq.subst (motive := fun n => Nat.le n ks.length)
                    (Nat.zero_add p.length.succ).symm (lift bound)))) Or.inr))
            (fun y p q a b eq hp hq wt t loop after c f eq2 hc hf wt2 same pos bound =>
              next done y p q a b eq hp hq wt t loop after c f eq2 hc hf wt2 same pos
                (Eq.subst (motive := fun n => Nat.le n ks.length)
                  (Nat.succ_add p.length loop.length).symm (lift bound))))) w
private theorem lengthAppendAny {T : Type u} (front tail : List T) :
    Eq (front.append tail).length (front.length.add tail.length) :=
  List.rec (motive := fun p => Eq (p.append tail).length (p.length.add tail.length))
    (Nat.zero_add tail.length).symm
    (fun _ p ih => (congrArg Nat.succ ih).trans (Nat.succ_add p.length tail.length).symm) front

private theorem deletingLoopShortens {T : Type u} {word p q segment endWord : List T}
    (split : Eq word (p.append q)) (loopSplit : Eq q (segment.append endWord))
    (nonempty : Nat.lt Nat.zero segment.length) : Nat.lt (p.append endWord).length word.length :=
  have skipped := Arithmetic.add_lt_add_left
    (Arithmetic.add_lt_add_right nonempty endWord.length) p.length
  have left := lengthAppendAny p endWord
  have right := (congrArg List.length split).trans ((lengthAppendAny p q).trans
    (congrArg p.length.add ((congrArg List.length loopSplit).trans (lengthAppendAny segment endWord))))
  Eq.subst (motive := fun q => Nat.lt (p.append endWord).length q) right.symm
    (Eq.subst (motive := fun n => Nat.lt n (p.length.add (segment.length.add endWord.length))) left.symm
      (Eq.subst (motive := fun n => Nat.lt (p.length.add n) (p.length.add (segment.length.add endWord.length)))
        (Nat.zero_add endWord.length) skipped))

theorem archive_discrepancy_has_bounded_lasso_witness (start : PProd S S)
    (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y))) (states : List S)
    (all : ∀ x, Exists (fun i => Eq (archiveStartAt states i) (.some x)))
    (verified : ∀ {pref loop mid offset gap}, archiveWeightedWalk step cost pref start mid offset →
      archiveWeightedWalk step cost loop mid mid gap → Nat.le (pref.length.add loop.length) (states.length.mul states.length.pred) →
      Eq gap Int.zero)
    {word finish gap} (run : archiveWeightedWalk step cost word start finish gap) :
    Exists (fun short => Exists (fun terminal => And
      (Nat.le (List.length short) (states.length.mul states.length.pred)) (archiveWeightedWalk step cost short start terminal gap))) :=
  let pool := archiveOrderedStatePairs states
  let budget := states.length.mul states.length.pred
  let Result gap := Exists (fun short => Exists (fun terminal => And
    (Nat.le (List.length short) budget) (archiveWeightedWalk step cost short start terminal gap)))
  have size : Eq pool.length budget := archiveOrderedStatePairs_length states
  let Goal n := ∀ (record : List (PProd A R)) endPair gap, Eq record.length n →
    archiveWeightedWalk step cost record start endPair gap → Result gap
  have allLengths (n : Nat) : Goal n := Arithmetic.strongInduction (P := Goal)
    (fun _ ih record endPair gap measured valid => (Arithmetic.le_or_lt record.length budget).elim
      (fun short => Exists.intro record (Exists.intro endPair (And.intro short valid)))
      (fun tooLong =>
        have limit := Eq.subst (motive := fun n => Nat.le n record.length) size.symm (Arithmetic.le_of_lt tooLong)
        have startCases : ReplayCuts step cost record start endPair gap
            (fun current pref _ _ _ => Nat.le pref.length pool.length → Or (Result gap) (InPool current pool)) :=
          fun current pref _ v _ _ prefixRun tailRun weighs within =>
            (compare current.fst current.snd).elim
              (fun same =>
                have ended := (archive_weighted_walk_from_same_state step cost same tailRun).right
                have gapEq := (weighs.trans ((congrArg v.add ended).trans (Int.add_zero v))).symm
                let cut := Eq.subst (motive := archiveWeightedWalk step cost pref start current) gapEq prefixRun
                Or.inl (Exists.intro pref (Exists.intro current
                  (And.intro (Eq.subst (motive := Nat.le pref.length) size within) cut))))
              (fun different => Or.inr ((archiveOrderedStatePairs_covers states current
                (all current.fst) (all current.snd) different).elim fun k indexed =>
                  indexed_in_pool pool current k indexed))
        have removeLoop : UseClosedSegment step cost (w := record) (x := start) (z := endPair) (d := gap) pool.length (Result gap) :=
          fun current pref _ frontCost _ split prefixRun _ weighs _ segment tail loopCost tailCost
              loopSplit segmentRun tailRun returnWeight same nonempty within =>
            have loop := Eq.subst (motive := fun p => archiveWeightedWalk step cost segment current p loopCost) same segmentRun
            have rest := Eq.subst (motive := fun p => archiveWeightedWalk step cost tail p endPair tailCost) same tailRun
            have noCost := verified prefixRun loop
              (Eq.subst (motive := Nat.le (pref.length.add segment.length)) size within)
            have backEquals := returnWeight.trans ((congrArg (fun t : Int => t.add tailCost) noCost).trans
              (Int.zero_add tailCost))
            have combined := append_weighted_archive_walk step cost prefixRun rest
            have sameGap := (weighs.trans (congrArg frontCost.add backEquals)).symm
            let cut := Eq.subst (motive := archiveWeightedWalk step cost (pref.append tail) start endPair) sameGap combined
            have smaller := deletingLoopShortens split loopSplit nonempty
            let shorterSize := (pref.append tail).length
            ih shorterSize (Eq.subst (motive := Nat.lt shorterSize) measured smaller) (pref.append tail)
              endPair gap rfl cut
        scanBoundaryPairs step cost (Result gap) record start endPair gap pool valid limit startCases removeLoop)) n
  allLengths word.length word finish gap rfl run


/-- Bounds on all compatible replay gaps are equivalent to checks of short
    archives and reachable returns within the same finite horizon. -/
theorem archive_replay_gap_bound_iff_bounded_lassos (sameReading : R → R → Bool)
    (correct : ∀ x y, Iff (Eq (sameReading x y) Bool.true) (Eq x y)) (start : PProd S S) (limit : Int)
    (compare : ∀ x y : S, Or (Eq x y) (Not (Eq x y))) (states : List S)
    (listsStates : ∀ x, Exists (fun j => Eq (archiveStartAt states j) (.some x))) :
    let horizon := states.length.mul states.length.pred
    let within (record : List (PProd A R)) := ∀ left right,
      Eq (replayArchiveClock step cost sameReading record start.fst) (Option.some left) →
      Eq (replayArchiveClock step cost sameReading record start.snd) (Option.some right) →
      And ((left.sub right).le limit) ((right.sub left).le limit)
    Iff (∀ record, within record)
      (And (∀ {initial segment atPair offset weight},
        archiveWeightedWalk step cost initial start atPair offset →
        archiveWeightedWalk step cost segment atPair atPair weight →
        Nat.le (initial.length.add segment.length) horizon → Eq weight Int.zero)
        (∀ record, Nat.le (List.length record) horizon → within record)) :=
  Iff.intro
    (fun bounds => And.intro
      (fun reaches closed _ => bounded_replays_force_closed_archive_zero step cost sameReading correct
        reaches closed limit bounds)
      (fun record _ => bounds record))
    (fun evidence record left right runL runR =>
      let run := matching_replays_form_weighted_walk step cost sameReading correct record
        start.fst start.snd left right runL runR
      run.elim fun _ path =>
        (archive_discrepancy_has_bounded_lasso_witness step cost start compare states listsStates evidence.left path).elim
          fun shorter rest => rest.elim fun _ found =>
        (weighted_walk_has_matching_replays step cost sameReading correct found.right).elim fun lo remaining =>
          remaining.elim fun hi compatible =>
        have fits := evidence.right shorter found.left lo hi compatible.left compatible.right.left
        have gap := compatible.right.right
        have opposite := (Int.neg_sub lo hi).symm.trans
          ((congrArg Int.neg gap).trans (Int.neg_sub left right))
        And.intro (Eq.subst (motive := fun d : Int => d.le limit) gap fits.left)
          (Eq.subst (motive := fun d : Int => d.le limit) opposite fits.right))

end Omega.Computability
