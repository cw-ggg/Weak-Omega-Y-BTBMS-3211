import R5ZRaiseGridYBound
import R5ZRenameYFullInternal
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5Z.Letter R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5ZRenameY (Prepared ValidZones Walk)
variable {u v w x y z pre : Word} {ds xs ys : Blocks} {b : Books}

theorem charged_prepared (a : Stage w u v ys xs) : Prepared (4 :: u) := by
  obtain ⟨_,_,_,g,_,h,e⟩ := reread a.head.1 a.read a.native
  have f : u = render g := List.append_cancel_left (as:=anchor) (a.body.symm.trans e)
  subst u
  have l : Above 4 (render g) := fun _ m => (by decide : 4 < 6).trans (stage_high a _ m)
  obtain ⟨zs,r,t,k⟩ := R5ZRenameY.legal_sweep (pre:=[4]) List.mem_cons_self l h
  have sh : Double (4::render g) := ⟨_,rfl,l⟩
  have m := (SupportY.scan_iff sh).mp r
  refine ⟨sh,by unfold ValidZones;rw [←m];exact k,?_⟩
  rw [names,at_four,h.scan le_rfl,←m];exact t

theorem low_order (o : Named.BookOrder words Y b) :
    Increasing Y.score Y.score (fun x y => words.low b.old x = some y) := by
  constructor
  · rintro x y h _;obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [words_ok.tag,Small.epsilon]
  rintro x y u v h k
  obtain ⟨i,g,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨j,f,rfl⟩ := Option.map_eq_some_iff.mp k
  rw [words_ok.tag,words_ok.tag];exact o.old.increasing.lt g f

theorem Paid.ordinary (o : Named.BookOrder words Y b) (e : b.high = [] ∨ ds = [])
    (p : Paid b (ds,x) y) : ds = [] ∧
    ∀ (_ : ds = []), x ≠ [] → R5ZRenameY.Pair (fun a z => words.low b.old a = some z) x y := by
  obtain ⟨g,n,a,z,⟨r,_⟩,_,f,k⟩ := p
  change Graph ds x (forest ds x) at g
  change Named.Assigned words b (forest ds x) a at r
  generalize forest ds x = t at g r
  cases g with
  | node =>
    cases r with
    | node l _ _ => have e := e.resolve_right (by simp);have j := (R5Z.Cantor.Table.lookup o.high).mp l;rw [e] at j;simp at j
  | tail h =>
    refine ⟨rfl,fun _ l => ⟨h,⟨_,f⟩,l,n,?_⟩⟩
    cases r with
    | @tail _ i m =>
      have j := R5ZRenameY.normal h
      obtain ⟨u,_,v,d,_⟩ := words_ok.lower_zone o.old j m
      change Y.rank z = val Small.score (number (parts i.term)) at k
      rw [(R5Z.Cantor.Table.compressed o.old j m).1.rebuild] at k
      obtain rfl := Y.unique (k.trans v.symm)
      rw [←f]
      apply ((Across.change m).compose d).sub
      rintro _ _ ⟨i,y,rfl⟩;rw [Codec.low,y];rfl

theorem Trace.plain (o : Named.BookOrder words Y b) (e : b.high = [])
    (p : Trace b pre w v) : Walk (fun a z => words.low b.old a = some z) pre w v := by
  induction p with
  | done => exact .done _
  | keep a l _ ih => exact .keep a (by omega) ih
  | hole p _ a k u v _ ih =>
    obtain ⟨rfl,h⟩ := p.ordinary o (.inl e)
    exact .hole (h rfl (fun z => a.live rfl (by rw [z];rfl))) k u v ih

theorem plain_internal (a : Stage w u v ys xs) (e : (book w).high = []) : Internal (4 :: u) := by
  obtain ⟨r,h,_⟩ := a.head.2
  obtain ⟨o,p⟩ := trace_stage a h
  have k := a.head.1;rw [h] at k
  exact R5ZRenameYFull.walk_internal (low_order o) (.keep (m:=2) rfl (by decide) (p.plain o e)) k
    (charged_prepared a)

theorem charged_cap (a : Stage w u v ys xs) (i : Internal (4 :: u)) :
    Internal (4 :: v) ∧ RealHead (cap v) ∧ R5ZYFirst.Native (cap v) := by
  rw [a.eq] at i
  exact ⟨internal_prefix (t:=xs.flatten) i (high_double a.high.1),native_cap i a.high⟩

theorem plain_letters (h : RealHead w) (e : (book w).high = []) :
    ∃ ys u v xs ds, Stage w u v ys xs ∧ Frame u v xs ds ∧
    promote w = some (book w,topped v ds) ∧ raisedRestore (topped v ds) = base u ∧
    Sorted (topped v ds) ∧ ∀ x ∈ topped v ds, R5ZYFirst.Native x := by
  obtain ⟨ys,u,v,xs,a⟩ := stage h
  have i := plain_internal a e
  obtain ⟨ds,f⟩ := charged_frame a i
  refine ⟨_,_,_,_,_,a,f,?_,f.exec.2,f.sorted (siblings a),f.native (fun _ => (charged_cap a i).1)⟩
  simp only [promote,a.price,Option.bind_eq_bind,Option.bind_some,a.body,f.exec.1];rfl
end R5ZRaiseGridY
