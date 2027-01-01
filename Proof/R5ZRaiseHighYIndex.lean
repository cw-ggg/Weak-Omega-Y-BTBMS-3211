import R5ZRaiseHighYLayer
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZRaiseHighY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZZoneYRun R5ZYZone R5ZRaiseImageY
open R5Z.Letter hiding Stop
variable {b : Books} {v y : Word} {ys bs : Blocks} {us : List ChargeLabel.Layer} {ts : List Tree} {n i : ℕ}

def Full (b : Books) (xs : Blocks) := xs = (List.range (b.old.length + b.high.length)).map words.tag

structure Decoded (b : Books) (ys : Blocks) (ts : List Tree) (us : List ChargeLabel.Layer) : Prop where
  indexed : Named.Indexed words Y b ts us
  readings : List.Forall₂ (Reading b) ys us
  decode : Named.demote words b ys = some ts
  ordered : ∀ t ∈ ts, Named.Ordered t

theorem all_read (o : Tables b) (p : Codec.Native Y ys)
    (d : words.directory ys ⊆ (common (b.old.length+b.high.length)).old) :
    ∃ ts us, Named.MatchAll words Y b ts us ∧ List.Forall₂ (Reading b) ys us ∧
      Named.demote words b ys = some ts ∧ ∀ t ∈ ts, Named.Ordered t := by
  induction ys with
  | nil => exact ⟨[],[],.nil,.nil,rfl,by simp⟩
  | cons y ys ih =>
    obtain ⟨u,r⟩ := read (b:=b) (p y List.mem_cons_self) (fun _ m =>
      d (member_directory.mpr ⟨_,List.mem_cons_self,m⟩))
    obtain ⟨t,e⟩ := matching o r.valid r.bound
    obtain ⟨ts,us,g,a,k,f⟩ := ih (fun _ m => p _ (.tail _ m)) (by
      intro x m;obtain ⟨z,h,l⟩ := member_directory.mp m;exact d (member_directory.mpr ⟨z,.tail _ h,l⟩))
    refine ⟨t::ts,u::us,.cons e g,.cons r a,?_,List.forall_mem_cons.mpr ⟨(r.tree o e).2,f⟩⟩
    exact Table.map_iff.mpr (.cons (r.decode o e) (Table.map_iff.mp k))

theorem decode (o : Tables b) (p : Codec.Native Y ys) (d : Full b (words.directory ys)) :
    ∃ ts us, Decoded b ys ts us := by
  obtain ⟨ts,us,k,a,w,f⟩ := all_read o p (by rw [show words.directory ys = _ from d];exact List.Subset.refl _)
  have seen (i) (h : i < b.old.length + b.high.length) :
      ∃ u ∈ us, ChargeLabel.Valid b.old.length u ∧ i ∈ leaves (ChargeLabel.write b.old.length u).term := by
    have l : words.tag i ∈ words.directory ys := by
      rw [show words.directory ys = _ from d];exact List.mem_map.mpr ⟨_,List.mem_range.mpr h,rfl⟩
    obtain ⟨y,m,v⟩ := member_directory.mp l
    obtain ⟨u,g,r⟩ := Table.memberLeft a m
    exact ⟨_,g,r.valid,(r.seen _).mpr v⟩
  refine ⟨_,_,Named.rebuild_index words_ok o.old o.high k ?_ ?_,a,w,f⟩
  · intro i l
    obtain ⟨u,m,v,g⟩ := seen (b.old.length+i) (by omega)
    exact ⟨_,m,(v.high i).mp g⟩
  intro i l
  obtain ⟨u,m,v,g⟩ := seen i (by omega)
  exact ⟨_,m,(v.low_members l).mp g⟩

theorem Decoded.encode (a : Decoded b ys ts us) (h : ∀ t ∈ ts, Named.height t ≤ n) :
    Named.books words n ts = b ∧ Named.promote words n ts = some ys := by
  have k := a.indexed.budget_bound words_ok h
  refine ⟨a.indexed.exact_books word_ready h,?_⟩
  rw [a.indexed.promote_eq word_ready h k]
  apply Table.map_iff.mpr
  obtain ⟨l,w⟩ := List.forall₂_iff_get.mp a.readings
  exact List.forall₂_iff_get.mpr ⟨l.symm,fun i c f => (w i f c).write _ (k _ (List.getElem_mem c))⟩

def Good (b : Books) (p : Packet) (y : Word) :=
  Paid b p y ∧ LettersOK p.1 ∧ Sorted p.1 ∧ (p.1 = [] → p.2 ≠ [])

theorem good (o : Tables b) {u : ChargeLabel.Layer} {t : Tree} (r : Reading b y u)
    (e : Named.Matched words Y b t u) (nz : y ≠ []) (d : Named.height t ≤ n) :
    Good b (writeAt n t) y ∧ forest (writeAt n t).1 (writeAt n t).2 = t := by
  obtain ⟨f,h⟩ := r.tree o e
  obtain ⟨ds,v,g⟩ := form_iff.mp f
  rw [g.write d]
  obtain ⟨l,s⟩ := g.ordered_iff.mp h
  refine ⟨⟨r.paid e nz g,l,s,?_⟩,g.exec⟩
  change ds = [] → v ≠ []
  rintro rfl rfl
  have eq : t = .tail [] := g.exec.symm
  subst t
  have a : Named.assign words b 1 (.tail []) = some (.low []) := rfl
  obtain rfl := Option.some.inj (a.symm.trans (e.1.exec le_rfl))
  exact nz (Option.some.inj ((r.write _ le_rfl).symm.trans rfl))

theorem Decoded.packets (o : Tables b) (a : Decoded b ys ts us) (nz : ∀ y ∈ ys, y ≠ []) :
    List.Forall₂ (Good b) (ts.map (writeAt (fuel ys))) ys ∧
    (ts.map (writeAt (fuel ys))).map (fun p => forest p.1 p.2) = ts := by
  have q := a.indexed.all
  obtain ⟨l,k⟩ := List.forall₂_iff_get.mp q
  obtain ⟨m,r⟩ := List.forall₂_iff_get.mp a.readings
  have step (j) (x : j < ts.length) (y : j < ys.length) := good o (r j y (by omega))
    (k j x (by omega)) (nz _ (List.getElem_mem y)) (fuel_ok a.decode (List.getElem_mem x))
  constructor
  · exact List.forall₂_map_left_iff.mpr (List.forall₂_iff_get.mpr ⟨by omega,fun j x y => (step j x y).1⟩)
  rw [List.map_map]
  apply List.ext_getElem (List.length_map _)
  intro j _ x;rw [List.getElem_map];exact (step j x (by omega)).2
end R5ZRaiseHighY
