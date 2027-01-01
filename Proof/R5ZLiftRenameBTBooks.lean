import R5ZLiftRenameBTPiece

/-! 按双册中相同的旧名和高名槽反读片树。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZLiftRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZZoneBTRun
open R5ZRenameBT (Related Graph)
open R5ZTreeBT (T packet unpack Shape join_double)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5Z.Cantor.Queries.LiftRun (BBook)
variable {S : List Forest} {k : R5ZRenameBT.Map} {x y : Forest} {b c : BBook}
  {s t : T} {u : R5Z.ChargeLabel.Layer}

structure Parallel (S : List Forest) (k : R5ZRenameBT.Map) (b c : BBook) : Prop where
  onS : R5ZRenameBT.On S k
  tables : Named.Replacement B B b c
  low : List.Forall₂ (Graph S k) b.old c.old
  high : List.Forall₂ (fun x y => RealHead x ∧ RealHead y ∧ R5ZRenameBT.Result S k x y) b.high c.high

theorem tail_piece (h : R5ZRenameBT.On S k) (a : Related S k x y) :
    Piece (Related S k) (plain x) (plain y) := by
  have w : forests.rename k x = some y := by
    obtain ⟨_,⟨j,rfl⟩,z⟩ := a
    exact forests_ok.apply_rename (z:=j) (z.sub fun _ _ g => g.2)
  have e : x = .empty ↔ y = .empty := by
    constructor
    · rintro rfl;exact (Option.some.inj w).symm
    rintro rfl;exact (Option.some.inj (a.inverse (g:=R5ZRenameBT.undo S k) (fun _ _ j => h.back j))).symm
  rcases eq_or_ne x .empty with z|z
  · obtain rfl := e.mp z;subst x
    exact ⟨⟨.inl rfl,by simp [plain]⟩,⟨.inl rfl,by simp [plain]⟩,fun _ _ _ _ => .nil⟩
  have rel := a
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,_⟩ := a
  have l := native_pos i z
  have r := native_pos j (e.not.mp z)
  refine ⟨⟨.inr l,by simp [plain]⟩,⟨.inr r,by simp [plain]⟩,?_⟩
  intro s t f n p live _ _ _
  obtain ⟨cs,q⟩ := l
  obtain ⟨ds,d⟩ := r
  have a : i.val.val = .node ([]::cs) := by rw [←q,R5ZPaste.node_cols]
  have b : j.val.val = .node ([]::ds) := by rw [←d,R5ZPaste.node_cols]
  change Related S k i.val.val j.val.val at rel
  change R5ZRenameBT.Align _ _ _ _ _ (putLayer _ _ (plain i.val.val)) (putLayer _ _ (plain j.val.val))
  rw [a,b] at rel ⊢
  simpa only [List.append_nil] using! (R5ZRenameBT.Align.gap (t:=t) (f:=f) (n:=n) live rel
    (cs:=[]) (ds:=[]) (by intro _ v;contradiction) (by intro _ v;contradiction) .nil)

theorem cell {R : Forest → Forest → Prop} {xs ys : List Forest} {i : ℕ} (p : List.Forall₂ R xs ys)
    (l : xs[i]? = some x) (r : ys[i]? = some y) : R x y := by
  obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp r
  exact (List.forall₂_iff_get.mp p).2 i a b

theorem tail_label (l : Named.Assigned forests b (.tail x) u) :
    ∃ z, Table.compress b.old (forests.read x) = some z ∧ u = .low (parts z.term) := by
  cases l with | tail j => exact ⟨_,j,rfl⟩

theorem Parallel.trees (h : Parallel S k b c) (l : Named.Matched forests B b s u)
    (r : Named.Matched forests B c t u) : Shape t ∧ Piece (Related S k) (unpack s) (unpack t) := by
  induction s generalizing u t with
  | tail x =>
    cases t with
    | node => obtain ⟨_,_,_,rfl,_⟩ := r.split;cases l.1
    | tail y =>
      obtain ⟨i,rfl⟩ := l.2 _ (List.mem_singleton_self _)
      obtain ⟨j,rfl⟩ := r.2 _ (List.mem_singleton_self _)
      obtain ⟨a,m,rfl⟩ := tail_label l.1
      obtain ⟨d,n,e⟩ := tail_label r.1
      have eq : a.term = d.term := by
        rw [←(Table.compressed h.tables.old (forests_ok.read i).1 m).1.rebuild,
          R5Z.Charge.Layer.low.inj e,(Table.compressed h.tables.newOld (forests_ok.read j).1 n).1.rebuild]
      have p := Across.change m;rw [eq] at p
      refine ⟨.tail (or_iff_not_imp_left.mpr (native_pos j)),tail_piece h.onS
        ⟨⟨i,rfl⟩,⟨j,rfl⟩,(p.compose (Across.change n).reverse).sub ?_⟩⟩
      rintro _ _ ⟨_,a,d⟩
      exact cell h.low ((Table.lookup h.tables.old.order).mp a) ((Table.lookup h.tables.newOld.order).mp d)
  | node x a d ih jh =>
    obtain ⟨_,_,_,rfl,m,i,j⟩ := l.split
    cases t with
    | tail => cases r.1
    | node y g z =>
      obtain ⟨_,_,_,e,n,v,w⟩ := r.split
      cases e
      obtain ⟨a1,b1,t1⟩ := cell h.high ((Table.lookup h.tables.high).mp m) ((Table.lookup h.tables.newHigh).mp n)
      obtain ⟨s1,k1⟩ := ih i v
      obtain ⟨s2,k2⟩ := jh j w
      exact ⟨.node (R5ZTreeSB.clean b1) s1 s2,prepend (join_double a1.1.1 k1.1)
        (join_double b1.1.1 k1.2.1) (join_align a1 b1 (R5ZStableBT.tail_align a1.1.1 t1) k1) k2⟩

open R5ZTreeBT (book)
open R5ZBTZone (atoms)

theorem translate (u : Supplied x) (h : R5ZRenameBT.On (atoms x) k) :
    ∃ c, (book x).translate (rename k) k = some c ∧ Parallel (atoms x) k (book x) c := by
  have d := Named.covers forest_ready (R5ZTreeBT.input_packets u)
  have v := R5ZBTZone.valid (R5ZBTMaterial.standard u)
  have sub : (book x).old ⊆ atoms x := by
    rw [←support_exact];exact fun _ m => (R5ZRaiseTagsBT.support u).mpr (.inl m)
  have incl {a} (m : a ∈ (book x).high) : atoms a ⊆ atoms x := by
    rw [←support_exact,←support_exact];exact fun _ j => (R5ZRaiseTagsBT.support u).mpr (.inr ⟨_,m,j⟩)
  have run {a} (m : a ∈ (book x).high) := R5ZRenameBT.actual h v (R5ZTreeBT.book_real u m).1 (incl m)
  have get {a b} (m : a ∈ (book x).high) (e : rename k a = some b) :
      R5ZRenameBT.Result (atoms x) k a b := by
    obtain ⟨_,r⟩ := run m;rw [←Option.some.inj (r.run.symm.trans e)];exact r
  obtain ⟨lo,g⟩ := (Table.map_all (f:=k) (xs:=(book x).old)).mpr
    (fun _ m => (h.defined _ (sub m)).imp fun _ p => p.1)
  obtain ⟨hi,f⟩ := (Table.map_all (f:=rename k) (xs:=(book x).high)).mpr
    (fun _ m => (run m).imp fun _ p => p.run)
  have e : (book x).translate (rename k) k = some ⟨hi,lo⟩ := Named.Books.translated.mpr ⟨f,g⟩
  have respect : Named.Respect B (rename k) k (book x) :=
    ⟨fun _ m _ n l _ _ i j => ((get m i).cmp (get n j) h v).lt.mp l,
      fun _ m _ n l _ _ i j => h.strict (sub m) (sub n) i j l,
      fun _ m _ j => h.fixed ⟨sub m,j⟩⟩
  refine ⟨_,e,h,respect.replacement forest_ready d.valid d.high_order e,?_,?_⟩
  · obtain ⟨l,t⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp g)
    exact List.forall₂_iff_get.mpr ⟨l,fun i s u => ⟨sub (List.getElem_mem s),t i s u⟩⟩
  obtain ⟨l,t⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp f)
  refine List.forall₂_iff_get.mpr ⟨l,fun i s j => ?_⟩
  have a := R5ZTreeBT.book_real u (List.getElem_mem s)
  have r := get (List.getElem_mem s) (t i s j)
  exact ⟨a,R5ZRenameBTFull.real a v h r,r⟩
end R5ZLiftRenameBT
