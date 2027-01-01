import R5ZRaiseJointYLabel
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseJointY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseGridY R5ZYZone
open R5Z.Letter (Word Blocks)
variable {b c : Books} {x y w z u v : Word} {a : Tree} {n : ℕ} {ts : List Tree} {ys xs zs : Blocks}

structure Charged (b : Books) (a : Tree) (y : Word) : Prop where
  back : Named.demoteOne words b y = some a
  data : ∃ d t, Named.Matched words Y b a d ∧ ChargeLabel.Valid b.old.length d ∧
    Y.raw t = y ∧ Y.rank t = (ChargeLabel.table b.old.length).val d

theorem batch (h : Named.Admissible Y n ts) : ∃ ys, Named.promote words n ts = some ys ∧
    List.Forall₂ (Charged (Named.books words n ts)) ts ys := by
  obtain ⟨us,g,k⟩ := Named.indexed word_ready h.toInput
  have r := k.fit words_ok Named.words_order h.depth h.ordered
  obtain ⟨ys,e⟩ := words_ok.layers r
  obtain ⟨l,p⟩ := List.forall₂_iff_get.mp k.paired
  obtain ⟨m,q⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp e)
  refine ⟨ys,by rw [Named.promote,g,Option.bind_some,e],List.forall₂_iff_get.mpr ⟨l.trans m,?_⟩⟩
  intro i u v
  have j : i < us.length := by omega
  have f : Named.Matched words Y (Named.books words n ts) ts[i] us[i] :=
    ⟨p i u j,fun _ b => h.native _ (List.mem_flatMap.mpr ⟨_,List.getElem_mem u,b⟩)⟩
  obtain ⟨a,b⟩ := r _ (List.getElem_mem j)
  obtain ⟨t,o,d,_⟩ := words_ok.place a b
  exact ⟨Named.recover words_ok f a k.valid k.high_order b (q i j v),_,_,f,a,Option.some.inj (o.symm.trans (q i j v)),d⟩

theorem Extension.value (e : Extension b c) (p : Charged b a x) (q : Charged c a y) :
    words.rename (relabel b c) x = some y := by
  obtain ⟨i,s,r,h,rfl,m⟩ := p.data
  obtain ⟨j,t,z,l,rfl,n⟩ := q.data
  obtain ⟨s',_,k,_,g⟩ := words_ok.place h le_rfl
  obtain ⟨t',_,d,_,f⟩ := words_ok.place l le_rfl
  obtain rfl := Y.unique (k.trans m.symm)
  obtain rfl := Y.unique (d.trans n.symm)
  rw [Encoded,h.written] at g;rw [Encoded,l.written] at f
  apply words_ok.apply_rename
  apply ((g.reverse.compose (e.across r z ((e.src.ordered r).mpr h))).compose f).sub
  rintro _ _ ⟨j,⟨i,u,v⟩,w⟩;exact TaggedMap.exec ⟨_,_,u,w,v⟩

theorem Extension.values (e : Extension b c) (p : List.Forall₂ (Charged b) ts ys)
    (q : List.Forall₂ (Charged c) ts zs) : ys.mapM (words.rename (relabel b c)) = some zs := by
  apply Table.map_iff.mpr
  induction p generalizing zs with
  | nil => cases q;exact .nil
  | cons k _ ih => cases q with | cons h q => exact .cons (e.value k h) (ih q)

theorem split {us : List Tree} (p : List.Forall₂ (Charged b) (ts ++ us) ys) :
    ∃ xs zs, ys = xs ++ zs ∧ List.Forall₂ (Charged b) ts xs ∧ List.Forall₂ (Charged b) us zs := by
  induction ts generalizing ys with
  | nil => exact ⟨[],ys,rfl,.nil,p⟩
  | cons a ts ih =>
    rw [List.cons_append] at p
    cases p with
    | cons h k => obtain ⟨_,_,rfl,l,r⟩ := ih k;exact ⟨_,_,rfl,.cons h l,r⟩

def common (w z : Word) := Named.books words (max w.length z.length) (trees w ++ trees z)

theorem inputs (p : Internal w) (q : Internal z) :
    Named.Admissible Y (max w.length z.length) (trees w ++ trees z) := by
  have a := input p;have b := input q
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t m;rcases List.mem_append.mp m with h|h
    · exact (a.depth _ h).trans (le_max_left _ _)
    exact (b.depth _ h).trans (le_max_right _ _)
  · rw [List.flatMap_append];exact List.forall_mem_append.mpr ⟨a.native,b.native⟩
  exact List.forall_mem_append.mpr ⟨a.ordered,b.ordered⟩

theorem union (p : Internal w) (q : Internal z) :
    (∀ x, x ∈ (common w z).old ↔ x ∈ (book w).old ∨ x ∈ (book z).old) ∧
    (∀ x, x ∈ (common w z).high ↔ x ∈ (book w).high ∨ x ∈ (book z).high) := by
  have a := (R5ZTreeY.directory p).1;have b := (R5ZTreeY.directory q).1
  have c := Named.covers word_ready (inputs p q).toInput
  unfold common book
  constructor
  · intro x;rw [a.old,b.old,c.old,List.flatMap_append,member_directory,member_directory,member_directory]
    simp only [List.mem_append];grind
  intro x;rw [a.high,b.high,c.high,List.flatMap_append,List.mem_append]

theorem extensions (p : Internal w) (q : Internal z) :
    Extension (book w) (common w z) ∧ Extension (book z) (common w z) := by
  have a := (R5ZTreeY.directory p).1;have b := (R5ZTreeY.directory q).1
  have c := Named.covers word_ready (inputs p q).toInput
  have o : Named.BookOrder words Y (common w z) := ⟨words_ok,Named.words_order,c.valid,c.high_order⟩
  obtain ⟨l,h⟩ := union p q
  exact ⟨⟨⟨words_ok,Named.words_order,a.valid,a.high_order⟩,o,fun _ m => (l _).mpr (.inl m),fun _ m => (h _).mpr (.inl m)⟩,
    ⟨⟨words_ok,Named.words_order,b.valid,b.high_order⟩,o,fun _ m => (l _).mpr (.inr m),fun _ m => (h _).mpr (.inr m)⟩⟩

theorem unprice (q : List.Forall₂ (Charged c) (trees w) zs) :
    Named.demote words c zs = some (trees w) := by
  apply Table.map_iff.mpr;apply List.Forall₂.flip
  exact q.imp (fun _ _ h => h.back)

theorem charged (i : Internal w) (q : List.Forall₂ (Charged c) (trees w) zs) :
    List.Forall₂ (Paid c) (packets (atHead true w)) zs := by
  obtain ⟨l,f⟩ := List.forall₂_iff_get.mp (List.forall₂_map_left_iff.mp q)
  refine List.forall₂_iff_get.mpr ⟨l,?_⟩
  intro j a b
  have r := f j a b
  have m := List.get_mem (l:=packets (atHead true w)) ⟨j,a⟩
  generalize (packets (atHead true w)).get ⟨j,a⟩ = p at m r ⊢
  obtain ⟨ds,v⟩ := p
  have g := (real_packet i m).1
  refine ⟨g,?_,r.data⟩
  intro h
  have k := r.back;rw [h] at k
  have e : forest ds v = .tail [] := Option.some.inj k.symm
  rw [e] at g
  cases g with
  | tail =>
    obtain ⟨n,t⟩ := R5ZTreeY.member.mp m
    obtain ⟨d,y,p,_⟩ := actual i true
    rw [y] at t
    exact live (m:=n) p (by simpa [front] using t)

theorem refill_clear (g : Zones) (ys zs : Blocks) : refill (clear g ys) zs = clear g zs := by
  induction g generalizing ys zs with
  | nil => rfl
  | cons c g ih =>
    cases c with
    | keep => exact congrArg (List.cons _) (ih _ _)
    | hole =>
      have h := ih ys.tail zs.tail
      cases ys <;> cases zs <;> exact congrArg (List.cons _) h

theorem lift_rename (s : Stage w u v ys xs) (e : Extension (book w) c)
    (q : List.Forall₂ (Charged c) (trees w) zs) :
    R5ZZoneYRun.rename (relabel (book w) c) (4::u) = some (dropBase (lifted w zs)) := by
  obtain ⟨a,k,t⟩ := batch (input s.head.1)
  obtain rfl := Option.some.inj (k.symm.trans s.price)
  have h := (reread s.head.1 s.read s.native).1
  rw [s.body] at h
  change extractZones (fullHead (4::u)) = _ at h
  rw [R5ZZoneYRun.rename,s.values_eq,e.values t q,Option.map_some,R5ZZoneYRun.replace,h,refill_clear];rfl

theorem price_trace (i : RealHead w) (q : List.Forall₂ (Charged c) (trees w) zs) :
    ∃ a u, w = 4::a ∧ lifted w zs = base u ∧ Trace c anchor a u := by
  obtain ⟨g,h,t,y⟩ := actual i.1 true
  have p := charged i.1 q
  rw [h] at p
  obtain ⟨a,k,b⟩ := i.2
  rw [(List.cons.inj (k.symm.trans y)).2] at b
  exact ⟨_,_,y,by rw [lifted,h];rfl,Trace.legal t p b (by simp [anchor])⟩

end R5ZRaiseJointY
