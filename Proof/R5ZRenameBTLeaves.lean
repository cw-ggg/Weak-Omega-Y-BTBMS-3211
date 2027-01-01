import R5ZZoneBTRun
import R5ZBTFirst

/-! 只在名表中实际用到的 ε 叶上要求严格保序。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal

abbrev Map := Forest → Option Forest

structure On (S : List Forest) (f : Map) : Prop where
  defined : ∀ x ∈ S, ∃ y, f x = some y ∧ ω ^ B.score y = B.score y
  strict : ∀ ⦃x y a b⦄, x ∈ S → y ∈ S → f x = some a → f y = some b → x < y → a < b

def Graph (S : List Forest) (f : Map) (x y : Forest) := x ∈ S ∧ f x = some y

def undo (S : List Forest) (f : Map) (y : Forest) := S.find? fun x => decide (f x = some y)

variable {S : List Forest} {f g : Map} {x y a b d : Forest}

theorem On.lt (h : On S f) (l : Graph S f x a) (r : Graph S f y b) : x < y ↔ a < b := by
  refine ⟨h.strict l.1 r.1 l.2 r.2,fun u => ?_⟩
  rcases lt_trichotomy x y with t|rfl|t
  · exact t
  · exact (u.ne (Option.some.inj (l.2.symm.trans r.2))).elim
  exact (u.not_gt (h.strict r.1 l.1 r.2 l.2 t)).elim

theorem On.back (h : On S f) (l : Graph S f x a) : undo S f a = some x := by
  unfold undo
  cases e : S.find? (fun z => decide (f z = some a)) with
  | none => exact (by simpa [l.2] using List.find?_eq_none.mp e x l.1 : False).elim
  | some y =>
    have r : Graph S f y a := ⟨List.mem_of_find?_eq_some e,by simpa using List.find?_some e⟩
    exact congrArg some (le_antisymm (not_lt.mp (mt (h.lt l r).mp (lt_irrefl _)))
      (not_lt.mp (mt (h.lt r l).mp (lt_irrefl _))))

theorem On.fixed (h : On S f) (l : Graph S f x a) : ω ^ B.score a = B.score a := by
  obtain ⟨_,e,t⟩ := h.defined _ l.1
  rw [← Option.some.inj (e.symm.trans l.2)];exact t

theorem On.increasing (h : On S f) (v : Table.Valid B.score S) :
    Increasing B.score B.score (Graph S f) := by
  refine ⟨fun l _ => h.fixed l,?_⟩
  intro x y a b l r
  rw [← v.rank _ l.1 _ r.1,h.lt l r]
  simpa using forest_ready.lt _ _ (h.fixed l) (h.fixed r)

theorem On.low (v : Table.Valid B.score S) : On S (forests.low S) := by
  constructor
  · intro x m
    refine ⟨forests.tag (S.idxOf x),by simp [Codec.low,Table.number,m],?_⟩
    rw [forests_ok.tag,R5Z.Cantor.Small.epsilon]
  intro x y a b _ _ l r t
  obtain ⟨i,k,rfl⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨j,w,rfl⟩ := Option.map_eq_some_iff.mp r
  exact forest_ready.tag_order ((Table.lookup_lt v.order ((Table.lookup v.order).mp k)
    ((Table.lookup v.order).mp w)).mpr t)

def Related (S : List Forest) (f : Map) (x y : Forest) :=
  (∃ z : B.point, B.raw z = x) ∧ (∃ z : B.point, B.raw z = y) ∧
    Across (Graph S f) (forests.read x).term (forests.read y).term

theorem Related.lt (h : On S f) (v : Table.Valid B.score S)
    (p : Related S f x a) (q : Related S f y b) : x < y ↔ a < b := by
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,p⟩ := p
  obtain ⟨⟨k,rfl⟩,⟨l,rfl⟩,q⟩ := q
  have m := p.strict (h.increasing v) q (forests_ok.read i).1 (forests_ok.read k).1
  rw [(forests_ok.read i).2,(forests_ok.read k).2,(forests_ok.read j).2,(forests_ok.read l).2] at m
  exact (R5TriProbe.compare i k).symm.trans (m.trans (R5TriProbe.compare j l))

theorem Related.inverse (p : Related S f x y) (b : ∀ x y, Graph S f x y → g y = some x) :
    forests.rename g y = some x := by
  obtain ⟨⟨i,rfl⟩,_,r⟩ := p
  exact forests_ok.apply_rename (z:=i) (r.reverse.sub (fun _ _ l => b _ _ l))

theorem apply_leaf (h : On S f) (v : Table.Valid B.score S) (u : Supplied d)
    (sub : atoms d ⊆ S) (m : x ∈ values d) :
    ∃ y, forests.rename f x = some y ∧ Related S f x y := by
  obtain ⟨i,rfl⟩ := native u x m
  have k (a) (e : a ∈ leaves (forests.read (B.raw i)).term) : a ∈ S := by
    apply sub;rw [← support_eq,Codec.directory];exact Table.inside.mpr ⟨_,List.mem_map_of_mem m,e⟩
  obtain ⟨t,c⟩ := (R5Z.Cantor.accepts (s:=forests.read (B.raw i)) (f:=f)).mpr
    fun a e => (h.defined a (k a e)).imp fun _ l => l.1
  have r : Across (Graph S f) (forests.read (B.raw i)).term t.term :=
    (Across.change c).refineGraph fun a e _ l => ⟨k a e,l⟩
  have w := r.lawful (h.increasing v) (forests_ok.read i).1
  obtain ⟨j,g,_⟩ := forests_ok.write _ w
  exact ⟨forests.write t,Option.map_eq_some_iff.mpr ⟨_,c,rfl⟩,⟨i,rfl⟩,⟨j,g.symm⟩,
    by rw [forests_ok.fixed_write w];exact r⟩

end R5ZRenameBT
