import R5GlobalAtom

/-! 全域互译精确归约到无内部 1、末位非 2 且异于 [1] 的主项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Closure
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data raw)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Forest)
variable (g : Translation) {p q : Data}

def run := (powers g).sum (nil.merge g)

abbrev Domain := (powers g).Domain (nil.merge g)

theorem graph (s : List ℕ) (x : Forest) : (run g).toOrdinary s = some x ↔ Domain g (s,x) :=
  (powers g).graph _ s x

theorem pair (h : Domain g p) : (run g).toOrdinary p.1 = some p.2 ∧ (run g).toWeak p.2 = some p.1 ∧
    EqualRank p.1 p.2 := (powers g).pair _ h

theorem old (h : g.toOrdinary p.1 = some p.2) : Domain g p :=
  .final ((Translation.merge_iff _ _ _ _).mpr (.inr h))

theorem add (h : Power g p) (k : Domain g q) (l : q.1 < p.1 ++ [2]) : Domain g (join p q) :=
  .add ((power_graph g).mpr h) k l

theorem base (h : g.toOrdinary p.1 = some p.2) (a : Atom p.1) : Power g p :=
  .start ((atom_graph _).mpr ⟨a,(Translation.merge_iff _ _ _ _).mpr (.inl h)⟩)

theorem one : Power g ([1],.node [[]]) := by
  apply Power.start
  exact (atom_graph (s:=[1]) (x:=.node [[]]) (g.merge (after nil))).mpr ⟨⟨by simp,by simp⟩,(Translation.merge_iff g (after nil) [1] (.node [[]])).mpr (.inr rfl)⟩

def Core (s : List ℕ) := Atom s ∧ s ≠ [1] ∧ ∀ t, s ≠ t ++ [2]

def Solves := ∀ s : GeneratedExpr, Core s.val.val → ∃ x, g.toOrdinary s.val.val = some x

theorem covers (h : Solves g) : Covers (powers g).toTranslation := by
  intro s
  induction s using (measure (fun v : GeneratedExpr => v.val.val.length)).wf.induction with
  | h s ih =>
    intro a
    suffices ∃ x, Power g (s.val.val,x) by
      obtain ⟨x,v⟩ := this;exact ⟨x,(power_graph g).mpr v⟩
    by_cases e : s.val.val = [1]
    · rw [e];exact ⟨_,one _⟩
    by_cases u : ∃ t, s.val.val = t ++ [2]
    · obtain ⟨t,u⟩ := u
      let v : GeneratedExpr := ⟨_,s.property.take t.length⟩
      have b : v.val.val = t := by change s.val.val.take _ = _;rw [u,List.take_left]
      have nt : t ≠ [] := by
        obtain ⟨l,w⟩ := first_one a.1
        intro z;rw [z,List.nil_append,w] at u;simp at u
      have d : v.val.val.length < s.val.val.length := by rw [b,u,List.length_append];simp
      have f : Atom v.val.val := by
        rw [u,Atom,List.tail_append_of_ne_nil nt] at a
        rw [b];exact ⟨nt,fun j => a.2 (List.mem_append_left _ j)⟩
      obtain ⟨x,r⟩ := ih v d f
      rw [u,← b];exact ⟨_,Power.up ((power_graph g (p:=(v.val.val,x))).mp r)⟩
    obtain ⟨x,r⟩ := h s ⟨a,e,not_exists.mp u⟩
    exact ⟨x,base g (p:=(s.val.val,x)) r a⟩

theorem omit_up {s : List ℕ} (c : Core (s ++ [1])) : False := by
  by_cases e : s = []
  · exact c.2.1 (by rw [e];rfl)
  exact c.1.2 (by rw [List.tail_append_of_ne_nil e];simp)

theorem only_power (h : Power g p) (c : Core p.1) : g.toOrdinary p.1 = some p.2 := by
  cases h with
  | start e =>
    have u := ((atom_graph _).mp e).2
    rcases (Translation.merge_iff _ _ _ _).mp u with q|q
    · exact q
    obtain ⟨a,t,_⟩ := (endY_iff _ _ _ _ _).mp q
    have z : p.1 = a.1 ++ [1] := congrArg Prod.fst t
    exact (omit_up (s:=a.1) (z ▸ c)).elim
  | @up a _ => exact (c.2.2 a.1 rfl).elim

theorem only (h : Domain g p) (c : Core p.1) : g.toOrdinary p.1 = some p.2 := by
  cases h with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact (c.1.1 (by by_contra q;simp [nil,q] at u)).elim
    exact u
  | up => exact (omit_up c).elim
  | @add a b e v _ =>
    have q := (powers g).room e
    have ne := q.atom.1
    have k := (pair g v).2.2
    obtain ⟨t,z,w,r,d⟩ := k
    by_cases f : t.val.val = []
    · have u : b.1 = [] := w.symm.trans f
      have j : b.2 = .empty := ((show EqualRank b.1 b.2 from ⟨t,z,w,r,d⟩).identify empty).mp u
      have same : join a b = a := by
        apply Prod.ext
        · change a.1 ++ b.1 = _;rw [u,List.append_nil]
        change plus a.2 b.2 = _;rw [j]
        change BTBMS.Tree.node (a.2.cols ++ []) = a.2
        rw [List.append_nil];cases a.2;rfl
      rw [same] at c ⊢
      exact only_power g ((power_graph g).mp e) c
    obtain ⟨l,z⟩ := first_one f
    apply False.elim;apply c.1.2
    change 1 ∈ (a.1 ++ b.1).tail
    rw [List.tail_append_of_ne_nil ne,← w,z];simp

theorem total_iff : Total (run g) ↔ Solves g := by
  constructor
  · intro e s c
    let x := R5WEquality.iso s
    have h : EqualRank s.val.val x.val.val := ⟨s,x,rfl,rfl,(R5HighIntegrate.rank R5WEquality.iso s).symm⟩
    exact ⟨_,only g (p:=(s.val.val,x.val.val)) ((graph g _ _).mp ((e _ _).mpr h)) c⟩
  intro h
  exact (powers g).total _ (covers g h) ((Translation.merge_iff _ _ _ _).mpr (.inl rfl))

end R5Global.Closure
