import R5ZSiteSweepTree

/-! 最小实头、无子树、普通尾严格小于首个 ε 数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open LiftRun (yRun bRun toB toY)
open Weak (Word)
open BTBMS (Forest)
open R5ZRenameBT (least)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {S H : α → Prop} {T K : β → Prop} {A : LiftRun α} {D : LiftRun β} {N : Names α} {M : Names β}
  {m d e : α} {n : β} {x y : N.point}

structure Line (A : LiftRun α) (N : Names α) (H S : α → Prop) (m : α) : Prop where
  src : A.site.Source N S H
  graft : A.site.Graft N S H
  support : A.site.Support S
  real : H m
  empty : A.site.q.support m = []
  live : A.stable m = false
  root : ∀ h, H h → A.site.tree h = .node h (.tail A.site.empty) (.tail A.site.empty)
  first : ∀ h, H h → m ≤ h
  zero : ∃ x, N.raw x = A.site.empty ∧ N.rank x = 0

def At (A : LiftRun α) (N : Names α) (S : α → Prop) (m d : α) (x : N.point) :=
  S d ∧ A.site.tree d = .node m (.tail (N.raw x)) (.tail A.site.empty)

def Low (A : LiftRun α) (N : Names α) (S : α → Prop) (m d : α) :=
  ∃ x, At A N S m d x ∧ N.rank x < Small.score 0

namespace Line
variable (a : Line A N H S m)
include a

theorem make (x : N.point) : ∃ d, At A N S m d x := by
  let t : Named α α := .node m (.tail (N.raw x)) (.tail A.site.empty)
  obtain ⟨z,k,_⟩ := a.zero
  have g : Named.Admissible N 2 [t] := by
    refine ⟨⟨List.forall_mem_singleton.mpr le_rfl,?_⟩,
      List.forall_mem_singleton.mpr (.node (.tail _) (.tail _) (by intro _ i;contradiction) trivial)⟩
    rw [List.flatMap_singleton]
    exact List.forall_mem_cons.mpr ⟨⟨_,rfl⟩,List.forall_mem_singleton.mpr ⟨_,k⟩⟩
  exact ⟨_,a.graft t ⟨_,_,rfl⟩ (List.forall_mem_singleton.mpr a.real) 2 g⟩

theorem order (u : At A N S m d x) (v : At A N S m e y) : d < e ↔ N.rank x < N.rank y := by
  rw [a.src.order _ _ u.1 v.1,u.2,v.2,a.src.raw]
  refine ⟨fun l => ?_,fun l => .kids (.low l)⟩
  generalize N.raw x = i at *
  generalize N.raw y = j at *
  cases l with
  | head k => exact (lt_irrefl _ k).elim
  | kids k => cases k with | low h => exact h
  | rest k => cases k with | low h => exact (lt_irrefl _ h).elim

theorem cut : SupplyCut S (Low A N S m) := by
  refine ⟨fun _ v => v.choose_spec.1.1,?_⟩
  rintro d e u ⟨y,v,k⟩ l
  have t := (a.src.order _ _ u v.1).mp l
  obtain ⟨h,w,f⟩ := a.src.one _ u
  have r := a.src.real _ u
  have j := (a.src.good _ u).native
  rw [List.flatMap_singleton,f] at j
  rw [f] at r
  rw [f,v.2] at t
  generalize z : N.raw y = b at t
  cases t with
  | head p => exact ((a.first _ (r _ (.head _))).not_gt p).elim
  | rest p => cases p with | low p => exact (lt_irrefl _ p).elim
  | kids p =>
    cases p with
    | low p =>
      obtain ⟨x,i⟩ := j _ (.head _)
      rw [← i,← z] at p
      exact ⟨x,⟨u,by rw [f,i]⟩,((a.src.raw x y).mpr p).trans k⟩

theorem clean (k : N.rank x < Small.score 0) :
    ∀ z ∈ leaves (A.site.c.read (N.raw x)).term, False := by
  intro z i
  obtain ⟨c,t⟩ := a.src.ready.toCorrect.read x
  obtain ⟨f,l⟩ := supported c z i
  exact (l.trans_lt (t.trans_lt k)).not_ge
    (OneY.PairPTO.epsilonAbove_le (R5ZFan.fixed_gt f) f)

theorem free : Free A H S (Low A N S m) where
  sub := a.cut.sub
  empty := by
    rintro d ⟨x,u,k⟩
    obtain ⟨y,t,j⟩ := a.zero
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z l
    rw [a.support d u.1 z,u.2] at l
    rcases l with l|⟨h,i,p⟩
    · obtain ⟨_,p,q⟩ := Table.inside.mp l
      obtain ⟨v,r,rfl⟩ := List.mem_map.mp p
      change v ∈ [N.raw x,A.site.empty] at r
      rcases List.mem_cons.mp r with rfl|r
      · exact a.clean k _ q
      rw [List.mem_singleton.mp r,←t] at q
      exact a.clean (x:=y) (j.trans_lt (zero_lt_one.trans (OneY.PairPTO.epsilonAbove_lt 1))) _ q
    obtain rfl := List.mem_singleton.mp (show h ∈ [m] from i)
    rw [a.empty] at p;contradiction
  live := by
    rintro d ⟨x,u,_⟩ v
    have e := u.2;rw [a.root _ v] at e
    rw [(Named.node.inj e).1];exact a.live

theorem send (b : Line D M K T n) (z : A.site.Empty D.site) {f : α → Option β}
    (p : f m = some n) (u : At A N S m d x) {y : M.point} {e : β} (v : At D M T n e y)
    (w : A.site.c.changeSmall D.site.c (N.raw x) = some (M.raw y)) : A.finite D f d = some e := by
  have k := a.src.height_le u.1
  rw [u.2] at k
  have j : Named.height (D.site.tree e) ≤ A.site.size d := by rw [v.2];exact k
  rw [LiftRun.finite,u.2,←b.src.recover _ v.1 _ j]
  rw [v.2]
  generalize A.site.size d = i at k ⊢
  change 2 ≤ i at k
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le k
  rw [Nat.add_comm]
  have l : A.site.c.changeSmall D.site.c A.site.empty = some D.site.empty := z _
  simp only [Named.mapAt,Named.mapStep,p,w,l,Option.bind_eq_bind,
    Option.bind_some,Option.map_some,Option.pure_def]

theorem pair (b : Line D M K T n) (z : A.site.Empty D.site) (j : D.site.Empty A.site)
    {f : α → Option β} {g : β → Option α} (p : f m = some n) (q : g n = some m) :
    Sends (Low A N S m) (Low D M T n) (A.finite D f) (D.finite A g) := by
  have aux {d : α} {x : N.point} (u : At A N S m d x) (k : N.rank x < Small.score 0) :
      ∃ e y, At D M T n e y ∧ M.rank y = N.rank x ∧ A.finite D f d = some e ∧ D.finite A g e = some d := by
    obtain ⟨y,l,i,r,_⟩ := a.src.ready.toCorrect.change_value b.src.ready.toCorrect
      (k.trans ((Small.range (Small.epsilon 0)).mp ⟨0,rfl⟩))
    obtain ⟨e,v⟩ := b.make y
    exact ⟨_,_,v,i,a.send b z p u v l,b.send a j q v u r⟩
  constructor
  · rintro d ⟨x,u,k⟩
    obtain ⟨e,y,v,i,r,t⟩ := aux u k
    exact ⟨_,⟨_,v,i.trans_lt k⟩,r,t⟩
  rintro d e ⟨x,u,k⟩ ⟨y,v,l⟩ h i j t r
  obtain ⟨_,_,w,o,f,_⟩ := aux u k
  obtain ⟨_,_,w',o',f',_⟩ := aux v l
  rw [Option.some.inj (t.symm.trans f),Option.some.inj (r.symm.trans f'),b.order w w',o,o']
  exact (a.order u v).mp h
end Line

theorem minimum_rank {N : Names α} (a : Named.RawOrder N) (x : N.point)
    (k : ∀ y, ¬ y < N.raw x) : N.rank x = 0 := by
  obtain ⟨y,h⟩ := N.initial x 0 bot_le
  exact (le_antisymm (le_of_not_gt (fun i => k _ ((a _ _).mp (h.trans_lt i)))) bot_le)

theorem lineY : Line yRun Y HY SY [4] where
  src := weak_source
  graft := weak_graft
  support := weak_support
  real := R5ZSiteMin.realY.1
  empty := emptyY
  live := rfl
  root _ := rootY
  first _ v := by
    obtain ⟨t,rfl,_⟩ := v.2
    exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))
  zero := by
    obtain ⟨x,k⟩ := R5ZTreeY.zero
    exact ⟨x,k,minimum_rank Named.words_order x (by rw [k];exact fun _ => List.not_lt_nil _)⟩

theorem lineB : Line bRun B HB SB least where
  src := ordinary_source
  graft := ordinary_graft
  support := ordinary_support
  real := R5ZSiteMin.realB.1
  empty := emptyB
  live := rfl
  root _ := rootB
  first d v := le_of_not_gt (fun l => (List.not_lt_nil _ ((R5ZTreeBT.tails_lt v.1.1
    R5ZSiteMin.realB.1.1.1).mp l)))
  zero := by
    obtain ⟨x,k⟩ := R5ZFan.zero_exists
    exact ⟨x,k,R5ZFan.empty.mp k⟩

abbrev LY := Low yRun Y SY [4]
abbrev LB := Low bRun B SB least
abbrev WY := Sweep yRun HY LY
abbrev WB := Sweep bRun HB LB

theorem lines (r : Heads.Forward) (s : Heads.Backward) :
    Sends LY LB (FE r) (GE s) ∧ Sends LB LY (GE s) (FE r) :=
  ⟨lineY.pair lineB weak_empty ordinary_empty (LiftRun.leastY r) (LiftRun.leastB s),
   lineB.pair lineY ordinary_empty weak_empty (LiftRun.leastB s) (LiftRun.leastY r)⟩
end R5ZSiteSweep
