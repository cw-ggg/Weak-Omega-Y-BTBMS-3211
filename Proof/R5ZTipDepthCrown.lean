import R5ZTipDepthBudget
import R5ZStableEntryY

namespace R5ZTipDepth
open R5Z.Cantor R5Z.Cantor.Queries R5ZHeadWF
open LiftRun (yRun bRun)
set_option maxHeartbeats 1800000
variable {X Y : Type} [LinearOrder X] {A : LiftRun X} {D : LiftRun Y} {P : Machine X Y}
  {H S T : X → Prop} {N : Names X} {x c : X} {b : Named.Books X X} {w : List X}

/-- 空词不需要比较，非空词只取首字母一枚根。 -/
def top (A : LiftRun X) (w : List X) : List X :=
  match w with
  | [] => []
  | d::_ => match A.site.tree d with
    | .tail _ => []
    | .node h _ _ => [h]

structure Crown (A : LiftRun X) (H : X → Prop) : Prop where
  roots : ∀ {x}, H x → ∀ {b w}, A.raise x = some (b,w) → ∀ {c}, x < c →
    ((∀ h, A.Calls b w h → h < c) ↔ ∀ h ∈ top A w, h < c)

theorem crown_of (s : A.site.Source N S T) (o : w.Pairwise (fun d e => e ≤ d))
    (a : ∀ d ∈ w, S d) (u : ∀ h ∈ b.high, h < c) :
    (∀ h, A.Calls b w h → h < c) ↔ ∀ h ∈ top A w, h < c := by
  cases w with
  | nil => simp [top,LiftRun.Calls]; exact u
  | cons d w =>
    have v := a d List.mem_cons_self
    obtain ⟨j,t,e⟩ := s.one d v
    rw [top,e]
    constructor
    · intro k
      exact List.forall_mem_singleton.mpr (k _ (.inr ⟨_,List.mem_cons_self,by rw [e];exact .head _⟩))
    intro lower h i
    rcases i with m | ⟨y,m,l⟩
    · exact u h m
    have yv := a _ m
    have yd : y ≤ d := by
      rcases List.mem_cons.mp m with rfl|k
      · exact le_rfl
      exact (List.pairwise_cons.mp o).1 _ k
    obtain ⟨k,r,f⟩ := s.one y yv
    have kj : k ≤ j := by
      rcases yd.eq_or_lt with rfl | lt
      · exact le_of_eq (Named.node.inj (f.symm.trans e)).1
      have i := (s.order _ _ yv v).mp lt
      rw [f,e] at i
      cases i with
      | head z => exact z.le
      | kids | rest => exact le_rfl
    have z := (s.good y yv).ordered _ List.mem_cons_self
    rw [f] at l z
    change h ∈ k :: (r.heads ++ []) at l
    rw [List.append_nil] at l
    apply lt_of_le_of_lt _ (lower j List.mem_cons_self)
    cases z with
    | node _ _ cap _ =>
      rcases List.mem_cons.mp l with rfl|g
      · exact kj
      exact (cap _ g).trans kj

theorem crownY : Crown yRun yFace.Fin where
  roots := by
    intro x v b w r c l
    obtain ⟨_,_,_,_,a⟩ := R5ZRaisedY.stage v.1
    obtain ⟨ds,_,e,i,_,k,j⟩ := R5ZRaisedInsideY.result a
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans e))
    apply crown_of Site.weak_source _ (fun _ m => (j _ m).1) (fun _ m => (k _ m).2.1.trans l)
    rcases i with t|t
    · rw [t];exact .nil
    have o := t.2.1
    unfold R5Z.Letter.Sorted at o
    exact o.imp (fun {_ _} p => le_of_not_gt p)

theorem crownB : Crown bRun bFace.Fin where
  roots := by
    intro x v b w r c l
    obtain ⟨y,g,a⟩ := R5ZRaisedBT.raise v.1.1
    change LiftRun.upB x = _ at r
    rw [LiftRun.upB,R5ZRaisedBT.word,g,Option.map_some,Option.map_some] at r
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj r)
    obtain ⟨o,j,_⟩ := R5ZRaisedBT.valid_iff.mp (R5ZRaiseNativeBT.read a v.1).1.1
    exact crown_of Site.ordinary_source o j fun _ m => (R5ZRaiseDescBT.highRank v.1.1 m).2.1.trans l

/-- 在稳定头 c 之后、下一稳定头为止的所有实际参数。 -/
inductive Inside (A : LiftRun X) (P : Machine X Y) (c : X) : X → Prop where
  | start {x : X} : x ∈ inner P c → Inside A P c x
  | next {x y : X} : Inside A P c x → A.stable x = false → y ∈ children A P x → Inside A P c y

variable (q : Closed A D P H) (v : H c) (t : A.stable c = true)
include q v t

omit [LinearOrder X] in
theorem inside_valid (i : Inside A P c x) : H x := by
  induction i with
  | start m => exact q.valid c v t _ m
  | next _ _ m ih => exact valid q ih m

/-- 只对升层首字母的根提出一次严格比较。高名表、同词余字及所有树内节点自动。 -/
theorem interval_iff (k : Crown A H) :
    (∀ y, Inside A P c y → y < c) ↔
    (∀ y ∈ inner P c, y < c) ∧
    (∀ y, Inside A P c y → y < c → A.stable y = false → ∀ b w, A.raise y = some (b,w) →
      ∀ h ∈ top A w, h < c) := by
  constructor
  · intro a
    refine ⟨fun _ m => a _ (.start m),?_⟩
    intro y i l s b w e
    have u := inside_valid q v t i
    apply (k.roots u e l).mp
    intro h m
    exact a h (.next i s (by rw [raised s e];exact (q.toLift.mem u s e _).mpr m))
  rintro ⟨a,j⟩ y i
  induction i with
  | start m => exact a _ m
  | @next x y i s m ih =>
    have u := inside_valid q v t i
    obtain ⟨b,w,r⟩ := q.drop.raise x u s
    rw [raised s r] at m
    exact (k.roots u r ih).mpr (j _ i ih s _ _ r) _ ((q.toLift.mem u s r _).mp m)

omit [LinearOrder X] in
theorem in_returns : x ∈ returns A P c ↔ Inside A P c x ∧ A.stable x = true := by
  rw [returns_iff q v t,stable t]
  constructor
  · rintro ⟨h,m,f⟩
    refine ⟨?_,(first_valid q (q.valid _ v t _ m) f).2⟩
    have i : Inside A P c h := .start m
    clear m
    induction f with
    | stop => exact i
    | more s l _ ih => exact ih (.next i s l)
  rintro ⟨p,a⟩
  suffices j : ∀ z, Inside A P c z → First A P z x → ∃ h ∈ inner P c, First A P h x from
    j _ p (.stop a)
  intro z i
  induction i with
  | start m => exact fun f => ⟨_,m,f⟩
  | next _ s m ih => exact fun f => ih (.more s m f)

theorem check_of_interval (l : ∀ y, Inside A P c y → y < c) : check A P c = true := by
  exact check_iff.mpr fun _ m => l _ ((in_returns q v t).mp m).1

end R5ZTipDepth
