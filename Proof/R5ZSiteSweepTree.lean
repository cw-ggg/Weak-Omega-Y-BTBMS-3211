import R5ZSiteSweepStep

/-! 空支撑头配对在整棵字母树上等于实际有限运输。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open LiftRun (Capped ClosedHead yRun bRun toB toY)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {P S H : α → Prop} {Q T K : β → Prop} {f : α → Option β} {g : β → Option α}
  {A : LiftRun α} {D : LiftRun β} {N : Names α} {M : Names β}

def Dry (A : LiftRun α) (P : α → Prop) (d : α) := P d ∧ A.site.q.support d = []

omit [LinearOrder α] [LinearOrder β] in
theorem empty_on {xs : List α} (e : xs = []) : On N M f xs := by
  subst xs;exact ⟨by simp,by simp⟩

omit [LinearOrder β] in
theorem finite_eq {i : BlockMap α β} (a : A.site.Source N S H) (p : A.site.Support S)
    (k : ∀ h, H h → ∀ z, A.site.q.applyBlock i z h = f h) {d : α} (u : Dry A S d) :
    A.site.q.applyBlock (A.site.letter D.site i) (A.site.c.moveSmall D.site.c) d = A.finite D f d := by
  rw [a.apply p u.1 (by rw [u.2];simp),direct,LiftRun.finite]
  exact congrArg (Option.map _) (LiftRun.same (fun h m => k _ (a.real _ u.1 h m) _))

theorem Sends.block {E : Face α} {F : Face β} (a : E.Model N) (b : F.Model M)
    (l : ∀ h, P h → E.real h ∧ E.q.support h = [])
    (r : ∀ h, Q h → F.real h ∧ F.q.support h = []) (z : Sends P Q f g) :
    ∀ h, P h → ∀ k, E.q.applyBlock (E.alphabet F f) k h = f h := by
  intro h u k
  obtain ⟨t,v,e,_⟩ := z.out _ u
  exact (LiftRun.empty_head a b (l _ u).1 (r _ v).1 (l _ u).2 (r _ v).2 e k).trans e.symm

theorem Sends.law {i : BlockMap α β}
    (z : Sends P Q f g) (e : ∀ h, P h → ∀ k, A.site.q.applyBlock i k h = f h)
    (r : ∀ h, Q h → D.site.q.support h = []) :
    BlockLaw A.site.q N P D.site.q M Q i where
  valid d h k _ := by
    obtain ⟨y,v,t,_⟩ := z.out _ h
    exact ⟨_,(e d h k).trans t,v,by rw [r _ v];simp⟩
  lt d h u v t k _ _ _ a b := z.lt _ _ u v t _ _ ((e _ u k).symm.trans a) ((e _ v k).symm.trans b)

theorem head_pair {i : BlockMap α β} {j : BlockMap β α}
    (z : Sends P Q f g) (w : Sends Q P g f)
    (l : ∀ h, P h → A.site.q.support h = []) (r : ∀ h, Q h → D.site.q.support h = [])
    (e : ∀ h, P h → ∀ k, A.site.q.applyBlock i k h = f h)
    (t : ∀ h, Q h → ∀ k, D.site.q.applyBlock j k h = g h) :
    Pair A.site.q N P D.site.q M Q i j := by
  refine ⟨z.law e r,w.law t l,?_⟩
  intro h u k _ y a m _
  obtain ⟨_,v,p,q⟩ := z.out _ u
  obtain rfl := Option.some.inj (a.symm.trans ((e _ u k).trans p))
  exact (t _ v m).trans q

theorem dry_out {i : BlockMap α β}
    (a : A.site.Source N S H) (p : A.site.Support S)
    (k : ∀ h, H h → ∀ z, A.site.q.applyBlock i z h = f h)
    (l : BlockLaw A.site.q N S D.site.q M T (A.site.letter D.site i)) {d : α} (v : Dry A S d) :
    ∃ y, Dry D T y ∧ A.finite D f d = some y := by
  obtain ⟨y,e,u,r⟩ := l.valid _ v.1 (A.site.c.moveSmall D.site.c) (empty_on v.2)
  refine ⟨y,⟨u,List.eq_nil_iff_forall_not_mem.mpr ?_⟩,(finite_eq a p k v).symm.trans e⟩
  intro x m;obtain ⟨_,h,_⟩ := r x m;rw [v.2] at h;contradiction

theorem trees {i : BlockMap α β} {j : BlockMap β α}
    (a : A.site.Source N S H) (b : D.site.Source M T K)
    (p : A.site.Support S) (q : D.site.Support T)
    (u : A.site.Graft N S H) (v : D.site.Graft M T K)
    (m : A.site.Empty D.site) (n : D.site.Empty A.site)
    (l : Pair A.site.q N H D.site.q M K i j)
    (e : ∀ h, H h → ∀ z, A.site.q.applyBlock i z h = f h)
    (t : ∀ h, K h → ∀ z, D.site.q.applyBlock j z h = g h) :
    Sends (Dry A S) (Dry D T) (A.finite D f) (D.finite A g) := by
  have z := Site.pair a b p q v m u n l
  constructor
  · intro d w
    obtain ⟨y,r,h⟩ := dry_out a p e z.left w
    refine ⟨_,r,h,?_⟩
    rw [← finite_eq b q t r]
    exact z.recover _ w.1 _ (empty_on w.2) _ ((finite_eq a p e w).trans h) _ (by rw [w.2];simp)
  intro d h w r k x y g i
  exact z.left.lt _ _ w.1 r.1 k _ (empty_on (by rw [w.2,r.2];rfl)) _ _
    ((finite_eq a p e w).trans g) ((finite_eq a p e r).trans i)

abbrev HY := R5ZZoneYRun.RealHead
abbrev HB := R5ZZoneBTRun.RealHead
abbrev SY := R5ZYFirst.Native
abbrev SB := R5ZSupportBT.Supplied

theorem rootY {h : Word} (u : HY h) : ySite.tree h = .node h (.tail []) (.tail []) := by
  have g := R5ZTreeY.Graph.node u (.tail R5ZTreeY.zero) (.tail R5ZTreeY.zero)
  rw [show R5ZTreeY.raw [] [] = [] from rfl,List.append_nil] at g
  exact g.exec

theorem rootB {h : Forest} (u : HB h) : bSite.tree h = .node h (.tail .empty) (.tail .empty) := by
  have g := R5ZTreeBT.tree_pack (R5ZTreeSB.clean u) (.tail (.inl rfl)) (n:=2) le_rfl
  rw [R5ZTreeBT.pack_eq (by exact le_rfl),R5ZTreeBT.join] at g
  change R5ZTreeBT.tree (.node (h.cols ++ [])) = _ at g
  rw [List.append_nil,R5ZPaste.node_cols] at g
  exact g

structure Segment (A : LiftRun α) (H : α → Prop) (x : α) : Prop where
  real : H x
  clear : ∀ d, ClosedHead H x d → A.site.q.support d = [] ∧ A.stable d = false

structure Seed (r : Heads.Forward) (s : Heads.Backward) (x : Word) (y : Forest) : Prop where
  left : Segment yRun HY x
  right : Segment bRun HB y
  out : Sends (ClosedHead HY x) (ClosedHead HB y) (toB r) (toY s)
  back : Sends (ClosedHead HB y) (ClosedHead HY x) (toY s) (toB r)

abbrev TY (x : Word) := Capped ySite SY x
abbrev TB (y : Forest) := Capped bSite SB y
abbrev DY (x : Word) := Dry yRun (TY x)
abbrev DB (y : Forest) := Dry bRun (TB y)

variable {r : Heads.Forward} {s : Heads.Backward} {x : Word} {y : Forest}

theorem freeY (a : Segment yRun HY x) : Free yRun HY SY (DY x) where
  sub _ u := u.1.1
  empty _ u := u.2
  live d u h := (a.clear _ ⟨h,u.1.2 d (by rw [rootY h];exact .head _)⟩).2

theorem freeB (a : Segment bRun HB y) : Free bRun HB SB (DB y) where
  sub _ u := u.1.1
  empty _ u := u.2
  live d u h := (a.clear _ ⟨h,u.1.2 d (by rw [rootB h];exact .head _)⟩).2

abbrev FE (r : Heads.Forward) := yRun.finite bRun (toB r)
abbrev GE (s : Heads.Backward) := bRun.finite yRun (toY s)

theorem Seed.maps (a : Seed r s x y) :
    (∀ h, ClosedHead HY x h → ∀ k, weak.applyBlock (yFace.alphabet bFace (toB r)) k h = toB r h) ∧
    (∀ h, ClosedHead HB y h → ∀ k, ordinary.applyBlock (bFace.alphabet yFace (toY s)) k h = toY s h) := by
  have l : ∀ h, ClosedHead HY x h → yFace.real h ∧ yFace.q.support h = [] := fun _ i => ⟨i.1,(a.left.clear _ i).1⟩
  have j : ∀ h, ClosedHead HB y h → bFace.real h ∧ bFace.q.support h = [] := fun _ i => ⟨i.1,(a.right.clear _ i).1⟩
  exact ⟨a.out.block Heads.weak_model Heads.ordinary_model l j,a.back.block Heads.ordinary_model Heads.weak_model j l⟩

theorem Seed.pair (a : Seed r s x y) : Pair weak Y (ClosedHead HY x) ordinary B (ClosedHead HB y)
    (yFace.alphabet bFace (toB r)) (bFace.alphabet yFace (toY s)) :=
  head_pair (A:=yRun) (D:=bRun) a.out a.back (fun _ i => (a.left.clear _ i).1)
    (fun _ i => (a.right.clear _ i).1) a.maps.1 a.maps.2

theorem Seed.letters (a : Seed r s x y) : Pair weak Y (TY x) ordinary B (TB y)
    (Heads.letterY (toB r)) (Heads.letterB (toY s)) :=
  Site.pair (LiftRun.cap_source weak_source) (LiftRun.cap_source ordinary_source)
    (fun _ u => weak_support _ u.1) (fun _ u => ordinary_support _ u.1)
    (LiftRun.cap_graft ordinary_graft) weak_empty (LiftRun.cap_graft weak_graft) ordinary_empty a.pair

theorem Seed.finite (a : Seed r s x y) : Sends (DY x) (DB y) (FE r) (GE s) :=
  trees (A:=yRun) (D:=bRun) (LiftRun.cap_source weak_source) (LiftRun.cap_source ordinary_source)
    (fun _ u => weak_support _ u.1) (fun _ u => ordinary_support _ u.1)
    (LiftRun.cap_graft weak_graft) (LiftRun.cap_graft ordinary_graft) weak_empty ordinary_empty a.pair a.maps.1 a.maps.2

theorem Seed.inverse (a : Seed r s x y) : Sends (DB y) (DY x) (GE s) (FE r) := by
  have h := head_pair (A:=bRun) (D:=yRun) (N:=B) (M:=Y) a.back a.out
    (fun _ i => (a.right.clear _ i).1) (fun _ i => (a.left.clear _ i).1) a.maps.2 a.maps.1
  exact trees (A:=bRun) (D:=yRun) (LiftRun.cap_source ordinary_source) (LiftRun.cap_source weak_source)
    (fun _ u => ordinary_support _ u.1) (fun _ u => weak_support _ u.1)
    (LiftRun.cap_graft ordinary_graft) (LiftRun.cap_graft weak_graft) ordinary_empty weak_empty h a.maps.2 a.maps.1

abbrev UY (x : Word) := Sweep yRun HY (DY x)
abbrev UB (y : Forest) := Sweep bRun HB (DB y)

theorem Seed.promote (a : Seed r s x y) :
    Sends (UY x) (UB y) (toB r) (toY s) ∧ Sends (UB y) (UY x) (toY s) (toB r) :=
  ⟨imageY.lift (freeY a.left) imageB (freeB a.right) a.finite,
   imageB.lift (freeB a.right) imageY (freeY a.left) a.inverse⟩
end R5ZSiteSweep
