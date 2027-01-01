import R5ZSiteSweepLine

/-! 升层词任取上端。每一对上端又给出可递用的新初段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open LiftRun (ClosedHead yRun bRun toB toY)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {S H P : α → Prop} {T K Q : β → Prop} {A : LiftRun α} {D : LiftRun β}
  {f : α → Option β} {g : β → Option α} {x : α} {y : β}

theorem below (a : SupplyCut H P) (v : P x) {d : α} (h : ClosedHead H x d) : P d := by
  rcases h.2.eq_or_lt with rfl|k
  · exact v
  exact a.down _ _ h.1 v k

theorem Sends.cap (a : Sends P Q f g) (l : SupplyCut H P) (t : SupplyCut K Q)
    (v : P x) (k : f x = some y) : Sends (ClosedHead H x) (ClosedHead K y) f g where
  out d h := by
    obtain ⟨z,p,e,r⟩ := a.out _ (below l v h)
    refine ⟨_,⟨t.sub _ p,?_⟩,e,r⟩
    rcases h.2.eq_or_lt with rfl|u
    · exact (Option.some.inj (e.symm.trans k)).le
    exact (a.lt _ _ (below l v h) v u _ _ e k).le
  lt _ _ u w := a.lt _ _ (below l v u) (below l v w)

theorem Image.segment (a : Image A H S) (p : Free A H S P) (c : SupplyCut S P)
    (v : Sweep A H P x) : Segment A H x :=
  ⟨v.1,fun _ h => a.clear p (below (a.initial p c) v h)⟩

variable {r : Heads.Forward} {s : Heads.Backward} {h : Word} {k : Forest}

theorem downY : SupplyCut HY WY := imageY.initial lineY.free lineY.cut
theorem downB : SupplyCut HB WB := imageB.initial lineB.free lineB.cut

theorem paired (r : Heads.Forward) (s : Heads.Backward) :
    Sends WY WB (toB r) (toY s) ∧ Sends WB WY (toY s) (toB r) :=
  ⟨imageY.lift lineY.free imageB lineB.free (lines r s).1,
    imageB.lift lineB.free imageY lineY.free (lines r s).2⟩

theorem seed (u : WY h) (v : WB k) (j : toB r h = some k) (t : toY s k = some h) : Seed r s h k :=
  ⟨imageY.segment lineY.free lineY.cut u,imageB.segment lineB.free lineB.cut v,
   (paired r s).1.cap downY downB u j,(paired r s).2.cap downB downY v t⟩

theorem realize (r : Heads.Forward) (s : Heads.Backward) {w : List Word} (i : OrderedWord LY w) :
    ∃ h k v, WY h ∧ WB k ∧ Seed r s h k ∧ yRun.raise h = some (⟨[],[]⟩,w) ∧
      bRun.raise k = some (⟨[],[]⟩,v) ∧ w.mapM (FE r) = some v ∧ v.mapM (GE s) = some w ∧
      toB r h = some k ∧ toY s k = some h := by
  obtain ⟨v,z,m,n⟩ := (lines r s).1.words i
  obtain ⟨h,u,e⟩ := imageY.make lineY.free i
  obtain ⟨k,a,p⟩ := imageB.make lineB.free z
  have l : toB r h = some k := imageY.turn lineY.free imageB u a e p m
  have t : toY s k = some h := imageB.turn lineB.free imageY a u p e n
  exact ⟨_,_,_,u,a,seed u a l t,e,p,m,n,l,t⟩

theorem top_least : LY [4] := by
  obtain ⟨x,k,j⟩ := lineY.zero
  exact ⟨x,⟨R5ZYFirst.native_iff.mpr lineY.real.1,by rw [k];rfl⟩,
    j.trans_lt (zero_lt_one.trans (OneY.PairPTO.epsilonAbove_lt 1))⟩

theorem min_letter {d : Word} (v : SY d) : [4] ≤ d := by
  obtain ⟨t,rfl,_⟩ := (R5ZYFirst.native_iff.mp v).1
  exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))

theorem next_word {u w : List α} {m : α} (a : ∀ d ∈ u, m ≤ d) : u < w ++ [m] ↔ u ≤ w := by
  induction w generalizing u with
  | nil =>
    cases u with
    | nil => exact iff_of_true List.Lex.nil le_rfl
    | cons d u =>
      have g : ¬ d::u < [m] := fun l => (a _ (.head _)).not_gt
        ((List.cons_lt_cons_iff.mp l).resolve_right fun q => List.not_lt_nil _ q.2)
      exact iff_of_false g (not_le_of_gt List.Lex.nil)
  | cons d w ih =>
    cases u with
    | nil => exact iff_of_true List.Lex.nil (le_of_lt List.Lex.nil)
    | cons e u =>
      rw [List.cons_append,List.cons_lt_cons_iff,ih (fun _ i => a _ (.tail _ i))]
      conv_rhs => rw [←not_lt,List.cons_lt_cons_iff]
      rcases lt_trichotomy e d with k|rfl|k
      · simp [k,k.not_gt,k.ne']
      · simp
      simp [k,k.not_gt,k.ne']

theorem minB {d : Forest} (u : SB d) : R5ZRenameBT.least ≤ d := by
  obtain ⟨cs,e⟩ := u.1.start
  rw [← R5ZPaste.node_cols d,e]
  cases cs with
  | nil => exact le_rfl
  | cons => exact le_of_lt ((R5Z.Phys.board_lt _ _).mpr (List.Lex.cons List.Lex.nil))

theorem gap {h k : α} {u : List α} {m : α} (a : Image A H S) (l : ∀ {d}, S d → m ≤ d)
    (empty : ∀ d ∈ u, A.site.q.support d = [])
    (v : H h) (t : H k) (p : A.raise h = some (⟨[],[]⟩,u))
    (q : A.raise k = some (⟨[],[]⟩,u ++ [m])) :
    h < k ∧ ∀ d, H d → (d < k ↔ d ≤ h) := by
  have g (d) (z : H d) : d < k ↔ d ≤ h := by
    obtain ⟨b,w,e,i⟩ := a.read _ z
    rw [a.compare _ _ z t _ _ _ e q,next_word (fun _ j => l (i.1 _ j))]
    constructor
    · intro j
      rcases j.eq_or_lt with rfl|j
      · rw [(a.blank _ z _ _ e empty).1] at e
        exact (Option.some.inj ((a.down _ z _ _ e).symm.trans (a.down _ v _ _ p))).le
      exact ((a.compare _ _ z v _ _ _ e p).mpr j).le
    intro j
    rcases j.eq_or_lt with rfl|j
    · exact (Prod.mk.inj (Option.some.inj (e.symm.trans p))).2.le
    exact ((a.compare _ _ z v _ _ _ e p).mp j).le
  exact ⟨(g _ v).mpr le_rfl,g⟩

structure Step (h : Word) (k : Forest) (x : Word) (y : Forest) : Prop where
  strictY : h < x
  strictB : k < y
  left : ∀ d, HY d → (d < x ↔ d ≤ h)
  right : ∀ d, HB d → (d < y ↔ d ≤ k)

structure Stage (r : Heads.Forward) (s : Heads.Backward) (h : Word) (k : Forest) : Prop where
  weak : WY h
  ordinary : WB k
  send : toB r h = some k
  back : toY s k = some h

theorem Stage.seed (a : Stage r s h k) : Seed r s h k :=
  R5ZSiteSweep.seed a.weak a.ordinary a.send a.back

theorem Stage.next (a : Stage r s h k) :
    ∃ x y, Stage r s x y ∧ Step h k x y := by
  obtain ⟨w,e,i⟩ := a.weak.2
  obtain ⟨v,t,m,n⟩ := (lines r s).1.words i
  obtain ⟨k',b,j⟩ := imageB.make lineB.free t
  have eq := Option.some.inj (a.send.symm.trans (imageY.turn lineY.free imageB a.weak b e j m))
  subst k'
  have u : OrderedWord LY (w ++ [[4]]) := by
    refine ⟨List.forall_mem_append.mpr ⟨i.1,List.forall_mem_singleton.mpr top_least⟩,
      List.pairwise_append.mpr ⟨i.2,List.pairwise_singleton _ _,?_⟩⟩
    intro d l;exact List.forall_mem_singleton.mpr (min_letter (lineY.cut.sub _ (i.1 _ l)))
  obtain ⟨x,y,z,p,q,_,l,o,f,_,c,g⟩ := realize r s u
  have same : (w ++ [[4]]).mapM (FE r) = some (v ++ [R5ZRenameBT.least]) := by
    rw [List.mapM_append,m,List.mapM_cons,show FE r [4] = some _ from LiftRun.letterY (LiftRun.leastY r)];rfl
  rw [Option.some.inj (f.symm.trans same)] at o
  obtain ⟨a₁,a₂⟩ := gap imageY min_letter (fun _ d => lineY.free.empty _ (i.1 _ d)) a.weak.1 p.1 e l
  obtain ⟨b₁,b₂⟩ := gap imageB minB (fun _ d => lineB.free.empty _ (t.1 _ d)) b.1 q.1 j o
  exact ⟨x,y,⟨p,q,c,g⟩,a₁,b₁,a₂,b₂⟩
end R5ZSiteSweep
