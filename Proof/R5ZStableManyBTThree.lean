import R5ZStableManyBTMenu
import R5ZStableManyBTHistory
import R5ZStableCrownBTPass
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

open R5ZStableInflate (RootTop first_apply)
open R5ZStableBT (decodeHead encodeHead stable original_run stable_iff)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)

/-- 最后一遍只选逐槽低接不动作的支路。保护及最高档均已结束。 -/
inductive LowRows : ℕ → Stack → Prop where
  | nil {z : ℕ} : LowRows z []
  | cons {z : ℕ} {b : Column} {R : Stack} : LowSkip z b →
      (∀ e ∈ b, LowRows (z+1) e.2.cols) → LowRows (z+1) R → LowRows z (b::R)

def Forward (E U : Forest) : Prop := ∃ J D, RootTop E J ∧ J.cols = []::D.cols ∧ Quiet [[]] D.cols ∧
  ∃ F, Descend [] [] D (menu 0 D) F ∧ U = forest ([]::F.cols) ∧ LowRows 0 U.cols

def Back (U E : Forest) : Prop := LowRows 0 U.cols ∧ ∃ D L,
  U = forest ([]::D.cols) ∧ execute [] [] D = some L ∧
  Quiet [[]] (finalBody 0 D L).cols ∧ UndoRoot (forest ([]::(finalBody 0 D L).cols)) E

theorem forward_unique {d : Forest} (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (v : Forward (decodeHead d) E) (w : Forward (decodeHead d) F) : E = F := by
  obtain ⟨J,D,i,e,_,V,a,rfl,_⟩ := v
  obtain ⟨K,G,k,y,_,H,b,rfl,_⟩ := w
  obtain rfl := (first_apply u h f).unique i k
  obtain rfl := cols_inj (List.cons.inj (e.symm.trans y)).2
  rw [descend_unique a b]

theorem back_unique {U : Forest} (v : Back U E) (w : Back U F) : E = F := by
  obtain ⟨_,D,L,rfl,e,_,a⟩ := v
  obtain ⟨_,G,K,y,k,_,b⟩ := w
  obtain rfl := cols_inj (List.cons.inj (Tree.node.inj y)).2
  obtain rfl := Option.some.inj (e.symm.trans k)
  exact undo_unique a b

theorem root_all (form : Formed D) : Phys.body (forest ([]::D.cols)) (R5ZFan.outer 0) = D := by
  have v : ∀ c ∈ D.cols, stays 0 c = true := by
    intro c m
    cases form with
    | node u _ =>
      obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil (u _ m)
      exact decide_eq_true (Nat.zero_le a.1)
  change forest (D.cols.takeWhile (stays 0)) = _
  have w := List.takeWhile_append_of_pos v (l₂:=[])
  simp only [List.append_nil,List.takeWhile_nil] at w
  rw [w,unpack]

structure RealTable (D : Forest) : Prop where
  form : Formed D
  path : Roads (forest ([]::D.cols))
  sib : SameFather (forest ([]::D.cols))
  last : LastB (forest ([]::D.cols))
  top : TopTwo (forest ([]::D.cols))
  ends : Ends (forest ([]::D.cols))
  fourth : ActualFourth (forest ([]::D.cols))
  surface : ∀ s ∈ menu 0 D, Surface (forest ([]::D.cols)) (R5ZFan.outer 0) s

theorem root_run (h : RealTable D) :
    ∃! L, execute [] [] D = some L ∧ Host [] [] ∧ HistLocal.Physical [] [] D L ∧ Versions [] [] D L ∧
      ∀ B T, ScanTo [[]] (finalBody 0 D L).cols B T → RowsOK B (forest T) := by
  have st : StackAt (forest ([]::D.cols)) (R5ZFan.outer 0) [] := ⟨rfl,by simp⟩
  have p := versions_at h.path h.sib h.last h.top h.ends h.fourth st (b:=[]) rfl .stop
  have i := entrance h.path h.sib h.last h.top h.ends st (b:=[]) rfl .stop
  have q := store_at h.path h.sib h.last st (b:=[]) rfl
  rw [root_all h.form] at p i q
  obtain ⟨L,⟨e,_,a,y⟩,_⟩ := p h.surface
  have init := (i h.surface).1
  exact ⟨L,⟨e,init.1.host,HistLocal.physical init.1 init.2.1 init.2.2.1 q e,a,y⟩,
    fun _ v => Option.some.inj (v.1.symm.trans e)⟩

/-- 从实际入场表计算 L。对恢复后的实头首笔与余段形式、低接无动作、菜单和整棵条件分别验收。 -/
theorem three (table : RealTable D) :
    ∃! L, execute [] [] D = some L ∧ Finished [] [] D L ∧ Versions [] [] D L ∧
      let J := finalBody 0 D L
      let U := forest ([]::D.cols)
      (∀ B T, ScanTo [[]] J.cols B T → RowsOK B (forest T)) ∧
      ∀ d, RealHead d → stable d = true → FiniteLeaves d → RootTop (decodeHead d) (forest ([]::J.cols)) →
        Quiet [[]] J.cols → LowRows 0 U.cols → (∀ t ∈ L, Faces [] [] t) → Listed [] [] D L (menu 0 J) →
        (∀ V, Forward (decodeHead d) V ↔ V = U) ∧ (∀ E, Back U E ↔ E = decodeHead d) ∧
        (∀ e, (∃ E, Back U E ∧ encodeHead E = e) ↔ e = d) := by
  obtain ⟨L,⟨e,host,p,a,y⟩,_⟩ := root_run table
  refine ⟨L,⟨e,p.finished,a,y,?_⟩,fun _ v => Option.some.inj (v.1.symm.trans e)⟩
  intro d u h f step quiet low face all
  let U := forest ([]::D.cols)
  have k := (rebuild host p e face all D).mpr rfl
  have g : Forward (decodeHead d) U := ⟨_,_,step,rfl,quiet,_,k,rfl,low⟩
  have r : Back U (decodeHead d) := ⟨low,D,L,rfl,e,quiet,(root_back u h f step).1⟩
  have eq := (original_run u.1 (stable_iff.mp h).2.2.2).2.2.1
  refine ⟨fun _ => ⟨fun v => forward_unique u h f v g,by rintro rfl;exact g⟩,
    fun _ => ⟨fun v => back_unique v r,by rintro rfl;exact r⟩,fun _ => ⟨?_,?_⟩⟩
  · rintro ⟨E,b,rfl⟩;rw [back_unique b r,eq]
  rintro rfl;exact ⟨_,r,eq⟩
end R5ZStableManyBT
