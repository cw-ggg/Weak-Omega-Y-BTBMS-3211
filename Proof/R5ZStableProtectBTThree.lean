import R5ZStableProtectBTStart
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}
open R5ZStableInflate (RootTop first_apply)
open R5ZStableBT (original_run stable_iff)

/-- 最高档只限制空根以外的实际公用位，无低接和保护门前提。 -/
inductive TopRest : Stack → Stack → Prop where
  | nil {A : Stack} : TopRest A []
  | cons {A T : Stack} {b : Column} : (Public (A ++ [b]) A.length →
      mark (priceRow A.length b) = none ∧ pureTop A.length b (forest T) = none) →
      (∀ e ∈ b, TopRest (A ++ [b]) e.2.cols) → TopRest (A ++ [b]) T → TopRest A (b::T)

/-- 空根本身不作为非空列送入 RowsOK。 -/
def Inflate (E V : Forest) := ∃ (K J D : Forest), RootTop E (forest ([]::K.cols)) ∧ TopRest [[]] K.cols ∧
  Post PutGuard [[]] K.cols J.cols ∧ Descend [] [] J (menu 0 J) D ∧ LowPost [] ([]::D.cols) V.cols

def Deflate (V E : Forest) := ∃ (D K : Forest) (L : List Patch), LowPre [] V.cols ([]::D.cols) ∧
  execute [] [] D = some L ∧ Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols ∧ TopRest [[]] K.cols ∧
  UndoRoot (forest ([]::K.cols)) E

theorem inflate_unique (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (a : Inflate (decodeHead d) E) (b : Inflate (decodeHead d) F) : E = F := by
  obtain ⟨_,_,_,p,_,i,r,y⟩ := a
  obtain ⟨_,_,_,q,_,j,s,z⟩ := b
  obtain rfl := cols_inj (List.cons.inj (Tree.node.inj ((first_apply u h f).unique p q))).2
  obtain rfl := cols_inj (post_unique (r:=PutGuard) put_single i j)
  obtain rfl := descend_unique r s
  exact cols_inj (low_post_unique y z)

theorem deflate_unique (a : Deflate V E) (b : Deflate V F) : E = F := by
  obtain ⟨_,_,_,p,i,r,_,y⟩ := a
  obtain ⟨_,_,_,q,j,s,_,z⟩ := b
  obtain rfl := cols_inj (List.cons.inj (low_pre_unique p q)).2
  obtain rfl := Option.some.inj (i.symm.trans j)
  obtain rfl := cols_inj (pre_unique (r:=ReadGuard) read_single r s)
  exact undo_unique y z

theorem root_low (h : CanLow 0 [[]] R) : CanLow 0 [] ([]::R) := by
  have z : ∀ c, LiftSlots ([] ++ [[]]) [] c → c = [] := by
    intro c y;exact List.map_eq_nil_iff.mp y.1.symm
  refine .cons (by simp) (fun c y => by rw [z c y];exact h) ?_
  intro c y;rw [z c y]
  exact ⟨by simp [LocalParent],by intro _ _ _ g;have q := g.2;contradiction⟩

def Visits (R : Stack) := GuardTests [[]] R ∧ Bounded [[]] R

def Result (d V : Forest) := (∀ U, Inflate (decodeHead d) U ↔ U = V) ∧
  (∀ E, Deflate V E ↔ E = decodeHead d) ∧ (∀ e, (∃ E, Deflate V E ∧ encodeHead E = e) ↔ e = d)

/-- 从保护逆遍入场实段构造根日志、同层终表和低接终表。判定最高档匹配放在这三者确定之后。 -/
theorem three (body : PhysBT.body 0 D.cols = D) (seed : Seed [] [] D) (check : VisitCheck [] [] D)
    (low : CanLow 0 [[]] D.cols) :
    ∃! L, execute [] [] D = some L ∧ Finished [] [] D L ∧ Versions [] [] D L ∧
      let J := finalBody 0 D L
      RowsOK [[]] J ∧ (Visits J.cols → ∃! K : Forest, Pre ReadGuard [[]] J.cols K.cols ∧
        Post PutGuard [[]] K.cols J.cols ∧ ∃! V : Forest, LowPost [] ([]::D.cols) V.cols ∧
          LowPre [] V.cols ([]::D.cols) ∧ ∀ d, RealHead d → stable d = true → FiniteLeaves d →
            RootTop (decodeHead d) (forest ([]::K.cols)) → TopRest [[]] K.cols → Result d V) := by
  obtain ⟨L,⟨run,fin,versions,rows,root⟩,_⟩ := start_log (A:=[]) (b:=[]) body seed check
  refine ⟨_,⟨run,fin,versions,rows,?_⟩,fun _ y => Option.some.inj (y.1.symm.trans run)⟩
  rintro ⟨test,bound⟩
  have first : RowsOK [[]] (forest (finalBody 0 D L).cols) := by rw [unpack];exact rows
  obtain ⟨T,⟨pre,post⟩,_⟩ := complete_guard first test bound
  obtain ⟨S,⟨fw,bw⟩,_⟩ := low_round (root_low low) le_rfl
  refine ⟨forest T,⟨pre,post,forest S,⟨fw,(bw _).mpr rfl,?_⟩,
    fun _ v => cols_inj (low_post_unique v.1 fw)⟩,
    fun _ z => cols_inj (pre_unique (r:=ReadGuard) read_single z.1 pre)⟩
  intro d u h f step rest
  have forth : Inflate (decodeHead d) (forest S) := ⟨forest T,_,D,step,rest,post,(root _).mpr rfl,fw⟩
  have back : Deflate (forest S) (decodeHead d) := ⟨D,forest T,_,(bw _).mpr rfl,run,pre,rest,(root_back u h f step).1⟩
  have eq := (original_run u.1 (stable_iff.mp h).2.2.2).2.2.1
  refine ⟨fun _ => ⟨fun v => inflate_unique u h f v forth,by rintro rfl;exact forth⟩,
    fun _ => ⟨fun v => deflate_unique v back,by rintro rfl;exact back⟩,fun _ => ⟨?_,?_⟩⟩
  · rintro ⟨E,b,rfl⟩;rw [deflate_unique b back,eq]
  rintro rfl;exact ⟨_,back,eq⟩
end R5ZStableProtectBT
