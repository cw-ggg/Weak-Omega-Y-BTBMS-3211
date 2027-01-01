import R5ZFrontBTWindowRoot

/-! 在取得许可之前，分开给出三遍实算、共尾截界与取得许可的条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontBTWindow
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT
open R5Z.History R5Z.HistRun R5Z.HistLocal R5ZStableProtectBT
open R5ZFrontBTGate (Shape Provisional Window Deferred)
open R5ZStableBT (decodeHead encodeHead)
open R5ZStableInflate (RootTop)
open R5ZStableManyBT (descend_unique Descend Versions RowsOK)
open R5ZZoneBTRun (RealHead)
variable {D E F G J K V H : Forest} {s : List Key} {L : List Patch}

theorem up_unique (a : Inflate D E) (b : Inflate D F) : E = F := by
  obtain ⟨_,_,_,p,_,i,r,y⟩ := a
  obtain ⟨_,_,_,q,_,j,t,z⟩ := b
  obtain rfl := cols_inj (List.cons.inj (Tree.node.inj (top_unique p q))).2
  obtain rfl := cols_inj (post_unique (r:=PutGuard) put_single i j)
  obtain rfl := descend_unique r t
  exact cols_inj (low_post_unique y z)

theorem real (p : Provisional H) (w : Window H) (d : Deferred H) : RealHead H := by
  obtain ⟨x,e⟩ := R5ZPaste.check_iff.mp (R5ZRaisedBT.local_iff.mp
    ⟨p.legal,(R5ZFrontBTGate.returns_iff p).mpr d,w⟩)
  have k := p.toShape.strong
  rw [e] at k
  have h := R5ZRaiseImageBT.real k
  rw [←e] at h
  change RealHead (encodeHead (decodeHead H)) at h
  rwa [(R5ZFrontBTGate.original p.toShape).2.2] at h

theorem both (s : Shape H) (a : Inflate (decodeHead H) V) (b : Deflate V (decodeHead H)) :
    Result H V := by
  have eq := (R5ZFrontBTGate.original s).2.2
  refine ⟨fun _ => ⟨fun t => up_unique t a,by rintro rfl;exact a⟩,
    fun _ => ⟨fun t => deflate_unique t b,by rintro rfl;exact b⟩,fun _ => ⟨?_,?_⟩⟩
  · rintro ⟨E,r,rfl⟩;rw [deflate_unique r b,eq]
  rintro rfl;exact ⟨_,b,eq⟩

def Outcome (D : Forest) (L : List Patch) (K V H : Forest) :=
  (Window H ↔ gate H ≠ none ∨ readTest D L = true) ∧
  (gate H ≠ none ∨ readTest D L = true → Deferred H → RealHead H) ∧
  (TopRest [[]] K.cols → Result H V)

theorem outcome (p : Provisional H) (top : RootTop (decodeHead H) (forest ([]::K.cols)))
    (run : execute [] [] D = some L) (tr : Trace [] [] D L)
    (pre : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (post : Post PutGuard [[]] K.cols (finalBody 0 D L).cols)
    (down : Descend [] [] (finalBody 0 D L) (menu 0 (finalBody 0 D L)) D)
    (lo : LowPost [] ([]::D.cols) V.cols) (back : LowPre [] V.cols ([]::D.cols)) :
    Outcome D L K V H := by
  have cut := guard_iff p tr pre top
  refine ⟨cut,fun h => real p (cut.mpr h),?_⟩
  intro rest
  have up : Inflate (decodeHead H) V := ⟨K,_,D,top,rest,post,down,lo⟩
  exact both p.toShape up ⟨D,K,L,back,run,pre,rest,root_inverse p top⟩

theorem three (seed : Seed [] [] D) (check : VisitCheck [] [] D) (low : CanLow 0 [[]] D.cols) :
    ∃! L, execute [] [] D = some L ∧ Finished [] [] D L ∧ Versions [] [] D L ∧
      let J := finalBody 0 D L
      RowsOK [[]] J ∧ (Visits J.cols → ∃! K : Forest, Pre ReadGuard [[]] J.cols K.cols ∧
        Post PutGuard [[]] K.cols J.cols ∧ ∃! V : Forest, LowPost [] ([]::D.cols) V.cols ∧
          LowPre [] V.cols ([]::D.cols) ∧ ∀ H, Provisional H →
            RootTop (decodeHead H) (forest ([]::K.cols)) → Outcome D L K V H) := by
  have body : PhysBT.body 0 D.cols = D := by
    have e := R5ZStableManyBT.root_all seed.start.entry.fit.1
    have y : stays 0 = PhysBT.below 0 := by
      funext a;cases a with
      | nil => rfl
      | cons a W => cases a;rfl
    change forest (D.cols.takeWhile (stays 0)) = D at e
    rw [y] at e;exact e
  obtain ⟨L,⟨run,fin,versions,rows,root⟩,_⟩ := start_log (A:=[]) (b:=[]) body seed check
  refine ⟨_,⟨run,fin,versions,rows,?_⟩,fun _ y => Option.some.inj (y.1.symm.trans run)⟩
  rintro ⟨tests,bound⟩
  have first : RowsOK [[]] (forest (finalBody 0 D L).cols) := by rw [unpack];exact rows
  obtain ⟨T,⟨pre,post⟩,_⟩ := complete_guard first tests bound
  obtain ⟨S,⟨fw,bw⟩,_⟩ := low_round (root_low low) le_rfl
  refine ⟨forest T,⟨pre,post,forest S,⟨fw,(bw _).mpr rfl,?_⟩,
    fun _ v => cols_inj (low_post_unique v.1 fw)⟩,
    fun _ z => cols_inj (pre_unique (r:=ReadGuard) read_single z.1 pre)⟩
  intro H p top
  exact outcome p top run fin.trace pre post ((root _).mpr rfl) fw ((bw _).mpr rfl)
end R5ZFrontBTWindow
