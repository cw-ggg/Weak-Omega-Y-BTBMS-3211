import R5ZFrontBTReturnGuard
import R5ZStableProtectBTThree

/-! 最高遍逆算只投影首棵高段。保留冠和删除冠都把同胞放回原有位置。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
open R5ZStableCrownBT (UndoRoot UndoShift)
open R5ZStableProtectBT (Pre ReadGuard Seed)
open R5ZStableManyBT (RowsOK)
open R5Z.HistRun (Fit fit_append fit_cons fit_shift unpack execute finalBody Patch)
open R5ZStableBT (decodeHead)
open R5ZFrontBTGate (Provisional)
variable {F G H V X W K D J : Forest} {s : List Key} {R : Stack} {L : List Patch}

theorem Contains.refl (z : ℕ) (F : Forest) : Contains z F F := fun _ a _ => ⟨_,a,List.prefix_refl _⟩

theorem selected (b : Column) (f : Fit 1 J) (e : J.cols.head? = some b)
    (v : At 1 (project 0 (forest (HistRun.top 1 s J.cols.tail))) X) (ne : X ≠ Tree.empty) : From 1 J X := by
  obtain ⟨T,t⟩ := List.head?_eq_some_iff.mp e
  rw [t,List.tail_cons] at v
  rw [←unpack J,t] at f ⊢
  have m := (fit_cons.mp f).2
  have pre : (HistRun.top 1 s T) <+: T := (HistRun.read_high _ _ _ _).1
  have a : Formed (forest (HistRun.top 1 s T)) := Protect.shorter_formed m.1 pre.subset
  have h : From 2 (forest (HistRun.top 1 s T)) X := by
    rcases crop 0 a with ⟨Y,q⟩|⟨Y,q⟩
    · rw [q,project_shift] at v
      rw [q];exact ⟨_,v.moveMany (Nat.zero_le 1) 1,List.prefix_refl _⟩
    rw [q.project] at v
    exact hit_from (A:=[[]]) (by simp) q (.inl rfl) v ne
  obtain ⟨Y,i,j⟩ := h
  obtain ⟨Z,k,l⟩ := i.extend (G:=forest T) pre
  exact ⟨_,at_cons.mpr (.inr (.inr k)),j.trans l⟩

theorem undo_shift (f : Fit 1 J) (d : Fit 1 D) (r : UndoShift s J D) : Contains 1 D J := by
  have a := r.2
  split at a
  · rename_i h
    dsimp only at a
    split at a
    · subst D;exact .refl _ _
    obtain ⟨V,W,_,w,rfl⟩ := a
    rw [fit_append,unpack,unpack,fit_shift le_rfl] at d
    intro X i ne
    rcases i.separate d.2 with k|k
    · rw [unpack] at k;exact selected _ f h k ne
    split at w
    · have eq : J.cols = (headColumn 0 1 [] s :: V.cols) ++ (shift 1 (headColumn 0 1 [] s :: V.cols).length W).cols := by
        obtain ⟨T,t⟩ := List.head?_eq_some_iff.mp h
        rw [t,List.tail_cons] at w
        rw [t];exact congrArg _ w
      rw [← unpack J,eq]
      exact ⟨_,(k.moveMany le_rfl _).prepend,List.prefix_refl _⟩
    subst W;exact ⟨_,k,List.prefix_refl _⟩
  subst D;exact .refl _ _

theorem undo (f : Fit 1 K) (d : Fit 1 (tail H)) (r : UndoRoot (forest ([]::K.cols)) H) :
    Contains 1 (tail H) K := by
  have a := r.2.2
  cases g : R5Z.HistRun.pureTop 0 [] (forest (forest ([]::K.cols)).cols.tail) <;> rw [g] at a
  · subst H;rw [tail,forest,Tree.cols,List.tail_cons,R5ZPaste.node_cols];exact .refl _ _
  obtain ⟨D,b,rfl⟩ := a
  change UndoShift _ (forest K.cols) D at b
  rw [unpack] at b
  change Fit 1 (forest D.cols) at d
  rw [unpack] at d
  change Contains 1 (forest D.cols) K
  rw [unpack];exact undo_shift f d b

theorem pre_fit {A T : Stack} (d : RowsOK A (forest R)) (pre : Pre ReadGuard A R T) :
    Fit A.length (forest T) := by
  induction pre with
  | nil => exact d.legal.1
  | @cons A R T U b r _ _ _ ih =>
    have scan : R5ZStableManyBT.ScanTo A (b::R) (A ++ [b]) T := by
      rcases r with ⟨off,rfl⟩|⟨on,J,F,⟨_,e,rfl⟩,sp,rfl⟩
      · exact .pass .start off
      exact .apply .start on e sp
    have y := ih (R5ZStableManyBT.scan_rows d scan)
    rw [List.length_append,List.length_singleton] at y
    exact fit_cons.mpr ⟨(fit_cons.mp d.legal.1).1,y⟩

theorem fit_tail (p : Provisional H) : Fit 1 (tail (decodeHead H)) := by
  have e : R5Z.Phys.body (decodeHead H) (R5ZFan.outer 0) = tail (decodeHead H) := by
    have y : ∀ c ∈ (decodeHead H).cols.tail, stays 0 c = true := by
      intro c m
      have t := p.tall c m
      cases c with
      | nil => contradiction
      | cons a c => exact decide_eq_true (Nat.zero_le a.1)
    have g := List.takeWhile_append_of_pos y (l₂:=[])
    simp only [List.append_nil,List.takeWhile_nil] at g
    exact congrArg Tree.node g
  rw [←e]
  refine ⟨Protect.native_body_formed p.legal.2.1 _,?_⟩
  intro P c G v
  obtain ⟨y,u,g,_⟩ := actual_place (R5ZStableInflate.root_stack H) (R5ZStableInflate.root_get H)
    (List.prefix_refl _) v
  have m := u.sound p.legal.1 g ([] ++ [[]] ++ P).length (by simp)
  have n := sorted_row p.legal.2.2.1 y
  rw [← u.equation g,List.length_append] at n
  rw [read_prefix (List.prefix_refl _),List.length_append] at m
  exact ⟨m,n⟩

theorem restore_from (p : Provisional H) (seed : Seed [] [] D) (e : execute [] [] D = some L)
    (rows : RowsOK [[]] (finalBody 0 D L)) (pre : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (r : UndoRoot (forest ([]::K.cols)) (decodeHead H)) : Contains 1 (tail (decodeHead H)) D := by
  have ph := HistLocal.physical seed.start seed.en seed.rank seed.store e
  have a := execute_from seed.start.host seed.start.entry e (fun t m => (ph.each t m).1)
  have init : RowsOK [[]] (forest (finalBody 0 D L).cols) := by rw [unpack];exact rows
  have d := pre_fit init pre
  have b := pre_from init pre (by simp)
  rw [unpack] at d
  rw [unpack,unpack] at b
  exact (undo d (fit_tail p) r).trans (b.trans a)

/-- 根处即使没有预先给出 RowsOK，也可由现有原料检查构造。 -/
theorem guarded_from (p : Provisional H) (seed : Seed [] [] D)
    (body : PhysBT.body 0 D.cols = D) (check : R5ZStableProtectBT.VisitCheck [] [] D)
    (e : execute [] [] D = some L) (pre : Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols)
    (r : UndoRoot (forest ([]::K.cols)) (decodeHead H)) : Contains 1 (tail (decodeHead H)) D := by
  obtain ⟨_,⟨g,_,_,rows,_⟩,_⟩ := R5ZStableProtectBT.start_log (A:=[]) (b:=[]) body seed check
  obtain rfl := Option.some.inj (g.symm.trans e)
  exact restore_from p seed g rows pre r
end R5ZFrontBTReturn
