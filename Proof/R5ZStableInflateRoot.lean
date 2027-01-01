import R5ZStableInflateEntry

/-! 一般稳定实头的第一步，含整棵压制、删去的高段和余段重新定位。 -/
set_option maxHeartbeats 1800000
namespace R5ZStableInflate
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5Z.HistLocal R5Z.HistStart R5ZStableBT
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J : Forest} {s : List Key} {R P T : Stack}

theorem root_body (u : RealHead d) (h : stable d = true) :
    Phys.body (decodeHead d) (R5ZFan.outer 0) = forest (decodeHead d).cols.tail := by
  have a := (original_run u.1 (stable_iff.mp h).2.2.2).2.1
  have n := a.outer R5ZZoneBTRun.start_link ⟨0,rfl⟩ rfl (R5ZRaisedBT.outer u)
  have k : ∀ c ∈ (decodeHead d).cols.tail, stays 0 c = true := by
    intro c m
    obtain ⟨e,t,rfl⟩ := List.exists_cons_of_ne_nil (n _ m).1
    exact decide_eq_true (Nat.zero_le e.1)
  change forest ((decodeHead d).cols.tail.takeWhile (stays 0)) = _
  have w := List.takeWhile_append_of_pos k (l₂:=[])
  rw [List.append_nil] at w
  exact congrArg forest (by simpa using w)

theorem root_stack (d : Forest) : StackAt (decodeHead d) (R5ZFan.outer 0) [] := ⟨rfl,by simp⟩

theorem root_get (d : Forest) : (decodeHead d).colAt (R5ZFan.outer 0) = some [] := rfl

theorem root_suffix (b : Borders 0 D) (f : Formed D) (s : List Key) :
    ∃! W, shift 1 (top 0 s D.cols).length W = forest (bottom 0 s D.cols) := by
  obtain ⟨W,m⟩ := b.replace f (divide 0 s D.cols).symm (by
    intro c T e p pay
    have l := (read_high 0 1 s D.cols).2.2 c T (by rw [← e];exact (divide _ _ _).symm)
    exact le_of_not_gt (fun gt => l (.inl ⟨p,(first_parent _).mpr pay,gt⟩)))
  have eq : shift 1 (top 0 s D.cols).length W = forest (bottom 0 s D.cols) :=
    cols_inj (List.append_cancel_left (m.symm.trans (divide _ _ _).symm))
  exact ⟨_,eq,fun _ t => shift_inj _ _ (t.trans eq.symm)⟩

/-- W 已按实际高段长度退号。只比较 W 的第一整棵。 -/
def Suppressed (s : List Key) (V W : Forest) : Prop := ∃ c T, W.cols = c::T ∧ paysFirst c 0 ∧
  forest (headColumn 0 1 [] s :: V.cols) < forest (c :: (PhysBT.body 1 T).cols)

def Replace (s : List Key) (V W J : Forest) : Prop :=
  let C := headColumn 0 1 [] s :: V.cols
  (Suppressed s V W ∧ J = W) ∨
    (¬ Suppressed s V W ∧ J = forest (C ++ (shift 1 C.length W).cols))

theorem replace_unique (s : List Key) (V W : Forest) : ∃! J, Replace s V W J := by
  by_cases y : Suppressed s V W
  · exact ⟨W,.inl ⟨y,rfl⟩,fun _ h => (h.resolve_right (fun q => q.1 y)).2⟩
  exact ⟨_,.inr ⟨y,rfl⟩,fun _ h => (h.resolve_left (fun q => y q.1)).2⟩

/-- 最高档没有强制最低回复，keep 为空。退号与试放两项存在性均为结论。 -/
def RootShift (s : List Key) (D J : Forest) : Prop :=
  let P := top 0 s D.cols
  if P = [] then J = D else ∃ W V,
    shift 1 P.length W = forest (bottom 0 s D.cols) ∧
    Drops 0 s 2 (shift 0 1 (forest P)) V ∧ Replace s V W J

theorem root_shift_unique (b : Borders 0 D) (f : Formed D) (s : List Key) :
    ∃! J, RootShift s D J := by
  unfold RootShift;dsimp only
  split
  · exact ⟨D,rfl,fun _ e => e⟩
  obtain ⟨W,w,wu⟩ := root_suffix b f s
  obtain ⟨V,v,vu⟩ := drop_unique 0 s 2 (shift 0 1 (forest (top 0 s D.cols)))
  obtain ⟨J,j,ju⟩ := replace_unique s V W
  refine ⟨J,⟨W,V,w,v,j⟩,?_⟩
  rintro J' ⟨W',V',e,g,q⟩
  rw [wu _ e,vu _ g] at q;exact ju _ q

/-- apply 在首个空根的全部分支。输入输出都保留真实空根。 -/
def RootTop (E F : Forest) : Prop :=
  let D := forest E.cols.tail
  E.cols.head? = some [] ∧ mark (priceRow 0 []) = none ∧
    match pureTop 0 [] D with
    | none => F = E
    | some s => ∃ J, RootShift s D J ∧ F = forest ([]::J.cols)

theorem first_apply (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    ∃! F, RootTop (decodeHead d) F := by
  have std := decode_std u h f
  have b : Borders 0 (Phys.body (decodeHead d) (R5ZFan.outer 0)) :=
    native_borders std (root_stack d) (root_get d)
  have form := (native_fit std (root_stack d) (root_get d)).1
  rw [root_body u h] at b form
  simp only [RootTop,show (decodeHead d).cols.head? = some [] from rfl,
    show mark (priceRow 0 []) = none from rfl,true_and]
  cases pureTop 0 [] (forest (decodeHead d).cols.tail) with
  | none => exact ⟨_,rfl,fun _ e => e⟩
  | some s =>
    obtain ⟨J,t,w⟩ := root_shift_unique b form s
    refine ⟨_,⟨J,t,rfl⟩,?_⟩
    rintro F ⟨K,k,rfl⟩;rw [w _ k]

theorem top_original (k : ℕ) : RootTop (decodeHead (letter k)) (original k) := by
  rw [decoded];refine ⟨rfl,rfl,?_⟩
  rw [show pureTop 0 [] (forest (original k).cols.tail) = none from no_pure k []]

end R5ZStableInflate
