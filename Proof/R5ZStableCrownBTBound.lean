import R5ZStableCrownBTTrial
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)

theorem high_part (sc : Scanned x s P) (sub : P <+: R) : P <+: top x s R := by
  have y : top x s R <+: R := (read_high _ _ _ _).1
  rcases List.prefix_or_prefix_of_prefix sub y with pre|⟨T,e⟩
  · exact pre
  cases T with
  | nil => rw [List.append_nil] at e;rw [e]
  | cons a T =>
    obtain ⟨U,m⟩ := sub
    rw [← e,List.append_assoc,List.cons_append] at m
    exact ((read_high _ _ _ _).2.2 a _ m.symm (sc _ _ _ e.symm)).elim

theorem full_high (sc : Scanned x s P) : top x s P = P :=
  by
    have f : top x s P <+: P := (read_high _ _ _ _).1
    exact (List.prefix_iff_eq_take.mp f).trans (List.take_of_length_le (high_part sc (List.prefix_refl _)).length_le)

theorem trim_trial (fit : Fit (x+1) (forest R)) (b : Band x s V.cols)
    (le : V ≤ PhysBT.body x R) : V ≤ forest (top x s R) := by
  by_contra! bad
  have act : UndoAt x s (forest R) V := by
    refine ⟨top x s R,V.cols,bottom x s R,[],congrArg forest (divide _ _ _).symm,
      by rw [List.append_nil,unpack],by rw [unpack];exact bad,b _,?_⟩
    intro a T e
    have eq := (divide x s R).symm
    rw [e] at eq
    exact fail_low (read_fit fit eq).ord ((read_high _ _ _ _).2.2 _ _ eq)
  exact act.grow.not_ge (le.trans (forest_prefix (List.takeWhile_prefix _)))

theorem original_fit (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d) :
    Fit 1 (forest (decodeHead d).cols.tail) := by
  rw [← root_body u h]
  exact native_fit (decode_std u h f) (root_stack d) (root_get d)

theorem first_low (k : KeyOK 0 s) (fit : Fit 1 (forest D.cols))
    (e : P = top 0 s D.cols) (lay : D.cols = P ++ (shift 1 P.length W).cols)
    (head : W.cols = c::T) : PhysBT.single c ≤ PhysBT.single (headColumn 0 1 [] s) := by
  rw [PhysBT.shift_cols,head,List.map_cons] at lay
  have off : ¬TestHigh 0 s (1+P.length) (move 1 P.length c) := by
    subst P
    exact (read_high 0 1 s D.cols).2.2 _ _ lay
  have l := low_bill (fail_low (read_fit fit lay).ord off) (fun _ _ => Nat.zero_le _)
  rw [← root_price k P,← crown_shift (by simp [Earlier]) k.2.2,← price_le] at l
  apply le_of_not_gt
  intro y
  have t := (shift_lt_shift 1 P.length).mpr y
  rw [PhysBT.single,PhysBT.single,Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton] at t
  exact l.not_gt t

theorem suffix_fit (fit : Fit 1 (forest D.cols)) (lay : D.cols = P ++ (shift 1 P.length W).cols) :
    Fit 1 (forest P) ∧ Fit 1 W := by
  rw [lay,fit_append,unpack,fit_shift le_rfl] at fit
  exact fit

theorem old_bound (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (k : KeyOK 0 s) (lay : (decodeHead d).cols.tail = P ++ (shift 1 P.length W).cols)
    (head : W.cols = headColumn 0 1 [] s :: T) :
    forest (top 1 s T) ≤ shift 0 1 (forest P) := by
  rw [PhysBT.shift_cols,head,List.map_cons,crown_shift (by simp [Earlier]) k.2.2] at lay
  have b := crown_upper u h f k lay
  have y := high_part (scanShift (w:=1) (by
    intro a m; obtain ⟨X,t⟩ := k.2.2 a m
    exact ⟨shift 0 1 X,by rw [t,relKey_shift 0 1 1 0 le_rfl,kappa_fix _ _ _ _ le_rfl]⟩)
    le_rfl (scanned 1 s T) P.length) ((show top 1 s T <+: T from (read_high _ _ _ _).1).map (move 1 P.length))
  have g := gap_comp (x:=0) (u:=1) (z:=1) P.length (by decide) le_rfl (forest P)
  rw [Nat.sub_zero,Nat.sub_zero] at g
  rw [← g] at b
  apply le_of_not_gt
  intro gt
  have r := (shift_lt_shift 1 P.length).mpr gt
  rw [Phys.shift_cols 1 P.length] at r
  exact r.not_ge ((forest_prefix (D:=forest (List.map (move 1 P.length) (top 1 s T))) (H:=forest (top (1+P.length) s (T.map (move 1 P.length)))) y).trans b)

theorem suppressed_read (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (k : KeyOK 0 s) (e : P = top 0 s (decodeHead d).cols.tail)
    (lay : (decodeHead d).cols.tail = P ++ (shift 1 P.length W).cols)
    (drop : Drops 0 s 2 (shift 0 1 (forest P)) V) (sup : Suppressed s V W) :
    ∃ T, W.cols = headColumn 0 1 [] s :: T ∧ V < PhysBT.body 1 T ∧
      V ≤ forest (top 1 s T) ∧ forest (top 1 s T) ≤ shift 0 1 (forest P) ∧
      project 0 (forest (top 1 s T)) = forest P := by
  obtain ⟨c,T,head,_,gt⟩ := sup
  have ft := original_fit u h f
  have low := first_low (D:=forest (decodeHead d).cols.tail) k ft e lay head
  rw [compare_rows 1] at gt
  obtain ⟨eq,r⟩ := gt.resolve_left ((price_le 1 _ _).mp low).not_gt
  obtain rfl := (price_eq _ _ _).mp eq
  have y := old_bound u h f k lay head
  obtain ⟨fit,tail⟩ := suffix_fit (D:=forest (decodeHead d).cols.tail) ft lay
  have sc : Scanned 0 s P := by rw [e];exact scanned _ _ _
  obtain ⟨n,b⟩ := trial k fit sc drop
  rw [← unpack W,head] at tail
  change forest V.cols < forest (PhysBT.body 1 T).cols at r
  rw [unpack,unpack] at r
  have m := trim_trial (fit_cons.mp tail).2 (rows_band n.2 b) r.le
  exact ⟨_,head,r,m,y,le_antisymm ((project_le _ _ _).mpr y)
    (drop.landing.cancel.symm.trans_le (project_mono _ m))⟩
end R5ZStableCrownBT
