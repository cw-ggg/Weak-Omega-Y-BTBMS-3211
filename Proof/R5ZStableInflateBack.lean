import R5ZStableInflateRoot

/-! 未经保护的第一笔。用原件同出口严格界限制任何实际匹配旧冠。 -/
set_option maxHeartbeats 1900000
namespace R5ZStableInflate
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5Z.HistLocal R5Z.HistStart R5ZStableBT
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J : Forest} {s : List Key} {R P T : Stack}

theorem root_key (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (gate : pureTop 0 [] (forest (decodeHead d).cols.tail) = some s) : KeyOK 0 s := by
  obtain ⟨_,_,_,_,k⟩ := first_gate u h f
  rcases k with ⟨_,off⟩|⟨Y,U,_,y,eq,_⟩
  · rw [off] at gate;contradiction
  rw [eq] at gate
  split at gate
  · rename_i a
    obtain rfl := Option.some.inj gate
    refine ⟨by simp [Noninc],List.Lex.rel (relKey_empty_lt (a:=0) (Forest.empty_lt y)),?_⟩
    intro v m
    rw [List.mem_singleton.mp m]
    have q := (of_decide_eq_true (show decide _ = true from a)).2
    rw [q,← early_represented,early,decide_eq_true_eq]
    exact moved_pure _ _ _
  contradiction

theorem native_slots (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    {o : ColAddr} {c : Column} {B : Stack} {a : Column} {F : Forest} {i : ℕ}
    (get : (decodeHead d).colAt o = some c)
    (v : Place (visible (decodeHead d) o ++ [c]).length (Phys.body (decodeHead d) o) B a F)
    (e : Exit (visible (decodeHead d) o ++ [c] ++ B) a i (visible (decodeHead d) o).length) :
    let A := visible (decodeHead d) o
    F < shift A.length (1+B.length) (Phys.body (decodeHead d) o) := by
  obtain ⟨st,_,_⟩ := stack_input u h f get
  obtain ⟨_,t,g,r,l⟩ := actual_place st get (List.prefix_refl _) v
  have b := l.trans_lt (exits (decode_std u h f) t g r e)
  rw [show (visible (decodeHead d) o ++ [c] ++ B).length - (visible (decodeHead d) o).length =
    1+B.length by simp;omega] at b
  exact b

theorem crown_upper (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (key : KeyOK 0 s) (lay : (decodeHead d).cols.tail = P ++ History.crown 0 [] s P :: R) :
    forest (top (1+P.length) s R) ≤ shift 0 (1+P.length) (forest P) := by
  have ear : Earlier 0 [] := by simp [Earlier]
  have n : Noninc (tokens (priceRow 0 [])) := by simp [priceRow,tokens,Noninc]
  have rows := (native_fit (decode_std u h f) (root_stack d) (root_get d)).2
  rw [root_body u h] at rows
  obtain ⟨i,e,_⟩ := crown_exit (A:=[]) ear key P
  have v : Place 1 (Phys.body (decodeHead d) (R5ZFan.outer 0)) P (History.crown 0 [] s P)
      (PhysBT.body (1+P.length) R) := by rw [root_body u h,lay];exact here _ _ _ _
  have b := native_slots u h f (root_get d) v e
  rw [root_body u h] at b
  exact cut_raw ear n key rows lay ((forest_prefix (D:=forest (top _ _ _))
    (high_prefix _ _ _)).trans b.le)

theorem old_high (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (gate : pureTop 0 [] (forest (decodeHead d).cols.tail) = some s)
    (lay : (decodeHead d).cols.tail = P ++ History.crown 0 [] s P :: R) :
    ∃! W, shift 1 P.length W = forest (top (1+P.length) s R) ∧
      W ≤ shift 0 1 (forest P) ∧ project 0 W ≤ forest P ∧
      ∀ V, Drops 0 s 2 (shift 0 1 (forest P)) V → V ≤ W → project 0 W = forest P := by
  have k := root_key u h f gate
  have b : Borders 0 (Phys.body (decodeHead d) (R5ZFan.outer 0)) :=
    native_borders (decode_std u h f) (root_stack d) (root_get d)
  rw [root_body u h] at b
  obtain ⟨Z,t⟩ := (b _ _ _ lay 0 (first_crown k.2.2 k.2.1 [] P) le_rfl).image
  have j := congrArg Tree.cols t
  rw [PhysBT.shift_cols, Nat.zero_add] at j
  let U := top (1+P.length) s R
  let W := forest ((Z.cols.drop 1).take U.length)
  have eq : shift 1 P.length W = forest U := by
    apply cols_inj
    rw [PhysBT.shift_cols,show W.cols = (Z.cols.drop 1).take U.length from rfl,List.map_take,List.map_drop,j,Tree.cols,
      List.drop_succ_cons,List.drop_zero]
    exact (List.prefix_iff_eq_take.mp (show U <+: R from (read_high _ _ _ _).1)).symm
  have cap : W ≤ shift 0 1 (forest P) := by
    have g := gap_comp (x:=0) (u:=1) (z:=1) P.length (by decide) le_rfl (forest P)
    rw [Nat.sub_zero,Nat.sub_zero] at g
    exact le_of_not_gt fun bad => (crown_upper u h f k lay).not_gt
      (by rw [← g,← eq];exact (shift_lt_shift _ _).mpr bad)
  have p := (project_le 0 W (forest P)).mpr cap
  refine ⟨W,⟨eq,cap,p,?_⟩,fun _ v => shift_inj _ _ (v.1.trans eq.symm)⟩
  intro V v l
  exact le_antisymm p (v.landing.cancel.symm.trans_le (project_mono 0 l))

end R5ZStableInflate
