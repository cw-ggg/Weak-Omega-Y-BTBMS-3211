import R5ZStableLineYEmit
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ}

variable {xs pre : List ℕ}
open R5Z.Fee.Pieces R5Z.Failure.FeeStar
variable {w : Y} {t : YTree}

/-- 完整块的长度和后缀等式。末列不能触发下一根借用。 -/
structure Restored (s : Expr) (x : ℕ) (t : YTree) : Prop where
  run : ∃ l, writeBlock x t = some l ∧ x+l.length = ystop s.val x ∧
    s.val.drop x = l ++ s.val.drop (ystop s.val x)
  keep : 8 < num s.val x → x+1 < ystop s.val x → ¬ lastPublic s.val (ystop s.val x-1)

theorem restored (a : Input s) (r : Root s x) (run : child s.val x = some t) : Restored s x t := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨u,g,p,h,rfl⟩ := run
  have k := r.bounds
  have l : x < len s := by omega
  rw [amount] at g
  split at g
  next b =>
    obtain rfl := (Option.some.inj g).symm
    have e : outerStop s.val x = x+1 := by rw [outerStop,if_pos b]
    rw [R5ZStableScanY.lower] at h
    split at h
    next m =>
      obtain rfl := (Option.some.inj h).symm
      have y := e.symm.trans m
      refine ⟨⟨_,block_single 0 x _ (tip_put 0),y,?_⟩,fun z => (z.ne' b).elim⟩
      rw [drop_num l,b,←y];rfl
    split at h
    next m =>
      obtain rfl := (Option.some.inj h).symm
      obtain ⟨_,y,_,i,j⟩ := m
      have v := even_value a r b (cell_iff.mp i) (cell_iff.mp j)
      refine ⟨⟨_,write_even x,y.symm,?_⟩,fun z => (z.ne' b).elim⟩
      rw [drop_num l,b,drop_num (show x+1 < len s by omega),v,y];rfl
    contradiction
  next b =>
    split at g
    next m =>
      obtain ⟨v,n,f,q⟩ := m
      obtain rfl := (Option.some.inj g).symm
      rw [R5ZStableScanY.lower,if_pos f] at h
      obtain rfl := (Option.some.inj h).symm
      have u := raw_ranges (code_order s) (not_not.mp (mt (full_iff s x 1).mpr n))
      have y := copies_eq (n:=s.val.length) u (by unfold len;omega)
      rw [←copy_eq] at u y
      have seg : segments s.val x = rawRanges (code s) x 2 (level 1) := congrArg Prod.fst y
      have stop : ystop s.val x = rawStop (code s) x 2 (level 1) := by
        rw [←f,outerStop,if_neg b,if_neg n];exact congrArg Prod.snd y
      rw [simple,seg] at q
      obtain ⟨i,j,t⟩ := private_trace a r v u q
      have w := write_private x (num s.val x - 9) (segments s.val x).length
      rw [show num s.val x - 9 + 1 + 8 = num s.val x by omega] at w
      refine ⟨⟨_,w,?_,?_⟩,?_⟩
      · rw [List.length_cons,List.length_replicate,seg,stop,i];omega
      · rw [drop_num l,j,seg,stop,List.cons_append]
      · rw [stop];exact fun _ => t
    contradiction
end R5ZStableLineY
