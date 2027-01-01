import R5ZFrontWeakOrderWrite

/-! 实际读表。仅需三锚、Input 和读取成功，无需局部返回许可。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontWeakOrder
open R5Z R5Z.OY R5Z.Fee R5Z.Outer R5Z.Letter.SupportY
open R5ZStableScanY R5ZStableLineY R5ZStableEntryY R5ZZoneYRun
open R5ZHeadWF R5ZStableY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {w : Y} {l : List YTree} {x n : ℕ} {t : YTree}

theorem shape (u : child w x = some t) : ∃ d n, t = node d n ∧ num w x = d+8 := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at u
  obtain ⟨v,g,b,h,rfl⟩ := u
  rw [amount] at g
  split at g
  next e =>
    obtain rfl := (Option.some.inj g).symm
    rw [R5ZStableScanY.lower] at h
    split at h
    · obtain rfl := (Option.some.inj h).symm
      exact ⟨0,0,rfl,e⟩
    split at h
    · obtain rfl := (Option.some.inj h).symm
      exact ⟨0,1,rfl,e⟩
    contradiction
  split at g
  next k =>
    obtain rfl := (Option.some.inj g).symm
    rw [R5ZStableScanY.lower,if_pos k.2.2.1] at h
    obtain rfl := (Option.some.inj h).symm
    exact ⟨num w x - 9 + 1,(segments w x).length,rfl,by omega⟩
  contradiction

theorem stop (w : Y) (x : ℕ) : Stop (num w x) (w.drop (ystop w x)) := by
  let z := w.drop (x+1)
  let p := fun i => decide (i > num w x)
  have e : z.drop (z.takeWhile p).length = z.dropWhile p := by
    exact (congrArg (List.drop (z.takeWhile p).length) (List.takeWhile_append_dropWhile
      (l:=z) (p:=p)).symm).trans List.drop_left
  change Stop _ (w.drop (x+1+(z.takeWhile p).length))
  rw [←List.drop_drop,e]
  exact stop_drop _ _

theorem layout_tail (a : Input s) (e : s.val = fullHead w) (b : len s ≤ x+n)
    (v : Visit s w x) (u : visit s w x n = some l) : Layout (s.val.drop x) l := by
  induction n generalizing x l with
  | zero =>
    have h : l = [] := (Option.some.inj u).symm
    rw [h,List.drop_eq_nil_of_le (show len s ≤ x by omega)]
    exact .nil
  | succ n ih =>
    change (((if x < len s then x :: scanRoots s.val (ystop s.val x) n else
      []).filter (fun i => !(omitRoot w i))).mapM (child s.val)) = _ at u
    split at u
    next k =>
      obtain ⟨y,z⟩ := v k
      rw [List.filter_cons,if_pos (by simp [Bool.eq_false_iff.mpr z]),List.mapM_cons] at u
      simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at u
      obtain ⟨t,h,rest,j,rfl⟩ := u
      obtain ⟨d,m,rfl,val⟩ := shape h
      have r := R5ZStableEntryY.root a y (by omega)
      have p := restored a r h
      have g := r.bounds
      have tail := ih (x:=ystop s.val x) (l:=rest) (by omega) (next_visit a e r p) j
      obtain ⟨xs,c,_,eq⟩ := p.run
      rw [write_node] at c
      rw [eq,← Option.some.inj c]
      apply Layout.cons d m _ tail
      intro i q
      have := stop s.val x i q
      omega
    next k =>
      have h : l = [] := (Option.some.inj u).symm
      rw [h,List.drop_eq_nil_of_le (le_of_not_gt k)]
      exact .nil

theorem raw (a : Input s) (e : s.val = fullHead w) (u : read w = some l) : Printed w l := by
  have v : Visit s w 3 := by
    intro b
    refine ⟨first_root a b,?_⟩
    intro cut
    unfold omitRoot at cut
    obtain ⟨_,_,_,_,j,m,_,k,_⟩ := of_decide_eq_true cut
    have := ((roots_spec a e).2 _).mp m |>.1.left
    omega
  have b : len s ≤ 3+w.length := by simp [len,e,fullHead];omega
  have run : visit s w 3 w.length = some l := by rw [visit,e];exact u
  have t := layout_tail a e b v run
  have c := a.first
  rw [e] at t c
  cases w with
  | nil => contradiction
  | cons y ys =>
    have z : y = 4 := (List.cons.inj (List.cons.inj (List.cons.inj c).2).2).1
    exact ⟨ys,by rw [z],t⟩

theorem actual (f : yFace.Fin w) (h : stable w = true) (u : read w = some l) : Printed w l := by
  obtain ⟨s,e,_,a,_⟩ := R5ZStableEntryY.readY f h
  exact raw a e u
end R5ZFrontWeakOrder
