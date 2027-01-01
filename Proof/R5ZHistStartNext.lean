import R5ZHistStartPull
/-! 升序后继的冠前空隙完全从原件的顺序条件推出。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem rewind (h : Host A b) (o : Current A b t.before) (ord : Orderly (A.length+1) t.before)
    (w : Write A b t) (eq : t.new.cols = B ++ a::U) (pay : paysFirst a A.length) :
    ∃ J, shift (A.length+1) B.length J = forest (a::U) := by
  have fr := high_below w.read.selection.run
  rw [PhysBT.shift_cols,List.forall_mem_map] at fr
  have v := w.read.formed o.fit.1
  obtain ⟨c,R,e,f,m⟩ := prefix_origin (by simp) v (fun a u => by
    rw [← below_move le_rfl t.kept.length];exact fr a u) w.close eq pay
  have y := ord.read w.read _ _ _ e _ f
  rw [List.length_map] at y
  obtain ⟨J,j⟩ := y.image
  have form : Formed (shift (A.length+1+1) B.length J) := by
    rw [j];apply Protect.shorter_formed v;rw [e];exact fun _ u => List.mem_append.mpr (.inr u)
  rw [← j,project_square (by omega) (formed_back form)] at m
  rcases m with m|m
  · exact ⟨_,m.symm⟩
  obtain ⟨K,k,_⟩ := projection_unique (A ++ [b]) A.length (formed_back form)
  have g := gap_insert h.sound (by simp) B
  rw [List.length_append,List.length_singleton] at g
  exact ⟨_,Protect.close_same (gap_close g k) m⟩

theorem later_flat (a : Opening A b t.before) (ord : Orderly (A.length+1) t.before) (w : Write A b t)
    (lt : t.fee < s) (k : KeyOK A.length s) : Tick A b (t.result A.length) s none := by
  by_cases hit : Matched A.length b s (t.result A.length)
  · obtain ⟨f,lo,ret⟩ := single_step a w
    obtain ⟨P,R,first,low,lay⟩ := match_layout hit
    have sc : Scanned A.length s P := by rw [first];exact scanned _ _ _
    have sub := higher_part lo lt k lay sc
    have cur : Current A b (t.result A.length) := f.trace.stop
    have u := high_bound a.start.host cur ret lt k hit.1.1 sc lay sub
    obtain ⟨W,r⟩ := sub
    rw [List.append_assoc,List.cons_append] at r
    obtain ⟨J,j⟩ := rewind a.start.host a.start.entry ord w r.symm (first_crown k.2.2 k.2.1 b P)
    let X := top (A.length+1+P.length) s R
    let V := forest ((J.cols.drop 1).take X.length)
    have d : Draw A.length b s (t.result A.length) P R V := by
      have eq := congrArg Tree.cols j
      rw [PhysBT.shift_cols] at eq
      refine ⟨hit.1,first,low,?_⟩
      rw [PhysBT.shift_cols,show V.cols = (J.cols.drop 1).take X.length from rfl,List.map_take,List.map_drop,
        eq,Tree.cols,List.drop_succ_cons,List.drop_zero]
      exact List.take_left
    obtain ⟨G,cl,_⟩ := projection_unique (A ++ [b]) A.length (d.formed cur.fit.1)
    exact .flat d cl (flat_raw cur.closed d u cl)
  exact .skip hit

end R5Z.HistStart
