import R5SeriesEndpoint

/-! 公开双层点和只记录局部秩的闭段允许任意交错。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Layer
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code child Live rank_limit smaller)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A : Table} {e r v : ℕ} {P : Points} {cs : List TBMS.Native.Column} {x y : Cut}

theorem After.active (v : After A e r) (f : wt e A = R x) (z : Live (code x)) :
    ∃ j h a, A.n = j+1 ∧ A.Peak j h a ∧ e ≤ a := by
  have pos : 0 < R x := zero_le.trans_lt (smaller z.ne 0)
  have m : e < A.n := lt_of_not_ge fun l => pos.not_ge (f.ge.trans_eq (wt_empty l))
  obtain ⟨j,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : A.n ≠ 0)
  rcases active_or A e j with b|⟨g,i,l,u⟩
  · rw [wt_blank w (by omega) b,rank_limit z] at f
    have h : wt e (A.take j) < ⨆ n, R (child x n) := by rw [← f];exact Order.lt_succ _
    obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp h
    exact (Order.succ_le_iff.mpr t |>.not_gt ((smaller z.ne _).trans_eq
      ((rank_limit z).trans f.symm))).elim
  obtain ⟨t,a,h⟩ := (split_last A j).resolve_left (fun b => b u)
  exact ⟨j,t,a,w,h,v.cross.active h l u⟩

theorem part_solve (w : e ≤ A.n) (t : Trace (A.take e) cs P) (a : After A e r)
    (s : P r v) (f : wt e A = R x) (q : (code y).columns = Socket.run cs v (code x))
    (h : Smaller A) (ih : Smaller (A.take e) → ∀ {z}, (code z).columns = cs → EqualFixed (A.take e) z) :
    EqualFixed A y := by
  have ok := agree (.part w t a s f) q
  have b := (t.info s).2.1
  have d := a.root.trans a.early
  have eq : code y = Socket.out cs v (code x) := by apply Scope.cols_inj;rw [q,Socket.out_cols]
  rcases R5PointAnchor.split_word (code x) with z|⟨c,z⟩|z
  · have j : A.n ≤ e := le_of_not_gt fun k => (wt_pos k).not_ge (f.le.trans_eq (R5PointAnchor.rank_nil z))
    rw [take_long j] at ih
    apply ih h
    rw [q,z,Socket.run];simp [TBMS.Native.Expr.columns]
  · rw [R5PointAnchor.rank_last z] at f
    obtain ⟨j,l,w',m,p⟩ := a.succ f
    have r0 : Trace (A.take j) (Socket.run cs v (code (child x 0))) P := by
      apply Trace.part (le_min l w) _ (a.take _) s m
      rw [take_take _ l];exact t
    have col : (code y).columns = Socket.run cs v (code (child x 0)) ++ [R5PointAnchor.bare (v+1)] := by
      rw [q,z,R5PointAnchor.drop _ z,Socket.run,Socket.run,TBMS.Native.Expr.columns,List.map_append,
        List.map_singleton,Socket.port_nil,List.append_assoc]
    have live : Live (code y) := by
      rw [eq,z,Socket.out_snoc,Socket.port_nil];exact ⟨_,_,_,_,rfl⟩
    have u (n : ℕ) : EqualFixed (term p n) (child y n) := by
      obtain ⟨_,b',_⟩ := r0.expose s a.root (Trace.part w t a s (f.trans (R5PointAnchor.rank_last z).symm)).cross p col n
      exact h (lt_wt (term_step p w' a.root.le n)) b' rfl
    refine ⟨?_,?_,ok⟩
    · rw [wt_limit p w' a.root.le,rank_limit live]
      exact congrArg iSup (funext fun n => (u n).eq)
    rw [rank_limit live];exact fixed_sup (fun n => (u n).fixed)
  · have live : Live (code y) := by rw [eq];exact Socket.out_live z
    have u (n : ℕ) : R (child y n) < wt 2 A ∧ ω ^ R (child y n) = R (child y n) := by
      have c := (smaller z.ne n).trans_eq f.symm
      obtain ⟨B,k,l,p,m,_,u⟩ := a.reach w c.le
      have r := h (u c) (y:=child y n) (.part l (p ▸ t) k s m)
        (by rw [Socket.step b z eq n,Socket.out_cols])
      exact ⟨r.eq.ge.trans_lt (u c),r.fixed⟩
    refine ⟨le_antisymm ?_ ?_,?_,ok⟩
    · obtain ⟨j,g,i,w',p,l⟩ := a.active f z
      rw [wt_limit p w' (d.le.trans l)]
      apply Ordinal.iSup_le
      intro n
      have c := lt_wt (term_step p w' l n)
      obtain ⟨x',u⟩ := lowerAt (c.trans_eq f)
      obtain ⟨y',v',m⟩ := Socket.realized b z eq (u.trans_lt (c.trans_eq f))
      have l' := l.trans p.left.le
      exact (h (lt_wt (term_step p w' (d.le.trans l) n)) (y:=y')
        (.part (by rw [term_n];exact l'.trans (border_ge _ _ _))
          (by rw [term_cut _ _ l'];exact t) (a.next p l n) s u.symm) (by rw [m,Socket.out_cols])).eq.le.trans v'.le
    · rw [rank_limit live];exact Ordinal.iSup_le fun n => (u n).1.le
    rw [rank_limit live];exact fixed_sup fun n => (u n).2

theorem solve (A : Table) : Sound A := by
  induction A using (InvImage.wf (wt 2) Ordinal.lt_wf).induction with
  | h A ih =>
    have small : Smaller A := fun {_} u => ih _ u
    clear ih
    intro P cs y t q
    induction t generalizing y with
    | @base A x w c g b =>
      have e : y = x := R5PointAnchor.code_inj (Scope.cols_inj q)
      rw [e];exact b
    | mark w c t p s => exact pair_solve w c t p s q small
    | part w t a s e ih => exact part_solve w t a s e q small (fun h _ u => ih h u)

end
end R5Series.Layer
