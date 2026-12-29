import R5SeriesReplayBlock

/-! 双头末点在第 2 列切割，上一子项恰为闭段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series.Grid
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (Ready code child Live rank_limit smaller)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
noncomputable section
open Layer (Points After EndPoint)
variable {A : Table} {e r x n a i j k d v u : ℕ} {P : Points} {cs b : List TBMS.Native.Column} {y t0 : Cut}


theorem ending (q : EndPoint A e r) (z : 2 < r) (c : Cross A 2 1)
    (t : Trace (A.take e) cs P) (s : P r v)
    (eq : (code y).columns = cs ++ [dbl v 0]) (n : ℕ)
    (h : ∀ m, m < n → EqualFixed (term q.mark m) (child y m)) :
    Trace (term q.mark n) (code (child y n)).columns P := by
  obtain ⟨_,zs,yc,_⟩ := t.safe
  let X := TBMS.Native.Expr.ofColumns cs
  have xf : X.columns = cs := TBMSY.Band.list_columns _
  have xh : X.columns = .nil :: zs := xf.trans yc
  let b := R5PointAnchor.bare (v+1)
  have kids (j : ℕ) : (code (child y j)).columns = X.columns ++
      R5PointAnchor.blocks zs b X.columns.length 0 j := by
    have f := R5PointAnchor.cut_root xh b j
    have y0 : code y = X.snoc (b.snoc 1 .nil) := by
      apply Scope.cols_inj;rw [eq,TBMS.Native.Expr.columns,xf];rfl
    rw [← y0] at f
    rw [R5PointAnchor.next_code f,TBMSY.Band.list_columns]
  cases n with
  | zero => rw [kids,xf,R5PointAnchor.blocks,List.append_nil,term_zero];exact t
  | succ n =>
    have f := h n (Nat.lt_succ_self _)
    rw [kids,R5PointAnchor.recursion xh,← kids,xf]
    have st : Linked A 2 e := by
      intro i l b
      exact (take_bit.mp (t.chain l (lt_min b (b.trans q.mark.bound)))).2
    rw [← Socket.full f.ready v]; change Trace _ (Socket.run cs v (code (child y n))) P
    apply Trace.part _ _ (Layer.EndPoint.next q z c st n) s
    · rw [shift_rank _ _ c (fun l t => ⟨(q.bound l t).1,by decide⟩),f.eq]
    · rw [term_n];exact border_ge _ _ _
    rw [term_cut _ _ le_rfl];exact t
def Sound (A : Table) := ∀ {P : Points} {cs : List TBMS.Native.Column} {y : Cut},
  Trace A cs P → (code y).columns = cs → EqualFixed A y

def Smaller (A : Table) := ∀ {B}, wt 2 B < wt 2 A → Sound B

theorem agree (t : Trace A cs P) (p : (code y).columns = cs) : Ready (code y).columns :=
  Trace.ready (P:=P) (A:=A) (by rw [p];exact t)

theorem pair_solve (w : A.n = e+1) (c : Cross A 2 1) (t : Trace (A.take e) cs P)
    (q : Stamp A e r 2) (s : P r v) (u : P 2 0) (eq : (code y).columns = cs ++ [dbl v 0])
    (h : Smaller A) : EqualFixed A y := by
  have a := agree (.mark w c t q s u) eq
  have o : code y = (TBMS.Native.Expr.ofColumns cs).snoc (dbl v 0) := by
    apply Scope.cols_inj;rw [eq,TBMS.Native.Expr.columns,TBMSY.Band.list_columns]
  have l : R5PointAnchor.Live (code y) := ⟨_,_,_,_,o⟩
  let d0 := q.basic
  rcases d0.lower.eq_or_lt with m|z
  · subst r
    obtain ⟨_,rfl⟩ := ((t.info s).2.2).resolve_right (by omega)
    have f := R4Prefix.columns (R5PointAnchor.gen y) (y:=TBMS.Native.Expr.ofColumns cs)
      (by rw [eq,TBMSY.Band.list_columns];exact List.prefix_append _ _)
    obtain ⟨x,p,_⟩ := R5PointAnchor.of_path f
    have u0 := h (wt_take d0.mark.left.le d0.mark.bound) (y:=x) t (by rw [p,TBMSY.Band.list_columns])
    rw [← p] at o
    have d : Gate A e := by
      refine ⟨d0.mark.bound,c,(Trace.mark w c t q s u).chain,d0.mark,?_,?_⟩
      · intro g i a
        constructor
        · intro f;exact ⟨(d0.bound a f).1,(d0.bound a f).2.antisymm a⟩
        rintro ⟨rfl,rfl⟩;exact d0.site
      intro g i j l b m n;omega
    have fix := u0.fixed
    rw [← u0.eq] at fix
    have r := R5PointAnchor.double_rank o u0.ready u0.fixed
    exact ⟨by rw [d.finish w fix,u0.eq,r],by rw [r];exact OneY.PairPTO.epsilonAbove_fixed _,a⟩
  have m (n : ℕ) : EqualFixed (term d0.mark n) (child y n) := by
    induction n using Nat.strong_induction_on with
    | h n ih => exact h (lt_wt (term_step d0.mark w le_rfl n)) (ending d0 z c t s eq n ih) rfl
  refine ⟨?_,?_,a⟩
  · rw [wt_limit d0.mark w le_rfl,rank_limit l]
    exact congrArg iSup (funext fun n => (m n).eq)
  rw [rank_limit l];exact fixed_sup (fun n => (m n).fixed)

theorem mark_solve {m z : ℕ} (w : A.n = e+1) (c : Cross A 2 1) (t : Trace (A.take e) cs P)
    (q : Stamp A e r m) (s : P r v) (u : P m z) (eq : (code y).columns = cs ++ [dbl v z])
    (h : Smaller A) : EqualFixed A y := by
  rcases q.root.eq_or_lt with l|l
  · subst m
    obtain ⟨_,rfl⟩ := ((t.info u).2.2).resolve_right (by omega)
    exact pair_solve w c t q s u eq h
  have a := agree (.mark w c t q s u) eq
  have o : code y = (TBMS.Native.Expr.ofColumns cs).snoc (dbl v z) := by
    apply Scope.cols_inj;rw [eq,TBMS.Native.Expr.columns,TBMSY.Band.list_columns]
  have g : R5PointAnchor.Live (code y) := ⟨_,_,_,_,o⟩
  have m (n : ℕ) : EqualFixed (term q.peak n) (child y n) := by
    obtain ⟨_,r⟩ := t.repeat u l c q s eq n
    exact h (lt_wt (term_step q.peak w l.le n)) r rfl
  refine ⟨?_,?_,a⟩
  · rw [wt_limit q.peak w l.le,rank_limit g]
    exact congrArg iSup (funext fun n => (m n).eq)
  rw [rank_limit g];exact fixed_sup (fun n => (m n).fixed)

theorem part_solve {x : Cut} (w : e ≤ A.n) (t : Trace (A.take e) cs P) (a : After A e r)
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
      obtain ⟨_,b'⟩ := r0.expose s a.root (Trace.part w t a s (f.trans (R5PointAnchor.rank_last z).symm)).cross p col n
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
    | mark w c t p s u => exact mark_solve w c t p s u q small
    | part w t a s e ih => exact part_solve w t a s e q small (fun h _ u => ih h u)

end
end R5Series.Grid
