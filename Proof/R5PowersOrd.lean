import R5BeyondFrontier
/-! 普通底数只需首列为空，允许宽度为一。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Global.Layers.Powers
open R5Series
open R5PointAnchor (code child bare duo)
open R5Series.Figure.Gate.Fall (powerB code_power)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Ordinal
open scoped Ordinal
open TBMS.Native
noncomputable section
variable {a x y z t : Cut} {cs : List Column}

theorem port_rank (h : (code a).columns = .nil :: cs)
    (e : code y = Socket.out (code a).columns 0 (code x)) : R y = R a * ω ^ R x := by
  have pos : 0 < R a := zero_le.trans_lt (R5PointAnchor.smaller (R5PointAnchor.first_nil h) 0)
  have w : 0 < (code a).columns.length := by rw [h];simp
  induction x using R5WEqualityWindow.orderF.wf.induction generalizing y with
  | h x ih =>
    rcases R5PointAnchor.split_word (code x) with nil|⟨b,last⟩|live
    · have t : code y = code a := by
        apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
        rw [e,Socket.out_cols,Socket.run,nil,Expr.columns,List.map_nil,List.append_nil]
      rw [R5PointAnchor.code_inj t,R5PointAnchor.rank_nil nil,opow_zero,mul_one]
    · have near : code y = (Socket.out (code a).columns 0 b).snoc (bare 1) := by
        rw [e,last,Socket.out_snoc,Socket.port_nil]
      have head : (Socket.out (code a).columns 0 b).columns = .nil ::
          (cs ++ b.columns.map (Socket.port 0 (code a).columns.length)) := by
        rw [Socket.out_cols,Socket.run];exact congrArg (· ++ _) h
      have e0 : code (child y 0) = Socket.out (code a).columns 0 b := by
        apply R5PointAnchor.next_code
        rw [near,bare,R5PointAnchor.cut_root head,R5PointAnchor.blocks,List.append_nil]
        exact congrArg some (TBMSY.BTBMS.NER.Raw.Scope.cols_inj (TBMSY.Band.list_columns _))
      have f : code (child y 0) = Socket.out (code a).columns 0 (code (child x 0)) := by
        rw [R5PointAnchor.drop _ last,e0]
      rw [← e0] at near head
      rw [R5PointAnchor.single_rank near head,R5PointAnchor.rank_last last,
        ih _ (R5PointAnchor.prior (by simp [last]) 0) f,opow_succ,mul_assoc]
    · have step (n : ℕ) := ih _ (R5PointAnchor.prior live.ne n) (Socket.step w live e n)
      have m : R5PointAnchor.Live (code y) := by rw [e];exact Socket.out_live live
      rw [R5PointAnchor.rank_limit m,R5PointAnchor.rank_limit live,
        (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
        (isNormal_mul_right pos).map_iSup bddAbove_of_small]
      exact congrArg iSup (funext step)

theorem out_clean (g : Ordinary.Clean x) (d : ℕ) : (code x).columns.map (Socket.port 0 d) =
    bare 1 :: (code x).columns.tail.map (TBMSY.BTBMS.NER.Raw.raiseColumn 1 d) := by
  obtain ⟨⟨cs,e⟩,h⟩ := g
  have u := Figure.Gate.moved x d 0
  rw [← R4Validity.raise_enc,TBMSY.BTBMS.NER.Raw.raised_columns] at u
  change _ = ((code x).columns.map _).map _ at u
  rw [u,e,List.map_cons,List.map_cons,List.tail_cons]
  refine congrArg (List.cons _) ?_
  rw [List.map_map]
  apply List.map_congr_left
  intro c m
  have n : c ≠ .nil := fun b => h (by rw [e,List.tail_cons];exact b ▸ m)
  cases c with
  | nil => contradiction
  | snoc => rfl

theorem child_code (h : (code a).columns = .nil :: cs) (g : Ordinary.Clean a)
    (e : code y = (code a).snoc duo) (n : ℕ) :
    code (child y (n+1)) = Socket.out (code a).columns 0 (code (child y n)) := by
  have c : Ordinary.Clean (child y n) := by
    rw [Ordinary.Clean,R5PointAnchor.double_cols e h,h,List.cons_append,List.tail_cons]
    refine ⟨⟨_,rfl⟩,?_⟩
    have b : Ordinary.Solid cs := by simpa only [h,List.tail_cons] using g.2
    have z := R5PointAnchor.clear_blocks (cs:=cs) (fun c m => Outlet.clear (y:=a) (by rw [h];simp [m])
      (fun t => b (t ▸ m))) (R5PointAnchor.clear_bare (by decide : 0 < 1))
    intro t
    have u := z _ _ _ _ ((List.mem_append.mp t).resolve_left b) 0 2 (by decide)
    contradiction
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [Socket.out_cols,Socket.run,out_clean c,R5PointAnchor.double_cols e h,R5PointAnchor.recursion h,
    ← R5PointAnchor.double_cols e h]

theorem ordinary (g : Ordinary.Clean a) (e : code y = (code a).snoc duo) (l : R t < R y) :
    ∃ d : Cut, powerB a.val.val t.val.val = d.val.val ∧ R d = R a * ω ^ R t ∧ R d < R y := by
  obtain ⟨cs,h⟩ := g.1
  obtain ⟨n,f⟩ := R5PointAnchor.cofinal l
  obtain ⟨d,v,c⟩ := Rows.shrink (by rw [h];simp) (child_code h g e n) f
  exact ⟨_,R4Validity.enc_injective ((code_power a t).trans c.symm),port_rank h c,
    v.trans_lt (R5PointAnchor.smaller (by rw [e];simp) _)⟩

theorem recurs (g : Ordinary.Clean a) (e : code y = (code a).snoc duo) :
    child y 0 = a ∧ ∀ n, R (child y (n+1)) = R a * ω ^ R (child y n) := by
  obtain ⟨cs,h⟩ := g.1
  refine ⟨R5PointAnchor.code_inj (TBMSY.BTBMS.NER.Raw.Scope.cols_inj ?_),
    fun n => port_rank h (child_code h g e n)⟩
  rw [R5PointAnchor.double_cols e h,R5PointAnchor.blocks,List.append_nil]
end
end R5Global.Layers.Powers
