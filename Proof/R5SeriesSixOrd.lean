import R5SeriesOutletCopy

/-! 在每个 J 后接任意正数个 3，复合裸头 (3,1) 的一步记为后段移植。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series.Ord
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open LetterHeight (ready)
open R5PointAnchor
open R5WReselectReview (Cut)
open R5TriProbe (node)
noncomputable section

theorem peak_path (k : ℕ) : R4Prefix.Path (((ready k).snoc duo).snoc
    (.snoc .nil 3 (.snoc .nil (bare 4)))) (code (R5TriProbe.child (k+1) 0)) := by
  have q := band_path k 2
  have t : (ready k).columns = [.nil,slot k] := rfl
  have y := cut_root t duo 1
  have e : Raw.fs ((ready k).snoc (band 1 3)) 1 =
      some (((ready k).snoc duo).snoc (raiseColumn 1 2 (slot k))) := by
    rw [t,R5PointAnchor.blocks,R5PointAnchor.blocks,Nat.zero_mul,fixedCol] at y
    exact y
  have u := q.head (show Raw.Step (((ready k).snoc duo).snoc (raiseColumn 1 2 (slot k))) _
    from ⟨by simp,1,e⟩)
  have h : R4Lower.Starts (raise 1 2 (H k)) 4 := (first_H k).move 1 2
  exact (R4Prefix.Archive.atom (R4Prefix.generated (gen _) u) (.inside (R4Prefix.fragment h.cut))).trans u

def peak (k : ℕ) := (of_path (peak_path k)).choose

theorem code_peak (k : ℕ) : code (peak k) = (code (Jk k)).snoc
    (.snoc .nil 3 (.snoc .nil (bare 4))) := by
  rw [codeJ,node_eq];exact (of_path (peak_path k)).choose_spec.1

def V (k t : ℕ) := child (peak k) t

theorem codeV (k t : ℕ) : code (V k t) = (code (Jk k)).snoc (band 3 (t+1)) := by
  apply next_code;rw [code_peak,codeJ,node_eq]
  have w := LetterHeight.special ((ready k).snoc duo) .nil 2 .nil (t+1) (Nat.succ_pos _)
  have eq : TBMS.Floor.refine .nil 3 (List.replicate (t+1) .nil) = band 3 (t+1) := by
    apply column_eq; simp [TBMS.Floor.refine_entries,band_entries,Column.entries]
  rw [eq] at w
  exact w

theorem Vzero (k : ℕ) : V k 0 = Mk k := by apply code_inj;rw [codeV,codeM];rfl

theorem Vone (n : ℕ) : V 1 n = row n := by apply code_inj;rw [codeV,firstJ,row_code,band_succ]

def mix (k : ℕ) := child (V k 1) 1

theorem mix_first : mix 1 = mixed := by rw [mix,Vone];rfl

theorem Jcols (k : ℕ) : (code (Jk k)).columns = [.nil,slot k,duo] := by rw [codeJ,node_eq];rfl

theorem mixcode (k : ℕ) : code (mix k) = (code (Jk k)).snoc ((bare 3).snoc 1 .nil) := by
  have e : code (V k 1) = (code (Jk k)).snoc ((bare 3).snoc 3 .nil) := codeV _ _
  have h := public_child (x:=V k 1) (p:=2) (c:=duo) e
    (by simp [Naked,duo,bare,Column.entries]) (by simp [Naked,bare,Column.entries])
    (by rw [Jcols];rfl) 1
  apply Scope.cols_inj;rw [mix,h,Jcols,codeJ,node_eq];rfl

theorem mixcols (k n : ℕ) : (code (child (mix k) n)).columns =
    (code (Jk k)).columns ++ R5PointAnchor.blocks [slot k,duo] (bare 3) 3 0 n := by
  have z := cut_root (Jcols k) (bare 3) n
  rw [← mixcode,show (code (Jk k)).columns.length = 3 by rw [Jcols];rfl] at z
  rw [next_code z,TBMSY.Band.list_columns]

theorem mixzero (k : ℕ) : child (mix k) 0 = Jk k := by
  apply code_inj;apply Scope.cols_inj;rw [mixcols];simp [R5PointAnchor.blocks]

theorem exit_move (x : Cut) (b : Ready (code x).columns) (d : ℕ) :
    ((Exit.mk d).word (code x)).columns = bare d :: ((code x).columns.tail.map (raiseColumn 1 d)) := by
  obtain ⟨_,cs,r,u⟩ := b
  have f := free_enc d x.val.val
  have h : (code x).columns.map (free d).column = (code x).columns.map (raiseColumn 1 d) := by
    rw [← Move.cols,code,f,raised_columns]
  rw [r,List.map_cons,List.map_cons] at h
  rw [Exit.cols,r,List.map_cons,List.tail_cons,← (List.cons.inj h).2]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro c m
  have ne : c ≠ .nil := by intro b;subst c;have z := u _ m 0 2 (by decide);contradiction
  have z := Exit.ok_good (Scope.generated_ok (gen x)) c (by rw [r];simp [m])
  have e : (Exit.mk d).column c = (Exit.mk d).cells c := by cases c <;> first | contradiction | rfl
  have q : (free d).column c = (free d).cells c := by cases c <;> rfl
  rw [e,q]
  apply column_eq;rw [Exit.ents,Move.ents]
  apply List.map_congr_left
  intro a t
  rw [Exit.cell,Move.cell,Exit.inside _ (z _ t)];rfl

theorem mixnext (k n : ℕ) (b : Ready (code (child (mix k) n)).columns) :
    code (child (mix k) (n+1)) = Outlet.attach (code (node k)) (code (child (mix k) n)) := by
  apply Scope.cols_inj
  rw [Outlet.attach,Outlet.ext,← codeJ,Expr.columns_append,exit_move _ b,mixcols,mixcols]
  have l := recursion (Jcols k) (bare 3) n
  rw [show (code (Jk k)).columns.length = 3 by rw [Jcols]; rfl] at l
  rw [l,node_eq]
  rfl

end
end R5Series.Ord
