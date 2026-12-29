import R5SeriesPath

/-! 在 3211 以下同时取得 J 及 J(3)。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Ord
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open LetterHeight (pile ready)
open R5TriProbe (R node)
open R5WReselectReview (Cut)
open R5PointAnchor
noncomputable section

theorem row_path (k : ℕ) : R4Prefix.Path (((ready k).snoc duo).snoc (bare 3))
    (code (R5TriProbe.child (k+1) 0)) := by
  have q := band_path k 2
  have t : (ready k).columns = [.nil,slot k] := rfl
  have y := cut_root t duo 1
  have e : Raw.fs ((ready k).snoc (band 1 3)) 1 =
      some (((ready k).snoc duo).snoc (raiseColumn 1 2 (slot k))) := by
    rw [t,R5PointAnchor.blocks,R5PointAnchor.blocks,Nat.zero_mul,fixedCol] at y
    exact y
  have u := q.head (show Raw.Step (((ready k).snoc duo).snoc (raiseColumn 1 2 (slot k))) _
    from ⟨by simp,1,e⟩)
  exact (R4Prefix.head_bare (c:=.nil) (p:=3) (x:=raise 1 2 (H k))
    (R4Prefix.generated (gen _) u) (List.prefix_refl _)).trans u

def Jk (k : ℕ) : Cut := (of_path (jump_path k)).choose
def Mk (k : ℕ) : Cut := (of_path (row_path k)).choose

theorem codeJ (k : ℕ) : code (Jk k) = (code (node k)).snoc duo :=
  by rw [node_eq];exact (of_path (jump_path k)).choose_spec.1

theorem codeM (k : ℕ) : code (Mk k) = (code (Jk k)).snoc (bare 3) := by
  rw [codeJ,node_eq]; exact (of_path (row_path k)).choose_spec.1

theorem firstJ : Jk 1 = R5PointAnchor.J := by
  apply code_inj;rw [codeJ,code_J];rfl

theorem firstM : Mk 1 = R5PointAnchor.row 0 := by
  apply code_inj;rw [codeM,firstJ,row_code];rfl

theorem slot_clear (k : ℕ) : Clear (slot k) := by
  intro j w l
  have eq (u k : ℕ) : (hook w l).word (pile u k) = raise 1 w (pile u k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [LetterHeight.pile_succ,Move.word,ih,raise]
      simp [hook,KCheck.UnderK.Second.two,KCheck.UnderK.Second.bare,Move.column,Move.cells,
        Move.word,raiseColumn,raise,bump]
  simp only [slot,H,raiseColumn,Move.column,Move.cells,raise,Move.word,
    LetterHeight.pile_raise 1 j 1 k (by decide),eq]
  simp [hook,KCheck.UnderK.Second.bare,Move.column,Move.cells,Move.word,raiseColumn,raise,bump]

theorem node_ready (k : ℕ) : Ready (code (node k)).columns := by
  rw [node_eq];exact ⟨by change 1 < 2;decide,[slot k],rfl,by simpa using slot_clear k⟩

theorem M_children (k n : ℕ) : (code (child (Mk k) n)).columns =
    (code (Jk k)).columns ++ List.replicate n duo := by
  have eq : (code (Jk k)).columns = [.nil,slot k,duo] := by rw [codeJ,node_eq];rfl
  have b := public_child (x:=Mk k) (p:=2) (q:=.nil) (c:=duo) (codeM k)
    (by simp [Naked,duo,bare,Column.entries]) (by simp [Naked,Column.entries])
    (by rw [eq];rfl) n
  rw [b,eq]
  have t : (fun j => pieceAt 2 ([Column.nil,slot k,duo].length-2) j .nil duo
      ([Column.nil,slot k,duo].drop 3)) = fun _ => [duo] := by
    funext j; rfl
  rw [t]
  clear b
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.replicate_succ',← List.append_assoc,
      ih,List.append_assoc]; rfl

theorem M_zero (k : ℕ) : child (Mk k) 0 = Jk k := by
  apply code_inj;apply Scope.cols_inj;rw [M_children,List.replicate_zero,List.append_nil]


theorem M_succ (k n : ℕ) : code (child (Mk k) (n+1)) = (code (child (Mk k) n)).snoc duo := by
  apply Scope.cols_inj;rw [M_children,Expr.columns,M_children,List.replicate_succ',List.append_assoc]

theorem M_ready (k n : ℕ) : Ready (code (child (Mk k) n)).columns := by
  rw [M_children,codeJ,Expr.columns]
  apply Ready.more ((node_ready k).more (by simp [clear_duo]))
  intro c h; rw [List.eq_of_mem_replicate h]; exact clear_duo

/-- 每一项都有来自普通三号种子的实际展开路径。 -/
theorem addressM (k : ℕ) : ∃ p, R5TriProbe.follow (BTBMS.seed 3) p = some (Mk k).val.val := by
  have g := (row_path k).trans (walk_path (show Raw.walk (limitChild 3)
      (R5TriProbe.address (k+1) ++ [0]) = some (code (R5TriProbe.child (k+1) 0)) by
    apply KCheck.UnderK.Second.appendWalk (R5TriProbe.raw_address _)
    rw [Raw.walk,if_neg (by rw [R5TriProbe.code_L];simp [ready,KCheck.UnderK.Second.wrap]),
      R4Validity.fs_eq (BTBMS.Closure.std_inL (R5TriProbe.generated _).2), R5TriProbe.first];rfl))
  obtain ⟨p,v⟩ := path_walk g
  refine ⟨p,(R5TriProbe.decode (.seed 3) ?_).1⟩
  rw [R4Validity.enc_seed,v]
  exact congrArg some (of_path (row_path k)).choose_spec.1.symm

end
end R5Series.Ord
