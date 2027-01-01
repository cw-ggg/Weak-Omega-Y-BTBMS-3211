import R5ZGraftBTAppend

/-! 选原生共尾列上的两列起点，固定母入口为 2。下一起点同时严格覆盖任意接入后缀。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}
open R5WEqualityWindow (term forest earlier cofinal)
noncomputable def anchor (n : ℕ) : Cut := ⟨term n,earlier n⟩
abbrev topH (n : ℕ) : Forest := .node (List.replicate (n+1) [(1,.empty),(1,.empty)])
abbrev peak (n : ℕ) : Column := [(0,topH n)]

theorem shape (n : ℕ) : (anchor n).val.val.cols = [[],peak n] := by
  change (term n).val.cols = _;rw [forest];rfl

theorem strong (n : ℕ) : Strong (anchor n).val.val ∧ doubles (anchor n).val.val = [] := by
  change Strong (term n).val ∧ doubles (term n).val = []
  rw [forest,List.replicate_succ]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rw [R4Validity.columns];rfl
  · simp [R4Validity.columns,Tree.cols];intro e;cases e
  · simp [Tree.cols,lowRoot,Tree.empty]
  rfl

theorem length_two (n : ℕ) : (anchor n).val.val.cols.length = 2 := by rw [shape];rfl

theorem top_more (n : ℕ) : topH n < topH (n+1) := by
  have l : (anchor n).val.val < (anchor (n+1)).val.val := R5WEqualityWindow.step n
  rw [← node_cols (anchor n).val.val,← node_cols (anchor (n+1)).val.val,shape,shape,board_lt] at l
  have u : [[toLex (0, topH n)]] < [[toLex (0, topH (n+1))]] := by simpa [board,tokens,peak] using l
  simp only [List.cons_lt_cons_iff,lt_self_iff_false,and_false,or_false,Prod.Lex.lt_iff,ofLex_toLex] at u
  simpa using u

theorem higher (n : ℕ) (ds : List Column) : add (anchor n).val.val ds < (anchor (n+1)).val.val := by
  rw [add,shape,← node_cols (anchor (n+1)).val.val,shape,board_lt]
  exact List.Lex.cons (List.Lex.rel (List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,top_more n⟩))))

theorem choose (u : Supplied d) (y : Cut) : ∃ n x, Admission (anchor n) x d ∧ y.val.val < (anchor n).val.val := by
  obtain ⟨_,a,b,f⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨z,l,h⟩ : ∃ z : Cut, b.val.val ≤ z.val.val ∧ y.val.val ≤ z.val.val :=
    (le_total b.val.val y.val.val).elim (fun t => ⟨_,t,le_rfl⟩) (fun t => ⟨_,le_rfl,t⟩)
  obtain ⟨n,_,_,t⟩ := cofinal z
  have g : z.val.val < (anchor n).val.val := t
  have w := (strong n).1
  have k : best d < adjoin (anchor n).val.val d := ((best_admitted f).trans l).trans_lt
    (g.trans_le (R5ZPaste.prefix_le (List.prefix_append _ _)))
  obtain ⟨x,e⟩ := pasting u (anchor n) w (by rw [(strong n).2];simp) k
  exact ⟨n,x,(R5ZPaste.install w u.1 e).1,h.trans_lt g⟩

theorem initial (u : DoubleBlock d) (a : Admission (anchor n) x d) :
    x.val.val.cols = [] :: peak n :: doubleRoot :: (rem 2 d).cols := by
  obtain ⟨ds,g⟩ := u.start
  rw [a.2.2,adjoin,Tree.cols,length_two,shape,← node_cols d,g,ker_shift_node,Tree.cols,rem,Tree.cols,
    List.tail_cons,ker_shift_node];rfl

theorem stripe (u : DoubleBlock d) (a : Admission (anchor n) x d) : Stripe x.val.val 2 := by
  have t := installed_stripe a u;rw [length_two] at t;exact t
end R5ZGraftBT
