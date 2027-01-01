import R5ZBareReverseGate
/-! 左闭右开窗口恰好由固定外列前缀给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZBareReverse
open BTBMS R5Z.Phys R5ZHZYBare
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5ZFullPairRank (array stripe)
open R5ZFan (leaf lowRoot rootBT)
open Ordinal
noncomputable section
variable {n : ℕ} {x : Cut}

theorem fixed_W (n : ℕ) : ω ^ R (W n) = R (W n) := by
  apply (R5ZFan.leaf_iff _).mp
  rw [rawW]
  have low : lowRoot ∉ (List.range n).map (stripe 0 0) := by
    intro h
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    simp [stripe,R5ZFullPairRank.pair,lowRoot,BTBMS.Tree.empty] at e
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [R5Global.Level.RawClean,R4Validity.columns,gate,tip,array,Tree.cols,Tree.cols]
    simp [R4Validity.col_nil,stripe]
    exact fun h => List.cons_ne_nil _ _ ((R4Validity.col_nil _).mp h.symm)
  · simp only [gate,tip,array,Tree.cols,List.cons_append,List.mem_cons,List.mem_append,low,false_or]
    simp [lowRoot]
  simp [gate,tip,array,Tree.cols,rootBT]

theorem upper (n : ℕ) : R (W n) < R (T n) := by
  rw [R5TriProbe.compare,rawW,T,expand_stack,gate,tower,tip,tip,board_lt,board,board,
    List.map_append,List.map_append]
  apply prepend_lt
  apply List.Lex.rel
  apply List.Lex.rel
  apply Prod.Lex.right
  rw [stack_succ,stack_zero,stack_succ]
  apply (board_lt _ _).mpr
  apply List.Lex.rel
  apply List.Lex.cons
  apply List.Lex.rel
  exact Prod.Lex.right _ (BTBMS.Forest.empty_lt (by simp [stack_succ,BTBMS.Tree.empty]))

theorem first_gap (c : Column) : ¬ tokens c < tokens [(0,.empty)] ∨ c = [] := by
  cases c with
  | nil => exact .inr rfl
  | cons a c =>
    left;intro h
    have l := (List.cons_lt_cons_iff.mp h).resolve_right (fun t => List.not_lt_nil _ t.2)
    rw [Prod.Lex.lt_iff] at l
    rcases l with l|⟨_,l⟩
    · exact Nat.not_lt_zero _ l
    exact (BTBMS.Forest.empty_lt l.ne).not_gt l

theorem whole {p c : Column} (l : tokens p ≤ tokens c)
    (h : tokens c < tokens (p ++ [(0,.empty)])) : c = p := by
  induction p generalizing c with
  | nil => exact (first_gap c).resolve_left (fun t => t h)
  | cons a p ih =>
    cases c with
    | nil => exact (l.not_gt (List.nil_lt_cons ..)).elim
    | cons b c =>
      change toLex a :: tokens p ≤ toLex b :: tokens c at l
      change toLex b :: tokens c < toLex a :: tokens (p ++ [(0,.empty)]) at h
      rcases head_le l with z|⟨z,u⟩
      · rcases List.cons_lt_cons_iff.mp h with e|⟨e,_⟩
        · exact (z.not_gt e).elim
        exact (z.ne e.symm).elim
      obtain rfl : a = b := congrArg ofLex z
      rw [ih u (List.cons_lt_cons_self.mp h)]

theorem cylinder {a : List Column} {p : Column} {b : List Column} :
    a ++ [p] <+: b ↔ board (a ++ [p]) ≤ board b ∧ board b < board (a ++ [p ++ [(0,.empty)]]) := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [List.append_assoc,List.singleton_append,board,board,board,List.map_append,
      List.map_append,List.map_append,List.map_singleton,List.map_singleton,List.map_cons]
    constructor
    · rcases u with _|⟨v,u⟩
      · exact le_rfl
      exact (prepend_lt _ (List.cons_lt_cons_self.mpr (List.nil_lt_cons ..))).le
    apply prepend_lt
    apply List.Lex.rel
    rw [tokens,tokens,List.map_append]
    conv => lhs; rw [←List.append_nil (List.map toLex p)]
    exact prepend_lt _ (List.nil_lt_cons ..)
  rintro ⟨l,h⟩
  obtain ⟨(_|⟨c,r⟩),eq,m,t⟩ := same_prefix l h
  · exact (m.not_gt (List.nil_lt_cons ..)).elim
  have lo := (head_le m).elim le_of_lt (fun g => g.1.le)
  have hi := (List.cons_lt_cons_iff.mp t).resolve_right (fun g => List.not_lt_nil _ g.2)
  obtain rfl := whole (p:=p) (c:=c) lo hi
  exact ⟨r,by rw [eq,List.append_assoc];rfl⟩

def Extends (n : ℕ) (x : Cut) : Prop := (middle n).cols <+: x.val.val.cols

theorem ext_iff : Extends n x ↔ R (Q n) ≤ R x ∧ R x < R (W n) := by
  rw [←not_lt,R5TriProbe.compare,R5TriProbe.compare,rawQ,rawW,not_lt]
  have eq : Tree.node x.val.val.cols = x.val.val := by cases x.val.val;rfl
  unfold Extends
  conv => rhs; rw [←eq]
  rw [middle,gate,tip,tip,board_lt,board_le]
  exact cylinder (a:=(array 0 0 n).cols) (p:=[(n,stack n 0 1),(n,.empty)])

theorem initial (n : ℕ) : Extends n (Q n) := by
  unfold Extends;rw [rawQ]

theorem lower (n : ℕ) : R (Q n) < R (W n) := (ext_iff.mp (initial n)).2

theorem old_band (a : Extends n x) : middle n ≤ x.val.val ∧ x.val.val < tower n 2 := by
  obtain ⟨l,h⟩ := ext_iff.mp a
  exact inside.mpr ⟨l,h.trans (upper n)⟩

theorem smaller_physical (a : Extends n x) : R5ZHZYPhys.P 1 0 x.val.val :=
  R5ZHZYBare.physical ⟨x,old_band a⟩
end
end R5ZBareReverse
