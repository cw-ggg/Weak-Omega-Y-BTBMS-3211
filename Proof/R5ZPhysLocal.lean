import R5ZPhysFocus

/-! 实际相邻转父时，已定价旧列只须核本次路径上的数值窗口。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
open OmegaY.Normalization.Scale (Addr Table Loc col Fits)
open R5Z.OY.Physical (pick Pricing Starts tag Turn)
variable {E : Forest} {c : ColAddr} {A : Table} {S : Stack} {q p k i : ℕ} {b h : Addr}
  {fee : ℕ → Addr → Key} {ok : Addr → Prop} {X : List ℕ} {C D : List (Token Key)}

def LocalTest (A : Table) (fee : ℕ → Addr → Key) (S : Stack) (E : Forest) (c : ColAddr)
    (q p : ℕ) (b : Addr) (W : List Key) : Prop :=
  ∀ ⦃u⦄, Focus E c S W q p u → W < OY.Physical.amount (prices S u) →
    InCash (lowerCost A fee u b) (prices S u) W

/-- 这条消息要走的路径和真实最后发送者由原生 B 确定。
    此处刻意没有输入任何新列的付款父字或可用性。 -/
theorem local_supply (std : IsStd E) (s : StackAt E c S) (old : Previous A fee S)
    (left : (parents E c)[k]? = some q) (right : (parents E c)[k+1]? = some p) (lt : p < q)
    (test : LocalTest A fee S E c q p b (query E c (k+1))) :
    ∃ u Y, OY.Path A b q u ∧ OY.Next (col A u) b p ∧ OY.Trace (col A u) u (b < ·) Y ∧
      tokens ((row E c).drop (k+1)) ≤ OY.Physical.gross A fee (b < ·) Y := by
  have ne := query_pos left
  have n : Noninc (query E c (k+1)) := cutQuery_noninc _ _
  have window := cash_window old (fun ⦃_⦄ a => a.live) (fun ⦃_⦄ a => prices_sorted std s a.live) test
  have path := narrow_bound s (std_inL std) n ne .refl .refl
    (native_bound std s (List.prefix_refl _) left right lt)
  exact (window.coupled (focus_bypass std s n ne q p)).last window.ceiling path

theorem local_available (std : IsStd E) (s : StackAt E c S) (old : Previous A fee S)
    (left : (parents E c)[k]? = some q) (right : (parents E c)[k+1]? = some p) (lt : p < q)
    (test : LocalTest A fee S E c q p b (query E c (k+1))) : ∃ g, Loc A p g ∧ b < g := by
  obtain ⟨_,_,_,⟨⟨g,t,y⟩,_⟩,_⟩ := local_supply std s old left right lt test
  exact ⟨_,OmegaY.Normalization.Scale.Table.loc y,t⟩

theorem local_turn {V : OmegaY.Normalization.Scale.Column} (std : IsStd E) (s : StackAt E c S)
    (old : Previous A fee S) (left : (parents E c)[k]? = some q) (right : (parents E c)[k+1]? = some p)
    (lt : p < q) (test : LocalTest A fee S E c q p b (query E c (k+1)))
    (v : Fits A (p+1) V) (f : OY.First V p h) (t : OY.Trace V (p+1) (b < ·) X)
    (pay : Pricing A fee (b < ·) X (tokens ((row E c).drop (k+1)))) : Turn A q b p V := by
  obtain ⟨_,_,a,d,r,l⟩ := local_supply std s old left right lt test
  exact OY.Physical.turn_price v (fun ⦃_ _⦄ y => f.last y) a d t r pay l

end R5Z.Phys
