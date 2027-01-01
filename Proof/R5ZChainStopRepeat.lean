import R5ZChainStopFrame

/-! 非底地址若切在标记右侧，必可重开原森林，从而找到更小的超价接缝。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open Ordinal
variable {T U : Table} {r p a i : ℕ} {g : Addr} {κ : Ordinal.{0}}

theorem attached (h : Reach 4 T (Blocks.B 0 i)) : Attached T 0 4 := by
  have o := (Segment.cut 0 i).1
  generalize Blocks.B 0 i = V at h o
  induction h with
  | refl => exact o
  | tail _ e ih =>
    apply ih
    cases e with
    | take => exact o.take _
    | copy _ q l v w => rw [term_eq q v w];exact o.next q l _

theorem Frame.peaks (b : Frame κ T r p) (k : Attached T 0 4) :
    ∃ g i a, T.Peak r g i ∧ T.Peak p g a ∧ r ≤ a ∧ g.q < r := by
  have z : T G 0 r := (k le_rfl (by decide) b.left (b.right.trans (by rw [b.width];omega))).mpr ⟨rfl,rfl⟩
  obtain ⟨g,i,l⟩ := (split_last _ _).resolve_left (fun u => u z)
  have y := b.full (Table.root l.bit)
  obtain ⟨v,a,q⟩ := (split_last _ _).resolve_left (fun u => u y)
  obtain rfl := (q.high y).1.antisymm (l.high (b.equal.mp (Table.root q.bit))).1
  exact ⟨_,_,_,l,q,(q.high y).2 rfl,Table.lt (Table.root l.bit)⟩

theorem Frame.arm (b : Frame κ T r p) (o : Sources T) (q : T.Peak p g a)
    (v : r < a) (k : g ≠ G) : T.Peak a (bare r 1) r := by
  have t := Table.root q.bit
  have m := Table.lt (b.equal.mp t)
  have h := (Table.branch q.bit (m.trans v) le_rfl).mp t
  rcases lift_visible q.left (legacy b.body v (take_bit.mpr ⟨q.left,h⟩) m.le k) with y|⟨_,d,f⟩
  · exact y
  exact (k (o.sink b.left d f q.bit)).elim

theorem Frame.reopen (b : Frame κ T r p) (o : Sources T) (q : T.Peak p g a)
    (v : T.Peak a (bare r 1) r) (bad : κ < wt 4 T) :
    ∃ U, Reach 4 U T ∧ Seam κ U ∧ κ < wt 4 U ∧ wt 4 U < wt 4 T := by
  have l := b.left
  have y := v.left
  have m := q.left
  obtain ⟨n,_,w⟩ := first q b.width (l.trans y.le) b.paid bad
  have low := short q.bit (Table.lt (b.equal.mp (Table.root q.bit)))
  have g' := renew_body q l b.body y v (low.trans (bare_mono _ (by decide : 0 < 1))).le (n+1)
  have paid : wt 4 ((term q (n+1)).take (r+1)) ≤ κ := by
    rw [term_cut q _ (by omega : r+1 ≤ p),← take_take T (by omega : r+1 ≤ p)]
    exact (monotone (R5ZChainContinue.truncate (by omega) (by rw [take_n,b.width];omega)) le_rfl).trans b.paid
  have e := term_step q b.width (l.trans y.le) (n+1)
  obtain ⟨U,u,s,k⟩ := seek (via o (.single e)) ⟨l,g',.inl paid⟩ w
  exact ⟨U,u.tail e,s,k,(monotone u le_rfl).trans_lt (lt_wt e)⟩
end R5ZChainStop
