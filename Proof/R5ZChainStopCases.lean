import R5ZChainStopTwin

/-! 同一阈值的两类剩余整表。底切在 4、切到 4 以前时可直接计算整表权。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
open Ordinal
open scoped Ordinal
variable {T U : Table} {r p n s i j : ℕ} {g : Addr} {κ : Ordinal.{0}}

def Small (g : Addr) : Prop := g = G ∨ (∃ s, 4 ≤ s ∧ g = bare s 0) ∨
  ∃ s a, 4 ≤ s ∧ s < a ∧ g = (bare s 1).tip a 0

theorem Frame.small (b : Frame κ T r p) (o : Sources T) (v : T.Peak r g i) : Small g := by
  rcases o.layer.kinds b.left v.bit with e|e|⟨s,l,e⟩|e
  · exact .inl e
  · exact .inr (.inl e)
  · subst g;exact (b.low l (Table.root v.bit)).elim
  exact .inr (.inr e)

def Rest (κ : Ordinal.{0}) (T : Table) : Prop :=
  (∃ r p a, Frame κ T r p ∧ Least κ T ∧ T.Peak p G a ∧ r < a ∧ ¬ T.Peak a (bare r 1) r) ∨
  (∃ r p g i, Twin κ T r p g i ∧ Small g)

theorem Rest.over (b : Rest κ T) : κ < wt 4 T := by
  rcases b with ⟨_,_,_,_,h,_⟩|⟨_,_,_,_,h,_⟩ <;> exact h.over

theorem finish (v : Reach 4 T (Blocks.B 0 i)) (b : Least κ T) : ∃ U, Reach 4 U T ∧ Rest κ U := by
  have o := sources v
  obtain ⟨r,p,f⟩ := framed b.seam
  obtain ⟨g,j,a,y,q,k,_⟩ := f.peaks (attached v)
  rcases b.where_cut o f q k with rfl|⟨l,rfl,m⟩
  · obtain ⟨U,s,x,h,_,a⟩ := twin b o f q y
    exact ⟨U,h,.inr ⟨_,_,_,_,a,f.small o y⟩⟩
  exact ⟨_,.refl,.inl ⟨_,_,_,f,b,q,l,m⟩⟩

theorem Twin.before (b : Twin κ T r p g i) (l : i < 4) :
    wt 4 (T.take p) = κ ∧ wt 4 T = Order.succ κ := by
  have t := blocked b.width b.last l (b.left.trans b.right.le)
  have e := b.paid.antisymm (Order.lt_succ_iff.mp (b.over.trans_eq t))
  exact ⟨e,by rwa [e] at t⟩

theorem Twin.four (b : Twin κ T r p G 4) (o : Sources T) (h : IsPrincipal (· + ·) κ) :
    wt 4 (T.take p) = κ ∧ wt 4 T = κ * ω := by
  have t := wt_single b.last b.width o.layer.cross
  have e := b.paid.eq_or_lt.resolve_right (fun l => (b.over.trans_eq t).not_ge
    (R5Global.Ordinary.principal_le l h))
  exact ⟨e,by rwa [e] at t⟩

theorem residual (v : Reach 4 T (Blocks.B 0 i)) (s : Seam κ T) (k : κ < wt 4 T) :
    ∃ U, Reach 4 U T ∧ Rest κ U := by
  obtain ⟨V,h,l⟩ := minimize s k
  obtain ⟨U,m,u⟩ := finish (h.trans v) l
  exact ⟨_,m.trans h,u⟩

theorem test (l : 1 ≤ κ) : κ < OmegaY.PTO.rho (left 0) ↔
    ∃ i U, Reach 4 U (Blocks.B 0 (i+1)) ∧ Rest κ U := by
  constructor
  · intro k
    obtain ⟨i,T,v,s,m⟩ := (exact_test l).mp k
    obtain ⟨U,u,b⟩ := residual v s m
    exact ⟨_,_,u.trans v,b⟩
  rintro ⟨i,U,v,b⟩
  exact b.over.trans ((monotone v le_rfl).trans_lt (Chart.below ⟨_,.refl⟩).1)
end R5ZChainStop
