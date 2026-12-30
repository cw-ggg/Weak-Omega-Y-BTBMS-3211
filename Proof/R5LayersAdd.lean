import R5LayersEquiv

/-! 在高层的局部指数前加上低层 J，允许整个严格低于 J 乘 ω 的后段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Global.Layers.Jump
open R5Series
open R5Series.Figure (Data raw tierB)
open R5Global.Level (Slice place unplace)
open R5Global.Power (tag Window low)
open R5Global.Exponents
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {s t : GeneratedExpr} {x : Cut} {p : Data}

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (J)
open R5Global.Exponents.Tier (stop)
noncomputable section

theorem pos (K : ℕ) : 0 < J K := positive (s:=R5PointWeak.Seam.entry (K+2)) (by
  rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)];simp [R5PointWeak.A])

theorem top (K : ℕ) : index (three (K+1) 1) = J K * ω ∧ J K * ω < Y K := by
  have u : index (three (K+1) 1) = J K * ω := by
    rw [index,wt_single (three_peak _ _) (three_size _ _) (three_low _ _),three_prev,prev_succ,wrow_local,
      level_succ,level_zero,J,entry_rank (by omega : 1 ≤ K+2)]
  have a : Slice K (board (three (K+1) 1)) := ⟨⟨_,rfl⟩,three_start _ _,three_attach _ _⟩
  refine ⟨u,u.symm.trans_lt ((local_le a).trans_lt ?_)⟩
  rw [core,Y,R5Global.less,val_three,R5PointWeak.y_values]
  exact .cons (.cons (.rel (by decide : 2 < 3)))

theorem room (K : ℕ) : ∃ z : GeneratedExpr,
    Slice (K+1) (board z) ∧ (board z).n = 6 ∧ (board z).Peak 5 G 2 ∧
    z.val.val = stop K ++ [3] ∧ wt 2 ((board z).take 5) = J K ∧ index z = J K * ω := by
  let y := three (K+1) 1
  have a : Slice K (board y) := ⟨⟨_,rfl⟩,three_start _ _,three_attach _ _⟩
  obtain ⟨s,z,v,e⟩ := realize (top K).2
  obtain rfl : s = y := identify v.one a (e.trans (top K).1.symm)
  have w : (board y).n = 6 := three_size _ _
  have m : index z = J K * ω := v.rank.symm.trans e
  have b := win v.two (m.trans_lt ((top K).2.trans (bound K)))
  refine ⟨z,v.two,v.size.symm.trans w,v.match_peak w (three_peak _ _) le_rfl,?_,?_,m⟩
  · rw [Tier.raw b v.words,Tier.changeY,val_three];rfl
  rw [← (v.take (by decide : 2 ≤ 5)).rank,three_prev,prev_succ,wrow_local,level_succ,level_zero,
    J,entry_rank (by omega : 1 ≤ K+2)]

theorem lt (b : Window (K+1) t.val.val) : t.val.val < stop K ++ [3] ↔ index t < J K * ω := by
  obtain ⟨z,u,_,_,f,_,q⟩ := room K
  rw [← f,← R5Global.less,Level.equal b (win u (q.trans_lt ((top K).2.trans (bound _)))),← q]

theorem weak (b : Window (K+1) t.val.val) (l : index t < J K * ω) :
    ∃ v : GeneratedExpr, Window (K+1) v.val.val ∧ index v = J K + index t ∧
      v.val.val = stop K ++ t.val.val.drop 2 := by
  obtain ⟨z,u,w,p,f,k,q⟩ := room K
  have j := q.trans_lt ((top K).2.trans (bound _))
  let d := 5
  have c : index t < index z := l.trans_eq q.symm
  unfold index at c
  rw [wt_limit p w le_rfl] at c
  obtain ⟨n,e⟩ := Ordinal.lt_iSup_iff.mp c
  obtain ⟨A,B,r,g⟩ := (Shift.seed u w p n).descend e.le
  obtain ⟨y,rfl⟩ := r.source.real
  obtain ⟨v,rfl⟩ := r.target.real
  obtain rfl : y = t := Level.unique (win r.source (g.trans_lt (Level.bounded b))) b g
  have a : index v = J K + index y := by unfold index;rw [r.rank,k]
  have i : index v < J (K+1) := by
    rw [a]
    apply lt_of_lt_of_le _ (q.symm.trans_lt j).le
    have m : J K < J K * ω := by
      simpa using (isNormal_mul_right (pos K)).strictMono one_lt_omega0
    exact cap_principal _ (pos K) m l
  refine ⟨v,win r.target i,a,?_⟩
  have same : OmegaY.Expansion.Dynamics.take v.val d = OmegaY.Expansion.Dynamics.take z.val d := by
    apply code_injective;rw [code_take,code_take];exact r.head
  have head : v.val.val.take d = stop K := (congrArg Subtype.val same).trans (by change z.val.val.take d = _;rw [f];rfl)
  exact (List.take_append_drop d v.val.val).symm.trans (congrArg₂ List.append head r.words)

end
end R5Global.Layers.Jump
