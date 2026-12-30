import R5BeyondInner
/-! 真实局部右乘 ω。先在本层取空间，再借本层 J 的不可分解性保持严格上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}

def times := endAt 3 [(0,.empty)]

theorem limit_core (K : ℕ) : Closure.Residual (J K) := by
  rw [J,← Closure.core_iff,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)]
  refine ⟨Jump.head K,by simp [R5PointWeak.A],?_⟩
  intro t h;have e := congrArg List.getLast? h;simp [R5PointWeak.A] at e

theorem times_lt {o : Ordinal.{0}} (l : o < J K) : o * ω < J K :=
  (Ordinary.principal_le l (limit_core K).2.1).lt_of_ne (Ne.symm ((limit_core K).2.2 _))

theorem times_rank (a : Inner K (raw s x)) (c : Clean s.val.val) :
    ∃ t y, times (raw s x) = raw t y ∧ Inner K (raw t y) ∧ R y = R x * ω := by
  obtain ⟨t,b,_,_,_,h,d⟩ := Figure.Gate.Zero.live a.1 c
  obtain ⟨y,v⟩ := Ordinary.clean_room ((Figure.Gate.Zero.ordinary_iff a.1).mp c)
  have e : y.val.val = (times (raw s x)).2 := by
    apply R4Validity.enc_injective
    change R5PointAnchor.code y = R4Validity.enc (.node (x.val.val.cols ++ [[(0,.empty)]]))
    rw [v.extra,R4Validity.enc_snoc,show BTBMS.Tree.node x.val.val.cols = x.val.val by cases x.val.val;rfl]
    simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl
  refine ⟨t,y,Prod.ext h.symm e.symm,inner_of ⟨_,_,rfl,?_,?_⟩ (v.rank.trans_lt (times_lt ((inner a.1).mp a))),v.rank⟩
  · rw [v.rank];exact mul_pos a.1.1.info.1 omega0_pos
  rw [← core,b.rank,d,v.rank]

theorem times_inner (a : Inner K p) (c : Clean p.1) : Inner K (times p) := by
  obtain ⟨s,x,rfl,_⟩ := Figure.Gate.Zero.real a.1
  obtain ⟨_,_,e,b,_⟩ := times_rank a c;rw [e];exact b

theorem peel (a : Inner K (raw s x)) {o : Ordinal.{0}} (e : R x = o * ω) :
    ∃ p, Inner K p ∧ Clean p.1 ∧ raw s x = times p := by
  have pos : 0 < o := by
    apply lt_of_le_of_ne zero_le;intro h;rw [← h,zero_mul] at e;exact a.1.1.info.1.ne e.symm
  have l : o < R x := by rw [e];simpa using (isNormal_mul_right pos).strictMono one_lt_omega0
  obtain ⟨_,_,f,b⟩ := Short.exists K pos (l.trans ((Figure.Nest.rank_lt _ _).mpr a.1.2))
  obtain ⟨t,y,d,c,m,u⟩ := Figure.Gate.Zero.cover b
  have v := m.trans_eq f
  have w : Inner K (raw t y) := (inner d).mpr (v.trans_lt (l.trans ((inner a.1).mp a)))
  obtain ⟨r,z,h,k,i⟩ := times_rank w c
  have q : R x = R z := by
    rw [e,i];exact (Ordinary.principal_le (f.symm.trans_lt u) (cap_principal _ d.1.info.1)).antisymm
      (mul_le_mul_left v _)
  obtain rfl := Figure.Gate.Anchor.eq_rank q
  exact ⟨_,w,c,by rw [h];exact Prod.ext ((a.1.1.equal k.1.1).mpr rfl) rfl⟩

theorem times_size (a : Inner K p) (c : Clean p.1) :
    massY (up K p).1 < massY (up K (times p)).1 ∧ massB (up K p).2 < massB (up K (times p)).2 := by
  have b := times_inner a c
  rw [(size a).1,(size a).2,(size b).1,(size b).2,Figure.Nest.Floor.wide,Figure.Nest.Floor.wide]
  simp [times,endAt,BTBMS.Tree.cols]

end R5Global.Layers.Beyond
