import R5ZChainRankBridgeCrown

/-! 在充分高的旧窗口中切去首两列。固定点的尾部就是唯一强代表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.RankBridge
open OmegaY.Normalization Scale OmegaY.Expansion Dynamics
open R5Z.Letter R5Global.Layers R5Series.Figure
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open scoped Ordinal
variable {s v : GeneratedExpr} {x : Cut} {K : ℕ} {w : List ℕ}

theorem inner_suffix (a : Beyond.Inner K (raw s x)) (f : ω ^ R x = R x) :
    ∃ u : Expr, u.val = 1 :: s.val.val.drop 2 ∧ Strong u ∧ Relative u ∧ rank u = R x := by
  obtain ⟨c,r,_⟩ := Gate.Zero.slice a.1
  have h := (R5Global.Power.test.mp (R5Global.Exponents.win c
    (r.trans_lt ((Beyond.inner a.1).mp a)))).1
  obtain ⟨l,d,_⟩ := Gate.Zero.lower a.1
  change 2 < len s.val at l
  change Affine.num s.val.val 2 = 2 at d
  obtain ⟨u,y,b,k,j⟩ := R5Z.Roots.excise (x:=s) h (by decide : 0 < 2) l.le (fun i => by
    rw [Affine.num,List.getElem?_eq_getElem i] at d;exact d)
  have z : rank u = R x := b.power.trans (by rw [j];exact (congrArg (ω ^ ·) r).trans f)
  refine ⟨u,y,?_,k,z⟩
  rcases b with b|b
  · have e : (1 :: s.val.val.drop 2) = [1] := y.symm.trans b
    have q := congrArg List.length e
    simp only [List.length_cons,List.length_drop,List.length_nil] at q
    unfold len at l;omega
  exact thin_fixed b k (by rw [z,f])

theorem lift_word (a : Beyond.Inner K (raw s x)) (f : ω ^ R x = R x)
    (m : 2 ∈ v.val.val) (b : rho v = R x) {p : Data} {o : Ordinal.{0}}
    (h : Eps.At K p o) (g : ω ^ o = o) (y : p.1 = s.val.val ++ 4 :: w) :
    ∃ t : GeneratedExpr, t.val.val = v.val.val ++ 4 :: w ∧ rho t = o := by
  have e : Epsilon v.val := ⟨v.property,by rw [generated_rank,b,f]⟩
  obtain ⟨u,i,j,k,d⟩ := fromTwo_sound e m
  obtain ⟨r,z,l,n,q⟩ := inner_suffix a f
  have eq : u = r := unique j.toThin k l.toThin n (by
    rw [← (spec u).2.1,d,generated_rank,b,q])
  subst r
  obtain ⟨t,c,rfl,h,rfl,_⟩ := h
  obtain ⟨r,o,l,n,q⟩ := inner_suffix h g
  have sz : 2 < s.val.val.length := (Gate.Zero.lower a.1).1
  change t.val.val = _ at y
  have u0 : r.val = u.val ++ 4 :: w := by
    rw [o,z,y,List.drop_append_of_le_length sz.le];rfl
  refine ⟨⟨normal r,(spec r).1⟩,keep_crown e m i l n u0,?_⟩
  rw [← generated_rank];exact (spec r).2.1.trans q

theorem inner_exists (x : Cut) (l : 0 < R x) :
    ∃ K s, Beyond.Inner K (raw s x) ∧ R x < R5Global.Level.root K := by
  obtain ⟨K,_,_,g⟩ := R5WEqualityWindow.cofinal x
  have a : R x < R5Global.Level.root K := ((Nest.rank_lt (R5WEqualityWindow.atTerm K) x).mpr g).trans
    ((R5TriProbe.at_term K).trans_lt (anchors K).2)
  have b := a.trans (Eps.ltJ _)
  obtain ⟨s,p,_⟩ := Gate.represent l (b.trans (Higher.aboveJ _))
  exact ⟨K,s,(Beyond.inner p).mpr b,a⟩

theorem limit_of_last (k : Eps.LastB x.val.val) (l : 1 < R x) : Eps.Limit (R x) := by
  obtain ⟨_,_,a,_⟩ := inner_exists x (zero_lt_one.trans l)
  exact (Eps.limit_iff a l).mp ((Eps.last_iff a).mpr k)
end R5ZChain.RankBridge
