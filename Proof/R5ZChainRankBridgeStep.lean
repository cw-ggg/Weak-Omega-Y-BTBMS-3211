import R5ZChainRankBridgeLift

/-! 标准域上的真实取支。双头列后接一列时，整个基本列均在同一支号等秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.RankBridge
open OmegaY.Normalization Scale OmegaY.Expansion Dynamics
open R5Z.Letter R5Global.Layers R5Series.Figure
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open R5PointAnchor (child)
open scoped Ordinal
variable {v t : GeneratedExpr} {x y : Cut}

theorem weak_children (h : t.val.val = v.val.val ++ [4,5]) (g : ω ^ rho t = rho t)
    (b : (Nest.Floor.single (raw v x)).2 = y.val.val)
    (p : 0 < v.val.val.length) (n : ℕ) :
    (OmegaY.PTO.child t n).val.val = v.val.val ++ List.replicate (n+1) 4 := by
  let i := v.val.val.length
  let u : GeneratedExpr := ⟨_,t.property.take (i+1)⟩
  have e : u.val.val = v.val.val ++ [4] := by
    change t.val.val.take (i+1) = _
    rw [h,List.take_append];simp [i]
  have w : len u.val = i+1 := by rw [len,e,List.length_append];rfl
  have d : Epsilon t.val := ⟨t.property,by rw [generated_rank,g]⟩
  have a : R5Series.board u R5Series.G 0 i := by
    change code (Dynamics.take t.val (i+1)) _ _ _
    rw [code_take];apply Table.take_bit.mpr
    exact ⟨Nat.lt_succ_self _,R5Global.atom_link (s:=t) d.single p (by
      rw [R5Series.board,code_n,len,h,List.length_append];unfold i;simp)⟩
  have k : Nest.Floor.single (raw u x) = raw t y := by
    apply Prod.ext _ b
    change u.val.val ++ [u.val.val.getLast?.getD 0+1] = t.val.val
    rw [e,h,List.getLast?_concat,List.append_assoc];rfl
  obtain ⟨b,c,m⟩ := Nest.Floor.weak k w p a
  have z := Nest.Floor.echo b p (s:=u.val) c.symm (fun j => (OmegaY.PTO.child t j).val)
    (R5Series.native t m b) n
  rw [e,List.getLast?_concat,Option.getD_some,List.append_assoc] at z
  rw [List.replicate_succ]
  exact z

structure MatchStep (v : GeneratedExpr) (x : Cut) (t : GeneratedExpr) (y : Cut) : Prop where
  weak : t.val.val = v.val.val ++ [4,5]
  forest : y.val.val = (ELimit.peak (raw v x)).2
  fixed : Eps.Limit (R y)
  value : R y = Eps.ceilingE (R x)
  equal : rho t = R y
  live : R5PointAnchor.Live (R5PointAnchor.code y)
  digits : ∀ n, (OmegaY.PTO.child t n).val.val = v.val.val ++ List.replicate (n+1) 4
  columns : ∀ n, (R5PointAnchor.code (child y n)).columns =
    (R5PointAnchor.code x).columns ++ List.replicate (n+1) R5PointAnchor.duo
  ranks : ∀ n, rho (OmegaY.PTO.child t n) = R (child y n) ∧
    R (child y n) = Eps.stage (R x) (n+1)

theorem extend (m : 2 ∈ v.val.val) (b : rho v = R x) (f : Eps.Limit (R x)) :
    ∃ t y, MatchStep v x t y := by
  obtain ⟨K,s,a,l⟩ := inner_exists x (zero_lt_one.trans f.1)
  have z : Eps.At K (raw s x) (R x) := ⟨_,_,rfl,a,rfl,.inr f.2.1⟩
  have u := (ELimit.reached z (.inr f) l).1
  obtain ⟨t,h,j⟩ := lift_word a f.2.1 m b u (Eps.limit _).2.1 (w:=[5]) rfl
  obtain ⟨r,y,e,_,k,_⟩ := u
  obtain ⟨_,_,d,c⟩ := ELimit.children z (ELimit.below l).le e
  have p : 0 < v.val.val.length := List.length_pos_of_mem m
  have r0 : (Nest.Floor.single (raw v (child y 0))).2 = y.val.val := by
    have q : (child y 0).val.val = (Gate.Fall.four (raw s x)).2 := (congrArg Prod.snd (c 0)).symm
    have w : y.val.val = (ELimit.peak (raw s x)).2 := (congrArg Prod.snd e).symm
    simp [Nest.Floor.single,raw,q,w,Gate.Fall.four,ELimit.peak,BTBMS.Tree.cols]
  have g := weak_children h (by rw [j];exact (Eps.limit _).2.1) r0 p
  refine ⟨t,y,h,(congrArg Prod.snd e).symm,by rw [k];exact Eps.limit _,k,j.trans k.symm,d,g,?_,?_⟩
  · intro n
    have q := Eps.tower_b (raw s x) (n+1)
    rw [c n] at q;exact q
  intro n
  have q := z.all (ELimit.below l).le (n+1)
  have w := Eps.tower_y (raw s x) (n+1)
  rw [List.replicate_succ] at w
  obtain ⟨v',i,o⟩ := lift_word a f.2.1 m b q (by rw [Eps.stage_succ];exact OneY.PairPTO.epsilonAbove_fixed _) w
  have eq : OmegaY.PTO.child t n = v' := Subtype.ext (Subtype.ext ((g n).trans
    (by rw [List.replicate_succ];exact i.symm)))
  obtain ⟨_,_,u,_,r',_⟩ := q
  obtain ⟨rfl,rfl⟩ := Nest.raw_inj (u.symm.trans (c n))
  exact ⟨eq ▸ o.trans r'.symm,r'⟩
end R5ZChain.RankBridge
