import R5ZChainZeroFamily
import R5ZBareSchedule

/-! 把真实弱词的冠换成局部秩窗口的前两位。保留末两位 4、9。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZBareNative
open R5ZChain.HZY R5ZChain.RankBridge
open R5Series R5Series.Figure R5Global.Layers R5Z.Letter
open OmegaY.Expansion Dynamics OmegaY.Normalization Scale
open OmegaY.PTO (rho child)
open R5TriProbe (R)
open scoped Ordinal
noncomputable section

theorem reached : Roof.Reached (Roof.base ++ [4,9]) := by
  have c : Roof.Reached [1,3,4,2,5,8,11] :=
    ⟨child Roof.upper 2,next_eq_of_run (by rw [Roof.upper_word];exact Roof.step1)⟩
  obtain ⟨v,e⟩ := Roof.small c (w:=Roof.base) (k:=1) (m:=15) (t:=[20]) Roof.step2
    (by decide : 0 < 5) (by decide)
  let t := child v 1
  have h : t.val.val = Roof.base ++ [4,9,14,18] := next_eq_of_run (by rw [e];exact Roof.step3)
  refine ⟨⟨_,t.property.take 9⟩,?_⟩
  change t.val.val.take 9 = _;rw [h];rfl

def Y := reached.choose

theorem digits : Y.val.val = Roof.base ++ [4,9] := reached.choose_spec

theorem earlier : rho Y < rho (R5ZFullPairRank.y false 1) := by
  rw [R5ZChain.compare,digits,R5ZFullPairRank.y,R5ZFullPairRank.Copy.weak];decide

theorem suffix : ∃ u t : Expr, u.val = [1,2,5,8,10] ∧ t.val = u.val ++ [4,9] ∧
    Strong u ∧ Relative u ∧ rank u = R A ∧ Strong t ∧ Relative t ∧ rank t = rho Y := by
  obtain ⟨v,e,r⟩ := Zero.anchor
  have h : Epsilon v.val := ⟨v.property,by rw [generated_rank,r.equal,r.fixed.2.1]⟩
  obtain ⟨u,i,j,k,d⟩ := fromTwo_sound h r.has
  have w : u.val = [1,2,5,8,10] := by rw [i,e];rfl
  have a : R5Global.Atom (R5Z.Roots.raw Y) := by rw [R5Z.Roots.raw,digits,R5Global.Atom];decide
  obtain ⟨t,b,_,q,_⟩ := R5Z.Roots.excise a (by decide : 0 < 3) (by rw [len,digits];decide)
    (fun l => by have g : Y.val.val[3]? = some 2 := by rw [digits];rfl
                 rw [List.getElem?_eq_getElem l] at g;exact Option.some.inj g)
  have f : t.val = u.val ++ [4,9] := by rw [b,R5Z.Roots.raw,digits,w];rfl
  have c : Strong t := by
    rw [w] at f
    refine ⟨⟨⟨[5,8,10,4,9],f⟩,by rw [f];decide⟩,by rw [len,f];decide,?_⟩
    intro z l p
    have g : z < 7 := by rw [len,f] at p;exact p
    simp only [f];rcases (show z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 by omega) with rfl|rfl|rfl|rfl|rfl <;> simp
  have y : normal t = Y.val := Subtype.ext (by rw [keep_crown h r.has i c q (w:=[9]) f,e,digits])
  exact ⟨u,t,w,f,j,k,by rw [←(spec u).2.1,d,generated_rank,r.equal],c,q,
    by rw [←(spec t).2.1,y,generated_rank]⟩

structure Window (B : Table) : Prop where
  size : B.n = 8
  weight : wt 2 B = rho Y
  base : wt 2 (B.take 6) = R A
  cross : Cross B 2 1
  link : Linked B 2 6
  root : B G 0 2
  stamp : Grid.Stamp B 6 2 2

theorem window : ∃ s : GeneratedExpr, Window (board s) ∧ s.val.val[6]? = some 4 ∧
    s.val.val[7]? = some 9 ∧ ∃ K, s.val.val = [1,K+4,2,5,8,10,4,9] := by
  obtain ⟨u,t,w,f,j,k,b,c,q,d⟩ := suffix
  let x := R5WEquality.iso Y
  have e : R x = rho Y := R5HighIntegrate.rank _ _
  have p : ω ^ R x = R x := by rw [e,←d];exact c.fixed
  obtain ⟨K,s,g,l⟩ := inner_exists x (zero_lt_one.trans (above_one p))
  have h : R A < R x := by
    rw [e,←d,←b,rank_iff j.toThin k c.toThin q];change Earlier u.val t.val
    rw [f,w];decide
  obtain ⟨v,m,_⟩ := R5ZChain.RankBridge.window (zero_lt_one.trans (above_one j.fixed) |>.trans_eq b) (h.trans l)
  obtain ⟨a,y,z,r,o⟩ := inner_suffix g p
  obtain rfl := unique c.toThin q z.toThin r (d.trans (e.symm.trans o.symm))
  have g0 : ω ^ R A = R A := by rw [← b];exact j.fixed
  obtain ⟨a,y',z',r',o'⟩ := inner_suffix m g0
  obtain rfl := unique j.toThin k z'.toThin r' (b.trans o'.symm)
  have u' : v.val.val.drop 2 = [2,5,8,10] := (List.cons.inj (y'.symm.trans w)).2
  have t' : s.val.val.drop 2 = [2,5,8,10,4,9] := (List.cons.inj (y.symm.trans (f.trans (by rw [w];rfl)))).2
  have v0 : v.val.val.take 2 = [1,K+4] := (Gate.Zero.lower m.1).2.2.1
  have s0 : s.val.val.take 2 = [1,K+4] := (Gate.Zero.lower g.1).2.2.1
  have v1 : v.val.val = [1,K+4,2,5,8,10] := by rw [←List.take_append_drop 2 v.val.val,v0,u'];rfl
  have s1 : s.val.val = [1,K+4,2,5,8,10,4,9] := by rw [←List.take_append_drop 2 s.val.val,s0,t'];rfl
  obtain ⟨y0,x0,D⟩ := Eps.door (Eps.cert m ((Eps.deep m).mpr (.inr g0)))
  have y0w : y0.val.val = v.val.val ++ [4] := (congrArg Prod.fst D.eq).symm
  have same : (board s).Same (board y0) 7 := code_front (front:=[1,K+4,2,5,8,10,4])
    (tail:=[9]) (tail':=[]) (by rw [s1];rfl) (by rw [y0w,v1,List.append_nil];rfl)
  have n : (board v).n = 6 := by rw [board,code_n,len,v1];rfl
  have z : (board s).take 6 = board v := by
    rw [board,←code_take];apply congrArg code;apply Subtype.ext
    change s.val.val.take 6 = _;rw [s1,v1];rfl
  obtain ⟨a,b',_⟩ := Gate.Zero.slice g.1
  have mark := D.mark;rw [n] at mark
  refine ⟨s,⟨by rw [board,code_n,len,s1];rfl,b'.trans e,by rw [z,D.value],a.cross (by decide),?_,?_,
    mark.same (same.symm (by decide : 6 < 7))⟩,by rw [s1];rfl,by rw [s1];rfl,K,s1⟩
  intro i h0 h1
  have j' := Gate.Zero.linked D.base D.clean h0 (h1.trans_eq n.symm)
  rw [←z] at j';exact (Table.take_bit.mp j').2
  apply (same (by decide : 2 < 7)).mpr
  exact (D.over.slice.attached le_rfl (by decide) le_rfl (by rw [D.over.size,n];decide)).mpr ⟨rfl,rfl⟩
end
end R5ZBareNative
