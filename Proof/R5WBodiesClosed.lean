import R5WBodiesSource

/-! The closed-descendant part of Lemma 5.1. The descent goes through a
closed sender, whose position is bounded below by the original closed root. -/
set_option autoImplicit false
namespace R5WBodies
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank
variable {E : Forest} {a t z : ColAddr}

theorem under_of_le (g : Under E a t) (h : Under E z t) (l : a.num 0 ≤ z.num 0) :
    Under E a z := by
  rcases Under.comparable g h with u|v
  · exact u
  rcases Relation.ReflTransGen.cases_head v with e|⟨b,step,r⟩
  · rw [e]; exact .refl
  exact (l.not_gt ((Under.le r).trans_lt (up_lt step))).elim

theorem closed_step (src : InL E) (closed : out E a = none)
    (ha : t ∈ blockCols E a) {q : Nat} (e : out E t = some q)
    (res : t.resolve 0 q = some z) : z ∈ blockCols E a := by
  have slot : (parents E t)[cursor (actualKeys E t) one]? = some q := by
    rwa [← Scan.resp_eq_parents]
  have low := closed_support src ha slot closed (fun _ => by subst t; exact le_rfl)
  obtain ⟨mem,h⟩ := block_mem.mp ha
  obtain ⟨z',u,v⟩ := under_slot src mem slot
  obtain rfl := Option.some.inj (u.symm.trans res)
  refine block_mem.mpr ⟨(Tree.mem_colAddrs_iff ..).mpr
    (onStack_colAt ((Tree.mem_colAddrs_iff ..).mp mem) ((ColAddr.resolve_spec ..).mp u).1),?_⟩
  exact under_of_le h v (by rw [ColAddr.resolve_num u]; exact low)

theorem closed_descendant (std : IsStd E) (ma : a ∈ E.colAddrs) (ca : out E a = none)
    {t : ColAddr} (ct : out E t = none) (d : Under E a t) (ne : t ≠ a) :
    paid E t < paid E a ∧ weight E t < weight E a := by
  have src := std_inL std
  rcases Relation.ReflTransGen.cases_head d with eq|⟨p,h,tail⟩
  · exact (ne eq).elim
  obtain ⟨r,first,res⟩ := Option.bind_eq_some_iff.mp h
  let y : Child := ⟨E,std,t,r,first⟩
  have start : p ∈ blockCols E a := by
    refine block_mem.mpr ⟨(Tree.mem_colAddrs_iff ..).mpr ?_,tail⟩
    exact onStack_colAt ((Tree.mem_colAddrs_iff ..).mp (mem_colAddrs_of_parents first))
      ((ColAddr.resolve_spec ..).mp res).1
  obtain ⟨z,hz,_,zt,e,k,l⟩ := y.sender (by change out E t ≠ some r; rw [ct]; simp)
    (fun b => b ∈ blockCols E a)
    (by intro b h'; exact Option.some.inj (res.symm.trans h') ▸ start)
    (fun _ w _ g _ u => closed_step src ca w g u)
  by_cases b : z = a
  · subst z; exact ⟨k,l⟩
  obtain ⟨v,s⟩ := closed_descendant std ma ca (e.trans ct) (block_mem.mp hz).2 b
  exact ⟨k.trans v,l.trans s⟩
termination_by t.num 0
decreasing_by
  rcases Relation.ReflTransGen.cases_head zt with eq|⟨b,edge,h⟩
  · exact (l.ne (congrArg (weight E) eq)).elim
  exact (Under.le h).trans_lt (up_lt edge)
end R5WBodies
