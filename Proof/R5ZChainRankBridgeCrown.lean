import R5ZChainLow
import R5ZRootsCut
import R5ZLetterNoFour
import R5ELimitAll

/-! 含 2 的标准 ε 词。首个新增数字为 4 时，投影不会移到另一顶冠。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.RankBridge
open OmegaY.Normalization Scale OmegaY.Expansion Dynamics
open R5Z.Letter
variable {s u t : Expr} {w : List ℕ}

theorem keep_crown (e : Epsilon s) (m : 2 ∈ s.val) (f : u.val = fromTwo s.val)
    (h : Strong t) (q : Relative t) (y : t.val = u.val ++ 4 :: w) :
    (normal t).val = s.val ++ 4 :: w := by
  have a := ((strong_iff (t:=u) e).mp (by rw [OpenStrong,if_pos m];exact f)).1
  obtain ⟨p,_,eq⟩ := two_project e m f
  have g : Dynamics.Lex u t := prefix_strict ⟨_,y.symm⟩ (by rw [y];simp)
  obtain ⟨r,k,b⟩ := crown_normal h q
  have z : r = crownPrefix s := by
    rcases lex_trichotomy r (crownPrefix s) with l|l|l
    · apply False.elim
      apply k.2.2 _ p.1 l
      rcases p.2.1 with d|⟨v,i,j,c⟩
      · exact .inl d
      exact .inr ⟨v,i,j,fun o => c (earlier_trans g o)⟩
    · exact l
    obtain ⟨v,i,j,c⟩ := k.2.1.resolve_left (p.1.not_one l)
    have d := ((open_iff v (k.standard h q)).mp j).1
    have o : Dynamics.Lex u i := by
      by_contra n;exact p.2.2 r k.1 l (.inr ⟨v,i,j,n⟩)
    exact (c (high_above_four (open_high d v j) a.wide.le o ⟨_,y⟩)).elim
  subst r
  rcases b with ⟨v,r⟩|⟨_,r⟩
  · have n : 2 ∉ (crownPrefix s).val := idx_free _
    have d := h.image
    rw [r] at d
    have i := open_high h ⟨d.wide,d.single.2,n⟩ v
    have j : len u < len t := by simp [len,y]
    have l := i.strict a.wide.le j
    have c := (List.getElem?_eq_getElem j).symm
    change some t.val[len u] = t.val[u.val.length]? at c
    conv at c => rhs;rw [y,List.getElem?_append_right le_rfl,Nat.sub_self]
    exact (l.ne (Option.some.inj c).symm).elim
  obtain ⟨v,d⟩ := a.start
  rw [r,eq,y,d,List.cons_append,List.tail_cons,List.tail_cons,List.append_assoc]
end R5ZChain.RankBridge
