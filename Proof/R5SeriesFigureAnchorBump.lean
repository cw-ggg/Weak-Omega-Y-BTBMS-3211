import R5SeriesFigureAnchorIndex

/-! 局部后继的一位读写等式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Gate
open R5WReselectReview (Cut)
open R5PointAnchor (code child smaller increasing Live)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.PTO (rho b)
open Ordinal
open scoped Ordinal
open Affine (num)
variable {K j r i : ℕ} {p q s t : Data} {y v u : GeneratedExpr} {x z : Cut}
noncomputable section

theorem last_two (g : Attached (board v) 0 2) {o : Ordinal.{0}} (t : wt 2 (board v) = Order.succ o) :
    ∃ i, 2 ≤ i ∧ v.val.val = v.val.val.take i ++ [2] ∧ wt 2 ((board v).take i) = o := by
  have w : 2 < (board v).n := lt_of_not_ge fun h =>
    (zero_le.trans_lt (Order.lt_succ o)).ne ((wt_empty h).symm.trans t)
  obtain ⟨i,u⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (board v).n ≠ 0)
  have l : 2 ≤ i := by omega
  have q : ∀ {a k}, 2 ≤ k → ¬ board v a k i := by
    intro h k e j
    obtain ⟨g',a,p⟩ := (split_last (board v) i).resolve_left (fun f => f j)
    have c : Cross (board v) 2 1 := fun ⦃_ _ _⦄ s d b => ⟨((g (Nat.zero_le _) s d (bound b)).mp b).1,by decide⟩
    have d := c.active p e j
    have z : wt 2 (board v) ≤ o := by
      rw [wt_limit p u d];apply Ordinal.iSup_le
      intro n;exact Order.lt_succ_iff.mp ((lt_wt (term_step p u d n)).trans_eq t)
    exact (Order.lt_succ _).not_ge (t.ge.trans z)
  have f : (board v).Peak i G 0 := by
    refine ⟨(g le_rfl (by decide) l (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
    intro h k t
    obtain ⟨rfl,rfl⟩ := (g (Nat.zero_le _) (lt_of_not_ge fun h => q h t) l (bound t)).mp t
    exact ⟨le_rfl,fun _ => le_rfl⟩
  have n : v.val.val.length = i+1 := (code_n _).symm.trans u
  have eq := Move.two (s:=v.val) n f
  rw [wt_blank u l q] at t
  refine ⟨i,l,?_,Order.succ_injective t⟩
  rw [← eq,← All.take_digit (by omega : i < v.val.val.length),← n,List.take_length]

theorem eight_live (K : ℕ) : Live (code (Ord.V (K+1) 2)) := by
  rw [Ord.codeV];exact ⟨_,_,_,_,rfl⟩

theorem Short.bump (a : Short K q) : Short K (Gate.bump q) := by
  obtain ⟨⟨v,z,rfl,d⟩,h⟩ := a
  have l := increase (eight_live K) ((Nest.rank_lt _ _).mpr h)
  obtain ⟨x,e⟩ := lowerAt l
  obtain ⟨u,q,g,m,n⟩ := represent ((d.1.trans (Order.lt_succ _)).trans_eq e.symm) (e.trans_lt l)
  obtain ⟨i,t,f,c⟩ := last_two g (n.trans e)
  let w : GeneratedExpr := ⟨_,u.property.take i⟩
  have eq : v = w := by
    apply Ordinal.typein_injective OmegaY.PTO.Before
    change rho v = rho w
    rw [d.2,← core,show board w = (board u).take i from code_take _ _,
      wt_power (cross_zero _ _) (by decide : 0 < 2) (g.take i),take_take _ t,m,c]
    rw [show wt 0 (R5Series.base (K+2)) = b (K+2) from core _]
  have o : Gate.bump (raw v z) = raw u x := by
    refine Prod.ext ?_ ?_
    · rw [eq];exact f.symm
    change BTBMS.Tree.node (z.val.val.cols ++ [[]]) = x.val.val
    apply R4Validity.enc_injective
    rw [R4Validity.enc_snoc,show BTBMS.Tree.node z.val.val.cols = z.val.val by cases z.val.val;rfl]
    exact (last_blank e).symm
  rw [o];exact q

theorem short_unit (K : ℕ) : Short K (unit K) := by
  obtain ⟨z,e,q,l⟩ := Nest.Floor.one_exists K
  obtain ⟨a,d⟩ := Nest.base_last K 0
  have h := ((smaller (Nest.Floor.live (K+1)).ne 0).trans ((Nest.rank_lt _ _).mpr
    ((Nest.Floor.lower a d.good.tier.1).trans (All.double d.good).below)))
  obtain ⟨v,t,g,m,n⟩ := represent (show 0 < R z by rw [q];exact zero_lt_one) (l.trans_lt h)
  have f : wt 2 (board v) = Order.succ 0 := by rw [n,q,Order.succ_eq_add_one,zero_add]
  obtain ⟨i,u,o,y⟩ := last_two g f
  have w : 2 < (board v).n := lt_of_not_ge fun h => by rw [wt_empty h,q] at n;exact zero_ne_one n
  have k := congrArg List.length o
  rw [List.length_append,List.length_singleton,List.length_take] at k
  have z' : i = 2 := by
    apply le_antisymm _ u
    exact le_of_not_gt fun l => (wt_pos (d:=2) (A:=(board v).take i)
      (by rw [take_n];omega)).ne' y
  subst i
  have m' : OmegaY.Expansion.Dynamics.take v.val 2 = (OmegaY.PTO.root (K+2)).val := by
    apply code_injective;rw [code_take];exact m
  have eq : raw v z = unit K := by
    refine Prod.ext ?_ (R4Validity.enc_injective ?_)
    exact o.trans (congrArg (fun x => x ++ [2]) (congrArg Subtype.val m'))
    change R5PointAnchor.code z = R4Validity.enc (.node ([] ++ [[]]))
    rw [e,R4Validity.enc_snoc,show R4Validity.enc (.node []) = .nil from R4Validity.enc_empty];rfl
  rw [← eq];exact t

end
end R5Series.Figure.Gate
