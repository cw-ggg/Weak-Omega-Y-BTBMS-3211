import R5EpsOrd
/-! 内部第一个 3 和第一个裸头 1 的两侧开区间。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}

theorem basis (m : Inner K (raw s x)) (d : Deep s.val.val) (b : DeepB x) : Basis K (raw s x) :=
  Powers.basis m (Figure.Gate.Zero.principal m.1 d.1) (weak m.1 d) (ordinary b)

theorem door (b : Basis K (raw s x)) : ∃ t y, Door K s x t y := by
  obtain ⟨u,z,t,y,e,_,d⟩ := b
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj e;exact ⟨_,_,d⟩

theorem split {α : Type} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    ∃ b t, l = b ++ a :: t ∧ a ∉ b := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases k : a = x
    · subst x;exact ⟨[],_,rfl,by simp⟩
    obtain ⟨b,t,rfl,f⟩ := ih ((List.mem_cons.mp h).resolve_left k)
    exact ⟨x::b,t,rfl,by simp [k,f]⟩

theorem gapY (m : Inner K (raw s x)) (c : Clean s.val.val) (h : ¬ Deep s.val.val) :
    ∃ t y, Inner K (raw t y) ∧ Deep t.val.val ∧ R y < R x ∧ s.val.val < t.val.val ++ [4] := by
  obtain ⟨a,b,e,r⟩ := split (show 3 ∈ s.val.val.drop 3 from by by_contra g;exact h ⟨c,g⟩)
  let p := s.val.val.take 3 ++ a
  have k : s.val.val = p ++ 3 :: b := by unfold p;rw [List.append_assoc,← e,List.take_append_drop]
  have l : (s.val.val.take 3).length = 3 := by
    have y : 2 < s.val.val.length := (Figure.Gate.Zero.lower m.1).1;rw [List.length_take,min_eq_left y]
  have d : 2 < p.length := by unfold p;rw [List.length_append,l];omega
  have v : p.length ≤ s.val.val.length := by rw [k,List.length_append (as:=p)];omega
  obtain ⟨t,y,u,f,z⟩ := Figure.Gate.Zero.prefix_short m.1 d v
  rw [k,List.take_left] at f
  have j : R y < R x := (Figure.Nest.rank_lt _ _).mpr ((u.1.lt m.1.1).mp (by
    change t.val.val < s.val.val;rw [k,f];simpa using List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=3::b) .nil p))
  refine ⟨_,_,(Beyond.inner u).mpr (z.trans_lt ((Beyond.inner m.1).mp m)),?_,j,?_⟩
  · rw [Deep,Clean,f,show p = s.val.val.take 3 ++ a from rfl,List.drop_append_of_le_length l.ge,
      List.drop_eq_nil_of_le l.le,List.nil_append]
    exact ⟨fun q => c (e.symm ▸ List.mem_append_left _ q),r⟩
  rw [k,f];exact List.Lex.append_left _ (.rel (by decide : 3 < 4)) p

open TBMS.Native in
theorem two_bounds {z : Cut} {t : List Column} (l : code z = (code y).snoc duo)
    (e : (code x).columns = (code y).columns ++ bare 1 :: t) : R y < R x ∧ R x < R z := by
  rw [R5PointAnchor.code_lt,R5PointAnchor.code_lt,l,ExprLt,ExprLt,TBMS.Native.cmp,
    TBMS.Native.cmp,expr_comparators,expr_comparators,e,Expr.columns]
  generalize (code y).columns = cs
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    simp only [List.cons_append,List.map_cons,lexRun,(columnCmp_eq_iff _ _).mpr rfl];exact ih

open TBMS.Native in
theorem gapB (m : Inner K (raw s x)) (c : Clean s.val.val) (h : ¬ DeepB x) :
    ∃ t y z, Inner K (raw t y) ∧ DeepB y ∧ R y < R x ∧ code z = (code y).snoc duo ∧ R x < R z := by
  have u := (Figure.Gate.Zero.ordinary_iff m.1).mp c
  obtain ⟨⟨cs,e⟩,f⟩ := u
  have g : bare 1 ∈ cs := by
    by_contra k;apply h;refine ⟨⟨⟨cs,e⟩,f⟩,?_⟩
    rw [e,List.tail_cons] at f ⊢
    exact fun _ w => ⟨fun v => f (v ▸ w),fun v => k (v ▸ w)⟩
  obtain ⟨a,b,w,r⟩ := split g
  let d := Expr.ofColumns (.nil :: a)
  have eq : d.columns = .nil :: a := TBMSY.Band.list_columns _
  have k : (code x).columns = d.columns ++ bare 1 :: b := by rw [eq,e,w];rfl
  obtain ⟨y,v,_⟩ := R5PointAnchor.of_path (x:=x) (b:=d)
    (R4Prefix.columns (R5PointAnchor.gen x) ⟨_,k.symm⟩)
  rw [← v] at eq k
  rw [e,w,List.tail_cons] at f
  have o : Ordinary.Solid a := fun n => f (List.mem_append_left _ n)
  have j : DeepB y := by
    rw [DeepB,Ordinary.Clean,eq,List.tail_cons]
    exact ⟨⟨⟨_,rfl⟩,o⟩,fun _ q => ⟨fun u => o (u ▸ q),fun u => r (u ▸ q)⟩⟩
  obtain ⟨z,q⟩ := ordinary j
  obtain ⟨l,t⟩ := two_bounds q k
  obtain ⟨v,b,_⟩ := Figure.Gate.represent (Ordinary.positive j.1) (l.trans ((Figure.Nest.rank_lt _ _).mpr m.1.2))
  exact ⟨_,_,_,(Beyond.inner b).mpr (l.trans ((Beyond.inner m.1).mp m)),j,l,q,t⟩

theorem inside (m : Inner K (raw s x)) (c : Clean s.val.val) (b : Basis K (raw t y))
    (l : R y < R x) (u : R x < epsilonAbove (R y)) :
    ∃ q, Inner K q ∧ q.2 < (four (raw t y)).2 ∧ raw s x = raise (raw t y) q := by
  obtain ⟨v,z,d⟩ := door b
  have a := d.start.info.1
  let r := log ω (R x) - log ω (R y)
  have e : R y * ω ^ r = R x := by
    have z := Ordinal.add_sub_cancel_of_le (log_mono_right ω l.le)
    calc
      _ = ω ^ log ω (R y) * ω ^ r := by rw [Power.logarithm a ((Ordinary.clean_iff _).mp d.outer).2]
      _ = R x := by rw [← opow_add,show log ω (R y) + r = _ from z,
          Power.logarithm (a.trans l) (Figure.Gate.Zero.principal m.1 c)]
  have j : 0 < r := by
    refine lt_of_le_of_ne zero_le ?_;intro f;rw [← f,opow_zero,mul_one] at e;exact l.ne e
  have n : r ≤ R x := (Ordinal.sub_le_self _ _).trans (log_le_self _ _)
  have f := n.trans_lt ((Beyond.inner m.1).mp m)
  obtain ⟨w,o,z0,g⟩ := Short.exists K j (f.trans (Higher.aboveJ K))
  rw [← z0] at f n e
  have h := (n.trans_lt u).trans_eq d.rank.symm
  obtain ⟨y',x',q,i',v',_⟩ := d.local_rank g.1 h
  obtain rfl := Figure.Gate.Anchor.eq_rank (v'.trans e)
  refine ⟨_,(Beyond.inner g).mpr f,?_,?_⟩
  · rw [d.eq];exact (Figure.Nest.rank_lt _ _).mp h
  rw [q];exact Prod.ext ((m.1.1.equal i').mpr rfl) rfl

theorem raised (b : Basis K p) (m : Inner K q) (_l : q.2 < (four p).2) :
    ¬ Deep (raise p q).1 ∧ ¬ Dense (Figure.cols (raise p q)).tail := by
  obtain ⟨s,x,rfl,e⟩ := Figure.Gate.Zero.real b.inner.1
  obtain ⟨t,y,rfl,h⟩ := Figure.Gate.Zero.real m.1
  obtain ⟨a,z,d⟩ := door b
  obtain ⟨u,f⟩ := Figure.Gate.Zero.first h
  obtain ⟨cs,k⟩ := Ordinary.front h.1.info.1
  constructor
  · intro r
    apply r.2
    have v := (Figure.Gate.Zero.lower e).1
    rw [raise,f,List.map_cons,List.drop_append_of_le_length v]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  intro r
  have col : Figure.cols (raise (raw s x) (raw t y)) = (Socket.out (code x).columns 0 (code y)).columns :=
    congrArg TBMS.Native.Expr.columns (Figure.Gate.Fall.code_power x y)
  obtain ⟨_,w⟩ := d.outer.1
  rw [col,Socket.out_cols,Socket.run,k,List.map_cons,Socket.port_nil,List.tail_append_of_ne_nil (by rw [w];simp)] at r
  exact (r _ (List.mem_append_right _ (List.mem_cons_self ..))).2 rfl

theorem agree (m : Inner K (raw s x)) : Deep s.val.val ↔ DeepB x := by
  by_cases c : Clean s.val.val
  · suffices (¬ Deep s.val.val ∨ ¬ DeepB x) → ¬ Deep s.val.val ∧ ¬ DeepB x by tauto
    intro a
    induction x using R5WEqualityWindow.orderF.wf.induction generalizing s with
    | h x ih =>
      have lower (t : GeneratedExpr) (y : Cut) (b : Inner K (raw t y)) (l : R y < R x)
          (d : Deep t.val.val ∨ DeepB y) : Basis K (raw t y) := by
        have u : Clean t.val.val := d.elim And.left (fun g => (Figure.Gate.Zero.ordinary_iff b.1).mpr g.1)
        have v := ih y ((Figure.Nest.rank_lt _ _).mp l) b u
        apply basis b
        · by_contra k;obtain ⟨g,h⟩ := v (.inl k);tauto
        by_contra k;obtain ⟨g,h⟩ := v (.inr k);tauto
      obtain ⟨t,y,b,l,u⟩ : ∃ t y, Basis K (raw t y) ∧ R y < R x ∧ R x < epsilonAbove (R y) := by
        rcases a with r|r
        · obtain ⟨t,y,f,d,l,u⟩ := gapY m c r
          have b := lower t y f l (.inl d)
          obtain ⟨v,z,w⟩ := door b
          have j := (m.1.1.lt b.top).mp u
          rw [w.eq] at j
          exact ⟨_,_,b,l,((Figure.Nest.rank_lt _ _).mpr j).trans_eq w.rank⟩
        obtain ⟨t,y,z,f,d,l,k,u⟩ := gapB m c r
        have b := lower t y f l (.inr d)
        obtain ⟨_,_,w⟩ := door b
        rw [R5PointAnchor.code_inj (k.trans w.col.symm)] at u
        exact ⟨_,_,b,l,u.trans_eq w.rank⟩
      obtain ⟨q,h,k,e⟩ := inside m c b l u
      have f := raised b h k;rw [← e] at f
      exact ⟨f.1,fun g => f.2 g.2⟩
  exact iff_of_false (fun h => c h.1) (fun h => c ((Figure.Gate.Zero.ordinary_iff m.1).mpr h.1))

end R5Global.Layers.Eps
