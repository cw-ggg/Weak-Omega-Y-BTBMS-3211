import R5PowersRemain
/-! 原程序首个双拒点的消去与新上边界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers.Global
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_fixed epsilonAbove_le epsilonAbove_lt)
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}
open Higher (Hit M)
open Beyond (N scale)
variable {a : Ordinal.{0}} {i : Key}

theorem repaired (K : ℕ) (h : a = M K ∨ a = N K) :
    ∃ s x, Window (K+1) s.val.val ∧ rho s = R x ∧ index s = a * scale ∧
      Beyond.Remain s.val.val ∧ Beyond.RemainB x.val.val ∧
      Beyond.sums.toOrdinary s.val.val = none ∧ Beyond.sums.toWeak x.val.val = none ∧
      ¬ Remain s.val.val ∧ ¬ RemainB x.val.val ∧ Higher.Success sums (raw s x) := by
  obtain ⟨s,x,b,e,k,d,f,u,v⟩ := (Beyond.first_missing K h).2
  obtain ⟨i,m⟩ := at_high h
  have w : ω < E := by
    have p := (isNormal_opow one_lt_omega0).strictMono (epsilonAbove_lt 1)
    rw [opow_one,epsilonAbove_fixed] at p;exact p
  have good := result b e (by rw [k];exact local_power m w)
  have r : ¬ Remain s.val.val := fun n => reject b e n good.1
  exact ⟨_,_,b,e,k,d,f,u,v,r,mt (remain_iff e).mpr r,good⟩

theorem no_gap (h : a = M K ∨ a = N K) (b : Window (K+1) s.val.val)
    (l : a ≤ index s) (u : index s < epsilonAbove a) : ¬ Remain s.val.val := by
  intro r
  obtain ⟨q,_,m,n⟩ := (remaining b).mp r
  obtain ⟨_,_,_,_,j,k,_⟩ := (Beyond.remaining b).mp q
  rcases h with rfl|rfl
  · exact u.not_ge (m (l.lt_of_ne j.symm))
  exact u.not_ge (n (l.lt_of_ne k.symm))

theorem cap_index (m : AtKey i K o) : ∃ s x, four (key i K) = raw s x ∧ Index K (raw s x) ∧ R x = epsilonAbove o := by
  obtain ⟨s,x,t,y,b,_,c⟩ := cert i K
  obtain ⟨z,d,rfl⟩ := m
  obtain rfl : x = z := Subtype.ext (Subtype.ext ((congrArg Prod.snd b.symm).trans d))
  have e := (congrArg four b).trans c.eq
  exact ⟨_,_,e,e ▸ (cert i K).top,c.rank⟩

theorem edge_bound (K : ℕ) : epsilonAbove (M K) < N K ∧ epsilonAbove (N K) < Y K := by
  obtain ⟨s,x,d,b,k⟩ := cap_index (at_eight K)
  obtain ⟨t,y,r,c,l⟩ := cap_index (at_nine K)
  have m := cert .nine (K+1)
  constructor
  · have j : (four (key .eight (K+1))).1 < (key .nine (K+1)).1 :=
      .cons (.cons (.cons (.cons (.cons (.rel (by decide : 8 < 9))))))
    rw [d] at j
    have h := (b.lt m.inner.1.1).mp j
    obtain ⟨z,f,w⟩ := at_nine K
    rw [f] at h
    rw [← k,← w];exact (Figure.Nest.rank_lt _ _).mpr h
  obtain ⟨u,a,e,f⟩ := endpoint K
  have g : (four (key .nine (K+1))).1 < ceiling K := .cons (.cons (.cons (.cons (.rel (by decide : 4 < 5)))))
  rw [r,← f] at g
  have z : rho t < rho u := by rw [R5Global.less];exact g
  rw [c.info.2,← core u,(Level.slice a).rank,(isNormal_mul_right (Level.pos _)).strictMono.lt_iff_lt,
    (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt] at z
  exact l.symm.trans_lt (z.trans_eq e)

theorem fix_residual (e : 1 < o) (f : ω ^ o = o) : Closure.Residual o := by
  have p : IsPrincipal (· + ·) o := f ▸ isPrincipal_add_omega0_opow _
  refine ⟨e,p,?_⟩
  intro a h
  have l : 0 < a := by
    refine lt_of_le_of_ne zero_le ?_;intro z;rw [← z,zero_mul] at h;exact (zero_lt_one.trans e).ne h.symm
  have m : a < o := by rw [h];simpa using (isNormal_mul_right l).strictMono one_lt_omega0
  have z := (isNormal_opow one_lt_omega0).strictMono (p m e)
  rw [opow_add,opow_one,f] at z
  exact z.not_ge (h.trans_le (mul_le_mul_left (Ordinal.right_le_opow _ one_lt_omega0) _))

theorem edge_missing (h : a = M K ∨ a = N K) (b : Window (K+1) s.val.val)
    (k : index s = epsilonAbove a) : Remain s.val.val := by
  have j := (Beyond.limit_core K).1.trans (Higher.aboveJ K)
  have r := edge_bound K
  have l : M K ≤ a := h.elim (fun e => e.ge) (fun e => (Beyond.gap_nine K).1.le.trans_eq e.symm)
  have p := l.trans_lt (epsilonAbove_lt a)
  have t := fix_residual (j.trans p) (epsilonAbove_fixed _)
  have d : epsilonAbove a < Y K ∧ epsilonAbove a ≠ N K := by
    rcases h with rfl|rfl
    · exact ⟨r.1.trans (Beyond.gap_nine K).2,r.1.ne⟩
    exact ⟨r.2,(epsilonAbove_lt _).ne'⟩
  rw [remaining b,Beyond.remaining b,k]
  refine ⟨⟨Beyond.large_core b (k ▸ t.1) (k ▸ t.2.1),t,Beyond.away t ((Higher.bound _).2.trans p),
    d.1.trans (above _).2,p.ne',d.2,fun u => (p.not_gt u).elim⟩,least _ (epsilonAbove_fixed _),?_,?_⟩
  all_goals exact fun g => epsilonAbove_le g (epsilonAbove_fixed _)

theorem double_none (b : Window (K+1) s.val.val) (e : rho s = R x) (m : Remain s.val.val) :
    sums.toOrdinary s.val.val = none ∧ sums.toWeak x.val.val = none := by
  have bad := reject b e m
  have y : EqualRank s.val.val x.val.val := ⟨_,_,rfl,rfl,e⟩
  constructor
  · by_contra n
    obtain ⟨f,h⟩ := Option.ne_none_iff_exists'.mp n
    exact bad (h.trans (congrArg some (((sums.sound h).identify y).mp rfl)))
  by_contra n
  obtain ⟨v,h⟩ := Option.ne_none_iff_exists'.mp n
  have t := (sums.inverse _ _).mpr h
  exact bad (by change sums.toOrdinary s.val.val = some x.val.val;rw [← ((sums.sound t).identify y).mpr rfl];exact t)

theorem first_missing (h : a = M K ∨ a = N K) (m : AtKey i (K+1) a) :
    (∀ t : GeneratedExpr, Window (K+1) t.val.val → a ≤ index t → index t < epsilonAbove a → ¬ Remain t.val.val) ∧
    ∃ s x, Beyond.up (K+1) (four (key i (K+1))) = raw s x ∧ Window (K+1) s.val.val ∧
      rho s = R x ∧ index s = epsilonAbove a ∧ Remain s.val.val ∧ RemainB x.val.val ∧
      sums.toOrdinary s.val.val = none ∧ sums.toWeak x.val.val = none := by
  obtain ⟨s,y,d,b,k⟩ := cap_index m
  have u := (edge_bound K).2.trans (Layers.bound K)
  have l : epsilonAbove a < J (K+1) := by
    rcases h with rfl|rfl
    · exact (edge_bound K).1.trans ((epsilonAbove_lt _).trans u)
    exact u
  have w := Beyond.inner_of b (k.trans_lt l)
  obtain ⟨c,f,_⟩ := Figure.Gate.Zero.slice w.1
  have g := Exponents.win c (f.trans_lt (k.trans_lt l))
  obtain ⟨x,v,r,_⟩ := Level.ordinary (k.trans_lt l)
  have e : rho s = R x := b.info.2.trans r.symm
  have t := edge_missing h g (f.trans k)
  refine ⟨fun _ => no_gap h,s,x,?_,g,e,f.trans k,t,(remain_iff e).mp t,double_none g e t⟩
  rw [d];exact Prod.ext rfl v.symm

theorem proper : {p | Beyond.Domain Beyond.source p} ⊂ {p | Domain Beyond.source p} := by
  refine ⟨fun _ => extend _,?_⟩
  obtain ⟨s,x,_,_,_,_,_,b,_,_,_,u⟩ := repaired 0 (a:=M 0) (.inl rfl)
  intro h
  have a : Beyond.sums.toOrdinary s.val.val = some x.val.val :=
    (Beyond.graph _ _ _).mpr (h (show Domain Beyond.source (raw s x) from (graph _ _ _).mp u.1))
  rw [b] at a;contradiction

theorem strictY : {w | Remain w} ⊂ {w | Beyond.Remain w} := by
  obtain ⟨_,_,_,_,_,b,_,_,_,h,_⟩ := repaired 0 (a:=M 0) (.inl rfl)
  exact ⟨fun _ m => (remain.mp m).1,fun g => h (g b)⟩

theorem strictB : {x | RemainB x} ⊂ {x | Beyond.RemainB x} := by
  obtain ⟨_,_,_,_,_,_,b,_,_,_,h,_⟩ := repaired 0 (a:=M 0) (.inl rfl)
  exact ⟨fun _ m => (remainB.mp m).1,fun g => h (g b)⟩

end R5Global.Layers.Powers.Global
