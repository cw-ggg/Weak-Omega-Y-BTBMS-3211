import R5PowersWindow
/-! 将每个相邻高层的整个开初段化约到前 J 和收缩后的余类。 -/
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
open Higher (Hit M Five)
open Beyond (N extra large_core local_gap)
variable {a o v : Ordinal.{0}} {i : Key}
open Beyond (inner_of CoreY core_y last_three times_rank times_size inner limit_core)
variable (g : Translation)
theorem tail_step (a : Window (K+1) s.val.val) (e : rho s = R x) (d : Higher.Removed s.val.val)
    (ih : ∀ t : GeneratedExpr, ∀ y : Cut, Window (K+1) t.val.val → rho t = R y → index t < M K →
      massY t.val.val < massY s.val.val → Range g (raw t y)) : Range g (raw s x) := by
  obtain ⟨k,p,c,m,u⟩ := d
  have b := Higher.raised c
  have h : raw s x = send k p := Prod.ext m (((show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩).identify b.1).mp m)
  have v := b.2.1;rw [← m] at v
  obtain rfl : k = K := Nat.succ.inj (Level.same_K a v)
  rw [h];apply eliminate c u;intro q l j
  obtain ⟨w,f,_⟩ := Higher.raised l
  obtain ⟨t,y,i,z,t0⟩ := w
  have r : raw t y = send k q := Prod.ext i z
  rw [← r];rw [← i] at f
  exact ih _ _ f t0 (Higher.index_at f r l).2 (by rw [i,m];exact j)

theorem low_step (a : Window (K+1) s.val.val) (e : rho s = R x)
    (d : 1 < index s) (f : ¬Closure.Residual (index s)) (z0 : IsPrincipal (· + ·) (index s))
    (ih : ∀ t : GeneratedExpr, ∀ y : Cut, Window (K+1) t.val.val → rho t = R y → index t < index s →
      massY t.val.val < massY s.val.val → Range g (raw t y)) : Range g (raw s x) := by
  obtain ⟨z,u,v,_⟩ := Level.paired a e
  have p : Inner (K+1) (raw s z) := inner_of ⟨_,_,rfl,(zero_lt_one.trans d).trans_eq u.symm,by
    rw [← core,(Level.slice a).rank,u]⟩ (u.trans_lt (Level.bounded a))
  have h : raw s x = Beyond.up (K+1) (raw s z) := Prod.ext rfl v
  change R z = index s at u
  have c := (Figure.Gate.Zero.principal_iff p.1).mpr (u ▸ z0)
  have t : ¬ CoreY s.val.val := fun c => f ⟨d,by rw [← u];exact (core_y p).mp c⟩
  obtain ⟨q,b,r,i⟩ := last_three p c (of_not_not (not_and.mp t c))
  obtain ⟨t,y,rfl,t0⟩ := Figure.Gate.Zero.real b.1
  obtain ⟨_,_,f0,_,a0⟩ := times_rank b r
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (i.trans f0)
  have m : R y < R z := by rw [a0];simpa using (isNormal_mul_right t0.1.info.1).strictMono one_lt_omega0
  have j := (times_size b r).1
  rw [← i] at j
  have k : index t = R y := (Figure.Gate.Zero.slice t0).2.1
  obtain ⟨z',w,v',_⟩ := Level.ordinary ((inner t0).mp b)
  have e' := t0.1.info.2.trans v'.symm
  have w' := Exponents.win (Figure.Gate.Zero.slice t0).1 (k.trans_lt ((inner t0).mp b))
  rw [h,i];apply Range.mul b r
  have h' : raw t z' = Beyond.up (K+1) (raw t y) := Prod.ext rfl w
  rw [← h'];exact ih _ _ w' e' (k.trans_lt (m.trans_eq u)) j

theorem fill_eight (a : Window (K+1) s.val.val) (e : rho s = R x) (l : index s < M K)
    (b : Full (K+1) (J K))
    (h : ∀ t : GeneratedExpr, Window (K+1) t.val.val → index t < M K → ¬ Remain t.val.val) :
    Range Beyond.source (raw s x) := by
  induction s using (measure (fun u : GeneratedExpr => massY u.val.val)).wf.induction generalizing x with
  | h s ih =>
    have r (t : GeneratedExpr) (y : Cut) (v : Window (K+1) t.val.val) (f : rho t = R y) (d : index t < M K)
        (k : massY t.val.val < massY s.val.val) : Range Beyond.source (raw t y) := ih t k v f d
    rcases lt_or_ge (index s) (J K) with u|u
    · exact (b _ u).2 _ _ a e rfl
    by_cases m : Higher.Removed s.val.val
    · exact tail_step _ a e m r
    have t := (limit_core K).1.trans_le u
    have p := zero_lt_one.trans t
    have f := (Higher.miss a p).mp m
    have z := Higher.miss_principal a p l (f l)
    by_cases c : Closure.Residual (index s)
    · have no : Power.Can s.val.val → ∀ i, ¬ Span i (tag s.val.val) s.val.val := by
        intro _ i
        rw [show tag s.val.val = K+1 from Power.tier a]
        cases i
        · rw [span_index (at_one _) a p]
          exact fun r => r.2.not_ge ((least _ (fixedJ K)).trans u)
        · rw [span_index (at_eight _) a p];exact fun r => l.not_ge r.1.le
        rw [span_index (at_nine _) a p];exact fun r => l.not_ge ((Beyond.gap_nine K).1.trans r.1).le
      have j : Five K ≤ index s := le_of_not_gt fun d => m (Higher.cleared a e u d)
      have v := (Higher.low_gap a).mpr ⟨large_core a t z,j,l.trans ((Higher.under _).trans (above _).2),f⟩
      have w := (local_gap a).mpr ⟨v,c⟩
      obtain ⟨y,d⟩ := Option.ne_none_iff_exists'.mp (show extra.toOrdinary s.val.val ≠ none from
        fun d => h s a l ((remain.mpr ⟨⟨(Beyond.left _).mp w,d⟩,no⟩)))
      obtain rfl : y = x.val.val := ((extra.sound d).identify (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩)).mp rfl
      exact base _ ((Translation.merge_iff _ _ _ _).mpr (.inr d))
    exact low_step _ a e t c z (fun _ _ v w k m => r _ _ v w (k.trans l) m)

def Clear (K : ℕ) (o : Ordinal.{0}) := ∀ s : GeneratedExpr,
  Window (K+1) s.val.val → index s < o → ¬ Remain s.val.val


theorem reduce_span (a : Window K s.val.val) (p : 0 < index s) (c : IsPrincipal (· + ·) (index s))
    (ih : ∀ v, v < index s → Covered K v) (b : Span i K s.val.val) : Covered K (index s) := by
  obtain ⟨y,x,t,z,r,_,_⟩ := cert i K
  have m : AtKey i K (R x) := ⟨x,congrArg Prod.snd r,rfl⟩
  obtain ⟨l,u⟩ := (span_index m a p).mp b
  obtain ⟨d,v,e⟩ := factor m l.le c
  have w := Power.logarithm p c
  have k := v.trans_lt ((log_le_self _ _).lt_of_ne (fun f => u.not_ge (epsilonAbove_le l (by rw [f] at w;exact w))))
  exact e ▸ product m (ih _ k) (k.trans u)

theorem high_iff (d : M K ≤ o) (l : o ≤ Level.root (K+1)) :
    Full (K+1) o ↔ Full (K+1) (J K) ∧ Clear K o := by
  have u : Level.root (K+1) < J (K+1) := by
    change rho (OmegaY.PTO.root (K+1+2)) < _
    rw [J,R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1+2)];exact .cons (.cons .nil)
  refine ⟨fun h => ⟨fun v m => h _ (m.trans ((Higher.aboveJ _).trans_le d)),?_⟩,?_⟩
  · intro s a v m
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    exact reject a e m (success a e (h _ v)).1
  rintro ⟨b,h⟩
  apply full
  intro v k p c ih
  refine ⟨k.trans (l.trans_lt u),?_⟩
  intro s x a e f
  subst v
  rcases lt_or_ge (index s) (M K) with t|t
  · exact fill_eight a e t b (fun y w i => h y w (i.trans_le d))
  have z := ((limit_core K).1.trans (Higher.aboveJ K)).trans_le t
  by_cases r : Closure.Residual (index s)
  · have q := (Beyond.not_old a e (large_core a z c) t (k.trans_le l)).1
    have w := (local_gap a).mpr ⟨q,r⟩
    by_cases v : ∀ i, ¬ Span i (K+1) s.val.val
    · have ne : extra.toOrdinary s.val.val ≠ none := by
        intro i;apply h s a k;rw [remain,show tag s.val.val = K+1 from Power.tier a]
        exact ⟨⟨(Beyond.left _).mp w,i⟩,fun _ => v⟩
      obtain ⟨y,m⟩ := Option.ne_none_iff_exists'.mp ne
      obtain rfl : y = x.val.val := ((extra.sound m).identify
        (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩)).mp rfl
      exact base _ ((Translation.merge_iff _ _ _ _).mpr (.inr m))
    obtain ⟨i,j⟩ := not_forall.mp v
    exact (reduce_span (i:=i) a p c ih (of_not_not j)).2 s x a e rfl
  apply low_step _ a e z r c
  exact fun _ _ b m j _ => (ih _ j).2 _ _ b m rfl

theorem to_eight (K : ℕ) : Full (K+1) (epsilonAbove (M K)) ↔ Full (K+1) (J K) ∧ Clear K (M K) := by
  rw [next_eps (at_eight _),high_iff le_rfl ((Higher.under K).trans (above _).2).le]

theorem to_nine (K : ℕ) : Full (K+1) (epsilonAbove (N K)) ↔ Full (K+1) (J K) ∧ Clear K (N K) := by
  rw [next_eps (at_nine _),high_iff (Beyond.gap_nine K).1.le ((Beyond.gap_nine K).2.trans (above _).2).le]

theorem not_full (h : a = M K ∨ a = N K) (l : epsilonAbove a < o) : ¬ Full (K+1) o := by
  obtain ⟨_,m⟩ := at_high h
  obtain ⟨s,x,_,b,e,k,t,_⟩ := (first_missing h m).2
  exact fun f => reject b e t (success b e (f _ (k.trans_lt l))).1

end R5Global.Layers.Powers.Global
