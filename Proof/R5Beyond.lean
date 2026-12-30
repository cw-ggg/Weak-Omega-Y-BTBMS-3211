import R5BeyondRemaining
/-! 将每个相邻层的整个末 8 窗口充要化约，保留前 J 窗口和未解余类。 -/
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
open Higher (M Five)
variable {o : Ordinal.{0}} (g : Translation)

theorem move (h : Covered g K o) : Covered g (K+1) o := by
  obtain ⟨s,a,k⟩ := Level.of_lt h.1
  have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
  obtain ⟨t,y,u,v,j,b,r,_⟩ := Exponents.Tier.joint a e
  have m := h.2 _ _ a e k
  have q : Can s.val.val := by unfold Can tag;rw [Power.tier a];exact a
  have d : raw t y = Exponents.Tier.move (raw s (R5WEquality.iso s)) := by
    simp only [Exponents.Tier.move,raw,tag,Power.tier a];exact Prod.ext u v
  refine ⟨h.1.trans (Exponents.Twins.lt_jump _),?_⟩
  intro s x w f z
  obtain rfl := Level.unique b w ((r.trans k).trans z.symm)
  obtain rfl := Figure.Gate.Anchor.eq_rank (j.symm.trans f)
  rw [d];exact .move m q

theorem reject (a : Window (K+1) s.val.val) (e : rho s = R x) (m : Remain s.val.val) :
    ¬ Range source (raw s x) := by
  intro r
  have d := necessary source (power _ r) ((left s).mpr m.1)
  rcases (Translation.merge_iff _ _ _ _).mp d with v|v
  · exact ((left s).mpr m.1).1.2 (old_removed a e v)
  change extra.toOrdinary s.val.val = some _ at v;rw [m.2] at v;contradiction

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

theorem low_step (a : Window (K+1) s.val.val) (e : rho s = R x) (l : index s < M K)
    (d : 1 < index s) (f : ¬Closure.Residual (index s)) (z0 : IsPrincipal (· + ·) (index s))
    (ih : ∀ t : GeneratedExpr, ∀ y : Cut, Window (K+1) t.val.val → rho t = R y → index t < M K →
      massY t.val.val < massY s.val.val → Range g (raw t y)) : Range g (raw s x) := by
  obtain ⟨z,u,v,_⟩ := Level.paired a e
  have p : Inner (K+1) (raw s z) := inner_of ⟨_,_,rfl,(zero_lt_one.trans d).trans_eq u.symm,by
    rw [← core,(Level.slice a).rank,u]⟩ (u.trans_lt (Level.bounded a))
  have h : raw s x = up (K+1) (raw s z) := Prod.ext rfl v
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
  have h' : raw t z' = up (K+1) (raw t y) := Prod.ext rfl w
  rw [← h'];exact ih _ _ w' e' (k.trans_lt (m.trans (u.trans_lt l))) j

theorem fill_eight (a : Window (K+1) s.val.val) (e : rho s = R x) (l : index s < M K)
    (b : Full source (K+1) (J K))
    (h : ∀ t : GeneratedExpr, Window (K+1) t.val.val → index t < M K → ¬ Remain t.val.val) :
    Range source (raw s x) := by
  induction s using (measure (fun u : GeneratedExpr => massY u.val.val)).wf.induction generalizing x with
  | h s ih =>
    have r (t : GeneratedExpr) (y : Cut) (v : Window (K+1) t.val.val) (f : rho t = R y) (d : index t < M K)
        (k : massY t.val.val < massY s.val.val) : Range source (raw t y) := ih t k v f d
    rcases lt_or_ge (index s) (J K) with u|u
    · exact (b _ u).2 _ _ a e rfl
    by_cases m : Higher.Removed s.val.val
    · exact tail_step _ a e m r
    have t := (limit_core K).1.trans_le u
    have p := zero_lt_one.trans t
    have f := (Higher.miss a p).mp m
    have z := Higher.miss_principal a p l (f l)
    by_cases c : Closure.Residual (index s)
    · have j : Five K ≤ index s := le_of_not_gt fun d => m (Higher.cleared a e u d)
      have v := (Higher.low_gap a).mpr ⟨large_core a t z,j,l.trans ((Higher.under _).trans (above _).2),f⟩
      have w := (local_gap a).mpr ⟨v,c⟩
      obtain ⟨y,d⟩ := Option.ne_none_iff_exists'.mp (show extra.toOrdinary s.val.val ≠ none from
        fun d => h s a l ⟨(left _).mp w,d⟩)
      obtain rfl : y = x.val.val := ((extra.sound d).identify (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩)).mp rfl
      exact base _ ((Translation.merge_iff _ _ _ _).mpr (.inr d))
    exact low_step _ a e l t c z r

def Clear (K : ℕ) (o : Ordinal.{0}) := ∀ s : GeneratedExpr,
  Window (K+1) s.val.val → index s < o → ¬ Remain s.val.val

theorem high_iff (d : M K ≤ o) (l : o ≤ Level.root (K+1)) :
    Full source (K+1) o ↔ Full source (K+1) (J K) ∧ Clear K o := by
  have u : Level.root (K+1) < J (K+1) := by
    change rho (OmegaY.PTO.root (K+1+2)) < _
    rw [J,R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1+2)];exact .cons (.cons .nil)
  refine ⟨fun h => ⟨fun v m => h _ (m.trans ((Higher.aboveJ _).trans_le d)),?_⟩,?_⟩
  · intro s a v m
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    exact reject a e m ((h _ v).2 _ _ a e rfl)
  rintro ⟨b,h⟩
  rw [full_iff _ (l.trans u.le)]
  intro v k c
  refine ⟨k.trans (l.trans_lt u),?_⟩
  intro s x a e f
  subst v
  rcases lt_or_ge (index s) (M K) with t|t
  · exact fill_eight a e t b (fun y w i => h y w (i.trans_le d))
  have q := (not_old a e (large_core a c.1 c.2.1) t (k.trans_le l)).1
  have w := (local_gap a).mpr ⟨q,c⟩
  obtain ⟨y,v⟩ := Option.ne_none_iff_exists'.mp (show extra.toOrdinary s.val.val ≠ none from
    fun i => h s a k ⟨(left _).mp w,i⟩)
  obtain rfl : y = x.val.val := ((extra.sound v).identify (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩)).mp rfl
  exact base _ ((Translation.merge_iff _ _ _ _).mpr (.inr v))

theorem root_iff (K : ℕ) : Full source (K+1) (Level.root (K+1)) ↔
    Full source (K+1) (J K) ∧ Clear K (Level.root (K+1)) :=
  high_iff ((Higher.under K).trans (above _).2).le le_rfl

theorem to_eight (K : ℕ) : Full source (K+1) (M K * scale) ↔
    Full source (K+1) (J K) ∧ Clear K (M K) := by
  rw [initial_eight,high_iff le_rfl ((Higher.under K).trans (above _).2).le]

theorem to_nine (K : ℕ) : Full source (K+1) (N K * scale) ↔
    Full source (K+1) (J K) ∧ Clear K (N K) := by
  rw [initial_nine,high_iff (gap_nine K).1.le ((gap_nine K).2.trans (above _).2).le]

end R5Global.Layers.Beyond
