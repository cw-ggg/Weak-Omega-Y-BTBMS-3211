import R5ELimitEdge
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.ELimit
open Eps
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

open Higher (M)
open Beyond (N extra large_core)
namespace Global
open Eps.Global (indexed)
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

def Clear (K : ℕ) (o : Ordinal.{0}) := ∀ s : GeneratedExpr,
  Window (K+1) s.val.val → index s < o → ¬ Remain s.val.val

theorem high_iff (d : M K ≤ o) (l : o ≤ Level.root (K+1)) :
    Full (K+1) o ↔ Full (K+1) (J K) ∧ Clear K o := by
  refine ⟨fun h => ⟨fun v m => h _ (m.trans ((Higher.aboveJ _).trans_le d)),?_⟩,?_⟩
  · intro s a v m
    have e := (R5HighIntegrate.rank R5WEquality.iso s).symm
    exact reject a e m (success a e (h _ v)).1
  rintro ⟨b,h⟩ v k
  refine ⟨k.trans_le (l.trans (ltJ _).le),?_⟩
  intro s x a e f
  subst v
  induction s using (measure (fun u : GeneratedExpr => massY u.val.val)).wf.induction generalizing x with
  | h s ih =>
    rcases lt_or_ge (index s) (J K) with u|u
    · exact (b _ u).2 _ _ a e rfl
    by_cases m : Higher.Removed s.val.val
    · exact tail_step _ a e m (fun t y w r z i => ih t i y w r (z.trans_le d))
    have t := (Beyond.limit_core K).1.trans_le u
    have p := zero_lt_one.trans t
    by_cases c : Double (index s)
    · have r := large_core a c.1.1 (Base.principal (.inr c.1.2.1))
      have v : Higher.Rest s.val.val := by
        rcases lt_or_ge (index s) (M K) with z|z
        · have j : Higher.Five K ≤ index s := le_of_not_gt fun y => m (Higher.cleared a e u y)
          exact (Higher.low_gap a).mpr ⟨r,j,k.trans_le l,(Higher.miss a p).mp m⟩
        exact (Beyond.not_old a e r z (k.trans_le l)).1
      have ne : extra.toOrdinary s.val.val ≠ none := fun i => h s a k ⟨(window a).mpr ⟨v,c⟩,i⟩
      obtain ⟨y,z⟩ := Option.ne_none_iff_exists'.mp ne
      obtain rfl : y = x.val.val := ((extra.sound z).identify (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩)).mp rfl
      exact base _ ((Translation.merge_iff _ _ _ _).mpr (.inr z))
    obtain ⟨y,i,r⟩ := indexed a p
    have ne : ¬ (LastY s.val.val ∧ ¬ Mark s.val.val) := by
      rintro ⟨d,j⟩;apply c;rw [← r];exact (ELimit.double i ((limit_iff i (t.trans_eq r.symm)).mp d)).mp j
    have eq : raw s x = Beyond.up (K+1) (raw s y) := by
      obtain ⟨z,j,v,_⟩ := Level.paired a e
      obtain rfl := Figure.Gate.Anchor.eq_rank (j.trans r.symm)
      exact Prod.ext rfl v
    rw [eq]
    apply local_step_below _ i ne (o:=o) ⟨_,_,rfl,i.1,r.trans_lt k⟩
    rintro q g ⟨w,y',rfl,z,j⟩ m
    obtain ⟨x',v,r',_⟩ := Level.ordinary ((Beyond.inner z).mp g)
    have w' := (Beyond.lift_up g).2.1.1
    have m' : raw w x' = Beyond.up (K+1) (raw w y') := Prod.ext rfl v
    rw [← m']
    exact ih w m x' w' (z.1.info.2.trans r'.symm) (((Figure.Gate.Zero.slice z).2.1).trans_lt j)

theorem Covered.move (h : Covered K a) : Covered (K+1) a := by
  refine ⟨h.1.trans (Exponents.Twins.lt_jump K),?_⟩
  intro s x b e r
  obtain ⟨t,u,v⟩ := Level.of_lt h.1
  let y := R5WEquality.iso t
  have f : rho t = R y := (R5HighIntegrate.rank R5WEquality.iso t).symm
  obtain ⟨w,z,i,j,d,q,m,_⟩ := Exponents.Tier.joint u f
  obtain rfl := Level.unique b q (r.trans (m.trans v).symm)
  obtain rfl := Figure.Gate.Anchor.eq_rank (d.symm.trans e)
  have eq : raw s z = Exponents.Tier.move (raw t y) := by
    unfold Exponents.Tier.move;rw [show tag (raw t y).1 = K from Power.tier u];exact Prod.ext i j
  rw [eq];exact .move (h.2 _ _ u f v) (by unfold Power.Can;rw [show tag (raw t y).1 = K from Power.tier u];exact u)

theorem Covered.lift (h : Covered K a) (n : ℕ) : Covered (K+n) a := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.move

theorem transfer (h : Full K o) (n : ℕ) : Full (K+n) o := fun _ b => (h _ b).lift n

theorem to_high (h : a = M K ∨ a = N K) :
    Full (K+1) (roof a) ↔ Full (K+1) (J K) ∧ Clear K a := by
  have z : a < Level.root (K+1) := (lower a 0).trans (limits h).2.2.1
  rw [climb (covered_old (Eps.Global.high h)) z,high_iff (limits h).1 z.le]

theorem higher_iff (h : a = M K ∨ a = N K) (b : Full K (J K)) :
    Full (K+1) (roof a) ↔ Clear K a := by
  rw [to_high h,and_iff_right (transfer b 1)]

theorem not_all (K : ℕ) : ¬ Full (K+1) (J (K+1)) :=
  not_full (a:=M K) (.inl rfl) ((limits (a:=M K) (.inl rfl)).2.2.1.trans (ltJ _))

theorem not_total : ¬ Total sums := by
  intro h
  obtain ⟨s,x,_,e,_,_,_,v,_⟩ := (first_missing (a:=M 0) (.inl rfl)).2
  have z := (h s.val.val x.val.val).mpr ⟨s,x,rfl,rfl,e⟩
  rw [v] at z;contradiction

theorem repairedAt {i : Powers.Key} (h : a = M K ∨ a = N K) (m : Powers.AtKey i (K+1) a) :
    ∃ s x, Beyond.up (K+1) (peak (Powers.key i (K+1))) = raw s x ∧
      Window (K+1) s.val.val ∧ rho s = R x ∧ index s = ceilingE a ∧
      Eps.Global.Remain s.val.val ∧ Eps.Global.RemainB x.val.val ∧
      Eps.Global.sums.toOrdinary s.val.val = none ∧ Eps.Global.sums.toWeak x.val.val = none ∧
      ¬ Remain s.val.val ∧ ¬ RemainB x.val.val ∧ Higher.Success sums (raw s x) := by
  obtain ⟨s,x,b,e,k,t,v,u,w,g⟩ := repaired h
  have d : At (K+1) (peak (Powers.key i (K+1))) (ceilingE a) := (highChain h m 1).1
  obtain ⟨z,y,r,c,j,_⟩ := d
  obtain ⟨f,q,_⟩ := Figure.Gate.Zero.slice c.1
  have l := (Beyond.inner c.1).mp c
  obtain rfl := Level.unique b (Exponents.win f (q.trans_lt l)) (k.trans (q.trans j).symm)
  obtain ⟨p,o,k0,_⟩ := Level.ordinary l
  obtain rfl := Figure.Gate.Anchor.eq_rank (e.symm.trans (c.1.1.info.2.trans k0.symm))
  have r0 : ¬ Remain s.val.val := fun n => reject b e n g.1
  exact ⟨_,_,by rw [r];exact Prod.ext rfl o.symm,b,e,k,t,v,u,w,r0,mt (remain_iff e).mpr r0,g⟩

end Global
end R5Global.Layers.ELimit
