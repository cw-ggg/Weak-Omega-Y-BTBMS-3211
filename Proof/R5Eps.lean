import R5EpsFrontier
/-! 相邻高层的整个开初段化约。 -/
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
open Higher (M)
open Beyond (N extra large_core)
namespace Global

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
    by_cases c : Limit (index s)
    · have r := large_core a c.1 (Base.principal (.inr c.2.1))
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
    have ne : ¬ LastY s.val.val := by rw [limit_iff i (t.trans_eq r.symm),r];exact c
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
    Full (K+1) (ceilingE a) ↔ Full (K+1) (J K) ∧ Clear K a := by
  rw [to_limit h,high_iff (limits h).1 ((gt a).trans (limits h).2.2.1).le]

theorem climb (h : a = M K ∨ a = N K) (b : Full K (J K)) :
    Full (K+1) (ceilingE a) ↔ Clear K a := by
  rw [to_high h,and_iff_right (transfer b 1)]

theorem tower_success (h : At K p a) (c : Covered K a) (l : ceilingE a ≤ J K) (n : ℕ) :
    Higher.Success sums (Beyond.up K (tower p n)) := by
  obtain ⟨_,_,e,d,f,_⟩ := h.all l n
  obtain ⟨_,_,_,_,_,m⟩ := h
  rw [e]
  exact pair _ (power _ ((match_iff d).mp (by rw [f];exact (stages m c l n).2)))

theorem high_tower {i : Powers.Key} (h : a = M K ∨ a = N K) (m : Powers.AtKey i (K+1) a) (n : ℕ) :
    Higher.Success sums (Beyond.up (K+1) (tower (Powers.key i (K+1)) n)) :=
  tower_success (At.key m (limits h).2.1) (high h) ((limits h).2.2.1.trans (ltJ _)).le n

theorem first_chain (K n : ℕ) : Higher.Success sums (Beyond.up K (tower (unit K) n)) :=
  tower_success (At.key (Powers.at_one _) (.inl rfl)) (one _) (initial_bound K) n

theorem initial_lt (K : ℕ) : ceilingE 1 < J K := by
  refine (initial_bound K).lt_of_ne ?_
  intro e
  have d := limit 1
  rw [e,J,entry_rank (by omega : 1 ≤ K+2)] at d
  exact (d.2.2 _ (epsilonAbove_lt _)).false

theorem not_all (K : ℕ) : ¬ Full (K+1) (J (K+1)) :=
  not_full (a:=M K) (.inl rfl) ((limits (a:=M K) (.inl rfl)).2.2.1.trans (ltJ _))

theorem not_total : ¬ Total sums := by
  intro h
  obtain ⟨s,x,_,e,_,_,_,v,_⟩ := (first_missing (a:=M 0) (.inl rfl)).2
  have z := (h s.val.val x.val.val).mpr ⟨s,x,rfl,rfl,e⟩
  rw [v] at z;contradiction

end Global
end R5Global.Layers.Eps
