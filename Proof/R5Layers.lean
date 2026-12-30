import R5LayersStrict

/-! 将任意指数读码器与原程序合并。兼容所有已配对的单出口嵌套。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Global.Layers
open R5Series
open R5Series.Figure (Data raw tierB)
open R5Global.Level (Slice place unplace)
open R5Global.Power (tag Window low)
open R5Global.Exponents
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K : ℕ} {s t : GeneratedExpr} {x : Cut} {p : Data}

open Jump (front rawJ)
open Level (J)
variable (g : Translation)

variable (r : Reader)

def combine := run (g.merge (lift r))

def sums := combine R5Translator.nested nested

theorem moved (l : p.1 < limit K) (a : r.readY K p.1 = some p.2) :
    Range (g.merge (lift r)) (send K p) := by
  apply base
  exact (Translation.merge_iff _ _ _ _).mpr (.inr ((fwd _).mpr ⟨_,_,rfl,l,a⟩))

theorem inherited (v : Range g p) : Range (g.merge (lift r)) p := by
  induction v with
  | start e =>
    apply Range.start
    rw [start,Power.start,Translation.merge_iff,Translation.merge_iff] at e
    rw [start,Power.start,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff];tauto
  | cap _ a ih => exact .cap ih a
  | put _ _ w ih ik => exact .put ih ik w
  | move _ w ih => exact .move ih w
  | jump _ w ih => exact .jump ih w

theorem old (h : Tier.Domain g p) : (combine g r).toOrdinary p.1 = some p.2 ∧
    (combine g r).toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 := by
  apply pair
  have u {q : Data} (e : (powers g).toOrdinary q.1 = some q.2) :
      (powers (g.merge (lift r))).toOrdinary q.1 = some q.2 :=
    (power_graph _).mpr (inherited g r ((power_graph _).mp e))
  have z {q} (v : Closure.Power (powers g) q) : Closure.Power (powers (g.merge (lift r))) q := by
    induction v with
    | up _ ih => exact .up ih
    | @start a e =>
      obtain ⟨d,b⟩ := (Closure.atom_graph _).mp e
      rcases (Translation.merge_iff _ _ _ _).mp b with w|w
      · exact Closure.base _ (u (q:=a) w) d
      exact .start ((Closure.atom_graph _).mpr ⟨d,(Translation.merge_iff _ _ _ _).mpr (.inr w)⟩)
  have v := extend _ h
  clear h
  induction v with
  | @final a e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with b|b
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl b))
    exact Closure.old _ (u (q:=a) b)
  | up _ ih => exact .up ih
  | add e _ l ih => exact Closure.add _ (z ((Closure.power_graph _).mp e)) ih l

theorem inside (h : Figure.Nest.Inside K p) :
    sums.toOrdinary (send K p).1 = some (send K p).2 ∧ sums.toWeak (send K p).2 = some (send K p).1 ∧
    EqualRank (send K p).1 (send K p).2 := by
  have a : tag p.1 = K := h.matched.tier
  have b : p.1 < limit K := by
    have e := (List.take_append_drop 5 p.1).symm
    rw [h.matched.header] at e;rw [e];exact .cons (.cons (.rel (by decide : 2 < 3)))
  apply pair
  apply power
  exact moved _ nested b (by change (if tag p.1 = K then R5Translator.nested.toOrdinary p.1 else none) = _
                             rw [if_pos a];exact (Figure.Nest.pair h).1)

def Remain (w : List ℕ) := Left w ∧ (lift r).toOrdinary w = none

def RemainB (f : Forest) := Right f ∧ (lift r).toWeak f = none

instance (w : List ℕ) : Decidable (Remain r w) := by unfold Remain;infer_instance
instance (f : Forest) : Decidable (RemainB r f) := by unfold RemainB;infer_instance

theorem combined : Total (combine g r) ↔
    ∀ s : GeneratedExpr, Remain r s.val.val → ∃ x, g.toOrdinary s.val.val = some x := by
  rw [combine,total]
  constructor
  · intro h s c
    obtain ⟨x,e⟩ := h s c.1
    rw [Translation.merge_iff,c.2] at e;exact ⟨x,e.resolve_right (by simp)⟩
  intro h s c
  cases e : (lift r).toOrdinary s.val.val with
  | none =>
    obtain ⟨x,z⟩ := h s ⟨c,e⟩
    exact ⟨_,(Translation.merge_iff _ _ _ _).mpr (.inl z)⟩
  | some x => exact ⟨_,(Translation.merge_iff _ _ _ _).mpr (.inr e)⟩

theorem combinedB : Total (combine g r) ↔
    ∀ x : Cut, RemainB r x.val.val → ∃ s, g.toWeak x.val.val = some s := by
  rw [combine,totalB]
  have b (f w) : (g.merge (lift r)).toWeak f = some w ↔
      g.toWeak f = some w ∨ (lift r).toWeak f = some w := by
    rw [← Translation.inverse,Translation.merge_iff,g.inverse,(lift r).inverse]
  constructor
  · intro h x c
    obtain ⟨s,e⟩ := h x c.1
    rw [b,c.2] at e;exact ⟨s,e.resolve_right (by simp)⟩
  intro h x c
  cases e : (lift r).toWeak x.val.val with
  | none =>
    obtain ⟨w,z⟩ := h x ⟨c,e⟩
    exact ⟨_,(b _ _).mpr (.inl z)⟩
  | some w => exact ⟨_,(b _ _).mpr (.inr e)⟩

theorem residual (a : Window (K+1) s.val.val) (e : rho s = R x) :
    Remain r s.val.val ↔ Closure.Core s.val.val ∧ J K * ω ≤ index s ∧ index s < Level.root (K+1) ∧
      (index s < Y K → r.readY K (Tier.changeY K s.val.val) ≠ some (unplace x.val.val)) := by
  have u : (lift r).toOrdinary s.val.val = none ↔
      (index s < Y K → r.readY K (Tier.changeY K s.val.val) ≠ some (unplace x.val.val)) := by
    constructor
    · intro h l d
      have b := (equiv r a ((below a).mpr l) e).mpr d
      rw [h] at b;contradiction
    intro h;by_contra b
    obtain ⟨f,d⟩ := Option.ne_none_iff_exists'.mp b
    have q : f = x.val.val := (((lift r).sound d).identify
      (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,e⟩)).mp rfl
    subst f
    obtain ⟨k,p,v,l,m⟩ := (fwd _).mp d
    obtain ⟨_,w,n,_⟩ := transfer (p:=p) (r.sound m) l
    have z : s.val.val = (send k p).1 := congrArg Prod.fst v
    rw [← z] at w n
    have j := Level.same_K a w
    obtain rfl : k = K := by omega
    exact h ((below a).mp n) ((equiv r a n e).mp d)
  rw [Remain,← left,gap a,u];tauto


theorem full_iff (K : ℕ) : (∀ o, o < J K * ω → Covered g K o) ↔
    ∀ o, o < J K → Covered g K o := by
  have l : J K < J K * ω := by simpa using (isNormal_mul_right (Jump.pos K)).strictMono one_lt_omega0
  constructor
  · exact fun h o b => h o (b.trans l)
  intro h o b
  obtain ⟨n,m⟩ := Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt (Jump.pos K).ne').mp b)
  have c := Ordinal.mod_lt o (Jump.pos K).ne'
  have t := (multiple g (h _ c) (c.trans l) n).1
  rw [← m,Ordinal.div_add_mod] at t;exact t

theorem supplying (a : Window (K+1) s.val.val) (e : rho s = R x) (l : index s < Y K)
    (d : r.readY K (Tier.changeY K s.val.val) = some (unplace x.val.val)) :
    (combine g r).toOrdinary s.val.val = some x.val.val ∧
    (combine g r).toWeak x.val.val = some s.val.val ∧ EqualRank s.val.val x.val.val := by
  apply pair (g.merge (lift r)) (p:=(s.val.val,x.val.val));apply power;apply base
  exact (Translation.merge_iff _ _ _ _).mpr (.inr ((equiv r a ((below a).mpr l) e).mpr d))

end R5Global.Layers
