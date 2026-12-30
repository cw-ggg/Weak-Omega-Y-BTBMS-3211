import R5HigherGap

/-! 旧闭包和 chambers 一并纳入。每层的末 5 植入点严格区分新旧程序。 -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Higher
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Series.Figure.Gate.Zero (Side Form CoreY CoreB)
open R5Series.Figure.Gate.Zero.Side (weak ordinary)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY stop)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}

def source := (R5Translator.nested.merge (lift nested)).merge chambers

def sums := run source

def Success (g : Translation) (p : Data) := g.toOrdinary p.1 = some p.2 ∧ g.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2

theorem added (a : Form K p) (g : Translation) : Success (run g) (send K p) := pair g (power g (.form a))

theorem whole (a : Figure.Gate.Zero.Top K p) : Success sums p :=
  pair source (power source (base source ((Translation.merge_iff _ _ _ _).mpr (.inr a.pair.1))))

variable (g u : Translation)
theorem inherited (v : Range g p) : Range (g.merge u) p := by
  induction v with
  | start e =>
    apply Range.start
    rw [start,Power.start,Translation.merge_iff,Translation.merge_iff] at e
    rw [start,Power.start,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff];tauto
  | cap _ a ih => exact .cap ih a
  | put _ _ w ih ik => exact .put ih ik w
  | move _ w ih => exact .move ih w
  | jump _ w ih => exact .jump ih w
  | form a => exact .form a
  | plus a b c _ _ i j => exact .plus a b c i j
  | plug a b c _ i => exact .plug a b c i

theorem old (h : Domain g p) : (run (g.merge u)).toOrdinary p.1 = some p.2 ∧
    (run (g.merge u)).toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 := by
  apply pair
  have mu {q : Data} (e : (powers g).toOrdinary q.1 = some q.2) :
      (powers (g.merge u)).toOrdinary q.1 = some q.2 :=
    (power_graph _).mpr (inherited g u ((power_graph _).mp e))
  have z {q} (v : Closure.Power (powers g) q) : Closure.Power (powers (g.merge u)) q := by
    induction v with
    | up _ ih => exact .up ih
    | @start a e =>
      obtain ⟨d,b⟩ := (Closure.atom_graph _).mp e
      rcases (Translation.merge_iff _ _ _ _).mp b with w|w
      · exact Closure.base _ (mu (q:=a) w) d
      exact .start ((Closure.atom_graph _).mpr ⟨d,(Translation.merge_iff _ _ _ _).mpr (.inr w)⟩)
  have v := h
  clear h
  induction v with
  | @final a e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with b|b
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl b))
    exact Closure.old _ (mu (q:=a) b)
  | up _ ih => exact .up ih
  | add e _ l ih => exact Closure.add _ (z ((Closure.power_graph _).mp e)) ih l

theorem old_sums (a : Layers.sums.toOrdinary p.1 = some p.2) : Success sums p :=
  old _ chambers (extend _ ((Layers.graph _ p.1 p.2).mp a))

open R5Series.Figure.Nest.Power (cap raw_cap)

def sample (K : ℕ) := send K (Figure.Nest.Power.cap K)

theorem formula (K : ℕ) : (sample K).1 = stop K ++ [5] := rfl

theorem marked (K : ℕ) : Layers.Rest (sample K).1 ∧ ¬ Rest (sample K).1 := by
  have d : Form K (Figure.Nest.Power.cap K) := by rw [raw_cap];exact five_form _
  refine ⟨?_,fun h => h.2 (form_free d)⟩
  have a := d.short
  obtain ⟨e,v,_⟩ := raised a
  obtain ⟨s,x,i,j,h⟩ := e
  change s.val.val = (sample K).1 at i
  change Window (K+1) (sample K).1 at v
  rw [← i] at v ⊢
  obtain ⟨y,r,_,t⟩ := Level.paired v h
  have b : y = Ord.Mk (K+1) := by
    apply Subtype.ext;apply Subtype.ext
    rw [← t,j,raw_cap];exact Level.recover _ _
  have l : index s = Five K := by subst y;exact r.symm
  rw [Layers.gap v,l]
  refine ⟨⟨v.1,?_,?_⟩,(bound _).1.le,(bound K).2.trans ((under _).trans (above _).2)⟩
  · rw [i,formula];simp [stop]
  intro z e
  have m := congrArg List.getLast? e
  rw [i,formula] at m;simp at m

theorem absent (K : ℕ) : ¬ Layers.Domain (R5Translator.nested.merge (lift nested)) (sample K) := by
  intro h
  have e := Layers.necessary _ h (marked K).1
  rcases (Translation.merge_iff _ _ _ _).mp e with a|a
  · obtain ⟨k,b⟩ := (Figure.Nest.graph _ _).mp a
    have v := b.matched.header
    rw [formula] at v
    exact wrong K k v
  obtain ⟨k,p,m,_,d⟩ := (Layers.fwd nested).mp a
  have z : (Figure.Nest.Power.cap K).2 = p.2 := by
    have q := congrArg (fun a : Data => unplace a.2) m
    change unplace (place (K+1) (Figure.Nest.Power.cap K).2) = unplace (place k.succ p.2) at q
    rw [Level.recover,Level.recover] at q;exact q
  change (if tag p.1 = k then R5Translator.nested.toOrdinary p.1 else none) = _ at d
  split at d
  · obtain ⟨i,u⟩ := (Figure.Nest.graph _ _).mp d
    exact Figure.Nest.cap_excluded (q:=p) u z.symm
  contradiction

theorem new_pairs (K : ℕ) : Success sums (sample K) ∧ Layers.sums.toOrdinary (sample K).1 = none ∧
    Layers.sums.toWeak (sample K).2 = none := by
  have a : Success sums (sample K) := added (by rw [raw_cap];exact five_form _) _
  have m : Layers.sums.toOrdinary (sample K).1 ≠ some (sample K).2 :=
    fun h => absent K ((Layers.graph _ _ _).mp h)
  refine ⟨a,?_,?_⟩
  · by_contra b
    obtain ⟨f,h⟩ := Option.ne_none_iff_exists'.mp b
    have z : (sample K).2 = f := (a.2.2.identify (Layers.sums.sound h)).mp rfl
    exact m (by rw [z];exact h)
  by_contra b
  obtain ⟨w,h⟩ := Option.ne_none_iff_exists'.mp b
  have d := (Layers.sums.inverse _ _).mpr h
  have z : (sample K).1 = w := (a.2.2.identify (Layers.sums.sound d)).mpr rfl
  exact m (by rw [z];exact d)

theorem strict : {p | Hit Layers.sums p} ⊂ {p | Hit sums p} := by
  refine ⟨fun _ h => (old_sums h).1,fun b => ?_⟩
  have u : Hit Layers.sums (sample 0) := b (new_pairs 0).1.1
  rw [Hit,(new_pairs 0).2.1] at u;contradiction

theorem strictY : {w | Rest w} ⊂ {w | Layers.Rest w} :=
  ⟨fun _ h => h.1,fun b => (marked 0).2 (b (marked 0).1)⟩

theorem strictB : {f | Right f} ⊂ {f | Layers.Right f} := by
  refine ⟨fun _ h => h.1,fun b => ?_⟩
  obtain ⟨s,x,w,_,d⟩ := (new_pairs 0).1.2.2
  have m := marked 0;rw [← w] at m
  exact m.2 ((right d).mpr (b ((Layers.right _).mp ((Layers.rest_iff d).mp m.1))))

end R5Global.Layers.Higher
