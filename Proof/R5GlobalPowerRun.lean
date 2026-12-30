import R5GlobalPowerRead

/-! 右乘 ω 与指数提升自由交错，再对结果取加法闭包。 -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace R5Global.Power
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Forest)
variable (g : Translation) {p : Data} {n : ℕ}

def start := g.merge (after nil)

def iter (n : ℕ) := Nat.rec (motive:=fun _ => Translation) (start g)
  (fun _ t => (start g).merge ((Closure.atoms t).limit.merge (raise t))) n

inductive Range : Data → Prop
  | start {p : Data} : (Power.start g).toOrdinary p.1 = some p.2 → Range p
  | cap {p : Data} : Range p → Atom p.1 → Range (R5Global.cap p)
  | lift {p : Data} : Range p → Can p.1 → Range (Power.lift p)

theorem step : (iter g (n+1)).toOrdinary p.1 = some p.2 ↔ (start g).toOrdinary p.1 = some p.2 ∨
    Last (Closure.atoms (iter g n)).toTranslation 2 [(0,.empty)] p ∨ Step (iter g n) p := by
  rw [show iter g (n+1) = (start g).merge ((Closure.atoms (iter g n)).limit.merge (raise (iter g n))) from rfl,
    Translation.merge_iff,Translation.merge_iff]
  exact or_congr_right (or_congr (endY_iff _ _ _ _ _) (forward_iff _))

theorem accepts (h : (iter g n).toOrdinary p.1 = some p.2) : Range g p := by
  induction n generalizing p with
  | zero => exact .start h
  | succ n ih =>
    rcases (step g).mp h with b|⟨a,rfl,e⟩|⟨a,rfl,w,e⟩
    · exact .start b
    · obtain ⟨q,b⟩ := (Closure.atom_graph _).mp e
      exact .cap (ih b) q
    exact .lift (ih e) w

theorem rank (h : Range g p) : EqualRank p.1 p.2 := by
  induction h with
  | start e => exact (start g).sound e
  | cap _ a ih => exact cap_rank (head_iff.mpr ⟨ih,a⟩)
  | lift _ a ih => exact (sound ih a).1

theorem complete (h : Range g p) (w : p.1.length ≤ n ∨ p.2.cols.length ≤ n) :
    (iter g n).toOrdinary p.1 = some p.2 := by
  induction h generalizing n with
  | start e =>
    cases n with
    | zero => exact e
    | succ n => exact (step g).mpr (.inl e)
  | @cap a _ v ih =>
    change (a.1 ++ [2]).length ≤ n ∨ (a.2.cols ++ [([(0,.empty)] : BTBMS.Column)]).length ≤ n at w
    simp only [List.length_append,List.length_singleton] at w
    cases n with
    | zero => omega
    | succ n => exact (step g).mpr (.inr (.inl ⟨_,rfl,(Closure.atom_graph _).mpr ⟨v,ih (by omega)⟩⟩))
  | @lift a u v ih =>
    obtain ⟨f,k⟩ := lengths (rank g u) v
    cases n with
    | zero => omega
    | succ n => exact (step g).mpr (.inr (.inr ⟨_,rfl,v,ih (by omega)⟩))

def powers : Translation where
  toOrdinary s := (iter g s.length).toOrdinary s
  toWeak x := (iter g x.cols.length).toWeak x
  inverse s x := by
    rw [← (iter g x.cols.length).inverse]
    exact ⟨fun e => complete g (p:=(s,x)) (accepts g (p:=(s,x)) (n:=s.length) e) (.inr le_rfl),
      fun e => complete g (p:=(s,x)) (accepts g (p:=(s,x)) (n:=x.cols.length) e) (.inl le_rfl)⟩
  sound := by intro s x e;exact (iter g s.length).sound e

theorem power_graph : (powers g).toOrdinary p.1 = some p.2 ↔ Range g p :=
  ⟨accepts g (n:=p.1.length),fun h => complete g (n:=p.1.length) h (.inl le_rfl)⟩

def run := Closure.run (powers g)

abbrev Domain := Closure.Domain (powers g)

theorem graph (s : List ℕ) (x : Forest) : (run g).toOrdinary s = some x ↔ Domain g (s,x) :=
  Closure.graph _ _ _

theorem pair (h : Domain g p) : (run g).toOrdinary p.1 = some p.2 ∧ (run g).toWeak p.2 = some p.1 ∧
    EqualRank p.1 p.2 := Closure.pair _ h

theorem power (h : Range g p) : Domain g p := Closure.old _ ((power_graph g).mpr h)

theorem base (h : g.toOrdinary p.1 = some p.2) : Range g p :=
  .start ((Translation.merge_iff _ _ _ _).mpr (.inl h))

theorem include_power (h : Closure.Power g p) : Closure.Power (powers g) p := by
  induction h with
  | up _ ih => exact .up ih
  | @start a e =>
    obtain ⟨u,v⟩ := (Closure.atom_graph _).mp e
    exact Closure.base _ ((power_graph g (p:=a)).mpr (.start v)) u

theorem extend (h : Closure.Domain g p) : Domain g p := by
  induction h with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl u))
    exact power g (base g u)
  | up _ ih => exact .up ih
  | add e _ l ih => exact Closure.add _ (include_power g ((Closure.power_graph g).mp e)) ih l

end R5Global.Power
