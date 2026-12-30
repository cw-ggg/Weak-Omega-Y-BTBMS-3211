import R5ExpStep

/-! 两侧分别按其原始长度递归，允许局部指数加法任意嵌套并与右乘 ω 交错。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Global.Exponents
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open BTBMS (Forest)
variable (g : Translation) {p q : Data} {n : ℕ}

def start := (Power.start g).merge seeds.toTranslation

def iter (n : ℕ) := Nat.rec (motive:=fun _ => Translation) (start g)
  (fun _ t => (start g).merge ((Closure.atoms t).limit.merge (step t))) n

inductive Range : Data → Prop
  | start {p : Data} : (Exponents.start g).toOrdinary p.1 = some p.2 → Range p
  | cap {p : Data} : Range p → Atom p.1 → Range (R5Global.cap p)
  | put {p q : Data} : Range p → Range q → Fits p.1 q.1 → Range (Exponents.put p q)

theorem next : (iter g (n+1)).toOrdinary p.1 = some p.2 ↔ (start g).toOrdinary p.1 = some p.2 ∨
    Last (Closure.atoms (iter g n)).toTranslation 2 [(0,.empty)] p ∨ Step (iter g n) p := by
  rw [show iter g (n+1) = (start g).merge ((Closure.atoms (iter g n)).limit.merge (step (iter g n))) from rfl,
    Translation.merge_iff,Translation.merge_iff]
  exact or_congr_right (or_congr (endY_iff _ _ _ _ _) (fwd _))

theorem accepts (h : (iter g n).toOrdinary p.1 = some p.2) : Range g p := by
  induction n generalizing p with
  | zero => exact .start h
  | succ n ih =>
    rcases (next g).mp h with b|⟨a,rfl,e⟩|⟨a,b,rfl,w,e,f⟩
    · exact .start b
    · obtain ⟨q,b⟩ := (Closure.atom_graph _).mp e
      exact .cap (ih b) q
    exact .put (ih e) (ih f) w

theorem rank (h : Range g p) : EqualRank p.1 p.2 := by
  induction h with
  | start e => exact (start g).sound e
  | cap _ a ih => exact cap_rank (head_iff.mpr ⟨ih,a⟩)
  | put _ _ l a b => exact (sound a b l).1

theorem complete (h : Range g p) (w : p.1.length ≤ n ∨ p.2.cols.length ≤ n) :
    (iter g n).toOrdinary p.1 = some p.2 := by
  induction h generalizing n with
  | start e =>
    cases n with
    | zero => exact e
    | succ n => exact (next g).mpr (.inl e)
  | @cap a _ v ih =>
    change (a.1 ++ [2]).length ≤ n ∨ (a.2.cols ++ [([(0,.empty)] : BTBMS.Column)]).length ≤ n at w
    simp only [List.length_append,List.length_singleton] at w
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inl ⟨_,rfl,(Closure.atom_graph _).mpr ⟨v,ih (by omega)⟩⟩))
  | @put a b r s l ia ib =>
    obtain ⟨u,v⟩ := sizes (rank g r) (rank g s) l
    obtain ⟨m,k,_⟩ := wide (rank g r) l.1
    obtain ⟨j,t,_⟩ := wide (rank g s) l.2.1
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr ⟨_,_,rfl,l,ia (by omega),ib (by omega)⟩))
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

theorem base (e : g.toOrdinary p.1 = some p.2) : Range g p :=
  .start ((Translation.merge_iff _ _ _ _).mpr (.inl ((Translation.merge_iff _ _ _ _).mpr (.inl e))))

theorem seed (K : ℕ) : Range g (stamp K) :=
  .start ((Translation.merge_iff _ _ _ _).mpr (.inr ((seed_graph _ _).mpr ⟨_,rfl⟩)))

theorem lift (a : Range g p) (h : Power.Can p.1) : Range g (Power.lift p) := by
  obtain ⟨l,u⟩ := only (rank g a) h
  rw [← u];exact .put a (seed g _) l

theorem inherit_range (v : Power.Range g p) : Range g p := by
  induction v with
  | start e => exact .start ((Translation.merge_iff _ _ _ _).mpr (.inl e))
  | cap _ a ih => exact .cap ih a
  | lift _ w ih => exact lift g ih w

theorem include_power (h : Closure.Power (Power.powers g) p) : Closure.Power (powers g) p := by
  induction h with
  | up _ ih => exact .up ih
  | @start a e =>
    obtain ⟨u,v⟩ := (Closure.atom_graph _).mp e
    rcases (Translation.merge_iff _ _ _ _).mp v with z|z
    · exact Closure.base _ ((power_graph g (p:=a)).mpr (inherit_range g ((Power.power_graph g).mp z))) u
    exact .start ((Closure.atom_graph _).mpr ⟨u,(Translation.merge_iff _ _ _ _).mpr (.inr z)⟩)

theorem extend (h : Power.Domain g p) : Domain g p := by
  induction h with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl u))
    exact power g (inherit_range g ((Power.power_graph g).mp u))
  | up _ ih => exact .up ih
  | add e _ l ih => exact Closure.add _ (include_power g ((Closure.power_graph _).mp e)) ih l

end R5Global.Exponents
