import R5ExpTierRead

/-! 种子切换、指数加法和右乘 ω 的统一闭包。递归界为长度加从本侧读出的种子层号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Exponents.Tier
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data tierB)
open R5Global.Power (tag Can)
open BTBMS (Forest)
variable (g : Translation) {p q : Data} {n : ℕ}

def iter (n : ℕ) := Nat.rec (motive:=fun _ => Translation) (Exponents.start g)
  (fun _ t => (Exponents.start g).merge ((Closure.atoms t).limit.merge
    ((Exponents.step t).merge (Tier.step t)))) n

inductive Range : Data → Prop
  | start {p : Data} : (Exponents.start g).toOrdinary p.1 = some p.2 → Range p
  | cap {p : Data} : Range p → Atom p.1 → Range (R5Global.cap p)
  | put {p q : Data} : Range p → Range q → Fits p.1 q.1 → Range (Exponents.put p q)
  | move {p : Data} : Range p → Can p.1 → Range (Tier.move p)

theorem next : (iter g (n+1)).toOrdinary p.1 = some p.2 ↔ (Exponents.start g).toOrdinary p.1 = some p.2 ∨
    Last (Closure.atoms (iter g n)).toTranslation 2 [(0,.empty)] p ∨
      Exponents.Step (iter g n) p ∨ Step (iter g n) p := by
  rw [show iter g (n+1) = (Exponents.start g).merge ((Closure.atoms (iter g n)).limit.merge
    ((Exponents.step (iter g n)).merge (Tier.step (iter g n)))) from rfl,
    Translation.merge_iff,Translation.merge_iff,Translation.merge_iff]
  exact or_congr_right (or_congr (endY_iff _ _ _ _ _) (or_congr (Exponents.fwd _) (fwd _)))

theorem accepts (h : (iter g n).toOrdinary p.1 = some p.2) : Range g p := by
  induction n generalizing p with
  | zero => exact .start h
  | succ n ih =>
    rcases (next g).mp h with b|⟨a,rfl,e⟩|⟨a,b,rfl,w,e,f⟩|⟨a,rfl,w,e⟩
    · exact .start b
    · obtain ⟨q,b⟩ := (Closure.atom_graph _).mp e
      exact .cap (ih b) q
    · exact .put (ih e) (ih f) w
    exact .move (ih e) w

theorem rank (h : Range g p) : EqualRank p.1 p.2 := by
  induction h with
  | start e => exact (Exponents.start g).sound e
  | cap _ a ih => exact cap_rank (head_iff.mpr ⟨ih,a⟩)
  | put _ _ l a b => exact (Exponents.sound a b l).1
  | move _ w a => exact (sound a w).1

def massY (w : List ℕ) := w.length + tag w
def massB (f : Forest) := f.cols.length + tierB f

theorem size_cap (p : Data) : massY (cap p).1 = massY p.1 + 1 ∧ massB (cap p).2 = massB p.2 + 1 := by
  have i : tag (p.1 ++ [2]) = tag p.1 := by
    cases p.1 with
    | nil => rfl
    | cons a v => cases v <;> rfl
  have j : tierB (cap p).2 = tierB p.2 := by
    change tierB (.node (p.2.cols ++ [[(0,.empty)]])) = _
    rw [tierB,tierB,R4Validity.columns,R4Validity.columns,BTBMS.Tree.cols]
    cases p.2.cols with
    | nil => rfl
    | cons c l =>
      cases l with
      | nil => simp [R4Validity.col,R4Validity.cell,R4Validity.enc_empty];rfl
      | cons => rfl
  change (p.1 ++ [2]).length + _ = _ ∧ (p.2.cols ++ [([(0,.empty)] : BTBMS.Column)]).length + _ = _
  rw [j];change (p.1 ++ [2]).length + tag (p.1 ++ [2]) = _ ∧ _
  rw [i,List.length_append,List.length_append];unfold massY massB;simp only [List.length_singleton];omega

theorem size_put (a : EqualRank p.1 p.2) (b : EqualRank q.1 q.2) (l : Fits p.1 q.1) :
    massY p.1 < massY (put p q).1 ∧ massY q.1 < massY (put p q).1 ∧
    massB p.2 < massB (put p q).2 ∧ massB q.2 < massB (put p q).2 := by
  obtain ⟨u,v⟩ := sizes a b l
  obtain ⟨m,k,_,_,f⟩ := wide a l.1
  obtain ⟨j,t,_,_,r⟩ := wide b l.2.1
  have z := Exponents.sound a b l
  have o := (wide (p:=put p q) z.1 z.2.1).2.2.2.2
  have d : tag (put p q).1 = tag p.1 := by
    obtain ⟨s,_,e,_⟩ := z.1
    have a := z.2.1;rw [← e] at a ⊢;exact Power.tier a
  have e : tag q.1 = tag p.1 := by
    obtain ⟨s,_,e,_⟩ := b
    have a := l.2.1;rw [← e] at a ⊢;exact Power.tier a
  unfold massY massB;omega

theorem size_move (a : EqualRank p.1 p.2) (w : Can p.1) :
    massY (move p).1 = massY p.1 + 1 ∧ massB (move p).2 = massB p.2 + 1 := by
  obtain ⟨u,v⟩ := size a w
  unfold massY massB
  rw [u,v,tag_up,tier_up a w,(wide a w).2.2.2.2];omega

theorem complete (h : Range g p) (w : massY p.1 ≤ n ∨ massB p.2 ≤ n) :
    (iter g n).toOrdinary p.1 = some p.2 := by
  induction h generalizing n with
  | start e =>
    cases n with
    | zero => exact e
    | succ n => exact (next g).mpr (.inl e)
  | @cap a _ v ih =>
    obtain ⟨i,j⟩ := size_cap a
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inl ⟨_,rfl,(Closure.atom_graph _).mpr ⟨v,ih (by omega)⟩⟩))
  | @put a b r s l ia ib =>
    obtain ⟨u,v,m,k⟩ := size_put (rank g r) (rank g s) l
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr (.inl ⟨_,_,rfl,l,ia (by omega),ib (by omega)⟩)))
  | @move a l c ih =>
    obtain ⟨u,v⟩ := size_move (rank g l) c
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr (.inr ⟨_,rfl,c,ih (by omega)⟩)))

def powers : Translation where
  toOrdinary s := (iter g (massY s)).toOrdinary s
  toWeak x := (iter g (massB x)).toWeak x
  inverse s x := by
    rw [← (iter g (massB x)).inverse]
    exact ⟨fun e => complete g (p:=(s,x)) (accepts g (p:=(s,x)) (n:=(massY s)) e) (.inr le_rfl),
      fun e => complete g (p:=(s,x)) (accepts g (p:=(s,x)) (n:=(massB x)) e) (.inl le_rfl)⟩
  sound := by intro s x e;exact (iter g (massY s)).sound e

theorem power_graph : (powers g).toOrdinary p.1 = some p.2 ↔ Range g p :=
  ⟨accepts g (n:=massY p.1),fun h => complete g (n:=massY p.1) h (.inl le_rfl)⟩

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

theorem inherit_range (v : Exponents.Range g p) : Range g p := by
  induction v with
  | start e => exact .start e
  | cap _ a ih => exact .cap ih a
  | put _ _ w ih ik => exact .put ih ik w

theorem include_power (h : Closure.Power (Exponents.powers g) p) : Closure.Power (powers g) p := by
  induction h with
  | up _ ih => exact .up ih
  | @start a e =>
    obtain ⟨u,v⟩ := (Closure.atom_graph _).mp e
    rcases (Translation.merge_iff _ _ _ _).mp v with z|z
    · exact Closure.base _ ((power_graph g (p:=a)).mpr (inherit_range g ((Exponents.power_graph g).mp z))) u
    exact .start ((Closure.atom_graph _).mpr ⟨u,(Translation.merge_iff _ _ _ _).mpr (.inr z)⟩)

theorem extend (h : Exponents.Domain g p) : Domain g p := by
  induction h with
  | final e =>
    rcases (Translation.merge_iff _ _ _ _).mp e with u|u
    · exact .final ((Translation.merge_iff _ _ _ _).mpr (.inl u))
    exact power g (inherit_range g ((Exponents.power_graph g).mp u))
  | up _ ih => exact .up ih
  | add e _ l ih => exact Closure.add _ (include_power g ((Closure.power_graph _).mp e)) ih l

end R5Global.Exponents.Tier
