import R4Reverse

/-! A full standard auxiliary frame. The clock of recursive symbols is
lexicographic in the symbol number and its finite ordinal key. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WCode.Standard
noncomputable section
open Function OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OmegaY.PTO.Gap Aux
open scoped Ordinal

abbrev O := (ω_ 1 : Ordinal.{0}).ToType
abbrev R := Nat → Prop
abbrev Env := Val Nat R O
abbrev A (m : Nat) := Args m Nat R O
abbrev Stage (K r : Nat) := Fin r × Keys K O
abbrev Table (K r m : Nat) := Stage K r → A m → Prop
variable {K r m : Nat}

local instance : Inhabited O := ⟨Ordinal.ToType.mk ⟨0,Ordinal.omega_pos _⟩⟩

theorem bound (f : Nat → O) : ∃ b, ∀ n, f n < b := by
  let g := fun n => Order.succ (Ordinal.ToType.mk.symm (f n)).val
  have lt : (⨆ n, g n) < ω_ 1 := Ordinal.iSup_lt_omega_one fun n =>
    (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.ToType.mk.symm (f n)).property
  refine ⟨Ordinal.ToType.mk ⟨_,lt⟩,fun n => ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt,OrderIso.symm_apply_apply]
  change (Ordinal.ToType.mk.symm (f n)).val < ⨆ n, g n
  exact (Order.lt_succ _).trans_le (le_ciSup Ordinal.bddAbove_of_small (f := g) n)

def frame (T : Table K r m) : Frame K r m Nat R O :=
  ⟨Eq, standard, fun n a => a n, Eq, (· < ·), fun i t a => T (i,t) a⟩

def prior : Stage K r → Stage K r → Prop :=
  Prod.Lex (· < ·) (Pi.Lex (· < ·) (· < ·))

theorem wf : WellFounded (prior (K := K) (r := r)) :=
  wellFounded_lt.prod_lex (Pi.Lex.wellFounded _ (fun _ => wellFounded_lt))

def legal (u : Keys K O) := ∀ i j, i ≤ j → u i < u j ∨ u i = u j

def restrict (s : Stage K r) (p : ∀ z, prior z s → A m → Prop) : Table K r m :=
  fun z a => ∃ h : prior z s, (z.1 = s.1 → legal z.2) ∧ p z h a

theorem guard (T : Table K r m) (i : Fin r) (p : F K r m) (v : Env)
    (cl : p.clean) (e : Continuations.earlierSymbols i p.shape) :
    (frame T).holds v (p.guarded i (keys K)) ↔
      (frame (restrict (i,v.ord ∘ keys K) (fun z _ => T z))).holds v p := by
  induction p generalizing v with
  | atom a =>
    cases a with
    | call j u a =>
      change j ≤ i at e
      rw [F.guarded]
      by_cases ji : j = i
      · subst j; rw [if_pos rfl,F.holds_both]
        constructor
        · rintro ⟨⟨l,past⟩,b⟩
          exact ⟨Prod.Lex.right _ past,fun _ => l,b⟩
        · rintro ⟨h,l,b⟩
          cases h with
          | left _ _ h => exact False.elim (lt_irrefl _ h)
          | right _ h => exact ⟨⟨l rfl,h⟩,b⟩
      · rw [if_neg ji]
        exact ⟨fun b => ⟨.left _ _ (lt_of_le_of_ne e ji),fun e => False.elim (ji e),b⟩,
          fun ⟨_,_,b⟩ => b⟩
    | _ => rfl
  | imp p q ih jh => exact imp_congr (ih _ cl.1 e.1) (jh _ cl.2 e.2)
  | all s j p ih =>
    cases s with
    | num => exact forall_congr' fun n => ih {v with num := update v.num j n} cl.2 e
    | set => exact forall_congr' fun a => ih {v with real := update v.real j a} cl.2 e
    | ord =>
      simp only [F.guarded,Frame.holds]
      refine forall_congr' fun a => ?_
      have eq : update v.ord j a ∘ keys K = v.ord ∘ keys K := funext fun x =>
        update_of_ne (ne_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ x.isLt) (cl.1 rfl))) _ _
      have u := ih {v with ord := update v.ord j a} cl.2 e
      exact u.trans (iff_of_eq (congrArg (fun t =>
        (frame (restrict (i,t) (fun z _ => T z))).holds {v with ord := update v.ord j a} p) eq))

def env (t : Keys K O) (a : A m) : Env :=
  ⟨fun i => if h : i < m then a.num ⟨i,h⟩ else 0,
   fun i => if h : i < m then a.real ⟨i,h⟩ else fun _ => False,
   fun i => if h : i < K+1 then t ⟨i,h⟩
     else if g : i-(K+1) < m then a.ord ⟨i-(K+1),g⟩ else default⟩

theorem envMatch (S : Signature K r m) (i : Fin r) (v : Env) :
    Match (env (v.ord ∘ keys K) (v.arg (params K m))) v (fun s x => (S.body i).free s x) := by
  constructor
  · intro j h
    have l : j < m := S.closed i _ _ h
    simp [env,Val.arg,params,l]
  · intro j h
    have l : j < m := S.closed i _ _ h
    simp [env,Val.arg,params,l]
  · intro j h
    have l : j < K+1+m := S.closed i _ _ h
    by_cases b : j < K+1
    · simp only [env, keys, dif_pos b,comp_apply]
    · have d : j-(K+1) < m := by omega
      simp only [env,Val.arg,params,dif_neg b,dif_pos d,comp_apply,Nat.add_sub_of_le (not_lt.mp b)]

def row (S : Signature K r m) (s : Stage K r) (past : ∀ z, prior z s → A m → Prop) (a : A m) :=
  legal s.2 ∧ (frame (restrict s past)).holds (env s.2 a) (S.body s.1)

def table (S : Signature K r m) : Table K r m := wf.fix (C := fun _ => A m → Prop) (row S)

theorem recurs (S : Signature K r m) (i : Fin r) (v : Env) :
    (frame (table S)).holds v (F.recursion i (S.body i)) := by
  rw [F.recursion,F.holds_iff,F.holds_both,guard _ _ _ _ (S.clean i) (S.earlier i)]
  change table S (i,v.ord ∘ keys K) (v.arg (params K m)) ↔ _
  unfold table
  rw [WellFounded.fix_eq]
  exact and_congr Iff.rfl (Match.holds _ _ (envMatch S i v))

theorem law (T : Table K r m) {p : F K r m} (h : Law p) (v : Env) : (frame T).holds v p := by
  cases h with
  | nrefl | orefl => rfl
  | nsym | osym => exact Eq.symm
  | ntrans | otrans => exact Eq.trans
  | test | mem | below =>
    simp only [Frame.holds,Frame.atom,F.holds_iff,frame]
    intros; simp_all
  | irrefl => exact lt_irrefl _
  | trans => exact lt_trans
  | trichotomy x y =>
    rw [F.either_real,F.either_real]; exact lt_trichotomy (v.ord x) (v.ord y)
  | later x y h =>
    obtain ⟨a,l⟩ := bound (fun _ => v.ord x)
    rw [F.ex_ord]
    exact ⟨a,by simpa only [Frame.holds,Frame.atom,frame,update_self,update_of_ne h] using l 0⟩
  | calls j u w a b er =>
    simp only [F.congrCall,Frame.holds,F.bundle_real,Frame.atom,frame,F.holds_iff]
    intro hk hn ho
    have ek : v.ord ∘ u = v.ord ∘ w := funext hk
    have en : v.num ∘ a.num = v.num ∘ b.num := funext hn
    have eo : v.ord ∘ a.ord = v.ord ∘ b.ord := funext ho
    simp only [Val.arg,ek,en,er,eo]

theorem ordInd (T : Table K r m) (v : Env) (x y : Nat) (p : F K r m)
    (ne : x ≠ y) (fresh : ¬p.free .ord y) : (frame T).holds v (F.induction x y p) := by
  have erase (a b : O) :
      (frame T).holds {v with ord := update (update v.ord y a) x b} p ↔
      (frame T).holds {v with ord := update v.ord x b} p := by
    rw [update_comm ne.symm]
    exact F.fresh_ord _ {v with ord := update v.ord x b} a fresh
  simp only [F.induction,Frame.holds,Frame.atom,frame,update_self,update_of_ne ne.symm]
  intro h a
  have w : WellFounded ((· < ·) : O → O → Prop) := wellFounded_lt
  induction a using w.induction with
  | h a ih => exact (erase a a).mp (h a (fun b l => (erase a b).mpr (ih b l)) a rfl)

theorem bounded (T : Table K r m) (v : Env) (n x y : Nat) (p : F K r m)
    (ne : x ≠ y) (fresh : ¬p.free .ord y) : (frame T).holds v (F.bound n x y p) := by
  simp only [F.bound,Frame.holds,F.ex_ord,F.holds_both,Frame.atom,frame,update_self,
    update_of_ne ne.symm]
  intro h
  choose f hf using h
  obtain ⟨a,la⟩ := bound f
  refine ⟨a, fun b => ⟨f b,la b,?_⟩⟩
  rw [update_comm ne.symm]
  exact (F.fresh_ord _ {v with num := update v.num n b,ord := update v.ord x (f b)} a fresh).mpr
    (hf b)

theorem good (S : Signature K r m) : Good (frame (table S)) S := by
  refine ⟨?_,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  intro p hp v
  cases hp with
  | law h => exact law _ h v
  | arithmetic h =>
    rw [Frame.numbers _ (fun _ _ => Iff.rfl),Formula.forget_real _ h.1 _ _ (fun _ => False)]
    exact h.2 _
  | natInd =>
    rw [Frame.numbers _ (fun _ _ => Iff.rfl),real_inductionOn]
    change Induct _ (standard lessIndex)
    rw [standard_less]
    exact fun _ _ h n => Nat.strong_induction_on n h
  | comprehension x X p f =>
    let B := frame (table S)
    let a := fun b => B.holds {v with num := update v.num x b} p
    rw [F.compre,F.ex_set]
    refine ⟨a,fun b => (F.holds_iff _ _ _ _).mpr ?_⟩
    simp only [Frame.holds,Frame.atom,update_self]
    exact (F.fresh_set B {v with num := update v.num x b} a f).symm
  | ordInd x y p ne h => exact ordInd _ v x y p ne h
  | bounded n x y p ne h => exact bounded _ v n x y p ne h
  | recurs i => exact recurs _ i v

/-- Plug the full standard frame into the upstream interpretation. -/
theorem placement (i : Nat) : ∃ (U : Type) (V : Nat → U → U → Prop) (M : Thin.Model true i V),
    Nonempty (Thin.RankTransfer.Placement M.toHeadData standard (fun _ => True)) := by
  obtain ⟨f,h⟩ := Script.interpret (Thin.HeadClock.NameEval.Schedule.elementary i)
    (Thin.HeadClock.NameEval.Schedule.promotes i)
  let B := frame (table (Script.laws f))
  obtain ⟨U,V,M,p⟩ := h B (good _)
  have eq : B.sets = fun _ => True := funext fun P => propext
    ⟨fun _ => trivial,fun _ => ⟨P,rfl⟩⟩
  rw [eq] at p
  exact ⟨U,V,M,p⟩

end
end R5WCode.Standard
