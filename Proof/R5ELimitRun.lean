import R5ELimitRead

/-! 在 ε 层递归图中加入可反读的极限步。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Layers.ELimit.Global
open Eps
open Beyond
open R5Series.Figure.Gate.Fall (four raise)
open Higher (Act Hit raised small sizes smaller)
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data tierB)
open R5Global.Power (tag Can)
open R5Global.Exponents
open R5Global.Exponents.Tier (massY massB size_move size_cap size_put)
open BTBMS (Forest)
open R5Series.Figure.Gate (Short Roof pack)
open R5Series.Figure.Gate.Zero (Form)
variable (g : Translation) {p q : Data} {n : ℕ}

def iter (n : ℕ) := Nat.rec (motive:=fun _ => Translation) (Layers.start g)
  (fun _ t => (Layers.start g).merge ((Closure.atoms t).limit.merge
    ((Exponents.step t).merge ((Tier.step t).merge ((Jump.step t).merge ((Higher.step t).merge ((Eps.step t).merge ((Beyond.step t).merge (ELimit.step t))))))))) n

inductive Range : Data → Prop
  | start {p : Data} : (Layers.start g).toOrdinary p.1 = some p.2 → Range p
  | cap {p : Data} : Range p → Atom p.1 → Range (R5Global.cap p)
  | put {p q : Data} : Range p → Range q → Exponents.Fits p.1 q.1 → Range (Exponents.put p q)
  | move {p : Data} : Range p → Can p.1 → Range (Tier.move p)
  | jump {K : ℕ} {q : Data} : Range q → Jump.Fits K q.1 → Range (Jump.add K q)
  | form {K : ℕ} {p : Data} : Form K p → Range (send K p)
  | plus {K : ℕ} {p q : Data} : Short K p → Short K q → R5Series.Figure.Gate.Zero.Fits p q →
      Range (send K p) → Range (send K q) → Range (send K (R5Series.Figure.Gate.Zero.add p q))
  | plug {K j r : ℕ} {p q : Data} : Roof K j r p → Short K q → q.2 < p.2 → Range (send K q) →
      Range (send K (pack j r p q))
  | sum {K : ℕ} {p q : Data} : Inner K p → Inner K q → R5Series.Figure.Gate.Zero.Fits p q →
      Range (Beyond.up K p) → Range (Beyond.up K q) → Range (Beyond.up K (R5Series.Figure.Gate.Zero.add p q))
  | mul {K : ℕ} {p : Data} : Inner K p → R5Series.Figure.Gate.Zero.Clean p.1 → Range (Beyond.up K p) → Range (Beyond.up K (times p))

  | rise {K : ℕ} {p : Data} : Inner K p → Deep p.1 → (four p).2 < Jump.front K → Range (Beyond.up K p) →
      Range (Beyond.up K (four p))
  | join {K : ℕ} {p q : Data} : Inner K p → Inner K q → Eps.Fits p q → Range (Beyond.up K p) →
      Range (Beyond.up K q) → Range (Beyond.up K (raise p q))

  | peak {K : ℕ} {p : Data} : Inner K p → LastY p.1 → p.2 < (stamp K).2 → Range (Beyond.up K p) →
      Range (Beyond.up K (ELimit.peak p))

theorem apply_act {K : ℕ} (a : Act K (Range g) p) : Range g (send K p) := by
  cases a with
  | form d => exact .form d
  | plus a b c d e => exact .plus a b c d e
  | plug a b c d => exact .plug a b c d

theorem next : (iter g (n+1)).toOrdinary p.1 = some p.2 ↔ (Layers.start g).toOrdinary p.1 = some p.2 ∨
    Last (Closure.atoms (iter g n)).toTranslation 2 [(0,.empty)] p ∨
      Exponents.Step (iter g n) p ∨ Tier.Step (iter g n) p ∨ Jump.Step (iter g n) p ∨
      (∃ K q, p = send K q ∧ Act K (Hit (iter g n)) q) ∨
      (Rise (Hit (iter g n)) p ∨ Join (Hit (iter g n)) p) ∨ (Joint (Hit (iter g n)) p ∨ Times (Hit (iter g n)) p) ∨ Action (Hit (iter g n)) p := by
  rw [show iter g (n+1) = (Layers.start g).merge ((Closure.atoms (iter g n)).limit.merge
    ((Exponents.step (iter g n)).merge ((Tier.step (iter g n)).merge ((Jump.step (iter g n)).merge ((Higher.step (iter g n)).merge ((Eps.step (iter g n)).merge ((Beyond.step (iter g n)).merge (ELimit.step (iter g n))))))))) from rfl,
    Translation.merge_iff,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff]
  exact or_congr_right (or_congr (endY_iff _ _ _ _ _) (or_congr (Exponents.fwd _) (or_congr (Tier.fwd _) (or_congr (Jump.fwd _) (or_congr (Higher.action _) (or_congr (Eps.action _) (or_congr (Beyond.action _) (ELimit.fwd _))))))))

theorem accepts (h : (iter g n).toOrdinary p.1 = some p.2) : Range g p := by
  induction n generalizing p with
  | zero => exact .start h
  | succ n ih =>
    rcases (next g).mp h with b|⟨a,rfl,e⟩|⟨a,b,rfl,w,e,f⟩|⟨a,rfl,w,e⟩|⟨_,a,rfl,w,e⟩|⟨k,q,rfl,d⟩|(⟨_,_,a,d,l,h0,rfl⟩|⟨_,_,_,a,b,c,e,f,rfl⟩)|(⟨_,_,_,a,b,c,e,f,rfl⟩|⟨_,_,a,c,e,rfl⟩)|⟨_,_,a,d,l,h0,rfl⟩
    · exact .start b
    · obtain ⟨q,b⟩ := (Closure.atom_graph _).mp e
      exact .cap (ih b) q
    · exact .put (ih e) (ih f) w
    · exact .move (ih e) w
    · exact .jump (ih e) w
    · exact apply_act g (d.map fun q h _ _ => ih h)
    · exact .rise a d l (ih h0)
    · exact .join a b c (ih e) (ih f)
    · exact .sum a b c (ih e) (ih f)
    · exact .mul a c (ih e)
    exact .peak a d l (ih h0)

theorem rank (h : Range g p) : EqualRank p.1 p.2 := by
  induction h with
  | start e => exact (Layers.start g).sound e
  | cap _ a ih => exact cap_rank (head_iff.mpr ⟨ih,a⟩)
  | put _ _ l a b => exact (Exponents.sound a b l).1
  | move _ w a => exact (Tier.sound a w).1
  | jump _ w a => exact (Jump.sound a w).1
  | form a => exact (Higher.raised a.short).1
  | plus a b l _ _ _ _ => exact (Higher.raised (R5Series.Figure.Gate.Zero.sum a b l)).1
  | plug a b l _ _ => exact (Higher.raised (small a b l)).1
  | sum a b c _ _ _ _ => exact (lift_up (inner_add a b c)).1
  | mul a c _ _ => exact (lift_up (times_inner a c)).1

  | rise a d l _ _ => exact (lift_up (higher a d l)).1
  | join a b d _ _ _ _ => exact (lift_up (raised_inner a b d)).1

  | peak a d l _ _ => exact (lift_up (ELimit.valid a d l)).1

theorem finish {K : ℕ} (a : Act K (Hit (iter g n)) p) :
    (iter g (n+1)).toOrdinary (send K p).1 = some (send K p).2 :=
  (next g (p:=send K p)).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,a⟩))))))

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
    | succ n => exact (next g).mpr (.inr (.inr (.inr (.inl ⟨_,rfl,c,ih (by omega)⟩))))
  | @jump k a l c ih =>
    obtain ⟨u,v⟩ := Jump.size (rank g l) c
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr (.inr (.inr (.inl ⟨k,_,rfl,c,ih (by omega)⟩)))))
  | @form k a b =>
    have ⟨u,v⟩ := Higher.sizes b.short
    cases n with
    | zero => omega
    | succ n => exact finish g (.form b)
  | @plus k a b d e f _ _ ia ib =>
    obtain ⟨_,_,i,j,x,y⟩ := R5Series.Figure.Gate.Zero.sizes d e
    have z := R5Series.Figure.Gate.Zero.sum d e f
    obtain ⟨t,u⟩ := Higher.smaller d z i x
    obtain ⟨v,l⟩ := Higher.smaller e z j y
    cases n with
    | zero => omega
    | succ n => exact finish g (.plus d e f (ia (by omega)) (ib (by omega)))
  | @plug k j r a b d e f _ ih =>
    obtain ⟨i,x⟩ := R5Series.Figure.Gate.Zero.sync e.1 d f
    have z := d.wide
    obtain ⟨u,v⟩ := Higher.smaller e (small d e f) (by omega) (by omega)
    cases n with
    | zero => omega
    | succ n => exact finish g (.plug d e f (ih (by omega)))
  | @sum k a b d e f _ _ ia ib =>
    obtain ⟨i,j,x,y⟩ := Beyond.plus_size d e f
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inl (.inl ⟨_,_,_,d,e,f,ia (by omega),ib (by omega),rfl⟩)))))))))
  | @mul k a d c _ ih =>
    obtain ⟨i,j⟩ := times_size d c
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inl (.inr ⟨_,_,d,c,ih (by omega),rfl⟩)))))))))
  | rise a d l _ ih =>
    obtain ⟨i,j⟩ := rise_size a d l
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (.inl ⟨_,_,a,d,l,ih (by omega),rfl⟩))))))))
  | join a b d _ _ ia ib =>
    obtain ⟨i,j,x,y⟩ := Eps.smaller a b d.1 ((Eps.bound a b d.1).mp d.2)
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inl (.inr ⟨_,_,_,a,b,d,ia (by omega),ib (by omega),rfl⟩))))))))

  | peak a d l _ ih =>
    obtain ⟨i,j⟩ := ELimit.size a d l
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inr (.inr (.inr (.inr (.inr (.inr
        (.inr (.inr ⟨_,_,a,d,l,ih (by omega),rfl⟩))))))))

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
  .start ((Translation.merge_iff _ _ _ _).mpr (.inr (seedY.mpr ⟨_,rfl⟩)))

def sums := run Beyond.source

end R5Global.Layers.ELimit.Global
