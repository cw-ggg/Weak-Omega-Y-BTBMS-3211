import R5PowersRead
/-! 同层拼接的双侧长度递归。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Global.Layers.Powers
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal OneY.PairPTO
open scoped Ordinal
open Beyond (Inner up strip Check)
variable {K : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {o v : Ordinal.{0}}
open Higher (Hit)
variable {n : ℕ} (g : Translation)

def step := (project .one g).merge ((project .eight g).merge ((project .nine g).merge (Beyond.sum g)))

theorem action : Hit (step g) p ↔ (∃ i, Project i (Hit g) p) ∨ Beyond.Joint (Hit g) p := by
  rw [Hit,step,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff]
  change readY .one g _ = _ ∨ readY .eight g _ = _ ∨ readY .nine g _ = _ ∨ Beyond.plusY g _ = _ ↔ _
  rw [readY_iff,readY_iff,readY_iff,Beyond.plusY_iff]
  constructor
  · rintro (h|h|h|h)
    · exact .inl ⟨.one,h⟩
    · exact .inl ⟨.eight,h⟩
    · exact .inl ⟨.nine,h⟩
    exact .inr h
  rintro (⟨i,h⟩|h)
  · cases i
    · exact .inl h
    · exact .inr (.inl h)
    exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr h))

def iter (n : ℕ) := Nat.rec (motive:=fun _ => Translation) g (fun _ t => (step t).merge g) n

inductive Range : Data → Prop
  | base {p : Data} : Hit g p → Range p
  | power {K : ℕ} (i : Key) {q : Data} : Inner K q → q.2 < (four (key i K)).2 → Range (Beyond.up K q) →
      Range (Beyond.up K (raise (key i K) q))
  | sum {K : ℕ} {p q : Data} : Inner K p → Inner K q → Figure.Gate.Zero.Fits p q →
      Range (Beyond.up K p) → Range (Beyond.up K q) → Range (Beyond.up K (Figure.Gate.Zero.add p q))

theorem next : Hit (iter g (n+1)) p ↔ ((∃ i, Project i (Hit (iter g n)) p) ∨
    Beyond.Joint (Hit (iter g n)) p) ∨ Hit g p :=
  (Translation.merge_iff _ _ _ _).trans (or_congr (action _) Iff.rfl)

theorem accepts (h : Hit (iter g n) p) : Range g p := by
  induction n generalizing p with
  | zero => exact .base h
  | succ n ih =>
    rcases (next g).mp h with (⟨i,k,q,d,l,e,rfl⟩|⟨_,_,_,a,b,c,u,v,rfl⟩)|h
    · exact .power i d l (ih e)
    · exact .sum a b c (ih u) (ih v)
    exact .base h

theorem complete (h : Range g p) (w : massY p.1 ≤ n ∨ massB p.2 ≤ n) : Hit (iter g n) p := by
  induction h generalizing n with
  | base e =>
    cases n with
    | zero => exact e
    | succ => exact (next g).mpr (.inr e)
  | @power k i q a l _ ih =>
    obtain ⟨u,v⟩ := smaller (cert i k) a l
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inl (.inl ⟨_,_,_,a,l,ih (by omega),rfl⟩))
  | sum a b c _ _ ia ib =>
    obtain ⟨i,j,u,v⟩ := Beyond.plus_size a b c
    cases n with
    | zero => omega
    | succ n => exact (next g).mpr (.inl (.inr ⟨_,_,_,a,b,c,ia (by omega),ib (by omega),rfl⟩))

def run : Translation where
  toOrdinary s := (iter g (massY s)).toOrdinary s
  toWeak x := (iter g (massB x)).toWeak x
  inverse s x := by
    rw [← (iter g (massB x)).inverse]
    exact ⟨fun e => complete g (p:=(s,x)) (accepts g (p:=(s,x)) (n:=massY s) e) (.inr le_rfl),
      fun e => complete g (p:=(s,x)) (accepts g (p:=(s,x)) (n:=massB x) e) (.inl le_rfl)⟩
  sound := by intro s x e;exact (iter g (massY s)).sound e

theorem graph : Hit (run g) p ↔ Range g p :=
  ⟨accepts g (n:=massY p.1),fun h => complete g (n:=massY p.1) h (.inl le_rfl)⟩

theorem pair (a : Range g p) : Higher.Success (run g) p := by
  have h := (graph g).mpr a
  exact ⟨h,((run g).inverse _ _).mp h,(run g).sound h⟩

def source := Beyond.powers Beyond.source

def sums := run source

end R5Global.Layers.Powers
