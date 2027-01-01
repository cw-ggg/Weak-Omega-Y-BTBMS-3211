import R5ZTowerMixedLow
/-! 低段、种子及 (1,4) 的全部弱基本列支可以在同一棵正规式中任意出现。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace R5ZTowerMixed
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open Heads (Backward)
open LiftRun.Tower (output)
open LiftRun.Line (Supported LowOrSeedY LowOrSeedB)
open R5ZYLiftPosition (b)
open R5TriProbe (L)
open R5ZSupportBT (Native)

variable {g g' : Backward} {P P' : Word → Prop} {Q Q' : Forest → Prop}

theorem Leaves.union (h : Leaves g P Q) (k : Leaves g P' Q') :
    Leaves g (fun x => P x ∨ P' x) (fun y => Q y ∨ Q' y) where
  left x p u := by
    rcases u with i|i
    · obtain ⟨y,j,l⟩ := h.left x p i;exact ⟨y,j,.inl l⟩
    obtain ⟨y,j,l⟩ := k.left x p i;exact ⟨y,j,.inr l⟩
  right y q u := by
    rcases u with i|i
    · obtain ⟨x,j,l⟩ := h.right y q i;exact ⟨x,j,.inl l⟩
    obtain ⟨x,j,l⟩ := k.right y q i;exact ⟨x,j,.inr l⟩

theorem Leaves.extend (h : Leaves g P Q) (k : ∀ y, Native y → ∀ x, g y = some x → g' y = some x) :
    Leaves g' P Q := by
  have move {x y} (v : PairAt g x y) : PairAt g' x y := by
    refine ⟨k y ?_ x v.1,v.2⟩
    obtain ⟨_,t,_,rfl,_⟩ := v.2
    exact ⟨t,rfl⟩
  constructor
  · intro x p u
    obtain ⟨y,j,l⟩ := h.left x p u;exact ⟨y,move j,l⟩
  intro y q u
  obtain ⟨x,j,l⟩ := h.right y q u;exact ⟨x,move j,l⟩

theorem family {s : ℕ → Word} {t : ℕ → Forest} (h : ∀ i, PairAt g (s i) (t i)) :
    Leaves g (fun x => ∃ i, x = s i) (fun y => ∃ i, y = t i) where
  left := by rintro _ _ ⟨i,rfl⟩;exact ⟨_,h i,i,rfl⟩
  right := by rintro _ _ ⟨i,rfl⟩;exact ⟨_,h i,i,rfl⟩

def SeedY (x : Word) := ∃ k : ℕ, x = [1,k+3]
def SeedB (y : Forest) := ∃ k, y = L k
def ChildY (x : Word) := ∃ i, x = b i
def ChildB (y : Forest) := ∃ i, y = output i

def MixedY (x : Word) := LowOrSeedY x ∨ ChildY x
def MixedB (y : Forest) := LowOrSeedB y ∨ ChildB y
abbrev AllowedY := Supported Codec.words MixedY
abbrev AllowedB := Supported Codec.forests MixedB
abbrev HighY := Supported Codec.words (fun x => SeedY x ∨ ChildY x)
abbrev HighB := Supported Codec.forests (fun y => SeedB y ∨ ChildB y)

theorem seeds (n : ℕ) : Leaves (LiftRun.Tower.toWeak (n+1)) SeedY SeedB :=
  family (s:=fun k => [1,k+3]) (t:=L) (fun k => (LiftRun.Tower.seed n k).2)

theorem children (n : ℕ) : Leaves (LiftRun.Tower.toWeak (n+1)) ChildY ChildB :=
  family (s:=b) (t:=output) (fun i => ⟨(LiftRun.Tower.all n i).2,LiftRun.Tower.equal_all i⟩)

theorem mixed (n : ℕ) : Leaves (LiftRun.Tower.toWeak (n+2)) MixedY MixedB :=
  ((low n).union (seeds (n+1))).union (children (n+1))

theorem zero_leaves : leaves (Codec.words.read (b 0)).term = [] ∧
    leaves (Codec.forests.read (output 0)).term = [] := by
  rw [R5ZYLiftPosition.small.2.1]
  exact ⟨rfl,rfl⟩

theorem zero_not_fixed : ¬ Fixed Y (b 0) ∧ ¬ Fixed B (output 0) := by
  constructor
  · intro p
    have h := zero_leaves.1
    rw [R5ZFullPairRank.atom Codec.words_ok p] at h
    exact List.cons_ne_nil _ _ h
  intro p
  have h := zero_leaves.2
  rw [R5ZFullPairRank.atom Codec.forests_ok p] at h
  exact List.cons_ne_nil _ _ h

theorem fixed_succ (n : ℕ) : Fixed Y (b (n+1)) ∧ Fixed B (output (n+1)) := by
  have p : Fixed Y (b (n+1)) := by
    cases n with
    | zero => rw [R5ZYLiftPosition.small.2.2.2];exact R5ZStableSeeds.fixedY 0
    | succ k =>
      obtain ⟨_,i,_⟩ := R5ZFullPairRank.diagonal k
      exact i.fixed
  exact ⟨p,by rw [Fixed,←scores (LiftRun.Tower.equal_all _)];exact p⟩

theorem supported_atom {α : Type} {C : Codec α} {N : Names α} {P : α → Prop} {x : α}
    (a : C.Correct N) (p : Fixed N x) (h : P x) : Supported C P x := by
  rw [Supported,R5ZFullPairRank.atom a p]
  exact List.forall_mem_singleton.mpr h

theorem high_children (i : ℕ) : HighY (b i) ∧ HighB (output i) := by
  cases i with
  | zero =>
    unfold HighY HighB Supported
    rw [zero_leaves.1,zero_leaves.2];simp
  | succ n =>
    exact ⟨supported_atom Codec.words_ok (fixed_succ n).1 (.inr ⟨_,rfl⟩),
      supported_atom Codec.forests_ok (fixed_succ n).2 (.inr ⟨_,rfl⟩)⟩

theorem high_seeds (k : ℕ) : HighY [1,k+3] ∧ HighB (L k) :=
  ⟨supported_atom Codec.words_ok (R5ZStableSeeds.fixedY k) (.inl ⟨_,rfl⟩),
    supported_atom Codec.forests_ok (R5ZStableSeeds.fixedB k) (.inl ⟨_,rfl⟩)⟩

theorem highY {x : Word} (h : HighY x) : AllowedY x :=
  fun z i => (h z i).imp Or.inr id

theorem highB {y : Forest} (h : HighB y) : AllowedB y :=
  fun z i => (h z i).imp Or.inr id
end R5ZTowerMixed
