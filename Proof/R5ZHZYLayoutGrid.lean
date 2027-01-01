import R5ZHZYScanActual
import R5ZHZYTrace
/-! 读取外层有限积图。末尾只用外层配对和并添有限多个后继。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYLayout
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R5WRegister
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {Γ : Set (X → U)}

abbrev Pos (H : HeadData V) (n : ℕ) := Lex (Fin n × O H)

structure Grid (H : HeadData V) (n : ℕ) where
  limit : U
  ord : Head.Ord V limit
  atPos : Pos H n → U
  inside : ∀ p, Mem V (atPos p) limit
  lt : ∀ p q, Mem V (atPos p) (atPos q) ↔ p < q
  test : ∀ {Y : Type} {Δ : Set (Y → U)} (i : Fin n) (x : Y → O H) (y : Y → U),
    Term Δ (fun z => mark (x z)) → Term Δ y →
    Def V Δ (fun z => atPos (toLex (i,x z)) = y z)

theorem grid (gl : Bare.Global H n) : Nonempty (Grid H n) := by
  obtain ⟨N,c,_,_,hn,t,_⟩ := gl
  obtain ⟨A⟩ := PacketTower.chart t
  let name := fun i : Fin n => (Check.in_omega H i.val).choose
  have named (i : Fin n) : Check.NatAt V i.val (name i) := (Check.in_omega H i.val).choose_spec.1
  have lt {i j : Fin n} (l : i < j) : Mem V (name i) (name j) := num_mem H (named i) (named j) l
  have total (p : Pos H n) := A.total (name (ofLex p).1) (mark (ofLex p).2)
    ⟨num_mem H (named _) hn (ofLex p).1.isLt,(ofLex p).2.property⟩
  choose f row using total
  have below (p) := (A.clean.typed (row p)).2
  have inc {p q : Pos H n} (l : p < q) : Mem V (f p) (f q) := by
    apply (A.cmp _ _ _ (row p) _ _ _ (row q)).2.mpr
    exact (Prod.Lex.lt_iff.mp l).imp lt fun w => ⟨congrArg name w.1,w.2⟩
  refine ⟨⟨c,A.ord,f,below,fun p q => ⟨fun h => ?_,inc⟩,?_⟩⟩
  · rcases lt_trichotomy p q with l|rfl|l
    · exact l
    · exact (irreflexive H _ h).elim
    exact (irreflexive H _ (A.ord.2 _ (below p) _ (inc l) _ h)).elim
  intro Y Δ i x y a b
  refine (PacketTower.row H A.graph (Term.const (name i)) a b).congr fun z => ?_
  have r := row (toLex (i,x z))
  exact ⟨fun v => (A.cmp _ _ _ r _ _ _ v).1.mpr ⟨rfl,rfl⟩,fun e => e ▸ r⟩

theorem outerSucc (H : HeadData V) (u : U) : ∃ v, Check.Succ V u v := by
  obtain ⟨s,a⟩ := Levels.History.double_exists H u u
  obtain ⟨p,b⟩ := Levels.History.double_exists H u s
  obtain ⟨v,t⟩ := PacketTower.unionSet H p
  refine ⟨v,fun z => (t z).trans ⟨?_,?_⟩⟩
  · rintro ⟨w,m,l⟩
    rcases (b _).mp m with rfl|rfl
    · exact .inl l
    exact .inr (((a _).mp l).elim id id)
  rintro (l|rfl)
  · exact ⟨_,(b _).mpr (.inl rfl),l⟩
  exact ⟨_,(b _).mpr (.inr rfl),(a _).mpr (.inl rfl)⟩

namespace Grid
variable (G : Grid H n)

def tail : ℕ → U := Nat.rec G.limit (fun _ x => (outerSucc H x).choose)

theorem step (i : ℕ) : Check.Succ V (G.tail i) (G.tail (i+1)) := (outerSucc H _).choose_spec

theorem ordinal (i : ℕ) : Head.Ord V (G.tail i) := by
  induction i with
  | zero => exact G.ord
  | succ i ih => exact ord_succ ih (G.step i)

theorem above (p) (i : ℕ) : Mem V (G.atPos p) (G.tail i) := by
  induction i with
  | zero => exact G.inside _
  | succ i ih => exact (G.step i _).mpr (.inl ih)

theorem later {i j : ℕ} (l : i < j) : Mem V (G.tail i) (G.tail j) := by
  induction j,l using Nat.le_induction with
  | base => exact (G.step i _).mpr (.inr rfl)
  | succ j _ ih => exact (G.step j _).mpr (.inl ih)

theorem read (i : Fin n) {x : X → O H} {y : X → U} (a : Eval V Γ mark x) (b : Term Γ y) :
    Def V Γ (fun z => G.atPos (toLex (i,x z)) = y z) :=
  a.bind (bounded H) (S := fun z => G.atPos (toLex (i,z.2)) = y z.1)
    (G.test i Prod.snd _ (Term.snd _ _) (b.fst _))
end Grid
end
end R5ZHZYLayout
