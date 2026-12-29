import R5HighUpCheck
import R5HighAuxStore

/-! 同一旧部中命名全部程序，保留数域、旧降列与旧表可读性。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighUp
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Aux
open Thin Reduct RankTransfer HeadClock SetTree.Build.Relative
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old (Tables Oracle signature Solves Stored result solution)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop}

/-- 程序扩张只改正偶数关系符号，成员与旧部标记不变。 -/
def named (H : HeadData V) : HeadData (TestExtension.extend H) where
  base _ b := (TestExtension.valid (TestExtension.agrees H) (TestExtension.basic b)).mp (H.base _ b)
  carrier := H.carrier
  height := H.height
  omega := H.omega
  nameA := H.nameA
  nameHeight := H.nameHeight
  nameOmega := H.nameOmega
  old := H.old
  trans := H.trans
  least := H.least
  numbers := H.numbers
  shared := H.shared
  ordinals := H.ordinals
  model := iso_head (V:=part V) (T:=part (TestExtension.extend H))
    (Equiv.refl _) (fun _ _ => Iff.rfl) H.model

theorem tests (H : HeadData V) : Eliminate.relation (named H) = Eliminate.relation H := by
  funext t x y
  exact propext (TestExtension.binary (V:=part (TestExtension.extend H)) (W:=part V)
    (BareRun.formula t) rfl (NatPlus.wObj (V:=V) H) (OldInduction.old (V:=V) H x) (OldInduction.old (V:=V) H y))

variable {K n : ℕ} {N R O : Type} [Nonempty N] [Nonempty R] [Nonempty O] [LinearOrder O]
  {C : Frame K (n+7) 2 N R O} {P : Tables K (n+6)}

def namedBase (B : Base) : Base := ⟨_,_,named B.H⟩

theorem graph_named (B : Base) {k n : ℕ} (z : Obj B) (h : oldGraph B k n z) :
    oldGraph (namedBase B) k n z := by
  refine ⟨h.1,?_⟩
  unfold namedBase
  dsimp only
  rw [tests]
  exact h.2

structure Ready (B : Base) : Prop where
  names : BareRun.Named B.H
  vl : Constructible Truth.checks (part B.V)
  ac : Graph.Choice (part B.V)
  hc : Graph.HC (part B.V)
  no : ¬∃ f, Graph.Surj B.V f B.H.omega B.H.height

theorem ready (g : Good C (signature P)) {D : SetTree.Arithmetic C.test C.sets} (h : Tall D) :
    Ready (namedBase (baseOf g D)) := by
  let B := baseOf g D
  let E := namedBase B
  obtain ⟨vl,ac,hc,no,_⟩ := oldFacts g h
  let e : Obj B ≃ Obj E := Equiv.refl _
  have m : ∀ x y, Mem (part B.V) x y ↔ Mem (part E.V) (e x) (e y) := fun _ _ => Iff.rfl
  exact ⟨TestExtension.extension_named B.H E.H,iso_vl e m (NatPlus.wObj B.H) vl,
    iso_ac e m (NatPlus.wObj B.H) ac,iso_hc e m hc (fun _ t => t),no⟩

/-- 扩张后的时钟和绑定均直接在新头上重新求值，故无需假设选取函数外延。 -/
theorem namedPack (g : Good C (signature P)) {D : SetTree.Arithmetic C.test C.sets} (h : Tall D) :
    let B := namedBase (baseOf g D)
    ∃ T : Obj B → Oracle K (n+6) B, Stored B T ∧ ∀ z, Solves P z (T z) := by
  intro B
  let L := oldClass g D
  let G : Copy B.H C D := (L.inside g).move (G:=B.H) (Equiv.refl _) (fun _ _ => Iff.rfl) rfl
  let d := Classical.arbitrary O
  refine ⟨_,?_,solution (P:=P) (B:=B) g G d (oldRange g h)⟩
  intro i
  obtain ⟨y,f⟩ := R5HighAux.row_class (A:=D) g (R5HighAux.Old.firstRow P) d i
  have im (z : Obj B) : z.val = Sum.inl (G.j z) := by
    exact congrArg Subtype.val ((L.copy _).apply_symm_apply z).symm
  refine ⟨y,fun t x z => ?_⟩
  rw [im,R5HighAux.Old.address,R5HighAux.Old.image (B:=B) G,G.pair (NameCode.pair_spec _ _ _)]
  exact f (G.j ∘ R5HighAux.Old.sums B t) (G.j x) (G.j z)

/-- 每一个终词都通过已核验的任一固定数值测试。 -/
def Checks (B : Base) (k n : ℕ) :=
  ∀ t, checked k n t → ∀ x, terminal k n (Eliminate.relation B.H) x → Eliminate.relation B.H t x x

/-- 从严格号失败，一次取齐旧部、共同参数和外层可读的解。无须假定外层全为旧实数。 -/
theorem namedExecution (P : Tables K (n+6))
    (fail : ¬ R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60))) :
    ∃ B : Base, Ready B ∧ Checks B (K+1) n ∧ (∃ z, oldGraph B (K+1) n z) ∧
      ∃ T : Obj B → Oracle K (n+6) B, Stored B T ∧ ∀ z, Solves P z (T z) := by
  obtain ⟨N,R,O,u,v,w,l,C,g,D,h,z,d,_⟩ := execution P fail
  letI := u
  letI := v
  letI := w
  letI := l
  refine ⟨_,ready g h,?_,⟨z,graph_named _ _ d⟩,namedPack g h⟩
  intro t a
  unfold namedBase
  dsimp only
  rw [tests]
  exact transferTest g (((oldClass g D).inside g).placement g) a

end
end R5HighUp
