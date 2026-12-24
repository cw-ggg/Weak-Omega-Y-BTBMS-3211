import R5WRenderBase
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges R5WKeys Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B] [LinearOrder K]

inductive Page (V : ℕ → U → U → Prop) where
  | cut (k : Num V)
  | node (a : Num V)

abbrev Place (V : ℕ → U → U → Prop) := Old V × Page V
abbrev title (a : Num V) := get R a R.zero
abbrev atCell (a i : Num V) := get R (title R a) i
abbrev gap (t i : Num V) := R5WHistory.diff R (R.pair i t)
abbrev originAt (H : HeadData V) (x : Old V) := phys R (address R H x)

variable (d : TextOrder R H A)

def existsAt (H : HeadData V) (z : Place V) (i : Num V) : Prop := match z.2 with
  | .cut k => R5WInternal.add R k i < lengthAt R H z.1
  | .node a => i < len R (title R a)

def distance (H : HeadData V) (z : Place V) (i : Num V) := match z.2 with
  | .cut _ => R.zero
  | .node a => gap R (originAt R H z.1) (R.left (atCell R a i))

def colour (H : HeadData V) (z : Place V) (i : Num V) := match z.2 with
  | .cut k => parent R H z.1 (R5WInternal.add R k i)
  | .node a => ink R H z.1 (R.left (atCell R a i))

def upper (H : HeadData V) (z : Place V) (i : Num V) := match z.2 with
  | .cut k => rise R (address R H z.1) (R5WInternal.add R k i)
  | .node a => expr R (R.right (atCell R a i))

def existsBelow (H : HeadData V) (z : Place V) (i : Num V) : Prop := match z.2 with
  | .cut _ => has R (address R H z.1) i
  | .node a => R.zero < i ∧ i < len R a

def lower (H : HeadData V) (z : Place V) (i : Num V) := match z.2 with
  | .cut _ => sheet R (address R H z.1) i
  | .node a => column R (get R a i)
abbrev Item (H : HeadData V) (A : Type) := WithBot ((Num V ×ₗ O H) ×ₗ A)

def topRow (z : Place V) (i : Num V) : Item H A :=
  if existsAt R H z i then ↑(toLex (toLex (distance R H z i,colour R H z i),d.weight z.1 (upper R H z i))) else ⊥

def lowRow (z : Place V) (i : Num V) : WithBot A :=
  if existsBelow R H z i then ↑(d.weight z.1 (lower R H z i)) else ⊥

variable (names : BareRun.Named H)
include names

theorem fields (z : Place V) :
    Def H {nat} (existsAt R H z) ∧ Calc H {nat} (distance R H z) ∧ Bare.Endpoint.Local.Eval H {nat} mark (colour R H z) ∧
    Calc H {nat} (upper R H z) ∧ Def H {nat} (existsBelow R H z) ∧ Calc H {nat} (lower R H z) := by
  have t : Term H {nat} (old ∘ fun _ : Num V => z.1) := Term.const H (.old z.1.property)
  have u : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
  rcases z with ⟨x,k|a⟩
  · have p := sum_test R names (Eval.constant H k) u
    exact ⟨lt_test R names p (Eval.constant H _),Eval.constant H _,parent_test R names t p,
      rise_test R names t p,has_test R names t u,sheet_test R names t u⟩
  have v := get_test R names (Eval.constant H (title R a)) u
  have p := apply_test R names Raw.PR.id.left v
  exact ⟨lt_test R names u (Eval.constant H _),apply_test R names R5WHistory.diff_pr
    (pair_test R names p (Eval.constant H _)),ink_test R names t p,
    apply_test R names (show Raw.PR expr from compute_pr _ _) (apply_test R names Raw.PR.id.right v),
    (lt_test R names (Eval.constant H _) u).and (lt_test R names u (Eval.constant H _)),
    apply_test R names (show Raw.PR column from compute_pr _ _) (get_test R names (Eval.constant H _) u)⟩

theorem tests (z w : Place V) :
    Def H {nat} (fun i => topRow R d z i < topRow R d w i) ∧
    Def H {nat} (fun i => lowRow R d z i < lowRow R d w i) := by
  obtain ⟨a,b,c,e,f,g⟩ := fields R names z
  obtain ⟨l,m,n,p,q,r⟩ := fields R names w
  have u : Term H {nat} (old ∘ fun _ : Num V => z.1) := Term.const H (.old z.1.property)
  have v : Term H {nat} (old ∘ fun _ : Num V => w.1) := Term.const H (.old w.1.property)
  have x := (num_test R names b m).lex ⟨mark_lt c n,mark_lt n c⟩
  have y := x.lex ⟨weight_test R names d u v e p,weight_test R names d v u p e⟩
  exact ⟨(y.pad a l).lt,(PairTest.pad ⟨weight_test R names d u v g r,weight_test R names d v u r g⟩ f q).lt⟩

omit names
structure Scale (K : Type) [LinearOrder K] where
  value : Place V → K
  lt : ∀ z w, value z < value w ↔ Diff (topRow R d z) (topRow R d w) ∨
    topRow R d z = topRow R d w ∧ Diff (lowRow R d z) (lowRow R d w)
  eq : ∀ z w, value z = value w ↔ topRow R d z = topRow R d w ∧ lowRow R d z = lowRow R d w

include names in
theorem scale : ∃ (K : Type) (_ : LinearOrder K), Nonempty (Scale R d K) := by
  obtain ⟨I,l,f,u,v⟩ := realize R names (topRow R d) (fun z w => (tests R d names z w).1)
  obtain ⟨J,o,g,p,q⟩ := realize R names (lowRow R d) (fun z w => (tests R d names z w).2)
  refine ⟨I ×ₗ J,inferInstance,⟨fun z => toLex (f z,g z),?_,?_⟩⟩
  · simp only [Prod.Lex.lt_iff,ofLex_toLex,u,v,p,iff_self,implies_true]
  simp only [toLex.injective.eq_iff,Prod.mk.injEq,v,q,iff_self,implies_true]
end
end R5WRender
