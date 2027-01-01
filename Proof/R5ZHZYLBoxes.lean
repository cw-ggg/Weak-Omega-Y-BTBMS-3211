import R5ZHZYLCollect
/-! 移植 R5WArrivalsLocal、Bind 与 R5WGoodPartGraph 的旧方块测试。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZHZYL
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock R5WDescent R5WRegister R5WChoose R5WArrivals R5WGoodPart
open BoundedDef (up)
open Bare.Endpoint.Local R5WPrices R5WChart R5WChanges
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {k : ℕ} {M : Bare.Ground V} {c : Y → U}
theorem gather (gl : Bare.Global M.toHeadData (k+2)) (names : BareRun.Named M.toHeadData)
    (a : SortCode M.toHeadData c) : Gather V {c} := by
  intro b P p
  obtain ⟨_,r⟩ := a.range
  let Q := fun x z : Old V => ∃ y, c y = x.val ∧ P (y,z)
  have q : BoundedDef.Def V (up {old} old) (fun v => Q v.1 v.2) := by
    have x : BoundedDef.Term {old} (old (V := V)) := .inl rfl
    refine BoundedDef.Def.ex (S := fun w : (Old V × Old V) × Y => c w.2 = w.1.1.val ∧ P (w.2,w.1.2)) ?_ r.2
    refine (BoundedDef.Def.eq (BoundedDef.Term.snd _ _) ((x.fst old).fst c)).and ?_
    apply p.comp (fun w : (Old V × Old V) × Y => (w.2,w.1.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact (BoundedDef.Term.snd _ _).fst _
    obtain rfl : j = c := hj
    exact BoundedDef.Term.snd _ _
  obtain ⟨u,get⟩ := R5ZHZYL.collectOld gl names (P := Q) q b
  refine ⟨u,?_⟩
  rintro y m ⟨z,h⟩
  obtain ⟨w,mw,t,e,l⟩ := get ⟨_,a.head y⟩ (m c rfl) ⟨z,y,rfl,h⟩
  obtain rfl := a.inj e
  exact ⟨_,mw,l⟩

theorem extendGather (a : Gather V Γ) (gl : Bare.Global M.toHeadData (k+2))
    (names : BareRun.Named M.toHeadData) (r : SortCode M.toHeadData c) : Gather V (up Γ c) := by
  intro b P p
  let Q := fun w : X × Old V => ∀ y, Mem V (c y) b.val → (∃ z, P ((w.1,y),z)) →
    ∃ z, Mem (part V) z w.2 ∧ P ((w.1,y),z)
  have q : BoundedDef.Def V (up Γ old) Q := by
    have test : BoundedDef.Def V (up (up (up Γ (old (V := V))) c) old) (fun z => P ((z.1.1.1,z.1.2),z.2)) := by
      apply p.comp (fun z : ((X × Old V) × Y) × Old V => ((z.1.1.1,z.1.2),z.2))
      rintro _ (rfl|⟨⟨_,rfl|⟨j,rfl⟩⟩,rfl⟩)
      · exact BoundedDef.Term.snd _ _
      · exact (BoundedDef.Term.snd _ _).fst _
      exact (((show BoundedDef.Term Γ j.val from .inl j.property).fst old).fst c).fst old
    obtain ⟨_,w⟩ := r.range
    have m := BoundedDef.Def.mem (V := V) (BoundedDef.Term.snd (up Γ (old (V := V))) c) (BoundedDef.Term.const b.val)
    exact (m.imp ((test.ex (BoundedDef.olds M.toHeadData)).imp
      (((BoundedDef.Def.mem (BoundedDef.Term.snd _ _) (((BoundedDef.Term.snd Γ old).fst c).fst old)).and test).ex
        (BoundedDef.olds M.toHeadData)))).all w.2
  obtain ⟨u,get⟩ := a b Q q
  obtain ⟨v,mv⟩ := PairLex.unionSet M.model u
  refine ⟨v,?_⟩
  rintro ⟨x,y⟩ h hit
  have cur : BoundedDef.Def V (up {c} old) (fun z => P ((x,z.1),z.2)) := by
    apply p.comp (fun z : Y × Old V => ((x,z.1),z.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨j,rfl⟩⟩,rfl⟩)
    · exact BoundedDef.Term.snd _ _
    · exact (show BoundedDef.Term {c} c from .inl rfl).fst old
    exact BoundedDef.Term.const (j.val x)
  obtain ⟨s,k⟩ := gather gl names r b _ cur
  obtain ⟨t,mt,l⟩ := get x (fun f hf => h _ (.inr ⟨⟨f,hf⟩,rfl⟩))
    ⟨s,fun i m => k i (by rintro _ rfl; exact m)⟩
  obtain ⟨z,mz,hz⟩ := l y (h _ (.inl rfl)) hit
  exact ⟨_,(mv _).mpr ⟨_,mt,mz⟩,hz⟩

structure Boxes (M : Bare.Ground V) (k : ℕ) (Γ : Set (X → U)) : Prop where
  gl : Bare.Global M.toHeadData (k+2)
  names : Nonempty (BareRun.Named M.toHeadData)
  collect : Gather V Γ

theorem boxes (gl : Bare.Global M.toHeadData (k+2)) (p : BareRun.Named M.toHeadData) {c : X → U} (r : SortCode M.toHeadData c) :
    Boxes M k {c} := ⟨gl,⟨p⟩,gather gl p r⟩

theorem Boxes.extend {c : Y → U} (t : Boxes M k Γ) (r : SortCode M.toHeadData c) : Boxes M k (up Γ c) :=
  ⟨t.gl,t.names,extendGather t.collect t.gl t.names.some r⟩

theorem Boxes.exObj (t : Boxes M k Γ) {p : X → Old V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Boxes M k Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Old V, Var Δ (old ∘ y) → Test M.toHeadData Δ (fun z => p (π z) (y z))) :
    Test M.toHeadData Γ (fun z => ∃ y, p z y) :=
  (h (t.extend (objects _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t.collect (objects _)

theorem Boxes.exNum (t : Boxes M k Γ) {p : X → Num V → Prop}
    (h : ∀ {Y : Type} {Δ : Set (Y → U)}, Boxes M k Δ → ∀ π : Y → X, Ren Δ Γ π →
      ∀ y : Y → Num V, Var Δ (nat ∘ y) → Test M.toHeadData Δ (fun z => p (π z) (y z))) :
    Test M.toHeadData Γ (fun z => ∃ y, p z y) :=
  (h (t.extend (nums _)) Prod.fst (fun f m => .inr ⟨⟨f,m⟩,rfl⟩) Prod.snd
    (Var.snd _ _)).ex t.collect (nums _)

variable {A B C : Type} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {F : Alphabet A C} (e : Fin (n+1)) {Y' : Rows M.toHeadData}
  {P' : R5WKeys.Parts M.toHeadData A B} (a' : Audit R D P' F Y') (b' : Letters P' F)

theorem le_test (gl : Bare.Global M.toHeadData (k+2)) (active : ActiveTest Y') :
    Test M.toHeadData (up {old} old) (fun z => LE a' b' e z.1 z.2) := by
  let H := M.toHeadData
  let T := fun r i g => Y'.active r i ∧ Exact b' (partAt a' (n-e.val) r i) g
  let Q := fun z : Old V × Old V => ∃ r i s j, T r i z.1 ∧ T s j z.2 ∧
    ¬Diff (bareAt a' e s j) (bareAt a' e r i)
  suffices p : Test H (up {old} old) Q by
    refine p.congr ?_
    rintro ⟨u,v⟩
    constructor
    · rintro ⟨r,i,s,j,⟨ar,pr⟩,⟨as',ps⟩,h⟩
      let x : Y'.Occ := ⟨(r,i),ar⟩
      let y : Y'.Occ := ⟨(s,j),as'⟩
      exact ⟨x,y,ext_graph b' (exact_code a' b' e x) pr,ext_graph b' (exact_code a' b' e y) ps,
        mt (compare_word a' e y x).mpr h⟩
    rintro ⟨x,y,rfl,rfl,h⟩
    exact ⟨_,_,_,_,⟨x.property,exact_code a' b' e x⟩,⟨y.property,exact_code a' b' e y⟩,
      mt (compare_word a' e y x).mp h⟩
  have c := (boxes gl a'.names (objects H)).extend (objects H)
  have t : Var {old} (old (V := V)) := rfl
  refine c.exObj ?_
  intro X Γ c₁ π m r u
  refine c₁.exNum ?_
  intro Z Δ c₂ ρ g i v
  refine c₂.exObj ?_
  intro W Θ c₃ σ h s w
  refine c₃.exNum ?_
  intro J Ξ _ τ k j l
  have q := h.trans k
  have p := g.trans q
  have x := p.var u
  have y := q.var v
  have z := k.var w
  have d := m.trans p
  have B := lift₂ (x := r ∘ ρ ∘ σ ∘ τ) (y := i ∘ σ ∘ τ) active x y
  have E := lift₂ (x := s ∘ τ) (y := j) active z l
  refine (B.and (.ofDef (code_def a' b' e (x := r ∘ ρ ∘ σ ∘ τ) (i := i ∘ σ ∘ τ)
    (v := Prod.fst ∘ π ∘ ρ ∘ σ ∘ τ) (x.term H) (y.term H) ((d.var (t.fst _)).term H)))).and ?_
  refine (E.and (.ofDef (code_def a' b' e (x := s ∘ τ) (i := j)
    (v := Prod.snd ∘ π ∘ ρ ∘ σ ∘ τ) (z.term H) (l.term H) ((d.var (Var.snd _ _)).term H)))).and ?_
  exact .ofDef (earlier_def a' e (x := s ∘ τ) (y := r ∘ ρ ∘ σ ∘ τ) (z.term H)
    (Eval.number H (a := j) (l.term H)) (x.term H) (Eval.number H (a := i ∘ σ ∘ τ) (y.term H))).neg
end R5ZHZYL
