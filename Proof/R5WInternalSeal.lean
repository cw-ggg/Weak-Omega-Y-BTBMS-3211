import R5WInternalPhysical

/-! Tighten just the word audit. The other three programs are unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WInternal
open R5WCode OneY.PairPTO.ACA R5KProgram R5KProgram.Finite OmegaY.PTO.Gap Thin Reduct
noncomputable section
variable {m k : Nat} (D : Decoder m) (T : BitTest (good m))

def Certified := ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (R : RawModel W) (x : N), W (indexOf D.audit.program) x x → Audit R D T x

def Restricts (E : Decoder m) := E.output = D.output ∧ E.history = D.history ∧
  E.compare = D.compare ∧ ∀ {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
    (_ : RawModel W) (x : N), E.vertex W x → D.vertex W x

theorem refineDecoder : ∃ E : Decoder m, Restricts D E ∧ Certified E T ∧ E.Linear := by
  have old := call_pr _ D.audit.bounded Raw.PR.id.left Raw.PR.id.left
  obtain ⟨a,h⟩ := uniformTest (r := fun i _ => allowed m i)
    (old.and ((audit_pr D T).pre Raw.PR.id.left)) (by
      intro x y
      change (standard _ (StdM.left (StdM.pair x y)) (StdM.left (StdM.pair x y)) ∧
        Audit StdM D T (StdM.left (StdM.pair x y))) ↔ _
      rw [StdM.left_pair,D.audit.std,audit_std,and_self])
  let F := { D with audit := a }
  obtain ⟨g⟩ := protect F.tests (word_linear _)
  let E := F.refineAudit g
  have ok {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
      (A : RawModel W) (x : N) (b : W (indexOf E.audit.program) x x) :
      W (indexOf D.audit.program) x x ∧ Audit A D T x := by
    have e := (h A x x).mp ((g.spec A x x).mp b).1
    rwa [A.left_pair] at e
  exact ⟨E,⟨rfl,rfl,rfl,fun A x v => ⟨(ok A x v.1).1,v.2⟩⟩,
    fun A x b => (ok A x b).2,F.refineLinear g⟩

theorem arithmetic {U : Type} {V : Nat → U → U → Prop} (H : HeadData V) :
    ∃ (_ : LinearOrder (Num V)) (_ : Zero (Num V)), Nonempty (RawModel (Eliminate.relation H)) := by
  letI : Nonempty (Num V) := ⟨(BareNumbers.numbers H).zero⟩
  have a := Bare.Reglue.arithmetic H
  obtain ⟨A,o,z,s,p,_⟩ := a.pa
  obtain ⟨_,u⟩ := a.existsSet
  obtain ⟨l,t,R,_⟩ := RawModel.of_raw A o z s p (a.ti_with u)
  exact ⟨l,t,⟨R⟩⟩

variable {D T} {E : Decoder m}

theorem Restricts.safe (r : Restricts D E) (h : D.SafeWords k) : E.SafeWords k := by
  intro U V M W
  obtain ⟨l,t,⟨A⟩⟩ := arithmetic M.toHeadData
  rintro ⟨B,b,d⟩
  refine h V M ⟨B,b,fun i => ?_⟩
  obtain ⟨x,a,u,j,y,v,w,p,q,e⟩ := d i
  rw [r.2.2.1] at e
  exact ⟨x,a,u,j,y,v,w,r.2.2.2 A y p,r.2.2.2 A x q,e⟩

theorem Certified.vertex (c : Certified D T) {N : Type} [LinearOrder N] [Zero N]
    {W : Nat → N → N → Prop} (R : RawModel W) {x : N} (hx : D.vertex W x) :
    Physical R m x ∧ ∃ i, i ≠ R.zero ∧ W (indexOf D.history.program) i i ∧ value D R i = x := by
  obtain ⟨audit,i,ne,ok,e⟩ := hx
  exact ⟨physical R D T (c R x audit),i,mt (R.zero_graph _ _).mpr ne,ok,
    ((value_graph D R _ _).mp e).symm⟩

theorem Certified.edge (c : Certified D T) {N : Type} [LinearOrder N] [Zero N]
    {W : Nat → N → N → Prop} (R : RawModel W) {x y : N} (hx : D.vertex W x) (hy : D.vertex W y) :
    D.lower W x y ↔ Earlier R x y := by
  rw [Decoder.lower,and_iff_right hx,and_iff_right hy]
  exact core_pair R D (c R x hx.1).1 (c R y hy.1).1

theorem available (m : Nat) : ∃ (D : Decoder m) (T : BitTest (good m)), Certified D T ∧ D.Linear := by
  obtain ⟨D⟩ := decoder m
  obtain ⟨T⟩ := test m
  obtain ⟨E,_,c,h⟩ := refineDecoder D T
  exact ⟨E,T,c,h⟩
end
end R5WInternal
