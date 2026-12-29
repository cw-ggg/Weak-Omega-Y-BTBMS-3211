import R5HighRootBound

/-! 首切只需提供未筛选原池的按名命中。其余测试均由固定的纯式给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent R5WFreeze
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}
  {L : Type} [LinearOrder L] [LinearOrder (Num B.V)] [Zero (Num B.V)]
  {R : RawModel (Tests B.V)} {m : ℕ} {D : R5WCode.Decoder m} {d : Num B.V → Num B.V}
  {A : Raw (Tests B.V)} (Y : Request R B.H D d A) (k : Keys B.V L)

def inspected : Slice B.H where
  prior := (Y.slice k).prior
  seed := (Y.slice k).seed
  hit := (Y.slice k).hit
  short := bounded B
  down a b x l h := (Y.slice k).down a b x ((slots_iff Y k (Y.hit_mem k h)).mp l) h
  same := (Y.slice k).same

theorem ready_eq : (inspected Y k).ready = (Y.slice k).ready := by
  funext a
  refine propext (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun g =>
    and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun x =>
      imp_congr Iff.rfl (and_congr_right fun h => ?_))))))
  apply slots_iff Y k
  rcases h with h|⟨b,_,h⟩ <;> exact Y.hit_mem k h

theorem kept_eq : (inspected Y k).kept = (Y.slice k).kept := by
  have e : (inspected Y k).edge = (Y.slice k).edge := by
    unfold Slice.edge
    rw [ready_eq]
    rfl
  unfold Slice.kept
  rw [ready_eq,e]

theorem selected_eq : (inspected Y k).selected = (Y.slice k).selected := by
  unfold Slice.selected
  rw [kept_eq]
  rfl

variable (p : Code K 1)

def tests : Syntax K := ⟨R5HighBody.issued,p,guard⟩

def start : Code K 1 := (tests p).start

def Hits (z : Obj B) := ∀ a x, p.eval (Syntax.empty K B)
  (Hist.cons (ordObj B a) (Hist.cons x (R5HighBody.base (bottom K B) z))) ↔
    Y.inputs.hit (Y.raw k) ↑a x

theorem reads (h : Hits Y k p z) : (tests p).Reads z (inspected Y k) :=
  ⟨issued_eval _ _,h,guard_eval _ _⟩

variable {T : Oracle K (n+6) B} {b : R5HighUp.Bodies K n}
  (a : b.start = start p) (sol : Solves b.tables z T) (h : Hits Y k p z)
include a sol h

theorem row (x : Obj B) : T 0 (bottom K B) x ↔
    (∃ u, flag B u = x ∧ (Y.slice k).kept u) ∨ (∃ y, chosen B y = x ∧ (Y.slice k).selected y) := by
  rw [(tests p).read a sol,Syntax.mask,← kept_eq,← selected_eq]
  exact (tests p).localRow.atoms.eval ((tests p).matchesRow (reads Y k p h) (fun _ => trivial) rfl) x

theorem flags (u : O B.H) : T 0 (bottom K B) (flag B u) ↔ (Y.slice k).kept u := by
  rw [(tests p).read a sol,Syntax.mask,← kept_eq]
  exact (tests p).localRow.atoms.eval_flag ((tests p).matchesRow (reads Y k p h) (fun _ => trivial) rfl) u

theorem members (x : Obj B) : T 0 (bottom K B) (chosen B x) ↔ (Y.slice k).selected x := by
  rw [(tests p).read a sol,Syntax.mask,← selected_eq]
  exact (tests p).localRow.atoms.eval_chosen ((tests p).matchesRow (reads Y k p h) (fun _ => trivial) rfl) x

theorem mother {u : O B.H} {g : Obj B} {v : Num B.V → Obj B}
    (issue : Issued B.H u g) (rep : Represents B.H g v) :
    T 0 (bottom K B) (flag B u) ↔ zero B.H < u ∧ ∀ i,
      T 0 (bottom K B) (chosen B (v i)) ∧ (Y.raw k).name (v i) < ↑u ∧
        ∀ j b, Slot R B.H (v i) j b → b < u := by
  rw [flags Y k p a sol h,(Y.slice k).request issue rep]
  simp only [members Y k p a sol h,Request.slice,true_and]

omit sol in
theorem readable {S : Obj B → Oracle K (n+6) B} (st : R5HighAux.Old.Stored B S)
    (eq : Solves b.tables z (S z)) :
    BoundedDef.Def B.V {BoundedDef.old} (Y.slice k).selected ∧
    BoundedDef.Def B.V {HullTriangle.mark} (Y.slice k).kept := by
  constructor
  · exact (chosen_bound (Γ:={BoundedDef.old}) st 0 (z:=fun _ => z) (x:=id) (t:=fun _ => bottom K B)
      (fun _ => BoundedDef.Term.const _) (BoundedDef.Term.const _) (.inl rfl)).congr
      (members Y k p a eq h)
  exact (flag_bound (Γ:={HullTriangle.mark}) st 0 (z:=fun _ => z) (f:=id) (t:=fun _ => bottom K B)
    (fun _ => BoundedDef.Term.const _) (BoundedDef.Term.const _) (.inl rfl)).congr
    (flags Y k p a eq h)
end
end R5HighRoot
