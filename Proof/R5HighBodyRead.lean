import R5HighBodyLocal

/-! 从旧部或外层按同一位编码读表，键无效时查询为假。 -/
set_option autoImplicit false
namespace R5HighBody
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second HeadClock HeadClock.OldDef Function
open R5HighAux.Old
open Aux (Keys)
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}

def read (i : Fin r) (u : Keys K ℕ) (b : Bool) (x : ℕ) : Code K r :=
  .ex (.both (pureCode K r (bit_def b (slot_term (x+1)) (slot_term 0))).choose
    (.read i (Nat.succ ∘ u) 0))

theorem read_spec (i : Fin r) (u : Keys K ℕ) (b : Bool) (x : ℕ) :
    (read i u b x).eval J v ↔ ∃ t, digits B t = v ∘ u ∧ J i t (bit B b (v x)) := by
  rw [read,ex_eval]
  simp only [both_eval,(pureCode K r (bit_def b (slot_term (x+1)) (slot_term 0))).choose_spec]
  change (∃ y, bit B b (v x) = y ∧ ∃ t, digits B t = v ∘ u ∧ J i t y) ↔ _
  simp only [exists_eq_left']

theorem read_eval (i : Fin r) {u : Keys K ℕ} (b : Bool) (x : ℕ) {t : Time K B}
    (l : digits B t = v ∘ u) : (read i u b x).eval J v ↔ J i t (bit B b (v x)) := by
  rw [read_spec,← l]
  simp only [digits_inj.eq_iff,exists_eq_left]

theorem read_earlier (T : Oracle K r B) (i : Fin r) (t : Time K B) (j : Fin (i.val+1))
    {u : Keys K ℕ} (b : Bool) (x : ℕ) {s : Time K B} (l : digits B s = v ∘ u) :
    (read j u b x).eval (earlier T i t) v ↔
      (R5HighAux.index i j = i → s < t) ∧ T (R5HighAux.index i j) s (bit B b (v x)) :=
  read_eval j b x l

variable {X : Type} {Γ : Set (X → B.U)} {T : Obj B → Oracle K r B}
  (w : Stored B T) (i : Fin r) {t : X → Time K B} {x z : X → Obj B}
  (a : ∀ j, BoundedDef.Term Γ (fun y => (digits B (t y) j).val))
  (q : BoundedDef.Term Γ (fun y => (z y).val))
include w a q

theorem read_bound (b : Bool) (p : BoundedDef.Term Γ (fun y => (x y).val)) :
    BoundedDef.Def B.V Γ (fun y => T (z y) i (t y) (bit B b (x y))) := by
  let σ := fun y => inputs (digits B (t y)) (x y) (z y)
  have terms (j) : BoundedDef.Term Γ (fun y => (σ y j).val) := by
    unfold σ inputs
    split_ifs
    · exact a _
    · exact p
    exact q
  refine ((read i Fin.val b (K+1)).bounded w (v:=σ) (z:=z) terms q).congr ?_
  intro y
  have e : digits B (t y) = σ y ∘ Fin.val := by
    funext j
    simp only [σ,inputs,comp_apply,dif_pos j.isLt]
  rw [read_eval i b _ e,show σ y (K+1) = x y by simp [σ,inputs]]

theorem flag_bound {f : X → O B.H} (p : BoundedDef.Term Γ (fun y => HullTriangle.mark (f y))) :
    BoundedDef.Def B.V Γ (fun y => T (z y) i (t y) (flag B (f y))) :=
  read_bound w i (x:=fun y => ordObj B (f y)) a q false p

theorem chosen_bound (p : BoundedDef.Term Γ (fun y => (x y).val)) :
    BoundedDef.Def B.V Γ (fun y => T (z y) i (t y) (chosen B (x y))) :=
  read_bound w i (x:=x) a q true p

end
end R5HighBody
