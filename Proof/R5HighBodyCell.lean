import R5HighBodyLogic

/-! 用纯成员公式读取路径图。仅在序数上检查每格的单值性。 -/
set_option autoImplicit false
namespace R5HighBody
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second HeadClock HeadClock.OldDef
open R5HighAux.Old
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}
  {X : Base → Type} {Γ : Ctx X} {g i a : Var X}

def cell (B : Base) (g i a : Obj B) := ∀ u, Graph.Entry (part B.V) g i (ordObj B u) ↔ ordObj B u = a

theorem cell_def (u : Term Γ g) (w : Term Γ i) (l : Term Γ a) :
    Def Γ (fun B z => cell B (g B z) (i B z) (a B z)) := by
  unfold cell
  refine Def.congr (Def.neg (Def.exOrd (R:=fun B z t =>
    ¬(Graph.Entry (part B.V) (g B z) (i B z) (ordObj B t) ↔ ordObj B t = a B z)) ?_)) ?_
  · intro Y Δ π m t h
    exact ((Def.entry (m u) (m w) h).iff (Def.eq h (m l))).neg
  exact fun _ _ => by simp

theorem cell_iff (g : Obj B) (i : Number B) (a : O B.H) :
    cell B g (num B i) (ordObj B a) ↔ R5HighCuts.Cell g i a :=
  forall_congr' fun _ => iff_congr Iff.rfl (obj_inj B.H).eq_iff

def origin (B : Base) := num B (BareNumbers.numbers B.H).zero

theorem origin_graph (Γ : Ctx X) : GraphOf Γ (fun B _ => origin B) := by
  have e (B : Base) : origin B = obj B.H (zero B.H) := Image.ext B.H.model fun x =>
    iff_of_false (((BareNumbers.numbers B.H).zero_spec _).mpr rfl x) (empty B.H x)
  simp only [e]
  exact zero_graph _

theorem origin_def (g a : ℕ) :
    Def (Set.range slot) (fun B z => cell B (z g) (origin B) (z a)) :=
  (origin_graph _).bind (R:=fun B z t => cell B (z g) t (z a))
    (fun _ m _ h => cell_def (m (slot_term g)) h (m (slot_term a)))

def after (B : Base) (g i a : Obj B) := ∃ j, Check.Succ (part B.V) i j ∧ cell B g j a

theorem after_def (g i a : ℕ) : Def (Set.range slot) (fun B z => after B (z g) (z i) (z a)) := by
  apply Def.exObj
  intro Y Δ π m t h
  exact (Def.succ (m (slot_term i)) h).and (cell_def (m (slot_term g)) h (m (slot_term a)))

theorem after_iff (g : Obj B) (i : Number B) (a : O B.H) :
    after B g (num B i) (ordObj B a) ↔ R5HighCuts.Cell g ((BareNumbers.numbers B.H).S i) a := by
  have p : Check.Succ (part B.V) (num B i) (num B ((BareNumbers.numbers B.H).S i)) :=
    ((BareNumbers.numbers B.H).succ_spec _ _).mpr rfl
  rw [← cell_iff]
  constructor
  · rintro ⟨j,h,q⟩
    exact (Image.ext B.H.model fun x => (h x).trans (p x).symm) ▸ q
  exact fun q => ⟨_,p,q⟩

def readCell (g i a : ℕ) : Code K r :=
  (pureCode K r (cell_def (slot_term g) (slot_term i) (slot_term a))).choose

def readZero (g a : ℕ) : Code K r := (pureCode K r (origin_def g a)).choose

def readNext (g i a : ℕ) : Code K r := (pureCode K r (after_def g i a)).choose

def belongs (i j : ℕ) : Code K r := (pureCode K r (Def.mem (slot_term i) (slot_term j))).choose

theorem readCell_eval (g i a : ℕ) : (readCell g i a).eval J v ↔ cell B (v g) (v i) (v a) :=
  (pureCode K r (cell_def (slot_term g) (slot_term i) (slot_term a))).choose_spec J v

theorem readZero_eval (g a : ℕ) : (readZero g a).eval J v ↔ cell B (v g) (origin B) (v a) :=
  (pureCode K r (origin_def g a)).choose_spec J v

theorem readNext_eval (g i a : ℕ) : (readNext g i a).eval J v ↔ after B (v g) (v i) (v a) :=
  (pureCode K r (after_def g i a)).choose_spec J v

theorem belongs_eval (i j : ℕ) : (belongs i j).eval J v ↔ Mem (part B.V) (v i) (v j) :=
  (pureCode K r (Def.mem (slot_term i) (slot_term j))).choose_spec J v

end
end R5HighBody
