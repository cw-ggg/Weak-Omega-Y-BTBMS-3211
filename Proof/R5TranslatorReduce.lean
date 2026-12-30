import R5TranslatorNarrow

/-! 两个单侧可判定的判据。只在标准域上主张与全域性等价。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Translator.Reduce
open R5Series.Figure (Data Good)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open R5Global.Level (Left Right)
open R5Global (Total)
open R5Series.Figure.All (checks accept Word Double)
variable {K : ℕ} {p : Data} {s : List ℕ} {x : Forest}

def left (s : List ℕ) := Left s ∧ checks s = false
def right (x : Forest) := Right x ∧ accept x = false

instance (s : List ℕ) : Decidable (left s) := by unfold left;infer_instance
instance (x : Forest) : Decidable (right x) := by unfold right;infer_instance

theorem weak (s : List ℕ) : left s ↔ Left s ∧ ¬ ∃ K, Word K s := by
  rw [left,← R5Series.Figure.All.checks_iff,Bool.not_eq_true]

theorem ordinary (x : Forest) : right x ↔ Right x ∧ ¬ ∃ K, Double K x := by
  rw [right,← R5Series.Figure.All.accept_iff,Bool.not_eq_true]

theorem first (s : List ℕ) : (∃ K, Word K s) ↔ ∃ x, doubles.toOrdinary s = some x :=
  (R5Series.Figure.All.exact_Y s).symm

theorem second (x : Forest) : (∃ K, Double K x) ↔ ∃ s, doubles.toWeak x = some s :=
  (R5Series.Figure.All.exact_B x).symm

theorem same {a : GeneratedExpr} {b : Cut} (r : EqualRank a.val.val b.val.val) :
    left a.val.val ↔ right b.val.val := by
  rw [weak,ordinary,R5Global.Level.match_test r,first,second]
  refine and_congr_right fun _ => not_congr ⟨?_,?_⟩
  · rintro ⟨x,e⟩
    have f := (r.identify (doubles.sound e)).mp rfl
    rw [f];exact ⟨_,(doubles.inverse _ _).mp e⟩
  rintro ⟨s,e⟩
  have u := (doubles.inverse _ _).mpr e
  have f := (r.identify (doubles.sound u)).mpr rfl
  rw [f];exact ⟨_,u⟩

theorem remove (g : Translation) : Total (R5Global.Power.run (doubles.merge g)) ↔
    ∀ a : GeneratedExpr, left a.val.val → ∃ x, g.toOrdinary a.val.val = some x := by
  rw [R5Global.Level.total]
  constructor
  · intro t a w
    obtain ⟨x,e⟩ := t a w.1
    exact ⟨x,((Translation.merge_iff _ _ _ _).mp e).resolve_left
      (fun u => ((weak _).mp w).2 ((first _).mpr ⟨_,u⟩))⟩
  intro t a w
  by_cases h : ∃ x, doubles.toOrdinary a.val.val = some x
  · obtain ⟨_,e⟩ := h;exact ⟨_,(Translation.merge_iff _ _ _ _).mpr (.inl e)⟩
  obtain ⟨_,e⟩ := t a ((weak _).mpr ⟨w,mt (first _).mp h⟩)
  exact ⟨_,(Translation.merge_iff _ _ _ _).mpr (.inr e)⟩

theorem remove_back (g : Translation) : Total (R5Global.Power.run (doubles.merge g)) ↔
    ∀ b : Cut, right b.val.val → ∃ s, g.toWeak b.val.val = some s := by
  rw [R5Global.Level.totalB]
  constructor
  · intro t b w
    obtain ⟨s,e⟩ := t b w.1
    exact ⟨s,((Translation.merge_symm_iff _ _ _ _).mp e).resolve_left
      (fun u => ((ordinary _).mp w).2 ((second _).mpr ⟨_,u⟩))⟩
  intro t b w
  by_cases h : ∃ s, doubles.toWeak b.val.val = some s
  · obtain ⟨_,e⟩ := h;exact ⟨_,(Translation.merge_symm_iff _ _ _ _).mpr (.inl e)⟩
  obtain ⟨_,e⟩ := t b ((ordinary _).mpr ⟨w,mt (second _).mp h⟩)
  exact ⟨_,(Translation.merge_symm_iff _ _ _ _).mpr (.inr e)⟩

theorem excluded (a : Good K p) : Left p.1 ∧ ¬ left p.1 ∧ Right p.2 ∧ ¬ right p.2 := by
  have v := Narrow.left (R5Series.Figure.All.word a)
  obtain ⟨y,x,rfl,t⟩ := a
  have d : Good K (R5Series.Figure.raw y x) := ⟨y,x,rfl,t⟩
  exact ⟨v,fun h => ((weak _).mp h).2 ⟨K,R5Series.Figure.All.word d⟩,
    (R5Global.Level.match_test (s:=y) (x:=x) d.rank).mp v,
    fun h => ((ordinary _).mp h).2 ⟨K,R5Series.Figure.All.double d⟩⟩

theorem smaller : {a : GeneratedExpr | left a.val.val} ⊂ {a : GeneratedExpr | Left a.val.val} ∧
    {b : Cut | right b.val.val} ⊂ {b : Cut | Right b.val.val} := by
  obtain ⟨a,b,_,t⟩ := R5Series.Figure.good_seed 0 0
  have z := excluded (p:=R5Series.Figure.raw a b) (K:=0) ⟨a,b,rfl,t⟩
  exact ⟨⟨fun _ h => h.1,fun l => z.2.1 (l (a:=a) z.1)⟩,
    ⟨fun _ h => h.1,fun l => z.2.2.2 (l (a:=b) z.2.2.1)⟩⟩

end R5Translator.Reduce
