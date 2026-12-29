import R5TranslatorOutside

/-! 把任意有限的代换嵌套加入统一译码程序，并精确刻画两方向新增的输入。 -/
set_option autoImplicit false
namespace R5Translator
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (Before rho)
open R5TriProbe (R)
open R5WReselectReview (Cut below)
open R5Series.Figure (Data Domain)
open R5Series.Figure.Nest (Inside of_domain sample infinite)

/-- 先解析嵌套，再处理其余已知对应。 -/
def extended := nested.merge peaks

theorem extended_iff (s : List ℕ) (x : BTBMS.Forest) : extended.toOrdinary s = some x ↔
    (∃ K, Inside K (s,x)) ∨ peaks.toOrdinary s = some x := by
  rw [extended,Translation.merge_iff,← R5Series.Figure.Nest.graph];rfl

theorem extended_inverse (s : List ℕ) (x : BTBMS.Forest) :
    extended.toOrdinary s = some x ↔ extended.toWeak x = some s := extended.inverse s x

theorem extended_translated {s : List ℕ} {x : BTBMS.Forest} (h : extended.toOrdinary s = some x) :
    ∃ y : GeneratedExpr, ∃ z : Cut, y.val.val = s ∧ z.val.val = x ∧ rho y = R z ∧
      ∀ i : Before ≃r below, i y = z ∧ i.symm z = y := extended.translated s x h

theorem extended_pair {K : ℕ} {p : Data} (d : Inside K p) :
    extended.toOrdinary p.1 = some p.2 ∧ extended.toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 := by
  have h := (extended_iff _ _).mpr (.inl ⟨_,d⟩)
  exact ⟨h,(extended_inverse _ _).mp h,d.rank⟩

theorem retains {s : List ℕ} {x : BTBMS.Forest} (h : direct.toOrdinary s = some x) :
    extended.toOrdinary s = some x ∧ extended.toWeak x = some s := by
  rw [← extended_inverse,and_self,extended_iff]
  exact ((direct_iff s x).mp h).imp_left of_domain

def Added (s : List ℕ) (x : BTBMS.Forest) := (∃ K, Inside K (s,x)) ∧ ¬ Domain (s,x)

theorem added_iff (s : List ℕ) (x : BTBMS.Forest) : Added s x ↔
    extended.toOrdinary s = some x ∧ direct.toOrdinary s ≠ some x := by
  constructor
  · rintro ⟨⟨_,a⟩,b⟩
    exact ⟨(extended_pair a).1,fun e => b ((Outside.intersection a).mp e)⟩
  rintro ⟨e,b⟩
  refine ⟨?_,fun d => b ((direct_iff s x).mpr (.inl d))⟩
  exact ((extended_iff s x).mp e).resolve_right (fun h => b ((direct_iff s x).mpr (.inr h)))

theorem new_inputs (s : List ℕ) (x : BTBMS.Forest) : Added s x ↔
    extended.toOrdinary s = some x ∧ extended.toWeak x = some s ∧ EqualRank s x ∧
    direct.toOrdinary s = none ∧ direct.toWeak x = none := by
  rw [added_iff]
  refine ⟨fun ⟨e,u⟩ => ⟨e,(extended_inverse s x).mp e,extended.sound e,?_,?_⟩,?_⟩
  · by_contra b
    obtain ⟨z,h⟩ := Option.ne_none_iff_exists'.mp b
    have t := (retains h).1
    rw [e] at t
    exact u (h.trans t.symm)
  · by_contra b
    obtain ⟨y,h⟩ := Option.ne_none_iff_exists'.mp b
    have t := (retains ((direct_inverse y x).mpr h)).2
    rw [(extended_inverse s x).mp e] at t
    exact u ((direct_inverse s x).mpr (h.trans t.symm))
  rintro ⟨e,_,_,a,_⟩
  exact ⟨e,by rw [a];simp⟩

theorem larger (K m n : ℕ) :
    let p := sample K m n
    p.2.cols.length = (n+1)*(m+4)+3 ∧ Added p.1 p.2 := by
  obtain ⟨a,b,c⟩ := infinite K m n
  rw [show 3+(m+1)=m+4 by omega] at c
  exact ⟨c,⟨_,a⟩,b⟩

end R5Translator
