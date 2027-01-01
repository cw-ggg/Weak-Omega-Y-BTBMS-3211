import R5ZScale
import R5ZNativeSum
/-! (1.2) 第一族有限和。准入测试与任一原生侧的标准性充要。 -/
set_option autoImplicit false
namespace R5Z.Scale
open R5Global (plus join)
open R5Series.Figure (Data)
open R5Translator (EqualRank)
open R5Z.Sum (Y B)

theorem y_start (l : List Index) : (render l).1 < [2] := by
  cases l with
  | nil => exact List.Lex.nil
  | cons => exact List.Lex.rel (by decide)

theorem b_start (i : Index) (l : List Index) : ∃ cs, (render (i :: l)).2.cols = [] :: cs :=
  ⟨_,rfl⟩

theorem legal (l : List Index) :
    (Y (render l).1 ↔ admissible l = true) ∧ (B (render l).2 ↔ admissible l = true) := by
  induction l with
  | nil =>
    obtain ⟨s,b,f,g,_⟩ := rank [] rfl
    exact ⟨iff_of_true ⟨s,f⟩ rfl,iff_of_true ⟨b,g⟩ rfl⟩
  | cons i l ih =>
    have one := head i
    have hY : Y (render (i::l)).1 → admissible l = true := by
      intro u
      change Y ((block i).1 ++ (render l).1) at u
      obtain ⟨s,b,e,r⟩ := one
      rw [e] at u
      exact ih.1.mp (Sum.splitY r (y_start l) u).1
    have hB : B (render (i::l)).2 → admissible l = true := by
      intro u
      change B (plus (block i).2 (render l).2) at u
      obtain ⟨s,b,e,r⟩ := one
      rw [e] at u
      cases l with
      | nil => rfl
      | cons a l =>
        obtain ⟨v,f,_⟩ := Sum.splitB r (b_start a l) u
        exact ih.2.mp ⟨v,f⟩
    by_cases h : admissible l = true
    · rw [admissible_cons,and_iff_left h]
      have a := Sum.pair_iff (q:=render l) one (rank _ h)
      exact ⟨a.1,a.2.1⟩
    rw [admissible_cons]
    exact ⟨iff_of_false (mt hY h) (fun a => h a.2),iff_of_false (mt hB h) (fun a => h a.2)⟩

theorem standard (l : List Index) :
    (Y (render l).1 ↔ B (render l).2) ∧
    (Y (render l).1 ↔ EqualRank (render l).1 (render l).2) ∧
    (Y (render l).1 ↔ toOrdinary (render l).1 = some (render l).2) ∧
    (B (render l).2 ↔ toWeak (render l).2 = some (render l).1) := by
  have a : EqualRank (render l).1 (render l).2 → Y (render l).1 := by
    rintro ⟨s,_,e,_⟩; exact ⟨s,e⟩
  have b := (legal l).1.trans (legal l).2.symm
  have c := fun h => (pair l ((legal l).1.mp h)).1
  have d := fun p => a (run.sound p)
  exact ⟨b,⟨fun h => rank _ ((legal l).1.mp h),a⟩,⟨c,d⟩,
    b.symm.trans ((show Y _ ↔ toOrdinary _ = some _ from ⟨c,d⟩).trans (inverse _ _))⟩

theorem reject (l : List Index) (f : admissible l = false) :
    (¬ Y (render l).1) ∧ (¬ B (render l).2) ∧
    toOrdinary (render l).1 = none ∧ toWeak (render l).2 = none := by
  simp [legal,toOrdinary,toWeak,word_render,parse,parse_render,f]

end R5Z.Scale
