import R5ZSiteRunEdge
import R5ZRaiseImageYImage

/-! 反读常值列，再由原生返回约束排除较小的其它实头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZSiteRun
open R5Z R5Z.Cantor R5Z.Cantor.Queries R5Z.Letter R5ZZoneYRun R5ZRaisedY
open R5ZRaiseImageY (dense_inverse)

theorem restoreY (n : ℕ) : raisedRestore (List.replicate n [4]) = base (List.replicate n 7) := by
  have single : raiseY [4] = [7] := by
    obtain ⟨⟨t,h,_⟩,r,_⟩ := R5ZRaiseImageY.raw R5ZSiteMin.realY.1.1.1
    have k := r.2.2.2.2
    rw [h,List.length_cons,List.length_singleton] at k
    rw [h,List.length_eq_zero_iff.mp (Nat.succ.inj k)]
  have one (k : ℕ) : (List.replicate k [7]).flatten = List.replicate k 7 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.flatten_cons,ih,List.replicate_succ];rfl
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.replicate_succ,raisedRestore,if_neg (by decide),← List.replicate_succ,List.map_replicate,
      single,one];rfl

theorem upY (n : ℕ) : RealHead (y n) ∧ weak.support (y n) = [] ∧
    (book (y n)).high = [] ∧ (book (y n)).old = [] ∧
    promote (y n) = some (book (y n),List.replicate n [4]) ∧
    demote (book (y n)) (List.replicate n [4]) = some (y n) := by
  have a : R5ZTreeY.LettersOK (List.replicate n [4]) := by
    intro d m;obtain rfl := (List.mem_replicate.mp m).2;exact R5ZSiteMin.realY.1.1
  have k : Sorted (List.replicate n [4]) := by
    clear a
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [List.replicate_succ]
      refine .cons ?_ ih
      intro d m;obtain rfl := (List.mem_replicate.mp m).2;exact lt_irrefl ([4] : Word)
  have l : R5ZRenameY.directory (List.replicate n [4]) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z m
    obtain ⟨d,i,j⟩ := R5ZRenameY.directory_mem.mp m
    obtain rfl := (List.mem_replicate.mp i).2
    exact List.not_mem_nil j
  obtain ⟨u,_,h,f,o,r,_,_,p,_,g⟩ := dense_inverse a k ⟨0,l⟩
  obtain rfl : List.replicate n 7 = u := List.append_cancel_left (as:=anchor) ((restoreY n).symm.trans r)
  exact ⟨h,(R5ZRaiseImageY.support a k r).trans l,f,o.trans l,p,g⟩

theorem realY (n : ℕ) : RealHead (y n) := (upY n).1
theorem emptyY (n : ℕ) : weak.support (y n) = [] := (upY n).2.1

theorem monoY : StrictMono y := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold y;rw [List.replicate_succ']
  apply List.Lex.cons
  change List.replicate n 7 < List.replicate n 7 ++ [7]
  simpa only [List.append_nil] using (R5Z.Thin.lex_left (List.replicate n 7) [] [7]).mpr List.Lex.nil

private theorem constant {t : Word} (l : t < 7 :: t) (a : ∀ x ∈ t, 7 ≤ x) :
    t = List.replicate t.length 7 := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨rfl,h⟩ := (List.cons_lt_cons_iff.mp l).resolve_left (a _ (.head _)).not_gt
    rw [List.length_cons,List.replicate_succ,← ih h (fun _ m => a _ (.tail _ m))]

theorem headsY {h : Word} (v : RealHead h) : (∃ n, h = y n) ↔ h < nextY := by
  constructor
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => exact List.Lex.cons List.Lex.nil
    | succ n =>
      unfold y;rw [List.replicate_succ]
      apply List.Lex.cons;apply List.Lex.cons
      cases n with
      | zero => exact List.Lex.nil
      | succ => rw [List.replicate_succ];exact List.Lex.rel (by decide)
  obtain ⟨w,rfl,a⟩ := v.2
  intro l
  cases w with
  | nil => exact ⟨0,rfl⟩
  | cons i w =>
    have t := (List.cons_lt_cons_iff.mp l).resolve_left (lt_irrefl _)
    have z := a i (.head _)
    obtain ⟨rfl,k⟩ := (List.cons_lt_cons_iff.mp t.2).resolve_left (by omega)
    cases w with
    | nil => exact ⟨1,rfl⟩
    | cons j w =>
      have c := (List.cons_lt_cons_iff.mp k).resolve_right (fun q => List.not_lt_nil _ q.2)
      have q := a j (.tail _ (.head _))
      obtain rfl : j = 7 := by omega
      obtain ⟨_,s,e,g⟩ := v.1
      have f := R5ZTreeY.suffix_lt (w:=[7]) (z:=[1,2,4]) (l:=7::w) (m:=7) g e (by decide) rfl rfl (by simp)
      exact ⟨(7::w).length+1,by unfold y;rw [List.replicate_succ,← constant f (fun _ m => a _ (.tail _ m))]⟩
end R5ZSiteRun
