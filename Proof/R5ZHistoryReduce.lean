import R5ZHistoryEligible
/-! 穷尽三种来源并递归消去全部复制。每个实表位置仅使用本次办理前的询问。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d i : ℕ} {X A S B P R T U : Stack} {a b c l : Column} {Q : List Key} {L : Log}
  {D H F V G : Forest}

structure Account (X : Stack) (a : Column) (D : Forest) (L : Log) (H : Forest) : Prop where
  steps : Schedule X a D L H
  earlier : Earlier X.length a
  active : Public (X ++ [a]) X.length
  cap : ActualCap X.length a H
  lower : Local X (a::D.cols)
  begin : Sealed (X ++ [a]) D
  states : ∀ e ∈ L, Sealed (X ++ [a]) e.2

theorem Account.low (h : Account X a D L H) : forest (closeLevel X.length a) ≤ D := by
  have y := (Agree.refl _).public_tail (by simp : X.length < (X ++ [a]).length) h.active D.cols
  rw [List.append_assoc] at y
  exact (closed_here h.lower y).trans_eq (by cases D;rfl)

structure Checks (x : ℕ) (H : Forest) (A : Stack) (G : Forest) : Prop where
  sound : ∀ B c F, Place A.length G B c F → Sound (A ++ B ++ [c])
  terminal : ∀ B c F i, Place A.length G B c F → F ≠ Tree.empty →
    F ≤ forest (closeLevel (A ++ B).length c) → Exit (A ++ B) c i x → Needed (A ++ B) c i x →
    Noninc (tokens (priceRow (A ++ B).length c)) ∧ Covers x H (A ++ B) c

def Window (x : ℕ) (D : Forest) (L : Log) (S : Stack) (c : Column) (i : ℕ) :=
  shift x (S.length-x) (history D L (due (priceRow S.length c) i))

theorem Account.reduce (h : Account X a D L H) (pre : X ++ [a] <+: A)
    (checks : Checks X.length H A G) (v : Place A.length G B c F) (r : Origin w A V B c F)
    (e : Exit (A ++ B) c i X.length) (t : Needed (A ++ B) c i X.length)
    (k : Eligible X.length (A ++ B) c i)
    (old : ∀ B U c F J, Place A.length G B c F → F ≠ Tree.empty → Aligned w B U → Tied w A.length B U c F →
      Place (A.length+1) V U (move w 1 c) J → Exit (A ++ B) c i X.length →
      Needed (A ++ B) c i X.length → Eligible X.length (A ++ B) c i →
      J ≤ shift w 1 (Window X.length D L (A ++ B) c i)) :
    PhysBT.Bound X.length D L (A ++ B) c i F := by
  induction r with
  | @terminal B c F l =>
    by_cases off : F = Tree.empty
    · rw [off];exact empty_le_D3 _
    have p := pre.trans (List.prefix_append A B)
    have y := checks.sound _ _ _ v
    have well := y (A ++ B).length (by simp)
    rw [read_prefix (List.prefix_refl _)] at well
    obtain ⟨n,m⟩ := checks.terminal _ _ _ _ v off l e t
    have ok := History.terminal h.steps (read_prefix p) well n e t m
      (fun _ _ _ => ⟨h.cap,h.earlier,h.low⟩)
    exact l.trans (ok.resolve_right ((eligible_iff n e).mp k))
  | @retained B U c F J r y z u =>
    by_cases off : F = Tree.empty
    · rw [off];exact empty_le_D3 _
    have p := (List.prefix_append X [a]).trans (pre.trans (List.prefix_append A B))
    exact u _ (sealed_upper h.active (sealed_history h.begin h.states _) p c) (old B U c F J v off r y z e t k)
  | @copied P U a' c b F j made link _ ih =>
    have p : A ++ P ++ [a'] <+: A ++ (P ++ [a'] ++ U) ++ [c] := by
      exact ⟨U ++ [c], by simp⟩
    have z := revisit_copy P A _ link v
    have sum := sound_prefix (checks.sound _ _ _ z) p
    have len := (List.getElem?_eq_some_iff.mp made).1
    have u := filled_copies U sum len
    have gt : X.length < (A ++ P).length := by have := pre.length_le;simp only [List.length_append,List.length_singleton] at this ⊢;omega
    rw [← List.append_assoc A,← List.append_assoc A,← List.append_assoc A] at e t k ⊢
    apply copy_bound u gt.le h.steps.early
    have prior := ih z
    rw [← List.append_assoc A,← List.append_assoc A] at prior
    exact prior (u.exit gt.le e) (u.needed (consecutive U len) gt t) (pull_eligibility u gt k)

end R5Z.History
