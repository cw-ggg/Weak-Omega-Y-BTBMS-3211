import R5HighChoiceNormal

/-! 数字优先。其余对象以最早目录号消歧，只需比较两处目录的见证。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5HighChoice
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef OneY.PairPTO.ACA Second
open R5HighAux.Old R5HighBody R5WDescent R5WPool R5HighUp
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n r : ℕ} {z : Obj B} {J : Oracle K r B} {v : Env B}

def precedes (B : Base) (x y : Obj B) := ∃ a, HullCatalog.Value B.H a x ∧
  ¬∃ b, HullCatalog.Value B.H b y ∧ b < a

theorem precedes_def (i j : ℕ) : Def (Set.range slot) (fun B v => precedes B (v i) (v j)) := by
  refine Def.exOrd ?_
  intro Y Δ π m a t
  refine (catalog_def (a:=a) t (m (slot_term i))).and (Def.neg (Def.exOrd ?_))
  intro Z Θ ρ s b w
  exact (catalog_def (a:=b) w ((m.trans s) (slot_term j))).and (Def.mem w (s t))

theorem precedes_iff {q : Ranking B.H} (h : Earliest (B:=B) q) (x y : Obj B) :
    precedes B x y ↔ q.code x ≤ q.code y := by
  constructor
  · rintro ⟨a,u,p⟩
    exact (le_of_not_gt fun l => (h x).2 _ l u).trans (le_of_not_gt fun l => p ⟨_,(h y).1,l⟩)
  exact fun l => ⟨_,(h x).1,fun ⟨b,v,t⟩ => (h y).2 b (t.trans_le l) v⟩

def numeric (B : Base) (x : Obj B) := ∃ i, num B i = x

def tie (B : Base) (x y : Obj B) :=
  (numeric B x ∧ (numeric B y → ¬Mem (part B.V) y x)) ∨
  (¬numeric B x ∧ ¬numeric B y ∧ precedes B x y)

theorem tie_def (i j : ℕ) : Def (Set.range slot) (fun B v => tie B (v i) (v j)) := by
  have x := Def.isNum (slot_term i)
  have y := Def.isNum (slot_term j)
  exact (x.and (y.imp (Def.mem (slot_term j) (slot_term i)).neg)).or
    (x.neg.and (y.neg.and (precedes_def i j)))

def second (i j : ℕ) : Code K r := (pureCode K r (tie_def i j)).choose

local instance : LinearOrder (Num B.V) := numOrder B.H

theorem tie_iff {q : Ranking B.H} (h : Earliest (B:=B) q) (x y : Obj B) :
    tie B x y ↔ patch B.H id (high q) x ≤ patch B.H id (high q) y := by
  have small (i : Num B.V) (w : Obj B) : HeadClock.cast B.H i < high q w :=
    (num_lt_omega B.H i).trans_le (grows B.H _ _)
  have off (u : Obj B) (t : ¬numeric B u) : patch B.H id (high q) u = high q u := by
    change ¬∃ i, OldInduction.old B.H i = u at t
    rw [patch,dif_neg t]
  unfold tie
  by_cases l : numeric B x
  · by_cases s : numeric B y
    · simp only [l,s,true_implies,true_and,not_true,false_and,or_false]
      obtain ⟨i,rfl⟩ := l
      obtain ⟨j,rfl⟩ := s
      change (¬j < i) ↔ patch B.H id (high q) (OldInduction.old B.H i) ≤
        patch B.H id (high q) (OldInduction.old B.H j)
      rw [patch_at,patch_at,(cast_strict B.H).le_iff_le,not_lt]; rfl
    simp only [l,s,false_implies,true_and,not_true,false_and,or_false,true_iff]
    obtain ⟨i,rfl⟩ := l
    rw [show num B i = OldInduction.old B.H i from rfl,patch_at,off y s]
    exact (small i y).le
  by_cases s : numeric B y
  · simp only [l,s,false_and,not_true,and_false,or_false,false_iff]
    obtain ⟨j,rfl⟩ := s
    rw [show num B j = OldInduction.old B.H j from rfl,patch_at,off x l]
    exact (small j x).not_ge
  simp only [l,s,false_and,not_false_eq_true,true_and,false_or]
  rw [off x l,off y s,precedes_iff h]
  exact (HeadClock.strict B.H (omega B.H)).le_iff_le.symm

variable [Zero (Num B.V)] {e : Entry B.H K n z}

theorem second_eval (h : Normal (B:=B) e) (i j : ℕ) :
    (second i j).eval J v ↔ e.X.r.code (v i) ≤ e.X.r.code (v j) := by
  obtain ⟨q,c,l⟩ := h
  rw [second,(pureCode K r (tie_def i j)).choose_spec,l]
  exact tie_iff c _ _

end
end R5HighChoice
