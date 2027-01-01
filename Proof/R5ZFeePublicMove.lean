import R5ZFeeRelative
/-! 相对头的公用位置与次行有效父逐一移号。首锚 q = 2 时用间隙下取，不把 P 当成固定地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {h g b : Addr} {x q d i j v m r n : ℕ}
local notation "μ" => push q d

def publicAt (A : Table) (x : ℕ) := x = 2 ∨ A publicRow 2 x

def enabled (A : Table) (x i : ℕ) := i = 2 ∨ A publicRow 2 i ∧ A secondRow i x

theorem public_anchor (w : Window A B 2 d h) (e : publicRow ≤ h) : B publicRow 2 (2+d) :=
  Table.lower w.top.bit (Loc.head 2 0 B) e

theorem public_copy (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (k : q < x) (l : x ≤ q+d) : B publicRow 2 (x+d) ↔ A publicRow 2 x := by
  have y := Nat.lt_succ_iff.mpr l
  have v := w.slide
  rcases p.lt_or_eq with t|rfl
  · have u := map_left (h:=publicRow) (d:=d) ⟨trivial,Nat.zero_le _,trivial⟩ (show publicRow.size ≤ q from t)
    rw [← push_right k.le (d:=d)]
    exact ⟨fun a => v.reflect y (by rw [u,push_left t];exact a),fun a => by
      have f := v.carry y a;rw [u,push_left t] at f;exact f⟩
  have low : ∀ j, j < 2 → push 2 d j < 2 := fun _ a => (push_left a).trans_lt a
  have gap : 2 < push 2 d 2 := (w.last.earlier).trans_eq (push_at 2 d).symm
  have u : Round (push 2 d) publicRow publicRow := Round.gap (P:=.sky) v.strict low gap
    ⟨trivial,Nat.zero_le _,trivial⟩ 0
  rw [← push_right k.le (d:=d)]
  refine ⟨fun a => (v.project y k ⟨gap.le,fun ⦃_⦄ l => low _ l⟩ u a).2,?_⟩
  intro a
  have f := v.carry y a
  rw [push_at] at f
  exact Table.trans (public_anchor w (e rfl)) f u.cap

theorem public_name (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (l : i ≤ q+d) : publicAt B (μ i) ↔ publicAt A i := by
  rcases lt_trichotomy i q with t|rfl|t
  · rw [push_left t,publicAt,publicAt,w.same (t.trans w.last.earlier)]
  · rw [push_at]
    rcases p.lt_or_eq with u|rfl
    · simp only [publicAt,(u.trans w.last.earlier).ne',u.ne',false_or,w.same w.last.earlier]
      exact w.last.eq u
    exact iff_of_true (.inr (public_anchor w (e rfl))) (.inl rfl)
  have u := p.trans_lt t
  rw [push_right t.le,publicAt,publicAt,public_copy w p e t l]
  simp only [u.ne',(u.trans_le (Nat.le_add_right _ _)).ne',false_or]

theorem enabled_copy (w : Window A B q d h) (p : 2 ≤ q) (e : q = 2 → publicRow ≤ h)
    (a : Anchors A) (k : q < x) (l : x ≤ q+d) (z : A publicRow 2 x) : enabled B (x+d) (μ i) ↔ enabled A x i := by
  have t : B secondRow (μ i) (x+d) ↔ A secondRow i x := by
    have b := Nat.lt_succ_iff.mpr l
    have u := second_fixed (d:=d) p
    rw [← push_right k.le (d:=d)]
    exact ⟨fun a => w.slide.reflect b (by rw [u];exact a),fun a => by
      have f := w.slide.carry b a;rw [u] at f;exact f⟩
  have name (U : Table) (x i : ℕ) (a : U publicRow 2 x) (s : Anchors U) :
      enabled U x i ↔ publicAt U i ∧ U secondRow i x := by
    rw [enabled,publicAt,or_and_right]
    exact or_congr_left ⟨fun r => ⟨r,by rw [r];exact Table.lower a (Table.dest s.second.bit) public_lt.le⟩,And.left⟩
  rw [name _ _ _ ((public_copy w p e k l).mpr z) (a.same w.same (p.trans_lt w.last.earlier)),name _ _ _ z a,t]
  exact and_congr_left fun b => public_name w p e ((Table.lt b).le.trans l)
end
end R5Z.Fee
