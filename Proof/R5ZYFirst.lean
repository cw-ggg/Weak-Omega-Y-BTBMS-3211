import R5ZYFirstNative
import R5ZYRestoreJoin
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYFirst
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- 一枚许可字母的实际严格支撑码。 -/
def K (w : Word) := above w (LetterRun.letters (YRestore.support w))

theorem code_eq (k : Code s cs) : LetterRun.letters s.val = cs := by
  rcases k with ⟨e,rfl⟩|⟨h,_,g⟩
  · rw [e];rfl
  exact (LetterRun.letters_graph h).mpr ((direct_letters h).mpr g)

theorem formula (p : Permitted w) : IsGreatest {v | ActualCut w v} (K w) := by
  obtain ⟨s,h⟩ := run_exists p
  obtain ⟨cs,q,r⟩ := support_max p h
  rw [K,YRestore.support_eq h,code_eq q];exact r

theorem cnf_formula (b : Native w) : IsGreatest
    {cs | cs = [] ∨ ∃ z, CnfLeaf w z ∧ above w (LetterRun.entry z) = cs} (K w) := by
  simp only [cnf_iff (native_iff.mp b)];exact formula (native_permitted.mp b)

theorem support_least (b : Native w) :
    IsLeast {v : Word | ∃ s : Expr, v = s.val ∧ Fits w s} (YRestore.support w) := by
  have p := native_permitted.mp b
  obtain ⟨s,h⟩ := run_exists p
  rw [YRestore.support_eq h];exact least p h

theorem position_iff (b : ∀ c ∈ bs, Permitted c) (k : Sorted bs) :
    (∀ ⦃left c right⦄, bs = left ++ c :: right → K c ≤ left) ↔ Strict bs := by
  rw [←max_test b k]
  constructor
  · intro h left c right e v m
    have f := formula (b c (e.symm ▸ List.mem_append_right _ List.mem_cons_self))
    exact (m.unique f).trans_le (h e)
  intro h left c right e
  exact h e _ (formula (b c (e.symm ▸ List.mem_append_right _ List.mem_cons_self)))

theorem image : (∃! s : Expr, Epsilon s ∧ LetterRun.entry s.val = bs) ↔
    bs ≠ [] ∧ (∀ c ∈ bs, Native c) ∧ Sorted bs ∧
      ∀ c ∈ bs, ∀ z, CnfLeaf c z → Before (LetterRun.entry z) bs := by
  rw [←LetterRun.image]
  cases bs with
  | nil =>
    exact iff_of_false (by rintro ⟨_,_,_,⟨_,_,_,e,_⟩,_⟩;cases e) (fun h => h.1 rfl)
  | cons w bs =>
    rw [entry_image,R5ZYFirst.entry_iff,and_iff_right (List.cons_ne_nil _ _)]
    simp only [native_iff]

theorem decode (b : ∀ c ∈ w :: bs, Native c) (q : Sorted (w :: bs))
    (k : ∀ c ∈ w :: bs, ∀ z, CnfLeaf c z → Before (LetterRun.entry z) (w :: bs)) :
    ∃ s : Expr, Epsilon s ∧ LetterRun.entry s.val = w :: bs ∧ YRestore.restoreY (w :: bs) = s.val := by
  obtain ⟨s,⟨e,g⟩,_⟩ := R5ZYFirst.image.mpr ⟨List.cons_ne_nil _ _,b,q,k⟩
  exact ⟨s,e,g,YRestore.restore_entry e ((LetterRun.graph e).mp g)⟩

theorem winner_empty (b : Native w) (win : best w [1,2] < YRestore.anchorY w) :
    K w = [] ∧ Admissible [w] := by
  have p := native_permitted.mp b
  obtain ⟨t,h⟩ := run_exists p
  obtain ⟨v,a,r⟩ := h
  rw [YRestore.anchor_eq a] at win
  have g := (first_cut (native_iff.mp b) a win).mpr (anchor (native_iff.mp b))
  obtain ⟨cs,k,m⟩ := first_code g (show RunSupport w t from ⟨v,a,r⟩)
  exact ⟨by rw [K,YRestore.support_eq (show RunSupport w t from ⟨v,a,r⟩),code_eq k,m],g⟩

/-- 最大材料 J 总是相对标准，包含两边打平及底词。 -/
theorem best_relative (b : Native w) : ∃ s : Expr,
    s.val = best w (YRestore.anchorY w) ∧ BaseStrong s ∧ Relative s := by
  have p := native_permitted.mp b
  obtain ⟨_,⟨s,a,_⟩⟩ := run_exists p
  obtain ⟨_,k,_⟩ := permitted_data p a
  rw [YRestore.anchor_eq a,best_split k]
  rcases le_or_gt s.val (best w [1,2]) with l|l
  · rw [max_eq_right l]
    rcases (material_max p).1 with e|⟨u,z,y⟩
    · refine ⟨(OmegaY.PTO.root 0).val,e.symm,.inl rfl,?_⟩
      intro r d j y f
      have c := f.bound_end;rw [code_n] at c
      change j+d < 2 at c;have := f.width;have := f.start;omega
    exact ⟨_,y,.inr (zone_strong z).1,(zone_strong z).2⟩
  exact ⟨_,(max_eq_left l.le).symm,k,winner_relative (native_iff.mp b) a l⟩

theorem winner_head (b : Native w) (a : AnchorY w s) (l : best w [1,2] ≤ s.val) :
    Relative s ∧ YRestore.support w = (headWord s).val := by
  obtain ⟨t,e,_,q⟩ := best_relative b
  have p := native_permitted.mp b
  obtain ⟨d₀,k,_⟩ := permitted_data p a
  rw [YRestore.anchor_eq a,best_split k,max_eq_left l] at e
  refine ⟨(show t = s from Subtype.ext e) ▸ q,?_⟩
  rw [YRestore.support,YRestore.anchor_eq a,best_split k,max_eq_left l]
  rcases k with h|h
  · change _ = s.val.take (s.val.idxOf 4);rw [h];rfl
  obtain ⟨v,y,_⟩ := materialized (high_base (.inr h)) w
  have z : keep w (chunks s) = [] := by
    cases r : chunks s with
    | nil => rfl
    | cons c cs => simp [R5ZYZone.keep,(chunks_lt (c:=c) (native_iff.mp b) a (by rw [r];exact List.mem_cons_self)).not_ge]
  rw [←y,(clipped d₀ h y).1,z];simp

end R5ZYFirst
