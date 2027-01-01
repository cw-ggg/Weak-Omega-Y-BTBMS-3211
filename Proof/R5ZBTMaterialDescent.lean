import R5ZBTMaterialReached

/-! 实际叶、严格支撑、子码字母与原生秩的严格下降。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {b d a : Forest} {x y : Cut} {w : List Forest}

/-- 一个实际调用先进入整张去重表中的一枚叶，再取它的一个双裸字母。 -/
def Subletter (b d : Forest) := Supplied d ∧ ∃ a ∈ atoms d, b ∈ scanLetters a

theorem descent (u : Supplied d) (m : a ∈ atoms d) (k : b ∈ scanLetters a) :
    Supplied b ∧ mu b < mu d := by
  obtain ⟨e,rfl,s⟩ := sound (standard u) m
  refine ⟨?_,shorter u.1.1 m (.inr k)⟩
  rw [scan_letters ((strong_raw _).mp s.1).1] at k
  exact supplied s.1 k

theorem subletter_iff (u : Supplied d) : Subletter b d ↔ ∃ e, Occurs d e ∧ b ∈ letters e.val.val := by
  constructor
  · rintro ⟨_,a,m,k⟩
    obtain ⟨e,rfl,s⟩ := sound (standard u) m
    rw [scan_letters ((strong_raw _).mp s.1).1] at k
    exact ⟨e,m,k⟩
  rintro ⟨e,h,k⟩
  exact ⟨u,_,h,by rw [scan_letters ((strong_raw _).mp (epsilon (standard u) h).1).1];exact k⟩

theorem subletter_wf : WellFounded Subletter := by
  apply Subrelation.wf _ (measure mu).wf
  rintro b d ⟨u,a,m,k⟩;exact (descent u m k).2

theorem strict_subletter (u : Supplied d) (m : b ∈ strictSupport d) : Subletter b d := by
  rw [strict u,readSupport] at m
  cases e : (atoms d).getLast? with
  | none => rw [e] at m;contradiction
  | some a =>
    rw [e] at m
    exact ⟨u,_,List.mem_of_mem_getLast? e,(List.takeWhile_prefix _).subset m⟩

theorem strict_descent (u : Supplied d) (m : b ∈ strictSupport d) : Supplied b ∧ mu b < mu d := by
  obtain ⟨_,_,h,k⟩ := strict_subletter u m
  exact descent u h k

theorem induction {P : Forest → Prop}
    (step : ∀ d, Supplied d → (∀ a ∈ atoms d, ∀ b ∈ scanLetters a, P b) → P d)
    (u : Supplied d) : P d := by
  induction d using subletter_wf.induction with
  | h d ih => exact step _ u (fun a m b k => ih _ ⟨u,a,m,k⟩ (descent u m k).1)

theorem test (o : Desc w) (u : ∀ d ∈ w, Supplied d) : Test w ↔ LeafTest Occurs w :=
  leaf_test o (fun _ m => leaves (u _ m))

theorem image (u : ∀ b ∈ d :: w, Supplied b) : Image (d :: w) ↔
    Desc (d :: w) ∧ Native (support d) ∧ LeafTest Occurs (d :: w) :=
  R5ZBTAdmit.leaf_image (fun _ m => data (u _ m))

theorem checked (u : ∀ b ∈ d :: w, Supplied b) : Image (d :: w) ↔
    Desc (d :: w) ∧ R5ZPaste.check (support d) = true ∧ LeafTest Occurs (d :: w) :=
  R5ZBTAdmit.checked_leaf (fun _ m => data (u _ m))

theorem actual (h : Image w) (m : d ∈ w) (t : a ∈ atoms d) :
    leaf a ∧ Image (scanLetters a) ∧ scanLetters a < w ∧
    ∀ b ∈ scanLetters a, Supplied b ∧ mu b < mu d := by
  have u : ∀ d ∈ w, Supplied d := by
    obtain ⟨x,s,rfl⟩ := h
    rw [scan_letters ((strong_raw _).mp s.1).1];exact fun _ m => supplied s.1 m
  obtain ⟨e,rfl,s⟩ := sound (standard (u d m)) t
  refine ⟨s,⟨e,s,rfl⟩,?_,fun _ k => descent (u d m) t k⟩
  cases w with
  | nil => contradiction
  | cons => exact ((image u).mp h).2.2 d m e t

theorem actual_rank (s : leaf x.val.val) (m : d ∈ scanLetters x.val.val) (h : Occurs d y) :
    R5TriProbe.R y < R5TriProbe.R x := by
  obtain ⟨l,_,k,_⟩ := actual (a:=y.val.val) ⟨x,s,rfl⟩ m h
  rw [scan_letters ((strong_raw _).mp l.1).1,scan_letters ((strong_raw _).mp s.1).1] at k
  exact (letters_rank l.1 s.1).mp k
end R5ZBTMaterial
