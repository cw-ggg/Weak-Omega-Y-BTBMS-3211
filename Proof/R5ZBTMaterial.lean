import R5ZBTMaterialDescent

/-! 普通弱区的无附加材料假设接口。 -/
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
variable {d a b : Forest} {w : List Forest}

theorem ordinary (u : Supplied d) : Standard d ∧ Upper d ∧ Reached d ∧
    LeafFormula Occurs d ∧ strictSupport d = readSupport d :=
  ⟨standard u,upper u,reached u,leaves u,strict u⟩

/-- 按实际去重表逐项检查，与量化原生 ε 点的测试一致。 -/
def TableTest (w : List Forest) := ∀ d ∈ w, ∀ a ∈ atoms d, scanLetters a < w

theorem table_iff (u : ∀ d ∈ w, Supplied d) : LeafTest Occurs w ↔ TableTest w := by
  constructor
  · intro h d m a t
    obtain ⟨e,rfl,_⟩ := sound (standard (u _ m)) t
    exact h _ m e t
  exact fun h d m e t => h d m _ t

theorem ordinary_test (o : Desc w) (u : ∀ d ∈ w, Supplied d) : Test w ↔ TableTest w :=
  (test o u).trans (table_iff u)

theorem ordinary_image : Image (d :: w) ↔ Desc (d :: w) ∧ (∀ b ∈ d :: w, Supplied b) ∧
    R5ZPaste.check (support d) = true ∧ TableTest (d :: w) := by
  constructor
  · intro h
    obtain ⟨_,u,_⟩ := R5ZBTAdmit.read_iff.mp h
    obtain ⟨l,k,t⟩ := (checked u).mp h
    exact ⟨l,u,k,(table_iff u).mp t⟩
  rintro ⟨l,u,k,t⟩
  exact (checked u).mpr ⟨l,k,(table_iff u).mpr t⟩
end R5ZBTMaterial
