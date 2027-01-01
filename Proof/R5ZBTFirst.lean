import R5ZBTFirstWeak
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

/-! 对已有供应的普通双裸块，消去 (3.1) 及其严格支撑公式中的原生性前提。 -/
variable {w : List Forest} {a : Cut}

theorem best_native (u : Supplied d) : Native (best d) := by
  obtain ⟨p,_,_,h⟩ := R5ZPaste.supplied_iff.mp u
  rcases best_cases d with z|⟨m,t,v,e⟩
  · obtain ⟨x,b,_⟩ := R5ZBTAdmit.root_exists;exact ⟨x,z.trans b.symm⟩
  rcases strong_max p h t v with ⟨q,f⟩|l
  · exact weak_best u t v e f
  have b := (e.trans_le l).antisymm (best_primary p)
  rw [b];exact primary_native u b

theorem support_native (u : Supplied d) : Native (support d) := by
  obtain ⟨x,e⟩ := best_native u
  obtain ⟨ds,b⟩ := support_prefix u
  rw [e] at b
  obtain ⟨y,f,_⟩ := prefix_cut b.symm
  exact ⟨y,by rw [f,node_cols]⟩

theorem minimum (u : Supplied d) (h : Least d a) : support d = a.val.val :=
  (R5ZBTAdmit.eq_minimum u h).mp (support_native u)

theorem strict (u : Supplied d) (h : Least d a) : strictSupport d = above d (letters a.val.val) :=
  (R5ZBTAdmit.strict_exact (data u) h).mpr (support_native u)

theorem read (u : Supplied d) (h : Least d a) : readSupport d = above d (letters a.val.val) :=
  (R5ZBTAdmit.read_exact (data u) h).mpr (support_native u)

theorem singleton (u : Supplied d) : Image [d] ↔ LeafTest Occurs [d] :=
  (R5ZBTAdmit.singleton_exact (data u)).mpr (support_native u)

theorem image : Image (d::w) ↔ Desc (d::w) ∧ (∀ b ∈ d::w, Supplied b) ∧ LeafTest Occurs (d::w) := by
  constructor
  · intro h
    obtain ⟨l,v,_⟩ := R5ZBTAdmit.read_iff.mp h
    exact ⟨l,v,((R5ZBTAdmit.leaf_image (fun b m => data (v b m))).mp h).2.2⟩
  rintro ⟨l,v,t⟩
  exact (R5ZBTAdmit.leaf_image (fun b m => data (v b m))).mpr ⟨l,support_native (v d (.head _)),t⟩

theorem ordinary_image : Image (d::w) ↔ Desc (d::w) ∧ (∀ b ∈ d::w, Supplied b) ∧ TableTest (d::w) := by
  rw [image];apply and_congr_right;intro _;apply and_congr_right;exact table_iff

theorem least (u : Supplied d) : ∃! a : Cut, support d = a.val.val ∧ Least d a :=
  R5ZBTAdmit.least u (support_native u)

/-- 以真实最小许可写出的严格前段是所有实际 ε 叶的严格前段与空词的最大值。 -/
theorem leaf_max (u : Supplied d) (h : Least d a) :
    let K := above d (letters a.val.val)
    (∀ e, Occurs d e → above d (letters e.val.val) ≤ K) ∧
    (K = [] ∨ ∃ e, Occurs d e ∧ K = above d (letters e.val.val)) := by
  dsimp only
  rw [← strict u h]
  exact ⟨fun e t => ((leaves u).1 e t).2.2,(leaves u).2⟩

theorem word_minimum (u : Supplied d) :
    Image (readSupport d ++ [d]) ∧ ∀ v, Image (v ++ [d]) → readSupport d ≤ v := by
  obtain ⟨a,⟨_,h⟩,_⟩ := least u
  rw [read u h];exact R5ZBTAdmit.min_word u h

theorem strict_image : Image (d::w) ↔ Desc (d::w) ∧ (∀ b ∈ d::w, Supplied b) ∧ Test (d::w) := by
  rw [image];apply and_congr_right;intro h;apply and_congr_right;intro u;exact (test h u).symm
end R5ZBTFirst
