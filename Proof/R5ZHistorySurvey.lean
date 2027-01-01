import R5ZHistoryInner
/-! §6.4 真实投影和末路补全产生的全部列，含多层嵌套和重复整件抄入。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {w p q z i d : ℕ} {A B P R T U : Stack} {H V F J K G : Forest} {a b c l : Column}

theorem survey (le : w < A.length) (a : Formed V) (e : Finish A (project w V) G) :
    Ready w A V G := by
  induction a generalizing A G with
  | @node X ne ok ih =>
    intro B u Y v
    obtain ⟨P,l,p,J,q,H,c,R,r,k,t⟩ := last_origin (.node ne ok) e (place_present v)
    obtain ⟨K,_,inner,fin⟩ := finish_split t
    obtain ⟨T,rfl,tail⟩ := fin.split
    rw [r]
    rcases v.cases' with ⟨_,m,rfl⟩|⟨Z,b,U,d,F,W,m,h,y,rfl⟩
    · exact index_horizontal le k t tail m
    have last : InnerCases w A (original w P l q H c R) P (l ++ [(p,K)]) := by
      apply inner_last le k inner
      have mem : move w 1 l ++ (q,H)::c ∈ X := by
        rw [Tree.node.inj r];simp
      exact fun f => ih _ mem (q,H) (by simp) (by simp;omega) f
    rcases locate m with ⟨L,rfl,_⟩|⟨rfl,rfl,_⟩|⟨L,rfl,r⟩
    · exact inner_prefix (A := A) le _ _ (show Z ++ b::L = Z ++ b::L from rfl) _ _ _ _ _ h y
    · exact last _ _ _ _ _ h y
    rcases tail with rfl|rfl
    · simp at r
    exact back_copy last r _ _ _ _ _ h y

theorem classify {t : Trail} (le : w < A.length) (a : Formed V) (e : Closes A (project w V) G)
    (v : View A.length G t i B c H) : Origin w A V B c H :=
  survey le a (.inr e) _ _ _ ⟨t,i,v⟩

theorem original_ready {E : Forest} {o : ColAddr} (std : IsStd E)
    (sub : V.cols ⊆ (Phys.body E o).cols) (le : w < A.length) (e : Closes A (project w V) G) :
    Ready w A V G :=
  survey le (Protect.shorter_formed (Protect.native_body_formed (std_inL std).2.1 o) sub) (.inr e)

end R5Z.History
