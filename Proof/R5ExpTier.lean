import R5ExpChange

/-! 高位种子替换的双侧公式及其精确开上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace R5Global.Exponents.Tier
open R5Series
open R5Series.Figure (Data tierB)
open R5Global.Level (Slice slice J place unplace)
open R5Global.Power (Window WindowB tag low high Can)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5PointWeak.Seam (entry)
open R5Translator (EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {s t : GeneratedExpr} {x y : Cut} {p : Data} {K : ℕ}

def changeY (K : ℕ) (w : List ℕ) := low K ++ w.drop 2

def changeB (K : ℕ) (z : Forest) := place K (unplace z)

def move (p : Data) : Data := (changeY (tag p.1+1) p.1,changeB (tag p.1+1) p.2)

def stop (K : ℕ) := [1,K+5,2,K+6,4]

theorem header (a : Window K s.val.val) : s.val.val.take 2 = low K := by
  obtain ⟨_,v⟩ := Power.span a;exact (Power.header v).2

theorem raw (a : Window K t.val.val) (b : t.val.val.drop 2 = s.val.val.drop 2) :
    t.val.val = changeY K s.val.val :=
  (List.take_append_drop 2 _).symm.trans (congrArg₂ List.append (header a) b)

theorem endpoint (K : ℕ) : ∃ t : GeneratedExpr, Window (K+1) t.val.val ∧
    index t = J K ∧ t.val.val = stop K := by
  obtain ⟨B,b⟩ := Twins.endpoint K
  obtain ⟨t,rfl⟩ := b.two.real
  have h : index t = J K := b.rank.symm.trans (Twins.jump K)
  have w := win b.two (h.trans_lt (Twins.lt_jump K))
  refine ⟨t,w,h,?_⟩
  rw [raw w (s:=entry (K+2)) b.words,changeY,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)];rfl

theorem lt_stop (w : Window (K+1) t.val.val) : t.val.val < stop K ↔ index t < J K := by
  obtain ⟨u,a,r,d⟩ := endpoint K
  rw [← d,← R5Global.less,Level.equal w a,← r]

theorem lower (a : Window (K+1) t.val.val) (l : t.val.val < stop K) :
    ∃ s : GeneratedExpr, Window K s.val.val ∧ t.val.val = changeY (K+1) s.val.val := by
  obtain ⟨s,b,d⟩ := Level.of_lt ((lt_stop a).mp l)
  obtain ⟨u,w,v,e⟩ := Twins.attach b
  obtain rfl := Level.unique w a (v.trans d)
  exact ⟨_,b,raw w e⟩

theorem joint (a : Window K s.val.val) (r : rho s = R x) :
    ∃ t : GeneratedExpr, ∃ y : Cut, t.val.val = changeY (K+1) s.val.val ∧
    y.val.val = changeB (K+1) x.val.val ∧ rho t = R y ∧ Window (K+1) t.val.val ∧
    index t = index s ∧ t.val.val < stop K := by
  obtain ⟨t,w,d,f⟩ := Twins.attach a
  obtain ⟨v,e,_,u⟩ := Level.paired a r
  obtain ⟨y,m,n,_⟩ := Level.ordinary (K:=K+1) (x:=v)
    (e.trans_lt ((Level.bounded a).trans (Twins.lt_jump K)))
  refine ⟨t,y,raw w f,by rw [m,changeB,u],?_,w,d,(lt_stop w).mpr (d.trans_lt (Level.bounded a))⟩
  rw [← R5Series.core,(slice w).rank,n,e];unfold index at d;rw [d]

theorem tag_change (K : ℕ) (w : List ℕ) : tag (changeY K w) = K := by simp [tag,changeY,low]

theorem tag_up (p : Data) : tag (move p).1 = tag p.1+1 := tag_change _ _

theorem sound (a : EqualRank p.1 p.2) (w : Can p.1) :
    EqualRank (move p).1 (move p).2 ∧ Window (tag p.1+1) (move p).1 ∧ (move p).1 < stop (tag p.1) := by
  obtain ⟨s,x,e,f,r⟩ := a
  rw [← e] at w
  unfold move;dsimp only;rw [← e,← f]
  obtain ⟨t,y,u,v,d,z,_,h⟩ := joint w r
  rw [← u,← v];exact ⟨⟨_,_,rfl,rfl,d⟩,z,h⟩

theorem downY (a : EqualRank p.1 p.2) (w : Can p.1) :
    changeY (tag (move p).1-1) (move p).1 = p.1 := by
  obtain ⟨s,_,e,_⟩ := a
  rw [← e] at w
  rw [tag_up,Nat.add_sub_cancel]
  change low (tag p.1) ++ (low _ ++ p.1.drop 2).drop 2 = _
  rw [show (2:ℕ) = (low (tag p.1+1)).length from rfl,List.drop_left,← e,← header w];exact List.take_append_drop 2 _

theorem tier_up (a : EqualRank p.1 p.2) (w : Can p.1) : tierB (move p).2 = tag p.1+1 := by
  have h := sound a w
  exact (wide (p:=move p) h.1 h.2.1).2.2.2.2

theorem downB (a : EqualRank p.1 p.2) (w : Can p.1) :
    changeB (tierB (move p).2-1) (move p).2 = p.2 := by
  rw [tier_up a w,Nat.add_sub_cancel]
  change place _ (unplace (place _ (unplace p.2))) = p.2
  rw [Level.recover,← (wide a w).2.2.2.1]

theorem size (a : EqualRank p.1 p.2) (w : Can p.1) :
    (move p).1.length = p.1.length ∧ (move p).2.cols.length = p.2.cols.length := by
  obtain ⟨u,_,k,_⟩ := wide a w
  unfold move;dsimp only
  rw [changeB,sizeB,k,changeY,low,List.length_append,List.length_drop]
  simp only [List.length_cons,List.length_nil];exact ⟨by omega,trivial⟩

end R5Global.Exponents.Tier
