import R5ZChainZeroSkip

/-! 到控制点前逐次下降，固定未付款列和动态壳。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal Payment
noncomputable section
variable {g j : ℕ} {z y x t : Cut} {b : Expr} {cs : List Column}

variable {i u r d n : ℕ} {c a : Column} {es : List Entry}

def fire (b : Expr) (j r : ℕ) := b.snoc ((shell b (j+1) (child C j)).snoc r .nil)

theorem jump (h : code z = fire b j (i+1)) (f : b.columns[i]? = some c) (q : Donor (j+1) i c) :
    ∃ t, code t = fire b j i ∧ R t < R z := by
  let a := shell b (j+1) (child C j)
  let d := b.columns.length+1-(i+1)
  have e : code (child z 1) = Expr.ofColumns (b.columns ++ packets b a (i+1) c 1) := by
    apply R5PointAnchor.next_code;rw [h];exact cut (Nat.succ_pos _) (by simpa using f) a _
  obtain ⟨H,es,m⟩ := skip q (List.getElem?_eq_some_iff.mp f).1.le j
  let D := Column.ofEntries (a.entries ++ (i,raise (i+1) d H) :: es.map (fun e => (e.1,raise (i+1) d e.2)))
  have k : R4Prefix.Path (b.snoc D) (code (child z 1)) := by
    apply R4Prefix.columns (R5PointAnchor.gen _)
    rw [e,TBMSY.Band.list_columns,Expr.columns,packets]
    change _ <+: _ ++ (burst _ _ a _ _ 0 ++ [])
    rw [List.append_nil,burst,Nat.zero_mul,fixedCol]
    simp only [zero_add,one_mul]
    unfold a;rw [m,List.map_cons]
    refine ⟨(b.columns.drop (i+1)).map (raiseColumn (i+1) d),?_⟩
    rw [List.append_assoc];rfl
  have o : R4Prefix.Path (fire b j i) (b.snoc D) := by
    apply R4Prefix.head_bare (x:=raise (i+1) d H) (R4Prefix.generated (R5PointAnchor.gen _) k)
    unfold D;rw [TBMS.Geometry.entries_of_list,Column.entries]
    refine ⟨es.map (fun e => (e.1,raise (i+1) d e.2)),?_⟩
    rw [List.append_assoc];rfl
  obtain ⟨t,u,l⟩ := R5PointAnchor.of_path (o.trans k)
  exact ⟨_,u,l.trans_lt (R5PointAnchor.smaller (by simp [h,fire]) _)⟩

def Route (j : ℕ) (b : Expr) := ∀ i, j+3 ≤ i → i < b.columns.length →
    ∃ c, b.columns[i]? = some c ∧ Donor (j+1) i c

theorem down (h : code z = fire b j r) (q : Route j b) (l : j+3 ≤ r) (u : r ≤ b.columns.length) :
    ∃ t, code t = fire b j (j+3) ∧ R t ≤ R z := by
  induction r,l using Nat.le_induction generalizing z with
  | base => exact ⟨_,h,le_rfl⟩
  | succ i l ih =>
    obtain ⟨c,f,a⟩ := q _ l u
    obtain ⟨t,y,w⟩ := jump h f a
    obtain ⟨v,e,k⟩ := ih y (by omega)
    exact ⟨_,e,k.trans w.le⟩

theorem route {T : OmegaY.Normalization.Scale.Table} {s : List ℕ} (m : Cover (j+1) T s b)
    (w : Ledger j b s.length) : Route j b := by
  induction m with
  | nil =>
    obtain ⟨cs,e,h,_⟩ := w
    have f : cs = [] := List.length_eq_zero_iff.mp h
    intro i p u
    rw [e,f,List.append_nil,Cap.size] at u
    obtain rfl : i = j+3 := by omega
    rw [e,f,List.append_nil,Cap.grow,Expr.columns,← Cap.size (j+2),List.getElem?_concat_length,Cap.size]
    exact ⟨_,rfl,_,Nat.le_succ _,Nat.lt_succ_self _,List.prefix_refl _⟩
  | @cons _ a s b c y _ l _ h ih =>
    intro i p u
    rw [Expr.columns,List.length_append,List.length_singleton] at u
    rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|k
    · rw [Expr.columns,List.getElem?_concat_length]
      exact ⟨_,rfl,j+1,le_rfl,by omega, (List.prefix_append _ [(b.columns.length,Height.J (b.columns.length+1) y)]).trans h⟩
    rw [Expr.columns,List.getElem?_append_left k];exact ih w.pop i p k
end
end R5ZChain.HZY.Zero
