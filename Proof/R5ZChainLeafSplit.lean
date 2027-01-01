import R5ZChainLeafHeight

/-! 任意较小秩的同父附高可由末头直接写出任意正份。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.HZY.Height
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut below)
open R5PointAnchor (code child Live Spine)
open R5Series (Exit)
open R5TriProbe (R)
open Ordinal
noncomputable section
variable {x y z : Cut} {b : Expr} {c : Column} {r i : ℕ}

def copies (b : Expr) (c : Column) (r : ℕ) (x : Cut) (n : ℕ) := b.snoc
  (TBMS.Floor.refine c r (List.replicate (n+1) (J (b.columns.length+1) x)))

theorem one (b : Expr) (c : Column) (r : ℕ) (x : Cut) : copies b c r x 0 = put b c r x := rfl

theorem ordinal_eq (e : R x = R y) : x = y := by
  letI := R5WEqualityWindow.orderF
  apply Ordinal.typein_injective below;rw [← R5TriProbe.position,← R5TriProbe.position,e]

theorem emit {u : Expr} (e : code x = u.snoc .nil) (n : ℕ) :
    ∃ k, Raw.fs (put b c r x) k = some (copies b c r (child x 0) n) := by
  by_cases f : c = .nil
  · exact ⟨n,by rw [split e,if_pos f];rfl⟩
  exact ⟨n+1,by rw [split e,if_neg f];rfl⟩

theorem write (l : R y < R x) (n : ℕ) : Relation.TransGen Raw.Step (copies b c r y n) (put b c r x) := by
  induction x using R5WEqualityWindow.orderF.wf.induction with
  | h x ih =>
    have ne : put b c r x ≠ .nil := by simp [put]
    rcases R5PointAnchor.split_word (code x) with z|⟨u,e⟩|v
    · rw [R5PointAnchor.rank_nil z] at l;exact (not_lt_of_ge zero_le l).elim
    · rw [R5PointAnchor.rank_last e,Order.lt_succ_iff] at l
      rcases l.eq_or_lt with q|q
      · obtain rfl := ordinal_eq q;exact .single ⟨ne,emit e n⟩
      exact (ih _ (R5PointAnchor.prior (by simp [e]) 0) q).tail ⟨ne,emit e 0⟩
    rw [R5PointAnchor.rank_limit v,Ordinal.lt_iSup_iff] at l
    obtain ⟨k,l⟩ := l
    exact (ih _ (R5PointAnchor.prior v.ne k) l).tail ⟨ne,k,live v k⟩

theorem written {u : Expr} (h : code z = u) {v : Expr} (p : Relation.TransGen Raw.Step v u) :
    ∃ t : Cut, code t = v ∧ R t < R z := by
  obtain ⟨w,q,ne,k,e⟩ := Relation.TransGen.tail'_iff.mp p
  rw [← h] at ne e
  have r := R5PointAnchor.next_code e
  rw [← r] at q
  obtain ⟨t,g,l⟩ := R5PointAnchor.of_path q
  exact ⟨t,g,l.trans_lt (R5PointAnchor.smaller ne _)⟩

theorem supply (h : code z = put b c r x) (l : R y < R x) (n : ℕ) :
    ∃ t : Cut, code t = copies b c r y n ∧ R t < R z := written h (write l n)

theorem obtain_rank {α : Ordinal.{0}} (h : α < R x) : ∃ y : Cut, R y = α := by
  letI := R5WEqualityWindow.orderF
  rw [R5TriProbe.position] at h
  obtain ⟨y,e⟩ := typein_surj below (h.trans (typein_lt_type below x))
  exact ⟨y,(R5TriProbe.position _).trans e⟩
end
end R5ZChain.HZY.Height
