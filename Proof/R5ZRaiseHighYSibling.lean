import R5ZRaiseHighYChild
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZRaiseHighY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY R5ZRaisedInsideY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

theorem emit_cons (w : Word) (ds : Blocks) (z : Word) (m₀ : 7 ≤ m) :
    emit (.hole m (w::ds) z) = w.map (· + (m-2)) ++ emit (.hole m ds z) := by
  rw [emit,kidsOut,List.flatten_cons,List.map_append,List.append_assoc,emit,kidsOut]
  congr 1;apply List.map_congr_left;intro i _;omega

theorem emit_stop (m₀ : 7 ≤ m) (p : Pieces ds) (v : Point z) (s : R5ZZoneYRun.Stop m tail) :
    R5ZZoneYRun.Stop (4+(m-2)) (emit (.hole m ds z) ++ tail) := by
  cases ds with
  | nil =>
    change R5ZZoneYRun.Stop _ (lowOut m z ++ tail)
    rcases (low_out v m).2.2 with e|⟨_,e⟩
    · rw [e,List.nil_append];exact fun i h => (s _ h).trans (by omega)
    rw [e];simp [R5ZZoneYRun.Stop];omega
  | cons w ds =>
    obtain ⟨a,rfl,_⟩ := p.head
    rw [emit_cons _ _ _ m₀];exact fun _ h => (Option.some.inj h).symm.le

/-- 允许相邻孩子相同。相同时须继续比较余列。 -/
theorem suffix (m₀ : 7 ≤ m) (p : Pieces (w::ds)) (v : Point z) (s : R5ZZoneYRun.Stop m tail)
    (k : Sorted (w::ds)) : emit (.hole m ds z) ++ tail ≤ emit (.hole m (w::ds) z) ++ tail := by
  induction ds generalizing w with
  | nil =>
    obtain ⟨_,rfl,_⟩ := p.head
    rw [emit_cons _ _ _ m₀,List.append_assoc]
    change lowOut m z ++ tail ≤ (4+(m-2))::_
    rcases (low_out v m).2.2 with e|⟨_,e⟩
    · rw [e,List.nil_append];cases tail with
      | nil => exact le_of_lt List.Lex.nil
      | cons x => exact le_of_lt (List.Lex.rel (by have := s x rfl;omega))
    rw [e];exact le_of_lt (List.Lex.rel (by omega))
  | cons x ds ih =>
    have l : x ≤ w := le_of_not_gt ((List.pairwise_cons.mp k).1 _ List.mem_cons_self)
    rw [emit_cons w _ _ m₀,List.append_assoc]
    rcases l.eq_or_lt with rfl|l
    · have a := ih p.tail (List.pairwise_cons.mp k).2
      conv => lhs;rw [emit_cons _ _ _ m₀,List.append_assoc]
      exact le_of_not_gt (fun y => a.not_gt ((R5Z.Thin.lex_left _ _ _).mp y))
    obtain ⟨u,rfl,h⟩ := p.head
    obtain ⟨v',rfl,_⟩ := p.tail.head
    have big : Above (4+(m-2)) (u.map (· + (m-2))) := by
      intro i b;obtain ⟨_,e,rfl⟩ := List.mem_map.mp b;exact Nat.add_lt_add_right (h _ e) _
    conv => lhs;rw [emit_cons _ _ _ m₀,List.append_assoc]
    exact le_of_lt (List.Lex.cons (extend_lt (emit_stop m₀ p.tail.tail v s) big
      ((R5Z.Thin.lex_shift _ _ _).mpr (List.lex_cons_iff.mp l))))

theorem next_owner (p : Double w) (m₀ : 7 ≤ m) (o : owner pre (m+2) = some m) :
    owner (pre ++ w.map (· + (m-2))) (leading m ds) = some m := by
  have n : (w.map (· + (m-2))).reverse.find? (· < leading m ds) = none := by
    refine List.find?_eq_none.mpr ?_
    intro i h;obtain ⟨a,k,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    obtain ⟨_,rfl,b⟩ := p
    have := (lead_range m ds).2
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp k with rfl|k
    · omega
    have := b _ k;omega
  rw [owner,List.reverse_append,List.find?_append,n]
  exact owner_lower o (lead_range m ds).1 (lead_range m ds).2
end R5ZRaiseHighY
