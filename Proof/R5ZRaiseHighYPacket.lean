import R5ZRaiseHighYSibling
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

def Hidden (s : Expr) (j : ℕ) : Prop :=
  (¬(code s) second 2 j) ∧
  (∀ ⦃d i⦄, Shortest s d → ¬(code s).Over j d i) ∧
  ∀ ⦃d i⦄, Shortest s d → j = 2+d → ¬(code s).Over 2 d i

theorem low_hidden (h : Input s) (m₀ : 7 ≤ m) (v : Point z) (st : R5ZZoneYRun.Stop m tail)
    (k : 4 ∈ pre) (o : owner (fullHead pre) (m+1) = some m)
    (eq : s.val = fullHead pre ++ lowOut m z ++ tail)
    (j₀ : (fullHead pre).length ≤ j) (j₁ : j < (fullHead pre ++ lowOut m z).length) :
    Hidden s j ∧ ¬(code s) second 1 j := by
  rcases (low_out v m).2.2 with e|⟨_,e⟩
  · rw [e,List.append_nil] at j₁;omega
  have q := (low_out v m).1
  obtain ⟨t,l,r⟩ := R5ZRenameY.low_relative v e
  rw [e] at q eq j₁
  have b := weak_cell h k m₀ o (by rw [←List.append_assoc];exact eq) (fun _ m => q _ (.tail _ m)) j₀ j₁
  refine ⟨⟨fun y => b (Table.trans (slot_four h.strong h.first).1 y),?_,?_⟩,b⟩
  · intro d i _ y
    exact R5ZRenameY.piece_safe (z:=[1,2]) h.strong (R5ZRenameY.full_owner k (by omega) o)
      (by decide) eq (fun _ m => q _ (.tail _ m)) st j₀ j₁ l r y
  intro d i _ e y
  rw [e] at b
  exact b ((R5Z.Thin.over_return y Nat.one_lt_two).mp (slot_four h.strong h.first).1)

theorem packet (h : Input s) (m₀ : 7 ≤ m) (v : Point z) (st : R5ZZoneYRun.Stop m tail)
    (k : 4 ∈ pre) (o : owner (fullHead pre) (leading m ds) = some m)
    (eq : s.val = fullHead pre ++ emit (.hole m ds z) ++ tail)
    (c : Clear s (fullHead pre).length) (a : LettersOK ds) (f : Sorted ds)
    (lt : ∀ w ∈ ds, w < s.val.drop 2)
    (j₀ : (fullHead pre).length ≤ j) (j₁ : j < (fullHead pre ++ emit (.hole m ds z)).length) :
    Hidden s j := by
  induction ds generalizing pre with
  | nil => exact (low_hidden h m₀ v st k o eq j₀ j₁).1
  | cons w ds ih =>
    let u := w.map (· + (m-2))
    let i := (fullHead pre).length
    let x := (fullHead pre ++ u).length
    let rest := emit (.hole m ds z) ++ tail
    have sh := a w List.mem_cons_self
    have p : Pieces (w::ds) := fun _ k => (a _ k).1
    have t₀ : ∃ t, u = (m+2)::t := by
      obtain ⟨t,rfl,_⟩ := sh.1;exact ⟨_,by unfold u;rw [List.map_cons,show 4+(m-2)=m+2 by omega]⟩
    change owner (fullHead pre) (m+2) = some m at o
    have eq' : s.val = fullHead pre ++ u ++ rest := by
      rw [eq,emit_cons _ _ _ m₀,List.append_assoc,List.append_assoc,List.append_assoc]
    have nx := next_owner (ds:=ds) sh.1 m₀ o
    have eq'' : s.val = fullHead (pre ++ u) ++ emit (.hole m ds z) ++ tail := by
      rw [eq',←List.append_assoc];rfl
    obtain ⟨t,r⟩ := t₀
    have eq₀ : s.val = fullHead pre ++ (m+2)::(t ++ rest) := by rw [eq',r,List.append_assoc];rfl
    obtain ⟨b,b₀,b₁,y,_,q⟩ := owner_at (R5ZRenameY.full_owner k (by omega) o) (z:=[1,2]) eq₀ (by decide)
    have b₂ : 2 < b := by
      have y' : num s.val 1 = 2 := by rw [eq₀];rfl
      have := h.four
      by_contra! l
      rcases l.eq_or_lt with rfl|l
      · omega
      rw [show b=1 by omega] at y;omega
    have j' : i < len s := by rw [len,eq₀];simp [i]
    have val : num s.val i = m+2 := at_append eq₀
    have peak := plus_two (x:=i) h b₂.le b₁ j'
      (fun i a h => by have := q _ a h;omega)
      (fun i v u => c v u.lt le_rfl u) (by omega)
    have child : Child s i x := make_child h (b₂.trans b₁) peak sh eq'
      (emit_stop m₀ p.tail v st) (lt _ List.mem_cons_self)
    have live := child.live
    have k' : 4 ∈ pre ++ u := List.mem_append_left _ k
    rcases lt_or_ge j x with l|l
    case inr =>
      apply ih k' nx eq'' _ (fun _ m => a _ (.tail _ m)) (List.pairwise_cons.mp f).2
        (fun _ m => lt _ (.tail _ m)) l
      · rw [emit_cons _ _ _ m₀,←List.append_assoc] at j₁;exact j₁
      intro r d y z t g
      exact (lt_or_ge r i).elim (fun b => c y b (live.le.trans t) g)
        (fun b => (child.out b z t g).elim)
    refine ⟨child.low h j₀ l,?_,?_⟩
    case refine_2 =>
      intro d j' sh e ov;subst j;exact child.no_root h ov sh j₀ l
    intro d a' sh' ov
    obtain ⟨rfl,lx⟩ := child.inside ov j₀ l
    have nxt : s.val.drop x ≤ s.val.drop i := by
      have left : s.val.drop x = rest := by rw [eq'];exact List.drop_left
      have right : s.val.drop i = emit (.hole m (w::ds) z) ++ tail := by
        rw [eq,List.append_assoc];exact List.drop_left
      rw [left,right];exact suffix m₀ p v st f
    cases ds with
    | cons d' ds =>
      have i₀ := child.pos
      have val' : num s.val x = m+2 := by
        obtain ⟨_,rfl,_⟩ := p.tail.head
        rw [emit_cons _ _ _ m₀,List.append_assoc,List.append_assoc,List.map_cons,List.cons_append] at eq''
        exact (at_append eq'').trans (by omega)
      apply gap_safe ov sh' i₀.le child.free (by omega) (by omega)
      · rw [Nat.add_sub_of_le live.le,val,val']
      rw [Nat.add_sub_of_le live.le];exact nxt
    | nil =>
      have high := (R5Z.Thin.over_return ov (show 1 < i by have := child.pos;omega)).mp child.peak.bit
      rcases lt_or_ge (i+d) (fullHead (pre ++ u) ++ lowOut m z).length with low|out
      · exact (low_hidden h m₀ v st k' nx eq'' lx low).2 high
      let end₀ := (fullHead (pre ++ u) ++ lowOut m z).length
      have touchb : (code s).Touch b i := by
        apply under_digits (show b < i from b₁) j'
        intro j t l;rcases l.eq_or_lt with rfl|l
        · omega
        have := q _ t l;omega
      obtain ⟨_,bit⟩ := touchb
      have hit := touch ((R5Z.Thin.over_return ov (show b < i from b₁)).mp bit)
      have last : x ≤ end₀ := (List.prefix_append (fullHead (pre ++ u)) (lowOut m z)).length_le
      have l₀ : b < i := b₁
      have z₀ := larger ((code_order _).interval hit (l₀.trans_le (live.le.trans last)) out)
      change s.val = fullHead (pre ++ u) ++ lowOut m z ++ tail at eq''
      cases tail with
      | nil => have := hit.bound;rw [code_n,len,eq'',List.append_nil] at this;omega
      | cons => rw [at_append eq''] at z₀;have := st _ rfl;omega
end R5ZRaiseHighY
