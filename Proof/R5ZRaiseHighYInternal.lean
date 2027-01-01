import R5ZRaiseHighYRoute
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

theorem transfer (q : Route s t book 0 0 n f g) (a : Grid s n f) (b : Grid t n g)
    (one : f 1 = 1) (o : Tables book) (h : Input s) (h' : Input t)
    (loc : Located s 0 n f) (safe : Failure.Local (code t) 2) : Failure.Local (code s) 2 := by
  by_contra bad
  obtain ⟨i,k,j,l,y,sh⟩ := shortest bad
  have w := y.bound_end;rw [code_n] at w
  have ij := y.start
  obtain ⟨r,rn,fr⟩ := (loc i (Nat.zero_le _) (by omega)).resolve_right (fun c => c.2.1 sh y)
  have x₀ : ¬ Hidden s (i+k) := by
    intro c
    rcases l.eq_or_lt with e|e
    · rw [←e] at c y;exact c.2.2 sh rfl y
    have bit := (q.kept rn).2.1 (by omega)
    rw [fr] at bit;exact c.1 ((R5Z.Thin.over_return y e).mp bit)
  obtain ⟨x,xn,fx⟩ := (loc (i+k) (Nat.zero_le _) (by omega)).resolve_right x₀
  have r₀ : 2 ≤ r := a.mono.lt_iff_lt.mp (by rw [one,fr];exact l : f 1 < f r)
  have pos := y.width
  have rx := a.mono.lt_iff_lt.mp (show f r < f x by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le rx.le
  have rr := b.mono rx
  obtain ⟨L,gl⟩ := Nat.exists_eq_add_of_le rr.le
  obtain ⟨_,left,right⟩ := q.common a b
  have ret : (code s).Return (f r) (f (r+d)) := by rw [fr,fx];exact R5Z.Thin.over_return y
  have old := right.forward (left.back rn xn ret)
  have end₀ := (b.mono xn).trans_eq (b.size.trans (code_n _).symm)
  rw [gl] at old end₀
  obtain ⟨u,pu⟩ := prediction (code_order _) y.width (by rw [code_n];omega) (R5Z.Thin.over_return y)
  obtain ⟨v,pv⟩ := prediction (code_order _) (by omega : 0 < L) end₀ old
  have lt := pu.fails.mp ⟨_,y⟩
  rw [←fr] at pu
  have cmp := q.compare a b o.order h h' r₀ (by omega) xn (by omega) gl pu pv
  obtain ⟨_,over⟩ := pv.fails.mpr (cmp.mp lt)
  exact safe (r₀.trans b.mono.le_apply) over

theorem internal {bs : Blocks} (p : Candidate book bs w) (o : Tables book) (k : Below book w) :
    Internal w := by
  obtain ⟨b,rfl,hi⟩ := p.shape
  obtain ⟨z,h,_,_,tr,_⟩ := p.trace
  have sh : Double (4::b) := ⟨_,rfl,fun _ m => (by decide : 4 < 6).trans (hi _ m)⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  obtain ⟨sh',t,e',safe⟩ := h.1
  have h₀ := input_raw e sh
  have h₁ := input_raw e' sh'
  have eq : s.val.drop 2 = 4::b := by rw [e];rfl
  obtain ⟨n,f,g,q,a⟩ := located_route (pre:=[4]) (post:=[4]) o (eq.symm ▸ k) (eq.symm ▸ p.shape)
    h₀ h₁ tr List.mem_cons_self (by intro i _ y z;change i < 3 at z;omega)
    (fun _ m => (by decide : 4 < 6).trans (hi _ m)) (fun _ _ _ _ => rfl) e e'
  change Route s t _ 3 3 n f g at q
  change Located s 3 n f at a
  have q₂ := q.keep (i:=2) (j:=2) (h₀.four.trans h₁.four.symm) (by omega)
    (fun _ => by rw [e,e'];exact tr)
  have q₁ := q₂.keep (i:=1) (j:=1) (by rw [e,e'];rfl) (by omega) (by omega)
  have q₀ := q₁.keep (i:=0) (j:=0) (by rw [e,e'];rfl) (by omega) (by omega)
  obtain ⟨l,r⟩ := q₀.lines
  exact ⟨sh,s,e,transfer q₀ (l.grid rfl) (r.grid rfl) rfl o h₀ h₁
    (keep_located (keep_located (keep_located a))) safe⟩
end R5ZRaiseHighY
