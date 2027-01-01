import R5ZChainArmsSplice

/-! 对任意长的弱降字移送整条路径。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open TBMS.Native TBMSY.BTBMS.NER WordPrice LetterBridge WeakE.Cover WeakE.Cover.Search
open LetterHeight (Row letters physical survivors move)
open WeakE (Segment)
variable {X Y : Segment} {i j x c p y n k : ℕ} {w v β δ : List Letter}

def Small (w : List Letter) (p : ℕ) := ∀ a ∈ w, Valid (p+1) a

theorem Small.mono (h : Small w p) (l : p ≤ i) : Small w i :=
  fun z m => valid_mono (h z m) (by omega)

theorem Small.fixed (h : Small w p) (l : p < c) : raisePrice x c k w = w := by
  apply List.map_congr_left (g:=id) (l:=w) (f:=move c (k*(x-c))) (fun z m =>
    LetterHeight.move_fixed (valid_mono (h z m) l) _) |>.trans
  exact List.map_id _

theorem shift_zero (x c : ℕ) (w : List Letter) : raisePrice x c 0 w = w := by
  have b : bump c 0 = id := by funext i;simp [bump]
  have eq : move c 0 = id := by
    funext z;cases z using WithBot.recBotCoe with
    | bot => rfl
    | coe a => simp [move,b]
  simp [raisePrice,eq]

theorem weaken (h : Route X w i j) (l : v ≤ w) : Route X v i j := by
  induction h with
  | single h => exact .single ⟨h.1,by obtain ⟨_,a,b,d,e,f,g,r,t,k⟩ := h;exact ⟨a,b,d,e,f,g,r,t,l.trans k⟩⟩
  | tail _ h ih =>
    obtain ⟨o,a,b,d,e,f,g,r,t,k⟩ := h
    exact ih.tail ⟨o,a,b,d,e,f,g,r,t,l.trans k⟩

theorem past (h : Route X w i j) (e : ∀ t, t ≤ i → Y.val.columns[t]? = X.val.columns[t]?) : Route Y w i j := by
  induction h with
  | single h => exact .single ⟨h.1,by obtain ⟨_,a,b,d,r,f,g,s,t,k⟩ := h;exact ⟨a,b,d,r,(e _ le_rfl).trans f,g,s,t,k⟩⟩
  | @tail j t prev h ih =>
    obtain ⟨o,a,b,d,r,f,g,s,u,z⟩ := h
    exact ih.tail ⟨o,a,b,d,r,(e _ (tail_le prev.to_reflTransGen)).trans f,g,s,u,z⟩

theorem earlier (h : Route X w i j) : j < i := by
  induction h with
  | single h => exact h.1
  | tail _ h ih => exact h.1.trans ih

theorem head_copy (h : Head X i j w) (e : Y.val.columns[i]? = X.val.columns[i]?) : Head Y i j w := by
  obtain ⟨o,a,b,d,r,f,g,s,u,z⟩ := h;exact ⟨o,a,b,d,r,e.trans f,g,s,u,z⟩

namespace Response
variable (r : Response X Y x c n δ)
include r

theorem across (l : k ≤ n) (h : Head X c j w) : Route Y w (slide x c k c) j := by
  induction k with
  | zero => rw [slide_zero];exact .single (head_copy h (r.keep _ r.left))
  | succ k ih =>
    have eq : slide x c (k+1) c = x+k*(x-c) := by
      change bump c _ c = _
      rw [bump,if_neg (lt_irrefl _),Nat.succ_mul];have := r.left;omega
    rw [eq]
    rcases r.root l h with u|u
    · exact .single u
    exact .head u (ih (by omega))

theorem hop (l : k ≤ n) (u : i < x) (d : Small w j) (h : Head X i j w) :
    Route Y (raisePrice x c k w) (slide x c k i) (slide x c k j) := by
  rcases lt_trichotomy i c with z|rfl|z
  · rw [d.fixed (h.1.trans z),show slide x c k j = j from if_pos (h.1.trans z),show slide x c k i = i from if_pos z]
    exact .single (head_copy h (r.keep _ u))
  · rw [d.fixed h.1,show slide x i k j = j from if_pos h.1];exact r.across l h
  cases k with
  | zero => rw [slide_zero,shift_zero];exact .single (head_copy h (r.keep _ u))
  | succ k => exact .single (r.body l z u h)

theorem carry (l : k ≤ n) (u : i < x) (d : Small w j) (h : Route X w i j) :
    Route Y (raisePrice x c k w) (slide x c k i) (slide x c k j) := by
  induction h with
  | single h => exact r.hop l u d h
  | tail t h ih => exact (ih (d.mono h.1.le)).trans (r.hop l ((earlier t).trans u) d h)

theorem join (l : k < n) (ne : w ≠ []) (d : Small w j) (le : w ≤ δ) (h : Route X w x j) :
    Route Y (raisePrice x c k w) (x+k*(x-c)) (slide x c k j) := by
  obtain ⟨i,u,b,t⟩ := r.low l ne le h
  rcases t.cases_head with rfl|⟨a,p,u'⟩
  · exact .single b
  exact .head b (r.carry l.le u d (.head' p u'))
end Response
end R5ZChainArms
