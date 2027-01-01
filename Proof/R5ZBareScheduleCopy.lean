import R5ZBareScheduleRun
/-! 用第 1 行复制严格前缀。原段迁到右方，新生的左段和旧段都保留左界。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZBareSchedule
open OneY.PairPTO R5ZBareClock Ordinal
variable {w c n u m : ℕ} {D E F : Scores} {α β : Ordinal.{0}}

theorem Box.duplicate (a : Box w E c n D) (s : Safe w E) (p : u < n) :
    ∃ r G f, Work w E c (c+n) r G f ∧ f c = c+1+u ∧ f (c+n) = f c+n ∧
    Box r G c u D ∧ Box r G (f c) n D ∧ ∀ x, x < c → f x = x := by
  let v := c+1+u
  have cv : c < v := by unfold v;omega
  have vb : v ≤ c+n := by unfold v;omega
  have edge : 1+1 ≤ E 0 c v := (a.guard cv.le vb).ge
  have t := one s le_rfl cv vb a.size (by decide : 0 < 2) edge (fun _ => by decide)
    (a.height le_rfl (by omega))
  refine ⟨_,_,_,t,Price.old_cut cv,?_,?_,?_,fun _ h => Price.old_of_lt h⟩
  · rw [Price.old_cut cv,Price.old_of_ge (show c ≤ c+n by omega)];omega
  · have := a.size
    refine ⟨⟨?_,?_,?_⟩,by omega,a.wall.before le_rfl cv (vb.trans_lt a.size)⟩
    · intro y l b;rw [Scores.copy,Score.copy_internal (by unfold v;omega)];exact a.guard l (by omega)
    · intro x y xy b;rw [Scores.copy,Score.copy_internal (by unfold v;omega)];exact a.low xy (by omega)
    intro x y xy b;rw [Scores.copy,Score.copy_internal (by unfold v;omega)];exact a.high xy (by omega)
  rw [Price.old_cut cv]
  have old (i x y : ℕ) (cx : c ≤ x) (xy : x ≤ y) :
      Scores.copy E c v 0 1 i (x+(v-c)) (y+(v-c)) = E i x y := by
    rw [Scores.copy,← Price.old_of_ge cx,← Price.old_of_ge (cx.trans xy),Score.copy_old cv xy,
      Score.updated_above (Nat.zero_le _)]
  have move (x) : v+1+x = c+1+x+(v-c) := by omega
  have := a.size
  refine ⟨⟨?_,?_,?_⟩,by omega,a.wall.divide cv⟩
  · intro y l b
    have h := old 0 c (y-(v-c)) le_rfl (by omega)
    rw [show c+(v-c) = v by omega,show y-(v-c)+(v-c) = y by omega] at h
    rw [h];exact a.guard (by omega) (by omega)
  · intro x y xy b;rw [move,move,old _ _ _ (by omega) (by omega)];exact a.low xy b
  intro x y xy b;rw [move,move,old _ _ _ (by omega) (by omega)];exact a.high xy b

/-- 一次可选的准备，随后可以只用真前缀支付给定预算。 -/
def Room (n : ℕ) (D : Scores) (α : Ordinal.{0}) :=
  ∃ m F e u, Scores.Prepare 2 n D m F e ∧ u < m ∧ ∃ h : Acc (R 2) (u,F), α ≤ h.rank

theorem room (h : Acc (R 2) (n,D)) (p : α < h.rank) : Room n D α := by
  rw [Acc.rank_eq,Ordinal.lt_iSup_iff] at p
  obtain ⟨⟨⟨u,F⟩,d⟩,l⟩ := p
  have b := h.inv d
  obtain ⟨m,G,e,t,q,r⟩ := d
  change F = G at r
  subst G
  exact ⟨m,F,e,u,t,q,b,Order.lt_succ_iff.mp l⟩

def Seat (w : ℕ) (E : Scores) (c b : ℕ) (α : Ordinal.{0}) :=
  ∃ n D, b = c+n ∧ Box w E c n D ∧ ThinTop (n,D) ∧ Room n D α

variable {b r : ℕ} {f : ℕ → ℕ}

theorem Seat.bounds (h : Seat w E c b α) : c ≤ b ∧ b < w := by
  obtain ⟨n,_,rfl,z,_⟩ := h;exact ⟨by omega,z.size⟩

theorem Work.save (a : Work w E c b r F f) {l z : ℕ} (h : Seat w E l z α) (p : z < c ∨ b < l) :
    Seat r F (f l) (f z) α := by
  obtain ⟨n,D,rfl,x,y⟩ := h
  obtain ⟨e,g⟩ := a.keep x p
  exact ⟨n,D,e,g,y⟩

theorem Seat.split (h : Seat w E c b α) (s : Safe w E) (l : β < α) :
    ∃ r F f z, Work w E c b r F f ∧ Seat r F c z β ∧ z < f c ∧ Seat r F (f c) (f b) α ∧
      ∀ x, x < c → f x < c := by
  obtain ⟨n,D,rfl,a,t,m,G,e,u,p,q,H,v⟩ := h
  obtain ⟨r,J,g,y,gc,gb,z⟩ := a.lift s t p
  obtain ⟨w',F,f,d,fc,fb,left,right,stable⟩ := z.duplicate y.safe q
  have new := y.trans (show Work r J (g c) (g (c+n)) w' F f by rw [gc,gb];exact d)
  have thin := thin_prepare t p
  refine ⟨_,_,_,c+u,new,⟨u,G,rfl,left,?_,room H (l.trans_le v)⟩,?_,?_,?_⟩
  · intro x y xy yu
    exact thin xy (yu.trans q)
  · simp only [Function.comp_apply,gc,fc];omega
  · simp only [Function.comp_apply,gc,gb]
    exact ⟨m,G,fb,right,thin,m,G,id,u,.refl,q,H,v⟩
  intro x xc
  have h := y.run.strict xc
  rw [gc] at h
  -- 两次准备均不能把旧的左方列移入新段。
  have : f (g x) = g x := by
    exact stable _ h
  exact this.trans_lt h
end R5ZBareSchedule
