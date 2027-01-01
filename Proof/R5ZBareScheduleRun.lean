import R5ZBareScheduleWall
/-! 在一个区间内执行有限准备。其余不相交区间都随旧址迁移。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZBareSchedule
open OneY.PairPTO R5ZBareClock
variable {w c b n u v k j m r : ℕ} {D E F G : Scores} {e f : ℕ → ℕ}

def Safe (w : ℕ) (E : Scores) := Scores.Valid E 2 w ∧ Ribbon.Rail w E

structure Work (w : ℕ) (E : Scores) (c b v : ℕ) (F : Scores) (e : ℕ → ℕ) : Prop where
  run : Scores.Prepare 2 w E v F e
  safe : Safe v F
  keep : ∀ ⦃l z A⦄, Box w E l z A → (l+z < c ∨ b < l) →
    e (l+z) = e l + z ∧ Box v F (e l) z A

theorem Work.trans (a : Work w E c b v F e) (q : Work v F (e c) (e b) r G f) :
    Work w E c b r G (f ∘ e) := by
  refine ⟨a.run.trans q.run,q.safe,?_⟩
  intro l z A x h
  obtain ⟨p,d⟩ := a.keep x h
  have sep : e l+z < e c ∨ e b < e l := by
    rw [←p];exact h.imp (fun t => a.run.strict t) (fun t => a.run.strict t)
  simp only [Function.comp_apply,p]
  exact q.keep d sep

theorem one (s : Safe w E) (cu : c ≤ u) (uv : u < v) (vb : v ≤ b) (bw : b < w)
    (hk : k < 2) (pay : j+1 ≤ E k u v) (pos : k = 0 → 0 < j) (ht : 2 ≤ E 0 u u) :
    Work w E c b (w+(v-u)) (Scores.copy E u v k j) (Price.old u v) := by
  have vw := vb.trans_lt bw
  refine ⟨.one uv vw hk pay,⟨s.1.copy uv vw hk pay,s.2.copy ⟨s.1,uv,vw,hk,pay⟩ pos⟩,?_⟩
  rintro l z A x (p|p)
  · rw [Price.old_of_lt (p.trans_le cu),Price.old_of_lt (show l < u by omega)]
    exact ⟨rfl,x.left uv vw (by omega)⟩
  rw [Price.old_of_ge (show u ≤ l+z by omega),Price.old_of_ge (show u ≤ l by omega)]
  exact ⟨by omega,x.right uv (by omega) ht hk⟩

theorem Box.lift (a : Box w E c n D) (s : Safe w E) (t : ThinTop (n,D))
    (p : Scores.Prepare 2 n D m F e) :
    ∃ r G f, Work w E c (c+n) r G f ∧ f c = c ∧ f (c+n) = c+m ∧ Box r G c m F := by
  induction p with
  | refl => exact ⟨_,_,_,⟨.refl,s,fun _ _ _ x _ => ⟨rfl,x⟩⟩,rfl,rfl,a⟩
  | @step m F e u v k j p uv vm hk pj ih =>
    obtain ⟨r,G,f,h,fc,fb,z⟩ := ih
    have l : c+1+u < c+1+v := by omega
    have b : c+1+v ≤ c+m := by omega
    have onepay : k = 1 → j = 0 := by
      rintro rfl
      have o : F 1 u v ≤ 1 := thin_prepare t p uv vm
      omega
    have y := one h.safe (show c ≤ c+1+u by omega) l b z.size hk (z.pay uv vm hk pj)
      (by intro e;rw [fee,if_pos e];omega) (z.height (by omega) (by omega))
    have q := h.trans (by rw [fc,fb];exact y : Work r G (f c) (f (c+n)) _ _ _)
    refine ⟨_,_,_,q,?_,?_,z.toShift.copy uv vm hk onepay,?_,z.wall.before (by omega) l (b.trans_lt z.size)⟩
    · simp only [Function.comp_apply,fc,Price.old_of_lt (show c < c+1+u by omega)]
    · simp only [Function.comp_apply,fb,Price.old_of_ge (show c+1+u ≤ c+m by omega)];omega
    have := z.size;omega
end R5ZBareSchedule
