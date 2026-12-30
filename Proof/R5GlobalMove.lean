import R5SeriesFigurePlus

/-! 与前缀无交叉的后段平移。它和峰、降一以及全部实际下标交换。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
noncomputable section

structure Free (d : ℕ) (A B : Table) : Prop where
  len : A.n+d = B.n
  gap : Cross B d 0
  up : Maps 0 d A B A.n
  back : Maps d 0 B A B.n

namespace Free
variable {A B : Table} {d x a i j n : ℕ} {h g : Addr}

theorem no (f : Free d A B) (u : d ≤ j) (v : B g i j) : d ≤ i :=
  le_of_not_gt fun l => (Nat.lt_irrefl 0) (f.gap l u v).2

theorem weight (f : Free d A B) : wt d B = wt 0 A := by
  symm
  exact shifted (cross_zero _ _) f.gap (by rw [f.len,Nat.add_zero]) f.up f.back

theorem peak (f : Free d A B) (p : A.Peak x h a) :
    B.Peak (mv 0 d x) (h.map (mv 0 d)) (mv 0 d a) := by
  have t := f.up (Nat.zero_le _) p.bound p.bit
  refine ⟨t,?_⟩
  intro g i b
  have u := f.no (mv_ge (Nat.zero_le x)) b
  have v := f.back u (bound b) b
  rw [mv_cancel (Nat.zero_le x)] at v
  have e := p.high v
  refine ⟨le_of_not_gt (fun l => ?_),fun r => ?_⟩
  · have s := (mv_lt f.gap (mv_ge (Nat.zero_le a)) t u b).mpr l
    rw [back_addr (cross_zero _ _) (Nat.zero_le _) p.bit] at s
    exact e.1.not_gt s
  have m := e.2 (by rw [r,back_addr (cross_zero _ _) (Nat.zero_le _) p.bit])
  unfold mv at *;split_ifs at * <;> omega

theorem unique {y b : ℕ} (p : A.Peak x h a) (q : A.Peak y g b) (e : y = x) :
    q.down = p.down ∧ ∀ n, term q n = term p n := by
  subst y;obtain ⟨rfl,rfl⟩ := q.unique p;exact ⟨rfl,fun _ => rfl⟩

theorem retract (d : ℕ) (p : A.Peak x h a) :
    A.Peak (mv d 0 (mv 0 d x)) ((h.map (mv 0 d)).map (mv d 0)) (mv d 0 (mv 0 d a)) := by
  rw [mv_cancel (Nat.zero_le x),mv_cancel (Nat.zero_le a),
    back_addr (cross_zero _ _) (Nat.zero_le _) p.bit];exact p

theorem down (f : Free d A B) (p : A.Peak x h a) : Free d p.down (f.peak p).down := by
  let q := f.peak p
  refine ⟨by rw [Peak.down_n,Peak.down_n];simp [mv];omega,
    f.gap.down q (mv_ge (Nat.zero_le _)),Maps.correspond (cross_zero _ _) f.up p (Nat.zero_le _) q,?_⟩
  have t := Maps.correspond f.gap f.back q (mv_ge (Nat.zero_le _)) (retract d p)
  rw [(unique p _ (mv_cancel (Nat.zero_le _))).1] at t;exact t

theorem step (f : Free d A B) (p : A.Peak x h a) (n : ℕ) :
    Free d (term p n) (term (f.peak p) n) := by
  let q := f.peak p
  have l : mv 0 d x - mv 0 d a = x-a := by simp [mv];omega
  refine ⟨by rw [term_n,term_n,border,border,l];simp [mv];omega,
    f.gap.next q (mv_ge (Nat.zero_le _)) n,Maps.child (cross_zero _ _) f.up p (Nat.zero_le _) q n,?_⟩
  have t := Maps.child f.gap f.back q (mv_ge (Nat.zero_le _)) (retract d p) n
  rw [(unique p _ (mv_cancel (Nat.zero_le _))).2 n] at t;exact t

theorem cut (f : Free d A B) (x : ℕ) : Free d (A.take x) (B.take (x+d)) := by
  have w := f.len
  refine ⟨by rw [take_n,take_n];omega,f.gap.take _,?_,?_⟩
  · intro g i j u _ b
    obtain ⟨t,v⟩ := take_bit.mp b
    exact take_bit.mpr ⟨by simp [mv,t],f.up u (bound v) v⟩
  intro g i j u _ b
  obtain ⟨t,v⟩ := take_bit.mp b
  have := lt v
  exact take_bit.mpr ⟨by unfold mv;split <;> omega,f.back u (bound v) v⟩

theorem blank (f : Free d A B) (b : A.Blank x) : B.Blank (x+d) := by
  intro g i v
  have t := f.back (f.no (by omega) v) (bound v) v
  rw [show mv d 0 (x+d) = x by simp [mv]] at t
  exact b t

theorem copy (p : A.Peak x G 0) (n : ℕ) : Free x (term p n) (term p (n+1)) := by
  have l := p.left
  have u : Cross (term p (n+1)) x 0 := by
    intro g i j a b v
    obtain ⟨s,t⟩ := (p.right_iff (Nat.zero_le i)).mp (first_link p b a v (Nat.zero_le _))
    exact (t.not_ge (minG s)).elim
  refine ⟨by rw [term_n,term_n,border,border,Nat.succ_mul];omega,u,?_,?_⟩
  · intro g i j s t v
    rw [mv_shift l.le s,mv_shift l.le (s.trans (lt v).le),mv_slide (cross_zero _ _) v s l.le]
    exact (periodic p n).carry t v
  intro g i j s t v
  apply (periodic p n).reflect
  · rw [term_n] at t ⊢;unfold border at *;rw [Nat.succ_mul] at t;unfold mv;split <;> omega
  rw [mv_unshift l.le s,mv_unshift l.le (s.trans (lt v).le),mv_slide_rev u v s l.le]
  exact v

end Free
end
end R5Global
