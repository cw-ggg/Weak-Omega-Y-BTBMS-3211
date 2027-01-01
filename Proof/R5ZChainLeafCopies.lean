import R5ZChainLeafSegment

/-! 末入口的底切。每份宿主保留原列，内容的内部图与局部秩按整段平移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Segment
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series
open OneY.Normalization (push)
noncomputable section
variable {T V : Table} {a x n i j d : ℕ} {h : Addr}

theorem absent (p : T.Peak x G a) (v : term p n h i j) (l : a ≤ i)
    (b : i < a+n*(x-a)) (z : a+n*(x-a) ≤ j) : False := by
  induction n generalizing i j h with
  | zero => simp at b;omega
  | succ n ih =>
    have ax := p.left
    rw [Nat.succ_mul] at b z
    rcases lt_or_ge i x with q|q
    · have k := (p.right_iff l).mp (first_link p (by omega) q v l)
      exact k.2.not_ge (minG k.1)
    have f := Table.lt v
    have y := bound v;rw [term_n,border,Nat.succ_mul] at y
    have w : j-(x-a) < (term p n).n := by rw [term_n,border];omega
    have t := periodic p n
    have eq (r : ℕ) (u : x ≤ r) : push a (x-a) (r-(x-a)) = r := by
      rw [push_right (by omega)];omega
    have k := (t.back w (by omega : i-(x-a) < j-(x-a)) (.last t.strict _)
      (by rw [eq _ q,eq _ (q.trans f.le)];exact v : term p (n+1) h _ _)).2
    obtain ⟨_,r,_⟩ := k
    exact ih r (by omega) (by omega) (by omega)

theorem slide (p : T.Peak x G a) (n : ℕ) :
    Slide (T.take x) (term p n) a (n*(x-a)) x := by
  apply (((((R5Series.tiles p n).block n le_rfl).restrict (Nat.le_succ _)).source
    ((take_same T x).trans p.down_same.symm))).target (take_same _ _).symm
  intro j k;unfold push border;split <;> omega

theorem host (p : T.Peak x G a) (n : ℕ) : col (term p n) (a+n*(x-a)) = col T a := by
  apply column_eq
  intro g i
  rcases lt_or_ge i a with f|f
  · rw [show col (term p n) (a+n*(x-a)) g i ↔ (term p n) g i (a+n*(x-a)) from Iff.rfl,
      (slide p n).late p.left le_rfl f,take_bit,and_iff_right p.left];rfl
  exact iff_of_false (fun h => absent p h f (Table.lt h) le_rfl) (fun h => f.not_gt (Table.lt h))

theorem clone (p : T.Peak x G a) (c : Closed T a) (b : 0 < a) (n : ℕ) :
    Closed (term p n) (a+n*(x-a)) := by
  have r := slide p n
  have ax := p.left
  constructor
  · intro g i j l u v
    have f := bound v;rw [term_n,border] at f
    rcases lt_or_ge i a with z|z
    · have h := r.late (by omega : j-n*(x-a) < x) (by omega : a ≤ j-n*(x-a)) z (h:=g)
      rw [Nat.sub_add_cancel (by omega)] at h
      exact (c.trim x).low (by omega) (by omega : a+1 ≤ j-n*(x-a)) (h.mp v)
    rcases (Nat.le_of_lt_succ l).eq_or_lt with e|e
    · subst i
      have w : j-n*(x-a) < x := by omega
      have t := r.back w (by omega : a < j-n*(x-a)) (.last r.strict a)
        (by rw [push_at,push_right (by omega),Nat.sub_add_cancel (by omega)];exact v : term p n g _ _)
      obtain ⟨_,y,o⟩ := t.2
      obtain rfl := ((c.trim x).low (by omega) (by omega) y).1
      rw [map_left (valid y) (show G.size ≤ a from b)] at o
      exact ⟨o.antisymm (minG v),Nat.one_pos⟩
    exact (absent p v z e (by omega)).elim
  intro i l u
  rw [term_n,border] at u
  have k : i-n*(x-a) < x := by omega
  have y := (c.trim x).linked (by omega : a < i-n*(x-a)) (by rw [take_n];exact lt_min k (k.trans p.bound))
  have t := r.carry k y
  rw [map_left (valid y) (show G.size ≤ a from b),push_at,push_right (by omega),
    Nat.sub_add_cancel (by omega)] at t
  exact t

theorem preserve (c : Closed T a) (q : Closed V (a+d)) (l : 0 < a)
    (s : T.Slide V a d T.n) (w : V.n = T.n+d) : mass V (a+d) = mass T a := by
  have f : Cross T (a+1) (a+d+1) := fun ⦃_ _ _⦄ i j z => ⟨(c.low i j z).1,by omega⟩
  have g : Cross V (a+d+1) (a+1) := fun ⦃_ _ _⦄ i j z => ⟨(q.low i j z).1,by omega⟩
  symm;apply shifted f g (by omega)
  · intro h i j u b v
    have r := Table.lt v
    have e : h.map (mv (a+1) (a+d+1)) = h.map (push a d) := by
      apply f.mapEq _ _ u v
      · intro _ _;simp [mv,push,l]
      intro k t;rw [push_right (by omega)];unfold mv;split <;> omega
    rw [e,show mv (a+1) (a+d+1) i = push a d i by rw [push_right (by omega)];unfold mv;split <;> omega,
      show mv (a+1) (a+d+1) j = push a d j by rw [push_right (by omega)];unfold mv;split <;> omega]
    exact s.carry b v
  intro h i j u b v
  have r := Table.lt v
  have e (k : ℕ) (t : a+d+1 ≤ k) : push a d (mv (a+d+1) (a+1) k) = k := by
    rw [push_right (by have := mv_ge (e:=a+1) t;omega)];unfold mv;split <;> omega
  apply s.reflect (by unfold mv;split <;> omega)
  rw [e i u,e j (by omega),Addr.map_map]
  have m : h.map (push a d ∘ mv (a+d+1) (a+1)) = h := by
    apply Eq.trans _ (Addr.map_id h)
    apply g.mapEq _ _ u v
    · intro _ _;simp [mv,push,l]
    exact e
  rwa [m]

theorem same_mass (p : T.Peak x G a) (c : Closed T a) (l : 0 < a) (n : ℕ) :
    mass (term p n) (a+n*(x-a)) = mass (T.take x) a := by
  have w : (T.take x).n = x := min_eq_left p.bound.le
  apply preserve (c.trim _) (clone p c l n) l
  · rw [w];exact slide p n
  rw [w,term_n]

theorem truncate (p : T.Peak x G a) (v : i ≤ n) : (term p n).take (border x a i) = term p i := by
  rw [term,take_take _ (border_mono _ _ v)]
  exact term_eq p ((R5Series.tiles p n).lower i v) (by rw [size_out];exact (border_mono _ _ v).trans (Nat.le_succ _))
end
end R5ZChain.HZY.Segment
