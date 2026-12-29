import R5SeriesGate

/-! 在外双层点之后重复整个闭段。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Gate
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {r x a n i j b : ℕ} {h g : Addr}

/-- 移位从 a 开始，计秩从更后的 r 开始。 -/
theorem move_rank (s : Slide A B a b A.n) (w : B.n = A.n+b) (l : a ≤ r) (z : 0 < a)
    (u : Cross A r 1) (v : Cross B (r+b) 1) : wt r A = wt (r+b) B := by
  have c : Cross A r (r+b) := fun ⦃_ _ _⦄ t e x => ⟨(u t e x).1,by omega⟩
  have d : Cross B (r+b) r := fun ⦃_ _ _⦄ t e x => ⟨(v t e x).1,by omega⟩
  have f {j} (k : r ≤ j) : mv r (r+b) j = push a b j := by
    rw [push_right (l.trans k)];unfold mv;split <;> omega
  have g {j} (k : r+b ≤ j) : push a b (mv (r+b) r j) = j := by rw [← f (mv_ge k),mv_cancel k]
  apply shifted c d (by omega)
  · intro h i j k m e
    have eq : h.map (mv r (r+b)) = h.map (push a b) := by
      exact c.mapEq (by intro _ _;simp [mv,push,z,show 0 < r by omega]) (fun _ t => f t) k e
    rw [f k,f (k.trans (lt e).le),eq]; exact s.carry m e
  intro h i j k m e
  have q := k.trans (lt e).le
  have eq : (h.map (mv (r+b) r)).map (push a b) = h := by
    rw [Addr.map_map]
    exact (d.mapEq (t:=id) (by intro _ _;simp [mv,push,z,show 0 < r+b by omega])
      (fun _ t => g t) k e).trans (Addr.map_id _)
  apply s.reflect
  · rw [w] at m; unfold mv;split <;> omega
  rw [g k,g q,eq];exact e

variable {p : A.Peak x G a}

theorem gap (m : x ≤ j) (l : a ≤ i) (t : i < x) : ¬term p (n+1) h i j := by
  intro e
  obtain ⟨k,b⟩ := (p.right_iff l).mp (first_link p m t e l)
  exact b.not_ge (minG k)

theorem after_bound (_l : a ≤ j) : j < (term p n).n ↔ j+(x-a) < (term p (n+1)).n := by
  rw [term_n,term_n,border,border,Nat.succ_mul];omega

theorem after_first (m : a ≤ j) (l : j < (term p n).n) (s : i < a) :
    term p (n+1) h i (j+(x-a)) ↔ term p n h i j := by
  exact (periodic p n).late l m s

theorem before_first (s : j < x) : term p (n+1) h i j ↔ term p n h i j :=
  (term_pre p _ s).trans (term_pre p _ s).symm

theorem crossed (z : 2 < a) {j} (s : i ≤ 2) (l : j < (term p (n+1)).n) :
    ∃ k, (2 ≤ j → 2 ≤ k) ∧ (2 < j → 2 < k) ∧ k < (term p n).n ∧
      (term p (n+1) h i j ↔ term p n h i k) := by
  rcases lt_or_ge j x with t|t
  · exact ⟨j,id,id,t.trans_le ((term_n p n).symm ▸ border_ge x a n),before_first t⟩
  have b := p.left
  have u : a ≤ j-(x-a) := by omega
  have f : j-(x-a)+(x-a)=j := by omega
  have v := (after_bound (p:=p) (n:=n) u).mpr (f.symm ▸ l)
  exact ⟨j-(x-a),fun _ => by omega,fun _ => by omega,v,by rw [← after_first u v (s.trans_lt z),f]⟩

theorem relocate (v : Gate (term p n) r) (z : 2 < a) (ar : a ≤ r) :
    Gate (term p (n+1)) (r+(x-a)) := by
  let d := x-a
  have hr := v.cut
  have z0 := p.left
  have h0 : Twin (term p n) (term p (n+1)) r (r+d) := by
    refine ⟨?_,?_⟩
    · intro g i j t
      rw [← term_head p n,take_bit,and_iff_right (t.trans (v.wide.trans_eq (term_n _ _)))]
    intro g i
    rcases lt_or_ge i a with t|t
    · exact (after_first ar v.wide t).symm
    rcases lt_or_ge i x with y|y
    · exact iff_of_false (fun e => by
        have u := v.mark.high e
        have w := v.seam (h:=g) (i:=i) (by omega)
        rw [v.mark.right_iff (by omega)] at w
        exact (show i ≠ 2 by omega) (w.mp ⟨e,u.1.lt_of_ne (fun k => (by have := u.2 k;omega))⟩).2)
        (gap (by unfold d;omega) t y)
    refine iff_of_false ?_ ?_
    · intro e
      have u := v.mark.high e
      have w := v.seam (h:=g) (i:=i) (by omega)
      rw [v.mark.right_iff (by omega)] at w
      exact (show i ≠ 2 by omega) (w.mp ⟨e,u.1.lt_of_ne (fun k => (by have := u.2 k;omega))⟩).2
    intro e
    have u : a ≤ i-d := by unfold d;omega
    have b : i = push a d (i-d) := by rw [push_right u];unfold d;omega
    have l := lt e
    rw [b,← push_right ar] at e
    obtain ⟨_,g,q,_⟩ := (periodic p n).back v.wide (show i-d < r by omega)
      (.last (periodic p n).strict _) e
    have u' := v.mark.high q
    have w := v.seam (h:=g) (i:=i-d) (by omega)
    rw [v.mark.right_iff (by omega)] at w
    exact (show i-d ≠ 2 by omega) (w.mp ⟨q,u'.1.lt_of_ne (fun k => (by have := u'.2 k;omega))⟩).2
  have jmp : (term p (n+1)).Peak (r+d) (bare 2 0) 2 :=
    ⟨h0.last.mp v.mark.bit,fun e => v.mark.high (h0.last.mpr e)⟩
  refine ⟨(after_bound ar).mp v.wide,?_,?_,jmp,?_,?_⟩
  · intro g i j l t e
    obtain ⟨k,y,_,_,u⟩ := crossed (h:=g) z l.le (bound e)
    exact v.cross l (y t) (u.mp e)
  · intro j l t
    obtain ⟨k,_,y,c,u⟩ := crossed (h:=G) z le_rfl t
    exact u.mpr (v.chain (y l) c)
  · intro g i t
    rw [jmp.right_iff t,h0.last.symm,← v.mark.right_iff t]
    exact v.seam t
  intro g i j t b c e
  change i ≤ r+d at b
  change r+d < j at c
  have w : a ≤ j-d := by omega
  have y : j-d+d=j := by omega
  have k := (after_bound (p:=p) (n:=n) w).mpr (by exact (show j-d+d < _ by rw [y];exact e))
  rw [← y,← show push a d (j-d) = j-d+d from push_right w]
  rcases lt_or_ge i a with u|u
  · rw [push_right w,(periodic p n).late k w u,v.tail t (by omega) (by omega) k]
    simp [show i ≠ r by omega,show i ≠ r+(x-a) by unfold d at *;omega]
  rcases lt_or_ge i x with s|s
  · exact iff_of_false (gap (by rw [push_right w,y];unfold d at *;omega) u s)
      (fun q => by rcases q.2 with l|l <;> unfold d at * <;> omega)
  have o : a ≤ i-d := by unfold d;omega
  have b0 : push a d (i-d) = i := by rw [push_right o];unfold d;omega
  constructor
  · intro f
    rw [← b0] at f
    obtain ⟨_,h,h',m⟩ := (periodic p n).back k (show i-d < j-d by omega) (.last (periodic p n).strict _) f
    obtain ⟨rfl,l⟩ := (v.tail (by omega) (by omega) (by omega) k).mp h'
    rw [map_left (valid h') (show G.size ≤ a by change 1 ≤ a;omega)] at m
    exact ⟨le_antisymm m (minG f),.inr (by unfold d at *;omega)⟩
  rintro ⟨rfl,l⟩
  have o' : i-d = r := by unfold d at *;omega
  have t0 := (periodic p n).carry k ((v.tail (h:=G) (i:=i-d) (by omega) (by omega)
    (by omega) k).mpr ⟨rfl,.inr o'⟩)
  rw [map_left (valid ((v.tail (h:=G) (i:=i-d) (by omega) (by omega) (by omega) k).mpr ⟨rfl,.inr o'⟩)) (show G.size ≤ a by change 1 ≤ a;omega),b0] at t0
  exact t0

end
end R5Series.Gate
