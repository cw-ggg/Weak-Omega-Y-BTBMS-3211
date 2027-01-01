import R5ZTreeYAnchor
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- 同锚位移的严格首差能提升为目标表的一次失败。 -/
theorem less (k : (code s).Slide (code t) a d (len s)) (l : 0 < d)
    (q : Failure.Local (code t) a) (b : Same (code s) (code t) (a+1))
    (w : len s+d ≤ len t) : s.val < t.val := by
  rcases first_difference (code s) (code t) (len s) with e|⟨i,y,h,c⟩
  · exact prefix_strict (word_prefix e (by omega)) (by change len s < len t;omega)
  rcases c with c|c
  · exact short_lex y (by omega) h c
  have z : a < i := lt_of_not_ge fun e => c.2 (b.symm.match_col (Nat.lt_succ_of_le e) _)
  obtain ⟨X,f⟩ := move_last ((k.restrict y.le).source h.symm) z
  exact (q le_rfl ⟨l,z,X,f.slide,f.pre,Slide.strict_lt f.slide (k.restrict y) z f.pre c⟩).elim

theorem slide_pair₂ (k : A.Slide B 2 L (x+1)) (b : 2 < a) (y : a < x)
    (v : A.Return a x) : B.Return (a+L) (x+L) := by
  intro g i w
  rw [←push_right b.le] at w
  obtain ⟨j,d,z⟩ := Span.push_range b w
  unfold col;rw [←push_right b.le,←push_right (by omega : 2 ≤ x),k.member (Nat.lt_succ_self _) (d.trans y) z,
    k.member (Nat.lt_succ_of_lt y) d z]
  exact and_congr_right (fun _ => exists_congr (fun _ => and_congr_left (fun _ => v d)))

theorem pull_local (k : A.Slide B 2 L A.n) (o : B.Ordered) (q : Failure.Local B (2+L))
    (g : ∀ x, 2 < x → x < A.n → A G 2 x) (b : Middle B L) :
    Failure.Local A 2 := by
  intro r d i l y
  have a := y.start
  have h := y.bound_end
  have w := y.width
  obtain ⟨X,f⟩ := move_last y.prior a
  obtain ⟨D,m,u,z⟩ := y.failed
  have cmp := (slide_same f.slide m a.le ((f.pre.trans u.symm).restrict (by omega))).symm.short z
  obtain ⟨Y,p⟩ := move_last ((k.restrict h.le).source f.pre) (by omega)
  have j := f.slide.join p.slide (by intro j h;unfold push;split <;> omega)
  rw [commute l] at j
  have ret : B.Return (r+L) (r+L+d) := by
    rw [show r+L+d = r+d+L by omega]
    have ret := R5Z.Thin.over_return y
    rcases l.eq_or_lt with rfl|l
    · have v := k.carry (by omega : 2+d < A.n) (g _ (by omega) (by omega))
      rw [push_at,push_right (by omega : 2 ≤ 2+d)] at v
      intro h i m
      rcases lt_or_ge i 2 with e|e
      · exact (k.late (by omega : 2 < A.n) le_rfl e).trans ((ret e).trans
          (k.late (by omega : 2+d < A.n) (by omega) e).symm)
      constructor
      · intro t
        obtain rfl := b e t
        exact (branch v m le_rfl).mpr t
      intro t;apply k.middle (by omega : 2+d < A.n) (by omega) e m
      rw [push_right (by omega : 2 ≤ 2+d)];exact t
    exact slide_pair₂ (k.restrict (by omega)) l (by omega) ret
  have start := (Failure.start o ret).target p.pre.symm (by intro j h;unfold push;split <;> omega)
  have c := (k.restrict (by omega : i+1 ≤ A.n)).cancel_tail (s:=push (r+L) d) j
    ((linear_shift _ _).sub l) (by rw [push_right l];exact linear_shift _ _) a.le
    (by rw [push_right l];exact start)
  rw [push_right (by omega : 2 ≤ i)] at c
  have z' := Slide.strict_lt p.slide (k.restrict h) (by omega) p.pre cmp
  have e' := p.pre
  rw [show i+d+L=i+L+d by omega] at z' e'
  exact q (by omega : 2+L ≤ r+L) (show B.Over (r+L) d (i+L) from ⟨w,by omega,Y,c,e',z'⟩)
end R5ZTreeY
