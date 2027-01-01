import R5ZRaisedInsideYRoute
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZRaisedInsideY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

structure Line (s : Expr) (i n : ℕ) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  start : i ≤ f 0
  size : f n = len s
  tail : ∀ j, n ≤ j → f (j+1) = f j+1
  front : ∀ ⦃a j⦄, i ≤ a → a < f 0 → f 0 ≤ j → ¬ (code s).Touch a j
  free : ∀ ⦃k a j⦄, k < n → f k < a → a < f (k+1) → f (k+1) ≤ j → ¬ (code s).Touch a j

theorem Line.grid (a : Line s 0 n f) (e : f 0 = 0) : Grid s n f :=
  ⟨a.mono,e,a.size,a.tail,fun ⦃_ _ _ _⦄ l j k b h => a.free l j k b (touch h)⟩

theorem Line.keep (a : Line s (i+1) n f) : Line s i (n+1) (extend i f) := by
  refine ⟨strictMono_nat_of_lt_succ ?_,le_rfl,a.size,?_,?_,?_⟩
  · rintro (_|k)
    · exact a.start
    exact a.mono (Nat.lt_succ_self _)
  · rintro (_|k) l
    · omega
    exact a.tail k (by omega)
  · exact fun ⦃_ _⦄ h y => (y.not_ge h).elim
  rintro (_|k) _ _ y
  · exact fun x => a.front x
  exact a.free (by omega : k < n)

theorem Line.hole (a : Line s x n f) (l : i < x)
    (d : ∀ ⦃b j⦄, i ≤ b → b < x → x ≤ j → ¬ (code s).Touch b j) : Line s i n f := by
  refine ⟨a.mono,l.le.trans a.start,a.size,a.tail,?_,a.free⟩
  intro b j h y k;rcases lt_or_ge b x with z|z
  · exact d h z (a.start.trans k)
  exact a.front z y k

theorem Route.lines (q : Route s t book i j n f g) : Line s i n f ∧ Line t j n g := by
  induction q with
  | done =>
    have line (s : Expr) : Line s (len s) 0 (len s + ·) :=
      ⟨strictMono_nat_of_lt_succ (fun _ => Nat.lt_succ_self _),le_rfl,rfl,fun _ _ => rfl,
       fun ⦃_ _⦄ h y => (y.not_ge h).elim,fun ⦃_ _ _⦄ h => (Nat.not_lt_zero _ h).elim⟩
    exact ⟨line s,line t⟩
  | keep _ _ _ _ ih => exact ⟨ih.1.keep,ih.2.keep⟩
  | hole c _ ih => exact ⟨ih.1.hole c.left.live (fun ⦃_ _⦄ => c.left.free),ih.2.hole c.right.end_lt (fun ⦃_ _⦄ => grip_free c.right)⟩

theorem Route.locate (q : Route s t book i j n f g) (h : Letter.Thin t) (l : j ≤ a)
    (bit : (code t) second 1 a) : ∃ k, k < n ∧ g k = a := by
  induction q with
  | done => have := (bound bit).trans_eq (code_n _);omega
  | @keep i j n f g _ _ _ _ ih =>
    rcases l.eq_or_lt with rfl|l
    · exact ⟨0,by omega,rfl⟩
    obtain ⟨k,b,e⟩ := ih l;exact ⟨k+1,by omega,e⟩
  | hole c _ ih => exact ih (le_of_not_gt (fun y => c.right.invisible h l y bit))

theorem Route.kept (q : Route s t book i j n f g) (l : a < n) :
    num s.val (f a) = num t.val (g a) ∧ (2 < f a → (code s) second 2 (f a)) ∧
    (2 ≤ f a → Trace book (s.val.take (f a+1)) (s.val.drop (f a+1)) (t.val.drop (g a+1))) := by
  induction q generalizing a with
  | done => omega
  | keep e y z _ ih => cases a with
    | zero => exact ⟨e,y,z⟩
    | succ a => exact ih (by omega : a < _)
  | hole _ _ ih => exact ih l

theorem Route.common (q : Route s t book 0 0 n f g) (a : Grid s n f) (b : Grid t n g) :
    ∃ u, Reduced u s n f ∧ Reduced u t n g := by
  obtain ⟨u,x⟩ := a.reduce;obtain ⟨v,y⟩ := b.reduce
  have eq := eq_digits x.size y.size (fun i h => (x.digit i h).trans ((q.kept h).1.trans (y.digit i h).symm))
  subst v;exact ⟨_,x,y⟩

theorem Route.pred_digits (q : Route s t book 0 0 n f g) (a : Grid s n f) (b : Grid t n g)
    (d₀ : 0 < d) (l : r+d < n) (y : f (r+d) = f r+k) (z : g (r+d) = g r+e)
    (pu : Prediction (code s) (code u) (f r) k) (pv : Prediction (code t) (code v) (g r) e) :
    ∀ i, i < n → num u.val (push (f r) k (f i)) = num v.val (push (g r) e (g i)) := by
  obtain ⟨_,c,c₀⟩ := q.common a b
  obtain ⟨w,h,uw⟩ := reduce_prediction a c d₀ l y pu
  obtain ⟨w',h',vw⟩ := reduce_prediction b c₀ d₀ l z pv
  obtain rfl := unique_prediction uw vw
  intro i j
  rcases lt_or_ge i r with m|m
  · have f₀ := (h.digit i (by omega)).symm.trans (h'.digit i (by omega))
    rwa [prior y (by omega : i ≤ r+d),prior z (by omega : i ≤ r+d),←push_left (d:=k) (a.mono m),←push_left (d:=e) (b.mono m)] at f₀
  have f₀ := (h.digit (i+d) (by omega)).symm.trans (h'.digit (i+d) (by omega))
  rw [push_right (a.mono.monotone m),push_right (b.mono.monotone m)]
  rwa [copied m,copied m] at f₀

end R5ZRaisedInsideY
