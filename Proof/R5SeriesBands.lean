import R5SeriesMove

/-! 板块平移与真实地址复制交换。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
noncomputable section
variable {A B X Y : Table} {d e x a n m i j k b r t : ℕ} {h g : Addr}

/-- 第 d 列以后的内部引用由平移送至第 e 列以后的内部引用。 -/
def Maps (d e : ℕ) (A B : Table) (n : ℕ) :=
  ∀ ⦃h i j⦄, d ≤ i → j < n → A h i j → B (h.map (mv d e)) (mv d e i) (mv d e j)

namespace Maps
local notation "f" => mv d e

theorem atLoc (c : Cross A d e) (u : Maps d e A B j) (s : d ≤ i) (v : A h i j)
    (r : d ≤ h.q) : Loc B (f i) (h.map f) := by
  have w : (h.map f).Valid := (Addr.map_valid (pushMono e d)).mp
    ((common_map c s v).symm ▸ (Addr.map_valid (pushMono d e)).mpr (valid v))
  refine ⟨w,?_⟩
  rcases (loc v).atCol with y|⟨P,k,rfl,b⟩
  · rw [Addr.q_map (pos v)]
    exact .inl (u r (lt v) y)
  refine .inr ⟨P.map f,k,rfl,?_⟩
  rcases b with rfl|b
  · exact .inl rfl
  rw [Addr.q_map (pos b)]
  by_cases low : P.q < d
  · have eq := (c low s b).1
    have y := (valid v).2.2
    rw [eq] at y
    exact (Nat.not_lt_zero _ y).elim
  exact .inr (u (le_of_not_gt low) (lt v) b)

theorem commute (c : Cross A d e) (l : d ≤ a) (s : d ≤ i) (v : A h i j) (b : ℕ) :
    (h.map (push a b)).map f = (h.map f).map (push (f a) b) := by
  rw [Addr.map_map,Addr.map_map]
  apply c.mapEq _ (fun _ s => mv_push s l _) s v
  intro x y
  have z := mv_ge (e:=e) l
  simp [push,mv,show 0 < a by omega,x]
  intro t; have := t l; omega

theorem slide (l : d ≤ a) (s : d ≤ t) (aj : a < j) (j0 : j < n)
    (p : Slide A X a b n) (q : Slide B Y (f a) b m) (w : f j < m)
    (c : Cross A d e) (z : Cross X d e)
    (v : Maps d e A B n) (prior : Maps d e X Y (push a b j))
    (u : X g t (push a b j)) : Y (g.map f) (f t) (f (push a b j)) := by
  obtain ⟨i,y,o⟩ := Span.push_range aj (lt u)
  have di : d ≤ i := le_of_not_gt fun low => (s.trans o.cap).not_gt
    ((push_left (low.trans_le l)).trans_lt low)
  have dj := di.trans y.le
  have direct {h} (r : A h i j) : Y ((h.map (push a b)).map f) (f (push a b i)) (f (push a b j)) := by
    rw [commute c l di r,mv_push di l,mv_push dj l]
    exact q.carry w (v di j0 r)
  obtain ⟨e0,h,r,tg⟩ := p.back j0 y o u
  have smaller : g.map f ≤ (h.map (push a b)).map f :=
    le_of_not_gt fun z' => tg.not_gt ((mv_lt z (di.trans (pushMono a b).le_apply) (p.carry j0 r) s u).mp z')
  rcases e0 with ⟨rfl,_⟩|e0
  · rcases lt_or_ge g.q d with low|high
    · have eq := map_left (a:=a) (d:=b) (valid u) ((Addr.size_eq (pos u)).trans_le (low.trans_le l))
      have h' := p.reflect j0 (h:=g) (by rw [eq]; exact u)
      rw [← eq]
      exact direct h'
    exact lower (direct r) (atLoc z prior s u high) smaller
  exact Table.trans (prior s (p.strict y) e0) (direct r) smaller


theorem upper (l : d ≤ a) (p : A.Peak x h a) (c : Cross A d e) (n : ℕ) :
    Cross (output p n) d e := by
  intro g i j u y z
  have t := bound z
  rw [size_out] at t
  rcases (Nat.le_of_lt_succ t).eq_or_lt with rfl|v
  · exact c u l ((p.left_iff (u.trans_le l)).mp (((tiles p n).past p.left (u.trans_le l)).mp z))
  exact c.next p l n u y (take_bit.mpr ⟨v,z⟩)

theorem pushTerms (l : d ≤ a) (p : A.Peak x h a) (q : B.Peak (f x) (h.map f) (f a))
    (c : Cross A d e) (v : Maps d e p.down q.down (x+1)) (n : ℕ) :
    Maps d e (output p n) (output q n) (border x a n + 1) := by
  have lx := l.trans p.left.le
  have diff : f x - f a = x-a := by have := p.left; unfold mv; split_ifs <;> omega
  intro g i j s y z
  induction j using Nat.strongRecOn generalizing i g with
  | ind j ih =>
    rcases le_or_gt j x with small|big
    · have b : f j < f x + 1 := by
        have t := s.trans (lt z).le; unfold mv; split_ifs <;> omega
      exact ((tiles q n).start b).mpr (v s (Nat.lt_succ_of_le small)
        (((tiles p n).start (Nat.lt_succ_of_le small)).mp z))
    have ax := p.left
    obtain ⟨r,k,l0,rx,b,t⟩ := slots_range p.left (n:=n) (j:=j-1) (by omega) (by omega)
    have eq : push a (k*(x-a)) (r+1) = j := by rw [push_right (by omega)]; omega
    have Q := (tiles q n).block k b
    rw [diff] at Q
    have prior : Maps d e (output p n) (output q n) j :=
      fun ⦃_ _ _⦄ m p' u => ih _ p' m (p'.trans y) u
    rw [← eq] at prior z ⊢
    exact slide l s (by omega : a < r+1) (by omega) ((tiles p n).block k b) Q
      (by unfold mv; split_ifs <;> omega) (c.down p l) (upper l p c n) v prior z

theorem correspond (c : Cross A d e) (v : Maps d e A B A.n)
    (p : A.Peak x h a) (l : d ≤ a) (q : B.Peak (f x) (h.map f) (f a)) :
    Maps d e p.down q.down (x+1) := by
  intro k i j di y u
  have dx := l.trans p.left.le
  rcases (Nat.le_of_lt_succ y).eq_or_lt with rfl|t
  · rcases lt_or_ge i a with s|s
    · exact (q.left_iff ((mv_inc di).mpr s)).mpr
        (v di (p.left.trans p.bound) ((p.left_iff s).mp u))
    obtain ⟨b,r⟩ := (p.right_iff s).mp u
    exact (q.right_iff (le_of_not_gt fun g => s.not_gt ((mv_inc di).mp g))).mpr
      ⟨v di p.bound b,(mv_lt c di b l p.bit).mpr r⟩
  exact (q.down_same ((mv_inc (di.trans (lt u).le)).mpr t)).mpr
    (v di (t.trans p.bound) ((p.down_same t).mp u))

end Maps
end
end R5Series
