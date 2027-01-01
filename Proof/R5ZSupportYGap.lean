import R5ZSupportYMark
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {g h : Addr} {q : ℕ}

theorem slide_pair (k : A.Slide B 1 1 (x+1))
    (b : 1 < a) (y : a < x) (v : ∀ ⦃g i⦄, i < a → (A g i x ↔ A g i a)) :
    Agree (col B (x+1)) (col B (a+1)) (a+1) := by
  intro g i w
  rw [←push_right (by omega : 1 ≤ a)] at w
  obtain ⟨j,d,z⟩ := Span.push_range b w
  unfold col;rw [←push_right b.le,←push_right (by omega : 1 ≤ x),k.member (Nat.lt_succ_self _) (d.trans y) z,
    k.member (Nat.lt_succ_of_lt y) d z]
  exact and_congr_right (fun _ => exists_congr (fun _ => and_congr_left (fun _ => v d)))

structure Gap (s t r u : Expr) (x a : ℕ) (p : (code s).Peak x second a) : Prop extends Window s t r x where
  pos : 1 ≤ a
  lower : p.down.Slide (code u) 1 1 (x+1)
  before : Same (code u) (code t) (x+1)
  strictLow : (code u).Short (x+1) (code t) (x+1) (x+1)

variable {P : (code s).Peak x second a}

theorem Gap.far (b : Gap s t r u x a P) (y : a+1 < i) (l : i < x+1) :
    (code u) g i (x+1) ↔ (code r) g i (x+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨v,z⟩ := slot_exists (code s) j x
  have z' : Slot P.down j x v := by
    have h : a < j := by omega
    cases v with
    | none => exact fun _ e => z _ ((P.far_iff h).mp e)
    | some _ => exact ⟨(P.far_iff h).mpr z.1,fun _ e => z.2 _ ((P.far_iff h).mp e)⟩
  exact slot_cmp (slot_map b.lower (Nat.lt_succ_self _) (by omega) (by omega) z')
    (slot_map b.slide (Nat.lt_succ_self _) (by omega) (by omega) z) (b.before.trans b.pre.symm) l

theorem Gap.late (b : Gap s t r u x a P) (y : a+1 < i) (l : i < x+1) :
    (code t) g i (x+1) ↔ (code r) g i (x+1) := by
  obtain ⟨j,_,z,h,k,w⟩ := b.strict.witness
  have d : j ≤ a+1 := by
    by_contra! e
    obtain ⟨i,_,v,m,q,f⟩ := b.strictLow.1 z ((b.far e z).mpr h) k
    exact f ((b.far (e.trans v) m).mpr ((w _ v m _).mp q))
  exact w _ (d.trans_lt y) l _

theorem Gap.early (b : Gap s t r u x a P) (l : 1 < a) :
    Agree (col (code u) (x+1)) (col (code t) (a+1)) (a+1) := by
  have f := slide_pair b.lower l P.left (by intro _ _ h;rw [P.left_iff h,P.down_same P.left])
  rw [←b.before.colEq (Nat.succ_lt_succ P.left)];exact f

theorem Gap.at_low (b : Gap s t r u x a P) : Slot (code u) (a+1) (x+1) (some G) := by
  have k : Slot P.down a x (some G) := by
    refine ⟨P.edge_iff.mpr ⟨base_loc b.source.toThin (P.left.trans_le (by rw [b.left];omega)),gap⟩,?_⟩
    intro g h
    obtain ⟨y,z⟩ := (P.right_iff le_rfl).mp h
    exact le_of_not_gt (fun d => z.not_ge (above_min b.source.toThin y d))
  exact slot_map b.lower (Nat.lt_succ_self _) b.pos P.left k

theorem Gap.at_real (b : Gap s t r u x a P) : (code t) G (a+1) (x+1) := by
  by_contra h
  obtain ⟨i,_,v,m,q,f⟩ := b.strictLow.1 (Nat.succ_lt_succ P.left) b.at_low.1 h
  exact f ((b.far v m).mpr ((b.late v m).mp q))

theorem Gap.cap (b : Gap s t r u x a P) (e : (code t) g (a+1) (x+1)) : g ≤ second := by
  have d : g < third := by
    by_contra! z
    have p : (code r).Peak (x+1) third (a+1) := by
      have k := b.slide.peak (Single.push b.cut 1) P
      rw [push_right b.cut.le,push_right b.pos] at k;exact k
    have v := Nat.succ_lt_succ P.left
    have f := Table.lower e ((b.pre.loc v).mp (loc p.bit)) z
    apply b.strict.not_ge
    intro i h l y r
    have k := (p.high y).1
    rcases lt_trichotomy i (a+1) with t|rfl|t
    · exact (r ((branch f t k).mpr ((b.pre v).mp ((branch p.bit t k).mp y)))).elim
    · exact (r (Table.lower f ((b.pre.loc l).mp (loc y)) k)).elim
    exact (r ((b.late t l).mpr y)).elim
  rcases only_B b.raw.toThin (slot_four b.raw b.first) e d with rfl|rfl
  · exact gap.le
  exact le_rfl

theorem Gap.bad (b : Gap s t r u x a P) : Bad t (x+1) (a+1) := by
  have l := b.pos
  have m := P.left
  refine ⟨?_,?_⟩
  · by_cases z : (code t) second (a+1) (x+1)
    · exact .inl ⟨by omega,by omega,z,fun _ => b.cap⟩
    have low : Slot (code t) (a+1) (x+1) (some G) := by
      refine ⟨b.at_real,fun h e => le_of_not_gt fun y => ?_⟩
      exact z ((b.cap e).antisymm (above_min b.raw.toThin e y) ▸ e)
    obtain ⟨i,g,d,e,f,h⟩ := b.strictLow.witness
    have y : i < a+1 := by
      rcases lt_trichotomy i (a+1) with k|k|k
      · exact k
      · subst i;exact (f ((slot_cmp b.at_low low b.before d).mpr e)).elim
      exact (f ((b.far k d).mpr ((b.late k d).mp e))).elim
    obtain rfl : 1 = a := l.eq_or_lt.resolve_right (by
      intro k
      obtain ⟨j,_,w,v,q,r⟩ := code_order t (Nat.succ_lt_succ P.left) y e
        (fun s => f ((b.early k y).mpr s))
      exact r ((h _ w (v.trans (Nat.succ_lt_succ P.left)) _).mp ((b.early k v).mpr q)))
    have u₀ : (code u) G 0 (x+1) := root b.at_low.1
    have q : i = 1 := by
      rcases Nat.eq_zero_or_pos i with rfl|a
      · exact (f ((b.raw.cross Nat.one_pos (by omega : 1 ≤ x+1) e).1.symm ▸ u₀)).elim
      omega
    subst i
    have u₁ : (code u) G 1 (x+1) := (branch b.at_low.1 (by decide : 1 < 2) le_rfl).mpr
      ((b.before (by omega : 2 < x+1)).mpr (Table.lower (slot_four b.raw b.first).1
        (base_loc b.raw.toThin (by have := b.fits;omega)) gap.le))
    have top : ∀ g, (code t) g 1 (x+1) → g ≤ second := by
      intro g h;by_contra! r
      obtain ⟨_,_,w,v,_⟩ := code_order t (by omega : 2 < x+1) Nat.one_lt_two h
        (fun k => r.not_ge ((slot_four b.raw b.first).2 _ k))
      omega
    have a := above_min b.raw.toThin e ((minG e).lt_of_ne (by rintro rfl;exact f u₁))
    exact .inr ⟨rfl,⟨(top _ e).antisymm a ▸ e,top⟩,low⟩
  intro i h
  rcases h with ⟨_,y,k⟩|⟨rfl,_⟩
  · by_contra! a'
    have u := (b.late a' y).mp k.1
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact no_marked b.source.toThin b.slide (by omega) (by omega) ⟨u,fun _ z => k.2 _ ((b.late a' y).mpr z)⟩
  omega

theorem Gap.parent (b : Gap s t r u x a P) (z : (code s).Child p x) : (code t).Child (p+1) (x+1) := by
  have y := le_of_not_gt (fun l => z.last l (touch P.bit))
  have h := slide_child b.slide z (b.pos.trans y)
  refine ⟨?_,?_⟩
  · rcases y.eq_or_lt with rfl|l
    · exact touch b.at_real
    obtain ⟨_,e⟩ := h.path
    exact touch ((b.late (Nat.succ_lt_succ l) (lt e)).mpr e)
  rintro i k ⟨_,e⟩
  exact h.last k (touch ((b.late (by omega) (lt e)).mp e))
end R5Z.Letter.SupportY
