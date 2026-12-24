import R5WRebaseTrace

/-! Old colours have displacement zero. Internal colours have positive displacement
and no old slot. Compare both in the actual glyph order. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WRebase
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest R5WDescent
open OneY.PairPTO.ACA Second Function R5WCode R5WInternal R5WPool R5WBlocks R5WBranches
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WFreeze (address Slot)
open R5WKeys (ink glyph smaller TextOrder)
noncomputable section
variable {U A : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) [LinearOrder A]
  {x y : Old V} {i j v w f g B : Num V} {a : O H} {r : O H → Num V}

theorem ink_zero (e : R.right i = R.zero ∨ limit R H x < R.right i) :
    ink R H x (R.right i) = zero H := by
  unfold ink
  split
  · rename_i h
    obtain ⟨p,b,z,o,l,t⟩ := h.choose_spec
    rw [← b] at e
    rcases e with e|e
    · exact ((show R.zero < R.S p from (lt_next R).mpr (zero_le R _)).ne' e).elim
    rw [limit,R5WFreeze.address_eq R l] at e
    exact ((lt_next R).mp e |>.not_gt (l.1 _ _ t).1).elim
  rfl

abbrev source (H : HeadData V) (x : Old V) (i : Num V) := ink R H x (R.right i)
abbrev distance (H : HeadData V) (x : Old V) (i : Num V) := gap R (R.right i) (limit R H x)

def Colour (H : HeadData V) (x : Old V) (r : O H → Num V) (B i w : Num V) :=
  R.left w = R.left i ∧
  ((R.left i ≠ R.S R.one ∧ R.right w = R.zero ∧ distance R H x i = R.zero ∧ source R H x i = zero H) ∨
   (R.left i = R.S R.one ∧
     ((distance R H x i = R.zero ∧ R.right w = R.S (r (source R H x i)) ∧ r (source R H x i) < B ∧
        Occ R x (limit R H x) (source R H x i)) ∨
      ∃ z, distance R H x i = R.S z ∧ source R H x i = zero H ∧ R.right w = R.S (R5WInternal.add R B z))))

theorem colour (l : ∀ j < limit R H x, get R f j = r (ink R H x (R.S j)) ∧ get R f j < B)
    (e : Mark R f B (limit R H x) i w) : Colour R H x r B i w := by
  refine ⟨e.1,?_⟩
  rcases e.2 with ⟨h,j,_,b,t⟩|⟨h,j,u,d⟩
  · right;refine ⟨h,?_⟩
    rcases t with ⟨p,q,u⟩|⟨p,q,u⟩
    · have v := l j p
      rw [b] at v
      exact .inl ⟨q,u.trans (congrArg R.S v.1),v.1 ▸ v.2,_,p,by rw [b]⟩
    exact .inr ⟨_,q,ink_zero R (.inr (b ▸ (lt_next R).mpr p)),u⟩
  exact .inl ⟨h,u,d,ink_zero R (.inl j)⟩

abbrev Increases (H : HeadData V) (x y : Old V) (r : O H → Num V) :=
  ∀ b, (Occ R x (limit R H x) b ∨ Occ R y (limit R H y) b) → ∀ c, b < c → r b < r c

theorem at_least (B i : Num V) : B ≤ R5WInternal.add R B i := by
  have a := (shift_strict R B).monotone (zero_le R i)
  rwa [R5WInternal.add,PA.Arithmetic.add_zero] at a

theorem succ_lt {a b : Num V} : R.S a < R.S b ↔ a < b := (lt_next R).trans (next R)

theorem same_colour (h : Increases R H x y r) (p : Colour R H x r B i w) (q : Colour R H y r B j v)
    (l : R.left w = R.left v) (u : R.right w = R.right v) : glyph R H x i = glyph R H y j := by
  change toLex (toLex (R.left i,distance R H x i),source R H x i) =
    toLex (toLex (R.left j,distance R H y j),source R H y j)
  have e := p.1.symm.trans (l.trans q.1)
  rw [e]
  rcases p.2 with ⟨a,_,b,c⟩|⟨a,t⟩ <;> rcases q.2 with ⟨d,_,f,g⟩|⟨d,z⟩
  · rw [b,c,f,g]
  · exact (a (e.trans d)).elim
  · exact (d (e.symm.trans a)).elim
  rcases t with ⟨s,b,c,k⟩|⟨n,b,c,s⟩ <;> rcases z with ⟨d,f,g,t⟩|⟨m,d,g,f⟩
  · have eq := R.succ_injective (b.symm.trans (u.trans f))
    have m : source R H x i = source R H y j := le_antisymm
      (le_of_not_gt fun p => eq.symm.not_lt (h _ (.inr t) _ p))
      (le_of_not_gt fun p => eq.not_lt (h _ (.inl k) _ p))
    rw [s,d,m]
  · exact (c.not_ge ((at_least R _ _).trans_eq (R.succ_injective (b.symm.trans (u.trans f))).symm)).elim
  · exact (g.not_ge ((at_least R _ _).trans_eq (R.succ_injective (s.symm.trans (u.trans f))))).elim
  obtain rfl := (shift_strict R B).injective (R.succ_injective (s.symm.trans (u.trans f)))
  rw [b,c,d,g]

theorem less_colour (h : Increases R H x y r) (p : Colour R H x r B i w) (q : Colour R H y r B j v)
    (l : smaller R w v) : glyph R H x i < glyph R H y j := by
  change toLex (toLex (R.left i,distance R H x i),source R H x i) <
    toLex (toLex (R.left j,distance R H y j),source R H y j)
  apply Prod.Lex.lt_iff.mpr
  simp only [ofLex_toLex]
  rcases l with l|⟨l,u⟩
  · exact .inl (Prod.Lex.lt_iff.mpr (.inl (p.1.symm.trans_lt (l.trans_eq q.1))))
  have e := p.1.symm.trans (l.trans q.1)
  rw [e]
  rcases p.2 with ⟨a,b,_⟩|⟨a,t⟩ <;> rcases q.2 with ⟨d,f,_⟩|⟨d,z⟩
  · exact (u.ne (b.trans f.symm)).elim
  · exact (a (e.trans d)).elim
  · exact (d (e.symm.trans a)).elim
  rcases t with ⟨s,b,c,k⟩|⟨n,b,c,s⟩ <;> rcases z with ⟨d,f,g,t⟩|⟨m,d,g,f⟩
  · rw [s,d]
    have k := (succ_lt R).mp (b.symm.trans_lt (u.trans_eq f))
    exact .inr ⟨rfl,lt_of_not_ge fun v => v.eq_or_lt.elim (fun z => k.ne (congrArg r z.symm))
      (fun l => k.not_gt (h _ (.inr t) _ l))⟩
  · rw [s,d]
    exact .inl (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,(lt_next R).mpr (zero_le R _)⟩))
  · exact (g.not_ge ((at_least R _ _).trans ((succ_lt R).mp (s.symm.trans_lt (u.trans_eq f))).le)).elim
  rw [b,d]
  exact .inl (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,(succ_lt R).mpr ((shift_strict R B).lt_iff_lt.mp
    ((succ_lt R).mp (s.symm.trans_lt (u.trans_eq f))))⟩))

def Printed (H : HeadData V) (x : Old V) (r : O H → Num V) (B i w : Num V) :=
  len R i = len R w ∧ ∀ k < len R w, Colour R H x r B (get R i k) (get R w k)

variable {ord : TextOrder R H A}
  (h : Increases R H x y r) (p : Printed R H x r B i w) (q : Printed R H y r B j v)
include h p q

theorem equal_weight (e : w = v) : ord.weight x i = ord.weight y j := by
  subst v
  apply (ord.same ..).mpr
  funext k
  rw [R5WKeys.text,R5WKeys.text,p.1,q.1]
  split
  · rename_i l
    rw [same_colour R h (p.2 _ l) (q.2 _ l) rfl rfl]
  rfl

theorem less_weight (l : First R (smaller R) w v) : ord.weight x i < ord.weight y j := by
  obtain ⟨k,s,e,u⟩ := l
  apply (ord.cmp ..).mpr
  refine ⟨k,fun n t => ?_,?_⟩
  · have m : n < len R w := t.trans_le (u.elim Eq.le fun g => g.1.le)
    have f := p.2 _ m
    rw [e _ t] at f
    rw [R5WKeys.text,R5WKeys.text,p.1,q.1,if_pos m,if_pos (t.trans s),
      same_colour R h f (q.2 _ (t.trans s)) rfl rfl]
  rw [R5WKeys.text,R5WKeys.text,p.1,q.1,if_pos s]
  rcases u with u|⟨u,z⟩
  · rw [if_neg u.not_lt];exact WithBot.bot_lt_coe _
  rw [if_pos u];exact WithBot.coe_lt_coe.mpr (less_colour R h (p.2 _ u) (q.2 _ s) z)

omit h p q
open R5WKeys (sheet has column)
variable {m : Nat} {D : Decoder m} {d : Num V → Num V}

theorem printed (s : Colours R D d) (l : Covered R d (address R H x)) (c : Cap R (address R H x) f B)
    (u : ∀ j < limit R H x, get R f j = r (ink R H x (R.S j)) ∧ get R f j < B)
    (t : has R (address R H x) i) : Printed R H x r B (sheet R (address R H x) i)
      (column R (paintAt R H x f B i)) := by
  have w := s.read _ _ _ l c i ((shift_ge R _ _).trans_lt t.2.1) t
  exact ⟨w.1,fun k h => colour R u (w.2 k h)⟩

theorem columns_of_printed (s : Colours R D d) (h : Increases R H x y r)
    (left : ∀ i, has R (address R H x) i → Printed R H x r B (sheet R (address R H x) i)
      (column R (paintAt R H x f B i)))
    (right : ∀ i, has R (address R H y) i → Printed R H y r B (sheet R (address R H y) i)
      (column R (paintAt R H y g B i))) (ord : TextOrder R H A) : Columns R D ord x f y g B := by
  have rev : Increases R H y x r := fun _ e => h _ e.symm
  suffices step : ∀ i, has R (address R H x) i → has R (address R H y) i →
      (paintAt R H x f B i = paintAt R H y g B i ↔ token R ord x i = token R ord y i) ∧
      (EarlierCol R D (paintAt R H x f B i) (paintAt R H y g B i) ↔ token R ord x i < token R ord y i) from
    ⟨fun i p q => (step i p q).1,fun i p q => (step i p q).2⟩
  intro i hx hy
  have p := left i hx
  have q := right i hy
  have lt : EarlierCol R D (paintAt R H x f B i) (paintAt R H y g B i) → token R ord x i < token R ord y i :=
    fun e => less_weight R h p q ((s.flat _ _).2 e)
  have gt : EarlierCol R D (paintAt R H y g B i) (paintAt R H x f B i) → token R ord y i < token R ord x i :=
    fun e => less_weight R rev q p ((s.flat _ _).2 e)
  have eq : paintAt R H x f B i = paintAt R H y g B i → token R ord x i = token R ord y i :=
    fun e => equal_weight R h p q (congrArg (column R) e)
  refine ⟨⟨eq,fun e => ?_⟩,⟨lt,fun e => ?_⟩⟩
  · exact ((s.tri _ _).resolve_left (mt lt e.not_lt)).resolve_right (mt gt e.symm.not_lt)
  exact (s.tri _ _).resolve_right (fun k => k.elim (mt eq e.ne) (mt gt e.not_gt))

theorem Common.columns (w : Common R x y a f g B) (s : Colours R D d)
    (l : Covered R d (address R H x)) (u : Covered R d (address R H y)) (ord : TextOrder R H A) :
    Columns R D ord x f y g B := by
  obtain ⟨r,_,b,c,h⟩ := w.shared
  exact columns_of_printed R s h (fun _ => printed R s l w.left b) (fun _ => printed R s u w.right c) ord
end
end R5WRebase
