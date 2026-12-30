import R5ELimitOrd
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Global.Layers.ELimit
open Eps
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index unit pullB)
open R5Series.Figure.Gate.Zero (Clean)
open R5Series.Figure.Gate.Fall (four raise powerB undoY unpower)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (massY massB)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5PointAnchor (code bare duo)
open BTBMS (Forest)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_le epsilonAbove_fixed)
open scoped Ordinal
open Beyond (Inner strip Check)
open Powers (Basis Door)
variable {K n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}
variable {a o v : Ordinal.{0}}

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (Slice)
open R5Global.Exponents (Shift)
open Figure.Gate.Fall (Over)
open Grid (Stamp)
variable {A B : Table} {i j u b m : ℕ} {g : Addr}

theorem mid (c : Slice K A) (p : A.Peak j g i) (_l : 2 ≤ i) (s : i < u) (w : u < j) :
    ∃ h k, i ≤ k ∧ A h k u := by
  obtain ⟨y,rfl⟩ := c.real
  by_cases d : board y g i u
  · exact ⟨_,_,le_rfl,d⟩
  obtain ⟨k,h,e,_,v,_⟩ := code_order y.val w s p.bit d
  exact ⟨_,_,e.le,v⟩

theorem loc (c : Slice K A) (p : A.Peak j g i) (l : 2 ≤ i)
    (d : j ≤ b) (e : Stamp (term p n) b 2 2) :
    ∃ k, k < n ∧ b = j + k*(j-i) := by
  have w := p.left
  obtain ⟨u,k,s,t,r,f⟩ := slots_range w (w.le.trans d) (e.peak.bound.trans_eq (term_n p n))
  have z : k ≠ 0 := by intro v;rw [v,Nat.zero_mul,Nat.add_zero] at f;omega
  have eq : i = u := by
    by_contra y
    obtain ⟨h,m,v,a⟩ := mid c p l (s.lt_of_ne y) t
    have q := ((tiles p n).block k r).carry (Nat.lt_succ_of_lt t) ((p.down_same t).mpr a)
    rw [push_right s,push_right v,← f] at q
    have d' : i+k*(j-i) ≥ j := by cases k with
      | zero => contradiction
      | succ k => rw [Nat.succ_mul];omega
    have r' := e.peak.bound.trans_eq (term_n p n)
    have v' := e.limit (take_bit.mpr ⟨r',q⟩)
    rcases v' with ⟨_,h⟩|⟨_,h⟩ <;> omega
  subst u;cases k with
  | zero => contradiction
  | succ k => rw [Nat.succ_mul] at f;exact ⟨k,r,by omega⟩

theorem again (c : Slice K A) (p : A.Peak j g i) (l : 2 ≤ i)
    (w : i+1 < j) (k : ℕ) (m : k+1 ≤ n) :
    term p n G (j+k*(j-i)) (j+k*(j-i)+1) := by
  obtain ⟨h,r,v,t⟩ := mid c p l (Nat.lt_succ_self i) w
  have z : r = i := v.antisymm' (Nat.le_of_lt_succ (Table.lt t))
  subst r
  have e := ((tiles p n).block (k+1) m).carry (Nat.lt_succ_of_lt w) ((p.down_same w).mpr
    (Table.lower t (Loc.of_bit ((c.attached le_rfl (by decide) l (p.left.trans p.bound)).mpr ⟨rfl,rfl⟩)) (minG t)))
  rw [push_right (Nat.le_succ _),push_at,Nat.succ_mul,show i+(k*(j-i)+(j-i))=j+k*(j-i) by omega,
    show i+1+(k*(j-i)+(j-i))=j+k*(j-i)+1 by omega] at e
  rw [map_left (valid (Table.lower t (Loc.of_bit ((c.attached le_rfl (by decide) l (p.left.trans p.bound)).mpr ⟨rfl,rfl⟩)) (minG t))) (by change 1 ≤ i;omega)] at e
  have r := Nat.mul_le_mul_right (j-i) m
  apply take_bit.mpr
  exact ⟨by unfold border;rw [Nat.succ_mul] at r;omega,e⟩

theorem unit_case (c : Slice K A) (p : A.Peak (i+1) g i) (l : 2 ≤ i)
    (d : i+1 ≤ b) (e : Stamp (term p n) b 2 2) :
    term p (n+1) G b (b+1) ∨ g = G := by
  rcases (minG p.bit).eq_or_lt with m|m
  · exact .inr m.symm
  have v : p.down G i (i+1) := p.edge_iff.mpr ⟨Loc.of_bit
    ((c.attached le_rfl (by decide) l (p.left.trans p.bound)).mpr ⟨rfl,rfl⟩),m⟩
  obtain ⟨k,w,rfl⟩ := loc c p l d e
  left
  have z := ((tiles p (n+1)).block (k+1) (by omega)).carry (Nat.lt_succ_self _) v
  rw [push_right (Nat.le_succ _),push_at] at z
  simp only [Nat.add_sub_cancel_left,Nat.mul_one] at z ⊢
  rw [show i+(k+1)=i+1+k by omega,show i+1+(k+1)=i+1+k+1 by omega] at z
  rw [map_left (valid v) (by change 1 ≤ i;omega)] at z
  exact take_bit.mpr ⟨by unfold border;simp;omega,z⟩

theorem carry {i j : ℕ} (s : Stamp A i 2 2) (t : ∀ {g k}, A g k i ↔ B g k j) : Stamp B j 2 2 :=
  ⟨le_rfl,le_rfl,t.mp s.low,t.mp s.high,fun h => s.limit (t.mpr h)⟩

theorem cross (c : Slice K A) (w : A.n = j+1) (p : A.Peak j g i) (l : 2 ≤ i)
    (m : Over K (board t) (board s)) (q : Stamp (board t) (board s).n 2 2)
    (h : s.val.val.getLast? ≠ some 4) (d : j < (board t).n) (f : (term p n).take (board t).n = board t) :
    OnY K (raw s x) := by
  have b := m.size
  have y : j ≤ (board s).n := by omega
  have e : Stamp (term p n) (board s).n 2 2 := q.same (by rw [← f];exact take_same _ _ (by omega))
  have z : term p (n+1) G (board s).n ((board s).n+1) := by
    rcases (show i+1 ≤ j from p.left).eq_or_lt with rfl|r
    · rcases unit_case c p l y e with v|rfl
      · exact v
      have k : (board s).n < i+1+n := by
        have g := e.peak.bound;rw [term_n,border,Nat.add_sub_cancel_left,Nat.mul_one] at g;exact g
      have a := Figure.Nest.Floor.copies p (by omega : i ≤ (board s).n) k
      have r := Figure.Nest.Floor.copies (n:=n) p (by omega : i ≤ (board s).n-1) (by omega)
      have v : Stamp (board s) ((board s).n-1) 2 2 := by
        apply carry e
        intro g k
        refine (a.last.symm.trans r.last).trans ?_
        exact ((take_same _ _ (by omega : (board s).n-1 < (board t).n)).symm.trans
          (by rw [f];exact (m.same (by omega)).symm))
      have o : len s.val = (board s).n-1+1 := by rw [← code_n];change (board s).n = _;omega
      have z : Slice K (board s) := by rw [← m.front];exact Shift.cut m.slice (by omega)
      have g : Figure.Digit.Base s.val := fun {_ _} b => (z.cross (by decide : 0 < 1) (Table.lt b) le_rfl b).1
      have u := Figure.All.initial o v g
      rw [Figure.Gate.top_two z.attached (by omega)] at u
      have t0 : (board s).n = s.val.val.length := code_n _
      rw [Figure.Affine.num,t0,← List.getLast?_eq_getElem?] at u
      cases v0 : s.val.val.getLast? <;> rw [v0] at u
      · contradiction
      exact (h (v0.trans (congrArg some u))).elim
    obtain ⟨k,h0,g0⟩ := loc c p l y e
    rw [g0];exact again c p l r k (by omega)
  apply adjacent m q (B:=(term p (n+1)).take ((board t).n+1)) _
    (take_bit.mpr ⟨Nat.lt_succ_self _,by rw [b];exact z⟩)
  have t0 := Table.bound z
  have t1 := e.peak.bound.trans_eq (term_n p n)
  exact ⟨Shift.cut (Shift.term_slice c w p l _) (by omega),by rw [take_n];omega,
    by rw [take_take _ (Nat.le_succ _),← take_take _ (show (board t).n ≤ border j i n from by omega),term_head,f]⟩

theorem trace (m : Index K (raw t y)) (d : Powers.Door K s x t y) (h : s.val.val.getLast? ≠ some 4)
    (c : Slice K A) (z : R y ≤ wt 2 A) : A.take (board t).n = board t ∨ OnY K (raw s x) := by
  induction A using (wf 2).induction with
  | h A ih =>
    rcases z.eq_or_lt with e|l
    · obtain ⟨u,rfl⟩ := c.real
      obtain rfl := Figure.Gate.Zero.identified c m e.symm;exact .inl (take_long le_rfl)
    obtain ⟨T,k,r⟩ : ∃ T, Edge 2 T A ∧ R y ≤ wt 2 T := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    have m : Slice K T := by
      cases k with
      | take _ h => exact Shift.cut c h
      | copy w p s a b => rw [term_eq p a b];exact Shift.term_slice c w p s _
    rcases ih T k m r with e|e
    · cases k with
      | take w h =>
        have b := congrArg Table.n e;rw [take_n,take_n] at b
        rw [take_take _ (by omega)] at e;exact .inl e
      | copy w p s a g =>
        rw [term_eq p a g] at e
        rcases le_or_gt (board t).n _ with u|u
        · rw [term_cut _ _ u] at e;exact .inl e
        exact .inr (cross c w p s d.over d.mark h u e)
    exact .inr e

theorem weakAll (m : Inner K (raw s x)) (h : LastY s.val.val) (l : epsilonAbove (R x) < J K) : OnY K (raw s x) := by
  have b := cert m h.1
  obtain ⟨t,y,d⟩ := door b
  have a : Index K (raw t y) := d.eq ▸ b.top
  have v := d.rank.trans_lt l
  rcases trace a d h.2 (Exponents.Twins.entry5 K) (v.le.trans_eq (Exponents.Twins.jump K).symm) with e|e
  · have w := congrArg Table.n e
    have u := d.over.size
    have z := d.mark.peak.left
    rw [take_n,begin_n (by omega)] at w
    rcases (show (board t).n = 4 ∨ (board t).n = 5 by omega) with f|f
    · have y0 := d.mark.limit (h:=OmegaY.Normalization.Scale.Table.bare 2 (K+2)) (i:=2) (by
        rw [show (board s).n=3 by omega,← e,f,begin4 (by omega)]
        exact (y_high (by omega : 1 ≤ K+2)).bit)
      rcases y0 with ⟨r,_⟩|⟨r,_⟩
      · exact ((Addr.tip_left _ (by decide : 0 < 2) 0 (K+2)).ne r.symm).elim
      exact ((bare_mono 2 (by omega : 0 < K+2)).ne r.symm).elim
    rw [f,take_long (by rw [begin_n (by omega)])] at e
    have c := (Figure.Gate.Zero.slice (Beyond.inner_of a v).1).2.1
    rw [← e,Exponents.Twins.jump] at c;exact (v.ne c.symm).elim
  exact e

end R5Global.Layers.ELimit
