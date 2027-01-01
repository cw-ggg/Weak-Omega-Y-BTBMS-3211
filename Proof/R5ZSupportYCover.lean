import R5ZSupportYZone
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}

def BaseStrong (r : Expr) := r.val = [1,2] ∨ Strong r

theorem BaseStrong.thin (g : BaseStrong s) : Thin s := by
  rcases g with y|u
  · exact ⟨⟨[],y⟩,by rw [y];simp⟩
  exact u.toThin

theorem BaseStrong.wide (g : BaseStrong s) : 2 ≤ len s := by
  obtain ⟨_,a⟩ := g.thin.start;unfold len;rw [a];simp

structure Direct (s t r : Expr) : Prop where
  source : BaseStrong s
  slide : (code s).Slide (code r) 1 1 (len s)
  width : len r = len s + 1
  start : Same (code r) (code t) 3

def Covers (t s : Expr) := len s+1 ≤ len t ∧ ∃ r, Direct s t r ∧ t.val ≤ r.val

def Minimum (t s : Expr) := Covers t s ∧ ∀ r, Covers t r → s.val ≤ r.val

theorem min_list (n : ℕ) (P : Word → Prop) (e : ∃ w, w.length ≤ n ∧ P w) :
    ∃ w, (w.length ≤ n ∧ P w) ∧ ∀ v, v.length ≤ n → P v → w ≤ v := by
  classical
  induction n generalizing P with
  | zero =>
    obtain ⟨w,b,h⟩ := e
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero b)
    exact ⟨[],⟨le_rfl,h⟩,fun _ _ _ => pre_le List.nil_prefix⟩
  | succ n ih =>
    by_cases h : P []
    · exact ⟨[],⟨Nat.zero_le _,h⟩,fun _ _ _ => pre_le List.nil_prefix⟩
    have b : ∃ i : ℕ, ∃ w : Word, w.length ≤ n ∧ P (i :: w) := by
      obtain ⟨_|⟨i,w⟩,l,v⟩ := e
      · exact (h v).elim
      exact ⟨i,w,Nat.le_of_succ_le_succ l,v⟩
    obtain ⟨w,⟨l,v⟩,y⟩ := ih _ (Nat.find_spec b)
    refine ⟨Nat.find b :: w,⟨Nat.succ_le_succ l,v⟩,?_⟩
    rintro (_|⟨i,t⟩) r u
    · exact (h u).elim
    have z := Nat.le_of_succ_le_succ r
    rcases (Nat.find_min' b ⟨t,z,u⟩).eq_or_lt with rfl|f
    · exact le_of_not_gt (fun a => (y t z u).not_gt (List.lex_cons_iff.mp a))
    exact le_of_lt (show Nat.find b :: w < i :: t from List.Lex.rel f)

theorem Witness.minimum (g : Witness s t d) : ∃ u, Minimum t u ∧ u.val ≤ s.val := by
  have e := g.width
  obtain ⟨_,f,_⟩ := g.block
  have a : 2 < len t := by rw [e,f];simp
  obtain ⟨r,k,w,z,y⟩ := g.predict (by decide : 0 < 1) a
  have b := g.wide
  let u := Dynamics.take s (len t-1)
  let r' := Dynamics.take r (len t)
  have u' : len u = len t-1 := List.length_take.trans (min_eq_left (by change len t-1 ≤ len s;omega))
  have z' : len r' = len t := List.length_take.trans (min_eq_left (by change len t ≤ len r;omega))
  have c : BaseStrong u := by
    rcases (show 2 ≤ len t-1 by omega).eq_or_lt with m|m
    · obtain ⟨_,q⟩ := g.strong.start
      left;change s.val.take _ = _;rw [←m,q];rfl
    exact .inr (g.strong.take m (by omega))
  have p : Covers t u := by
    refine ⟨by omega,r',⟨c,?_,by omega,?_⟩,?_⟩
    · rw [u'];unfold u r';rw [code_take,code_take]
      apply ((k.restrict (by omega : len t-1 ≤ len s)).source (take_same _ _)).target (take_same _ _).symm
      intro i h;unfold push;split <;> omega
    · unfold r';rw [code_take];exact ((take_same _ _).restrict a).trans z
    change t.val ≤ r.val.take (len t)
    suffices h : ∀ (v w : Word) (n : ℕ), v ≤ w → v.take n ≤ w.take n by
      simpa only [len,List.take_length] using h _ _ (len t) y
    intro v w n h
    induction n generalizing v w with
    | zero => simp
    | succ n ih =>
      cases v with
      | nil => exact pre_le List.nil_prefix
      | cons i v =>
        cases w with
        | nil => exact (h.not_gt (show [] < i :: v from List.Lex.nil)).elim
        | cons j w =>
          rw [List.take_succ_cons,List.take_succ_cons]
          rcases lt_trichotomy i j with f|rfl|f
          · exact le_of_lt (show i :: _ < j :: _ from List.Lex.rel f)
          · exact le_of_not_gt (fun q => (ih v w (le_of_not_gt fun y => h.not_gt (List.Lex.cons y))).not_gt (List.lex_cons_iff.mp q))
          exact (h.not_gt (List.Lex.rel f)).elim
  obtain ⟨_,⟨_,v,rfl,h⟩,m⟩ := min_list (len t) (fun l => ∃ v : Expr, l = v.val ∧ Covers t v)
    ⟨_,by change len u ≤ len t;omega,u,rfl,p⟩
  have q : Minimum t v := ⟨h,fun j k => m _ (by change len j ≤ len t;have := k.1;omega) ⟨_,rfl,k⟩⟩
  exact ⟨_,q,(q.2 _ p).trans (pre_le (List.take_prefix _ _))⟩

theorem Direct.below_cap {b : Expr} (k : Direct s t r) (q : Split (code u) (code b) 1 second x)
    (h : AllHigh u) (m : Same (code t) (code b) 3) (l : s.val < u.val) : r.val < b.val := by
  have a := k.source.wide
  have y := (code_n _).symm.trans q.left
  have z := (code_n _).symm.trans q.width
  have w := k.width
  have p := h.tall q.cut (by omega)
  have g := (q.division (code_order _) p).slide
  have e := k.start.trans m
  rcases first_difference (code s) (code u) (min (len s) (len u)) with f|⟨j,d,c,b'⟩
  · have lt : len s < len u := by
      by_contra! v
      rw [min_eq_right v] at f
      exact l.not_ge (pre_le (word_prefix f.symm v))
    rw [min_eq_left lt.le] at f
    have v : Same (code r) (code b) (len r) := by
      rw [w]
      obtain ⟨i,q⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : len s ≠ 0)
      have v := k.slide.source f.symm
      rw [q] at v ⊢
      exact slide_same v (g.restrict (by omega)) (by omega) e
    exact prefix_strict (word_prefix v (by omega)) (by change len r < len b;omega)
  rcases b' with b'|b'
  case inr => exact (l.asymm (show u.val < s.val from short_lex (by omega) (by omega) c.symm b')).elim
  have j' : 1 < j := lt_of_not_ge (fun z => b'.2 ((k.source.thin.pre.trans h.pre.symm).match_col (Nat.lt_succ_of_le z) _))
  have same : Same (code r) (code b) (j+1) := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact slide_same ((k.slide.restrict (by omega : i+1 ≤ len s)).source c.symm)
      (g.restrict (by omega)) (by omega) e
  obtain ⟨F,Y,v,r',f⟩ := q.lower_at (code_order _) p (by omega : j ≤ x) c b' (code_order _)
  have e' := same.trans r'
  have k' := k.slide.restrict (by omega : j+1 ≤ len s)
  apply short_lex (by omega : j+1 < len r) (by omega) same
  rcases f with ⟨f,z⟩|⟨f,z⟩
  · exact (Slide.strict_lt k' v j' e' f).trans_dom z
  rcases e'.tri with b|b|b
  · exact b.trans z
  · exact b.dom.trans_earlier z
  exact ((Slide.reflect_lt v k' j' e'.symm b).2.not_ge f).elim

theorem level_le (g : Witness s t d) (l : Level d u) (c : Covers t r) : u.val ≤ r.val := by
  obtain ⟨_,v,k,b⟩ := c
  rcases l.1 with e|⟨h,_,a,⟨z,x,q,rfl⟩,y⟩
  · obtain ⟨_,p⟩ := k.source.thin.start;rw [e,p];exact pre_le ⟨_,rfl⟩
  have m : t.val.take 3 = [1,2,4] := by obtain ⟨_,f,_⟩ := g.block;rw [g.raw,f];rfl
  have w : z.val.take 2 = [1,2] := by simpa [List.take_take] using congrArg (List.take 2) (q.anchor h).first
  have a : Same (code t) (code z) 3 := by
    apply code_front (front:=[1,2,4]) (tail:=t.val.drop 3) (tail':=z.val.drop 3)
    · exact (List.take_append_drop 3 t.val).symm.trans (by rw [m])
    exact (List.take_append_drop 3 z.val).symm.trans (by rw [(q.anchor h).first])
  refine le_of_not_gt (fun v' => y ?_)
  have eq : t.val < z.val := b.trans_lt (k.below_cap q h a v')
  rw [g.raw,←List.take_append_drop 2 z.val,w] at eq
  exact List.lex_cons_iff.mp (List.lex_cons_iff.mp eq)
end R5Z.Letter.SupportY
