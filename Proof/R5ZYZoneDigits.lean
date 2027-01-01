import R5ZYZoneSlice
/-! 沿 R5ZThinDigits 的同步降峰，空内部列按挂点数字计费。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
theorem Footing.down (v : Footing B e P) (p : B.Peak x h a) (l : e ≤ a) :
    Footing p.down e P := by
  have m := p.left
  refine ⟨v.pos,v.zero,by rw [p.down_n];omega,?_⟩
  intro g i j k y z
  rw [p.down_n] at z
  rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|u
  · rw [p.left_iff (k.trans_le l)];exact v.fill k l (m.trans p.bound)
  rw [p.down_same u];exact v.fill k y (u.trans p.bound)

theorem Slice.lowered (v : Slice A B e P) (p : A.Peak x h a) (l : 1 ≤ a) (w : A.n = x+1) :
    ∃ q : B.Peak (mv 1 e x) (h.map (mv 1 e)) (mv 1 e a), Slice p.down q.down e P := by
  obtain ⟨q,f,r⟩ := Figure.Affine.align v.cross v.toFooting.cross v.length w v.fwd v.rev p l
  have m := p.left
  have u := v.pos
  have t : Footing A 1 (· = 0) := ⟨Nat.one_pos,rfl,by omega,by
    intro g i j k y z
    rw [v.low (Nat.zero_le _) k y z]⟩
  refine ⟨q,v.toFooting.down q (mv_ge l),by rw [p.down_n,q.down_n];unfold mv;split <;> omega,?_,f,r⟩
  intro g i j _ k y z
  rw [(t.down p l).fill k y z]

theorem Slice.last (v : Slice (code s) (code t) e P) (l₀ : b < e)
    (pb : P b) (top : ∀ i, P i → i ≤ b) (eq : num t.val b = m+1) (l : 1 ≤ x) (w : len s = x+1) :
    num t.val (mv 1 e x) = num s.val x + m := by
  generalize digits : num s.val x = n
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    have y := v.length
    rw [code_n,code_n] at y
    have z : len t = mv 1 e x + 1 := by unfold mv;split <;> omega
    have width := (code_n _).trans w
    have k := mv_ge (e:=e) l
    rcases active_or (code s) 1 x with f|⟨g,i,a,d⟩
    · have p : (code s).Peak x G 0 := by
        refine ⟨(v.low le_rfl Nat.one_pos l (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
        intro g i t
        rcases lt_or_ge i 1 with r|r
        · obtain ⟨rfl,rfl⟩ := (v.low (Nat.zero_le _) r l (bound t)).mp t
          exact ⟨le_rfl,fun _ => le_rfl⟩
        exact (f r t).elim
      have q : (code t).Peak (mv 1 e x) G b := by
        refine ⟨(v.fill l₀ k (by rw [code_n];omega)).mpr ⟨rfl,pb⟩,?_⟩
        intro g i t
        rcases lt_or_ge i e with r|r
        · obtain ⟨rfl,u⟩ := (v.fill r k (bound t)).mp t
          exact ⟨le_rfl,fun _ => top _ u⟩
        have u := v.rev r (bound t) t
        rw [mv_cancel l] at u;exact (f (mv_ge r) u).elim
      have u := R5Z.Thin.last_num w (Letter.peak_value w p)
      have f := low_digit z q
      omega
    obtain ⟨g,r,p⟩ := (split_last (code s) x).resolve_left (fun b => b d)
    have k' := v.cross.active p a d
    obtain ⟨q,f⟩ := v.lowered p k' width
    obtain ⟨s',w',e',_,u⟩ := Figure.Affine.reduce w p
    obtain ⟨t',_,b',t₀,a'⟩ := Figure.Affine.reduce z q
    have z' : num t'.val b = m+1 := (t₀ b (by omega)).trans eq
    rw [← e',← b'] at f
    rw [a',ih _ (by omega : num s'.val x < n) f z' w' rfl];omega

theorem Slice.cut (v : Slice A B e P) (l : 1 ≤ x) (w : x < A.n) :
    Slice (A.take (x+1)) (B.take (mv 1 e x+1)) e P := by
  have width := v.length
  have k := mv_ge (e:=e) l
  have t : mv 1 e x < B.n := by unfold mv;split <;> omega
  refine ⟨⟨v.pos,v.zero,by rw [take_n];omega,?_⟩,?_,v.low.take _,?_,?_⟩
  · intro h i j z r u
    rw [take_n] at u
    rw [take_bit,and_iff_right (lt_min_iff.mp u).1,v.fill z r (lt_min_iff.mp u).2]
  · rw [take_n,take_n];unfold mv;split <;> omega
  · intro h i j z _ u
    obtain ⟨a,d⟩ := take_bit.mp u
    exact take_bit.mpr ⟨by unfold mv;split_ifs <;> omega,v.fwd z (bound d) d⟩
  intro h i j z _ u
  obtain ⟨a,d⟩ := take_bit.mp u
  exact take_bit.mpr ⟨by unfold mv at *;split_ifs at * <;> omega,v.rev z (bound d) d⟩

theorem Slice.word (v : Slice (code s) (code t) e P) (l₀ : b < e)
    (pb : P b) (top : ∀ i, P i → i ≤ b) (eq : num t.val b = m+1) : t.val.drop e = s.val.tail.map (· + m) := by
  have width := v.length
  rw [code_n,code_n,len,len] at width
  apply List.ext_getElem (by rw [List.length_map,List.length_drop,List.length_tail];omega)
  intro i r u
  rw [List.length_drop] at r
  let a := Dynamics.take s (i+1+1)
  let z := Dynamics.take t (mv 1 e (i+1)+1)
  have v' : Slice (code a) (code z) e P := by
    unfold a z;rw [code_take,code_take]
    exact v.cut (by omega) (by rw [code_n,len];omega)
  have y := v'.last l₀ pb top (by change num (t.val.take _) b = _;rw [num_take _ (by have := mv_ge (e:=e) (by omega : 1 ≤ i+1);omega),eq]) (by omega : 1 ≤ i+1)
    (by unfold a;change (s.val.take _).length = _;rw [List.length_take];omega)
  have eq : mv 1 e (i+1) = e+i := by unfold mv;split <;> omega
  change num (t.val.take _) _ = num (s.val.take _) _ + _ at y
  rw [eq,num_take _ (by omega),num_take _ (by omega),num,num,
    List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at y
  rw [List.getElem_drop,List.getElem_map,List.getElem_tail];exact y


end R5ZYZone
