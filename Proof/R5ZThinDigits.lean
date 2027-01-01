import R5ZThinSlice
import R5SeriesFigureMaps
import R5SeriesFigureOffset

/-! 共根拼接及首个 3 切分的原生数字恒等式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num num_take)
variable {A B : Table} {e b i j x a : ℕ} {h : Addr} {s t : Expr}

theorem Footing.down (v : Footing B e b) (p : B.Peak x h a) (l : e ≤ a) :
    Footing p.down e b := by
  have m := p.left
  refine ⟨v.first,by rw [p.down_n];omega,?_⟩
  intro g i j k y z
  rw [p.down_n] at z
  rcases (Nat.le_of_lt_succ z).eq_or_lt with rfl|u
  · rw [p.left_iff (k.trans_le l)];exact v.fill k l (m.trans p.bound)
  rw [p.down_same u];exact v.fill k y (u.trans p.bound)

theorem Slice.lowered (v : Slice A B e b) (p : A.Peak x h a) (l : 1 ≤ a) (w : A.n = x+1) :
    ∃ q : B.Peak (mv 1 e x) (h.map (mv 1 e)) (mv 1 e a), Slice p.down q.down e b := by
  obtain ⟨q,f,r⟩ := Figure.Affine.align v.cross v.toFooting.cross v.length w v.fwd v.rev p l
  have m := p.left
  have u := v.pos
  have t : Footing A 1 0 := ⟨Nat.one_pos,by omega,by
    intro g i j k y z
    rw [v.low (Nat.zero_le _) k y z,Nat.le_zero]⟩
  refine ⟨q,v.toFooting.down q (mv_ge l),by rw [p.down_n,q.down_n];unfold mv;split <;> omega,?_,f,r⟩
  intro g i j _ k y z
  rw [(t.down p l).fill k y z,Nat.le_zero]

theorem last_num {n : ℕ} (w : len s = x+1) (r : s.val = s.val.take x ++ [n]) : num s.val x = n := by
  have h : (s.val.take x).length = x := by rw [List.length_take];unfold len at w;omega
  unfold num
  conv => lhs;arg 1;arg 1;rw [r]
  have m := List.getElem?_concat_length (l:=s.val.take x) (a:=n)
  rw [h] at m
  rw [m];rfl

theorem Slice.last (v : Slice (code s) (code t) e b) (h : b ≤ 1)
    (c : Attached (code t) 0 1) (l : 1 ≤ x) (w : len s = x+1) :
    num t.val (mv 1 e x) = num s.val x + b := by
  generalize m : num s.val x = n
  induction n using Nat.strongRecOn generalizing s t with
  | ind n ih =>
    have y := v.length
    rw [code_n,code_n] at y
    have z : len t = mv 1 e x + 1 := by unfold mv;split <;> omega
    have eq := (code_n _).trans w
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
        refine ⟨(v.fill v.first k (by rw [code_n];omega)).mpr ⟨rfl,le_rfl⟩,?_⟩
        intro g i t
        rcases lt_or_ge i e with r|r
        · obtain ⟨rfl,u⟩ := (v.fill r k (bound t)).mp t
          exact ⟨le_rfl,fun _ => u⟩
        have u := v.rev r (bound t) t
        rw [mv_cancel l] at u;exact (f (mv_ge r) u).elim
      have u := last_num w (Letter.peak_value w p)
      rcases h.eq_or_lt with rfl|h
      · have d := v.first
        have g : Cross (code t) 1 1 := fun ⦃_ _ _⦄ r j t =>
          ⟨((c (Nat.zero_le _) r j (bound t)).mp t).1,Nat.one_pos⟩
        rw [last_num z (Letter.peak_three z q ((c le_rfl Nat.one_pos le_rfl
          (by rw [code_n];omega)).mpr ⟨rfl,rfl⟩) g)];omega
      obtain rfl : b = 0 := by omega
      rw [last_num z (Letter.peak_value z q)];omega
    obtain ⟨g,r,p⟩ := (split_last (code s) x).resolve_left (fun b => b d)
    have k' := v.cross.active p a d
    obtain ⟨q,f⟩ := v.lowered p k' eq
    obtain ⟨s',w',e',_,u⟩ := Figure.Affine.reduce w p
    obtain ⟨t',_,b',_,a'⟩ := Figure.Affine.reduce z q
    have c' : Attached (code t') 0 1 := by
      rw [b'];intro g i j _ r' k' t'
      have z' : Footing (code t) 1 0 := ⟨Nat.one_pos,by rw [code_n];omega,by
        intro g i j k y z
        rw [c (Nat.zero_le _) k y z,Nat.le_zero]⟩
      rw [(z'.down q (v.pos.trans (mv_ge (by assumption)))).fill r' k' t',Nat.le_zero]
    rw [← e',← b'] at f
    rw [a',ih _ (by omega : num s'.val x < n) f c' w' rfl];omega

theorem Slice.cut (v : Slice A B e b) (l : 1 ≤ x) (w : x < A.n) :
    Slice (A.take (x+1)) (B.take (mv 1 e x+1)) e b := by
  have m := v.length
  have k := mv_ge (e:=e) l
  have t : mv 1 e x < B.n := by unfold mv;split <;> omega
  refine ⟨⟨v.first,by rw [take_n];omega,?_⟩,?_,v.low.take _,?_,?_⟩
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

theorem Slice.word (v : Slice (code s) (code t) e b) (h : b ≤ 1)
    (c : Attached (code t) 0 1) : t.val.drop e = s.val.tail.map (· + b) := by
  have m := v.length
  rw [code_n,code_n,len,len] at m
  apply List.ext_getElem (by rw [List.length_map,List.length_drop,List.length_tail];omega)
  intro i r u
  rw [List.length_drop] at r
  let a := Dynamics.take s (i+1+1)
  let z := Dynamics.take t (mv 1 e (i+1)+1)
  have v' : Slice (code a) (code z) e b := by
    unfold a z;rw [code_take,code_take]
    exact v.cut (by omega) (by rw [code_n,len];omega)
  have y := v'.last h (by unfold z;rw [code_take];exact c.take _) (by omega : 1 ≤ i+1)
    (by unfold a;change (s.val.take _).length = _;rw [List.length_take];omega)
  have eq : mv 1 e (i+1) = e+i := by unfold mv;split <;> omega
  change num (t.val.take _) _ = num (s.val.take _) _ + _ at y
  rw [eq,num_take _ (by omega),num_take _ (by omega),num,num,
    List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at y
  rw [List.getElem_drop,List.getElem_map,List.getElem_tail];exact y

theorem slice_of_word (v : Footing (code t) e b) (h : b ≤ 1) (c : Attached (code t) 0 1)
    (start : ∃ l, s.val = 1 :: l) (w : t.val.drop e = s.val.tail.map (· + b)) :
    Slice (code s) (code t) e b := by
  obtain ⟨u,r⟩ := v.pick (code_order _)
  have a := (r.word h c).symm.trans w
  have y := r.length
  have k := v.width
  rw [code_n,len] at y
  have u0 : u.val ≠ [] := by intro d;rw [d,List.length_nil] at y;omega
  obtain ⟨l,f⟩ := start
  obtain ⟨l',d,_⟩ := u.property.resolve_left u0
  rw [d,f,List.tail_cons,List.tail_cons] at a
  have eq := List.map_injective_iff.mpr (show Function.Injective (· + b) from fun _ _ e => Nat.add_right_cancel e) a
  rwa [show s = u from Subtype.ext (by rw [d,f,eq])]
end R5Z.Thin
