import R5ZThinBlock

/-! 原生单块乘方和各 2 块的共根乘积。不要求标准性或相对许可。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series Ordinal
open OmegaY.Expansion Dynamics
open scoped Ordinal
open R5Series.Figure.Affine (num)
variable {s t u : Expr} {b : ℕ}

def join (s u : Expr) (b : ℕ) := s.val ++ u.val.tail.map (· + b)

noncomputable def atom (s : Expr) : Ordinal.{0} := if s.val = [1,2] then 0 else rank s

noncomputable def expo (u : Expr) := wt 1 (code u)

theorem Shape.power (v : Shape u) : rank u = ω ^ expo u := by
  rw [← code_rank];exact Letter.root_power (by rw [code_n];exact v.wide) v.low

theorem Shape.one (h : s.val = [1]) : expo s = 0 := wt_empty (by rw [code_n,len,h];exact le_rfl)

theorem thin_length (v : Letter.Thin s) : 1 < len s := by
  obtain ⟨a,f⟩ := v.start;unfold len;rw [f];simp

theorem Head.block (v : Head s) : Block s := by
  rcases v with h|h
  · exact ⟨⟨⟨[],h⟩,by simp [h]⟩,by simp [h]⟩
  refine ⟨h.toThin,?_⟩
  intro t
  obtain ⟨i,m,k⟩ := List.getElem_of_mem t
  rw [List.length_drop] at m
  rw [List.getElem_drop] at k
  have := h.high (by omega : 2 ≤ 2+i) (by unfold len;omega);omega

theorem Head.upper (v : Head s) : Letter.Upper (code s) := by
  rcases v with h|h
  · intro j k l;rw [code_n,len,h] at l;simp at l;omega
  exact h.upper

theorem Head.val (v : Head s) : expo s = ω ^ atom s := by
  unfold atom expo
  split
  next h =>
    have w : (code s).n = 1+1 := by rw [code_n,len,h];rfl
    rw [opow_zero,wt_blank w le_rfl (fun y t => y.not_gt (lt t)),wt_empty (by rw [take_n];omega)]
    simp
  next h =>
    have t := v.resolve_left h
    rw [t.fixed,t.power]
    exact (Letter.upper_fixed (by rw [code_n];exact t.wide) t.cross
      (t.link Nat.one_pos (by rw [code_n];exact thin_length t.toThin)) t.upper).symm

theorem join_width (z : Shape u) (w : t.val = join s u b) : len t + 1 = len s + len u := by
  have m := z.wide
  unfold len at *;rw [w,join,List.length_append,List.length_map,List.length_tail];omega

theorem join_start (v : Letter.Thin s) (z : Shape u) (w : t.val = join s u b) : Letter.Thin t := by
  obtain ⟨l,f⟩ := v.start
  refine ⟨⟨l ++ _,by rw [w,join,f];rfl⟩,?_⟩
  rw [w,join,f,List.cons_append,List.tail_cons,List.mem_append]
  have a := v.tail;rw [f,List.tail_cons] at a
  rintro (k|k)
  · contradiction
  obtain ⟨i,y,h⟩ := List.mem_map.mp k;have := z.min y;omega

theorem join_block (v : Block s) (z : Shape u) (w : t.val = join s u 1) : Block t := by
  refine ⟨join_start v.toThin z w,?_⟩
  rw [w,join,List.drop_append_of_le_length (thin_length v.toThin),List.mem_append]
  rintro (k|k)
  · exact v.single k
  obtain ⟨i,y,h⟩ := List.mem_map.mp k;have := z.min y;omega

theorem join_take (w : t.val = join s u b) : (code t).take (len s) = code s := by
  rw [← code_take]
  exact congrArg code (Subtype.ext (by change t.val.take s.val.length = _;rw [w,join,List.take_left]))

theorem join_slice (v : Letter.Thin s) (z : Shape u) (w : t.val = join s u b)
    (y : b = 0 ∨ b = 1 ∧ Block s) : Slice (code u) (code t) (len s) b := by
  have k := thin_length v
  have m := join_width z w
  have l := z.wide
  have a := join_start v z w
  have f : len s < len t → num t.val (len s) = 2+b := by
    intro r
    rcases z with z|z
    · have : len u = 1 := by rw [len,z];rfl
      omega
    obtain ⟨c,h⟩ := z.start
    unfold num;rw [w,join,List.getElem?_append_right le_rfl,h,Nat.sub_self];rfl
  refine slice_of_word ?_ (by rcases y with rfl|⟨rfl,_⟩ <;> omega) a.attached z.start ?_
  · rcases y with rfl|⟨rfl,r⟩
    · exact foot_two a k (by omega) f
    exact foot_three (join_block r z w) k (by omega) f
  rw [w,join,len,List.drop_left]

theorem join_exp (v : Block s) (z : Shape u) (w : t.val = join s u 1) :
    expo t = expo s * rank u := by
  have p := join_slice v.toThin z w (.inr ⟨rfl,v⟩)
  have a : Attached (code t) 1 (len s) := by
    intro h i j l m k y
    rw [p.fill m k y];exact and_congr_right fun _ => ⟨fun h => le_antisymm h l,fun h => h.le⟩
  rw [z.power,expo,expo,expo,wt_power (join_block v z w).cross (thin_length v.toThin) a,
    join_take w,p.weight]

theorem join_power (v : Block s) (z : Shape u) (w : t.val = join s u 1) :
    rank t = rank s ^ rank u := by
  rw [(join_block v z w).power,v.power,← opow_mul];exact congrArg (ω ^ ·) (join_exp v z w)

theorem block_expo (v : Head s) (z : Shape u) (w : t.val = join s u 1) :
    expo t = ω ^ (atom s + expo u) := by
  rw [join_exp v.block z w,v.val,z.power,opow_add]

theorem block_rank (v : Head s) (z : Shape u) (w : t.val = join s u 1) :
    rank t = ω ^ ω ^ (atom s + expo u) := by
  rw [Shape.power (.inr (join_block v.block z w).toThin),block_expo v z w]

theorem join_add (v : Letter.Thin s) (z : Shape u) (w : t.val = join s u 0) :
    expo t = expo s + expo u := by
  have p := join_slice v z w (.inl rfl)
  have f : Separate (code t) 1 (len s) := by
    intro h i j l m k y
    have := ((p.fill m k (bound y)).mp y).2;omega
  rw [expo,expo,expo,wt_add (join_start v z w).cross (thin_length v).le f,join_take w,p.weight]

theorem join_mul (v : Letter.Thin s) (z : Shape u) (w : t.val = join s u 0) :
    rank t = rank s * rank u := by
  rw [Shape.power (.inr (join_start v z w)),Shape.power (.inr v),z.power,join_add v z w,opow_add]
end R5Z.Thin
