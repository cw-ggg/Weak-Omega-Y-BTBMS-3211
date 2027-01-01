import R5ZThinReturn

/-! 分块词及首个 3 的精确切分，允许空后缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Thin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open Letter (Relative)
variable {s t u : Expr} {l w : List ℕ} {b : ℕ}

theorem at_digit (b : ℕ) (l : List ℕ) : ∃ x y : List ℕ,
    x = l.takeWhile (· != b) ∧ y = l.dropWhile (· != b) ∧ l = x ++ y ∧
    b ∉ x ∧ (y = [] ∨ ∃ z, y = b :: z) := by
  induction l with
  | nil => exact ⟨[],[],rfl,rfl,rfl,by simp,.inl rfl⟩
  | cons a l ih =>
    by_cases h : a = b
    · subst a;exact ⟨[],b::l,by simp,by simp,rfl,by simp,.inr ⟨l,rfl⟩⟩
    obtain ⟨x,y,t,d,r,n,m⟩ := ih
    exact ⟨a::x,y,by simp [h,t],by simp [h,d],
      by rw [List.cons_append,← r],by simp [Ne.symm h,n],m⟩

theorem shape_of_list (p : ∀ i ∈ w, 2 ≤ i) (h : w = [] ∨ ∃ y, w = 2 :: y) :
    ∃ t : Expr, t.val = 1 :: w ∧ Shape t := by
  let t : Expr := ⟨1::w,.inr ⟨_,rfl,fun i a => (by have := p i a;omega)⟩⟩
  refine ⟨t,rfl,?_⟩
  rcases h with rfl|⟨y,h⟩
  · exact .inl rfl
  exact .inr ⟨⟨_,congrArg (1 :: ·) h⟩,fun e => (by have := p 1 e;omega)⟩

theorem Block.inside (v : Block s) (h : s.val = 1 :: 2 :: l) : ∀ i ∈ l, 3 ≤ i := by
  intro i y
  have k := Shape.min (.inr v.toThin) (i:=i) (by rw [h];simp [y])
  have n := v.single
  rw [h] at n
  change 2 ∉ l at n
  have : i ≠ 2 := by intro e;subst i;contradiction
  omega

theorem head_of_high (h : ∀ i ∈ l, 4 ≤ i) : ∃ s : Expr, s.val = 1 :: 2 :: l ∧ Head s := by
  obtain ⟨s,e,v⟩ := shape_of_list (w:=2 :: l) (by
    intro i k;rcases List.mem_cons.mp k with rfl|k
    · exact le_rfl
    have := h i k;omega) (.inr ⟨_,rfl⟩)
  refine ⟨s,e,?_⟩
  rcases v with v|v
  · rw [v] at e;simp at e
  cases l with
  | nil => exact .inl e
  | cons a l =>
    refine .inr ⟨v,by rw [len,e];simp,?_⟩
    intro i k w
    have m : i-2 < (s.val.drop 2).length := by rw [List.length_drop];unfold len at w;omega
    have r := List.getElem_mem m
    simp only [List.getElem_drop,Nat.add_sub_of_le k] at r
    have y : s.val.drop 2 = a :: l := by rw [e];rfl
    exact h _ (y ▸ r)

theorem split_three (v : Block t) : ∃ s u : Expr,
    s.val = 1 :: t.val.tail.takeWhile (· != 3) ∧ u.val = 1 :: (t.val.tail.dropWhile (· != 3)).map (· - 1) ∧
    Head s ∧ Shape u ∧ t.val = join s u 1 ∧ len u < len t ∧ len s ≤ len t := by
  obtain ⟨l,h⟩ := v.start
  obtain ⟨x,y,p,q,a,n,k⟩ := at_digit 3 l
  have f := v.inside h
  rw [a] at f
  obtain ⟨s,d,g⟩ := head_of_high (l:=x) (by
    intro i m
    have := f i (List.mem_append_left _ m)
    have : i ≠ 3 := by intro e;subst i;contradiction
    omega)
  have b : ∀ i ∈ y, 3 ≤ i := fun i m => f i (List.mem_append_right _ m)
  obtain ⟨u,r,z⟩ := shape_of_list (w:=y.map (· - 1)) (by
    intro i m;obtain ⟨j,v,rfl⟩ := List.mem_map.mp m;have := b j v;omega) (by
    rcases k with rfl|⟨w,rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,rfl⟩)
  refine ⟨s,u,by rw [h,d,p];rfl,by rw [h,r,q];rfl,g,z,?_,?_,?_⟩
  · have c : (y.map (· - 1)).map (· + 1) = y := by
      rw [List.map_map]
      have a : y.map ((fun j : ℕ => j+1) ∘ (fun j : ℕ => j-1)) = y.map id := by
        apply List.map_congr_left;intro j m
        exact Nat.sub_add_cancel (show 1 ≤ j by have := b j m;omega)
      rw [a,List.map_id]
    rw [join,d,r,List.tail_cons,c,h,a];rfl
  · rw [len,len,h,a,r];simp
  rw [len,len,h,a,d];simp

theorem split_two (v : Letter.Thin t) : ∃ s u : Expr,
    Block s ∧ Shape u ∧ t.val = join s u 0 ∧ len u < len t := by
  obtain ⟨l,h⟩ := v.start
  obtain ⟨x,y,_,_,a,n,k⟩ := at_digit 2 l
  have f : ∀ i ∈ 2 :: (x ++ y), 2 ≤ i := by
    intro i m;apply Shape.min (.inr v);rwa [h,a,List.tail_cons]
  obtain ⟨s,d,g⟩ := shape_of_list (w:=2 :: x) (by
    intro i m;apply f;rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_left _ m)) (.inr ⟨_,rfl⟩)
  obtain ⟨u,r,z⟩ := shape_of_list (w:=y) (fun i m => f i
    (List.mem_cons_of_mem _ (List.mem_append_right _ m))) k
  have b : Block s := ⟨g.resolve_left (by rw [d];simp),by rw [d];exact n⟩
  have j : t.val = join s u 0 := by rw [join,h,a,d,r,List.tail_cons];simp
  have m := join_width z j
  have := thin_length b.toThin
  exact ⟨s,u,b,z,j,by omega⟩
end R5Z.Thin
