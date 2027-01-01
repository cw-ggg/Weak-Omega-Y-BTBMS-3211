import R5ZTreeYGraft
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZTreeY
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}
open R5ZZoneYRun

theorem graft_child (h : Internal (4 :: w)) (f : Above 5 w) (p : Internal c)
    (a : TailBound (c.map (· + 2)) w) (k : c < 4 :: (w ++ c.map (· + 2))) :
    Internal (4 :: (w ++ c.map (· + 2))) := by
  obtain ⟨d,s,u,v⟩ := p
  have high : Above 4 (c.map (· + 2)) := by
    intro i y;obtain ⟨j,o,rfl⟩ := List.mem_map.mp y
    obtain ⟨_,rfl,b⟩ := d;rcases List.mem_cons.mp o with rfl|z
    · decide
    have := b j z;omega
  apply add_last h f high (m:=6) (by obtain ⟨_,rfl,_⟩ := d;rfl) (by decide) a
  intro t b eq j je l r g y
  have p := plus_two b le_rfl l r (fun _ k w => b.four.trans_lt (b.body k (w.trans r))) (by
    intro i s z
    obtain rfl : i = 2 := (le_of_not_gt (fun e => by have := g _ e z.lt;have := larger z;omega)).antisymm s
    exact (slot_four b.strong b.first).1) (by rw [b.four,y])
  have j₀ := Nat.add_sub_of_le l.le
  have p' : (code t).Peak (2+(j-2)) second 1 := by rwa [j₀]
  have z : j = ([1,2,4] ++ w).length := by simp;omega
  have pre : t.val.take j = [1,2,4] ++ w := by rw [eq,z,List.take_left]
  have rest : t.val.drop j = c.map (· + 2) := by rw [eq,z,List.drop_left]
  constructor
  · obtain ⟨r₀,i,w₀⟩ := exact_image (input_raw u d) b p'
    have same : r₀ = t := Subtype.ext (by
      rw [w₀,j₀,y,u,List.drop_succ_cons,List.drop_succ_cons,List.drop_zero,pre];exact eq.symm)
    subst r₀
    have b₀ := (input_raw u d).strong.wide
    have v₀ := v.copy (d:=j-2) (z:=len s-1) (V:=code t) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ len s)];exact i)
      (by rw [code_n,len,eq,List.length_append,List.length_map,←z];unfold len;rw [u];simp;omega)
    rwa [j₀] at v₀
  intro i u₀
  obtain ⟨s',m,n⟩ := exact_image b b p'
  rw [j₀,y] at n
  have d₀ : t.val.drop 2 = 4 :: (w ++ c.map (· + 2)) := by rw [eq];rfl
  have p₀ : Prediction (code t) (code s') 2 (j-2) := by
    refine ⟨by omega,by rw [code_n,j₀];exact r,?_,?_,by rw [code_n];exact m⟩
    · rw [code_n,code_n,len,n,List.length_append,List.length_take,List.length_map,List.length_drop]
      unfold len at r ⊢;omega
    rw [j₀]
    have k₀ : t.val.take (j+1) = t.val.take j ++ [6] := by
      rw [List.take_succ_eq_append_getElem r,←val_num r,y]
    have z₀ := code_front (s:=s') (t:=t) (front:=t.val.take (j+1))
      (tail:=(w ++ c.map (· + 2)).map (· + 2)) (by rw [n,d₀,k₀,List.append_assoc];rfl)
      (List.take_append_drop (j+1) t.val).symm
    rwa [List.length_take,min_eq_left r] at z₀
  have lt := p₀.fails.mp ⟨i,u₀⟩
  have y₀ := (R5Z.Thin.lex_shift 2 _ _).mpr (show c < t.val.drop 2 by rw [d₀];exact k)
  rw [←rest] at y₀
  have q := (R5Z.Thin.lex_left (t.val.take j) _ _).mpr y₀
  rw [List.take_append_drop] at q
  rw [n] at lt;exact lt.not_ge q.le
end R5ZTreeY
