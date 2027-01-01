import R5ZSupportYActual
import R5ZCantorSupport
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
open R5Z.Cantor.Weak (Occurs)
open R5Z.Thin (Piece pack)

def Placed (d : Word) (t : Expr) := ∃ (a b c : Word) (m : ℕ),
  d = (a ++ (m+1) :: b) ++ (t.val.tail.map (· + m) ++ c) ∧ ∀ i ∈ b, m+1 < i

theorem placed_scan (b : Double d) (h : (m,v) ∈ scan d) (e : t.val = 1 :: 2 :: unbias m v) :
    Placed d t := by
  have z := scan_zone h
  have l := z.positive b
  obtain ⟨a,b,c,k,q,y⟩ := z
  have f : (unbias m v).map (· + (m-1)) = v := by
    rw [unbias,List.map_map]
    exact (List.map_congr_left (g:=id) (by intro i u;have := y _ u;dsimp;omega)).trans (List.map_id _)
  exact ⟨a,b,c,m-1,by rw [e,List.tail_cons,List.map_cons,f,show 2+(m-1)=m+1 by omega,
    Nat.sub_add_cancel l];exact k,by rw [Nat.sub_add_cancel l];exact q⟩

theorem Placed.zone (h : Placed d t) (k : Strong t) :
    ∃ m v, Zone d m v ∧ t.val = 1 :: 2 :: unbias m v := by
  obtain ⟨a,b,c,m,y,z⟩ := h
  obtain ⟨v,e⟩ := k.start
  have high : ∀ i ∈ v, 2 ≤ i := by
    intro i g;apply R5Z.Thin.Shape.min (.inr k.toThin);rw [e];simp [g]
  refine ⟨m+1,v.map (· + m),⟨a,b,c,?_,z,?_⟩,?_⟩
  · rw [y,e,List.tail_cons,List.map_cons,show 2+m=m+1+1 by omega];rfl
  · intro i g;obtain ⟨x,l,rfl⟩ := List.mem_map.mp g;have := high x l;omega
  rw [e,unbias,List.map_map]
  have f := List.map_congr_left (l:=v) (f:=(fun x => x-(m+1)+1) ∘ (· + m)) (g:=id)
    (by intro i u;have := high i u;dsimp;omega)
  rw [f,List.map_id]

theorem placed_sub {xs : List Piece} {z : Piece} (h : Placed d t) (e : t.val = pack xs) (j : z ∈ xs) :
    Placed d z.head ∧ Placed d z.rest := by
  obtain ⟨a,b,c,m,y,u⟩ := h
  obtain ⟨l,r,rfl⟩ := List.append_of_mem j
  let pre := (l.flatMap Piece.raw).map (· + m)
  let post := (r.flatMap Piece.raw).map (· + m) ++ c
  have hp : ∀ i ∈ pre, m+1 < i := by
    intro i k;obtain ⟨i,h,rfl⟩ := List.mem_map.mp k
    obtain ⟨p,_,h⟩ := List.mem_flatMap.mp h
    have := R5Z.Thin.Shape.min (.inr p.block.toThin) (i:=i) (by rw [p.spelling];exact h)
    omega
  have y' : d = (a ++ (m+1) :: (b ++ pre)) ++ (z.head.val.tail.map (· + m) ++
      (z.rest.val.tail.map (· + (m+1)) ++ post)) := by
    rw [y,e]
    simp only [pack,List.tail_cons,List.flatMap_append,List.flatMap_cons,Piece.raw,List.map_append,List.map_map,
      List.append_assoc,List.cons_append,pre,post,
      show (· + m) ∘ (· + 1) = (· + (m+1)) from funext (fun i : ℕ => by dsimp;omega)]
  refine ⟨⟨_,_,_,_,y',?_⟩,?_⟩
  · intro i k;exact (List.mem_append.mp k).elim (u _) (hp _)
  obtain ⟨w,k⟩ := z.strong.block.start
  refine ⟨a ++ (m+1) :: (b ++ pre),w.map (· + m),post,m+1,?_,?_⟩
  · rw [y',k,List.tail_cons,List.map_cons,List.append_assoc,List.cons_append,show 2+m=m+1+1 by omega];simp only [List.append_assoc,List.cons_append]
  intro i k';obtain ⟨i,h,rfl⟩ := List.mem_map.mp k'
  have := z.strong.block.inside k i h;omega

theorem placed_occurs (p : Placed d t) (k : Occurs s t) : Placed d s := by
  induction k with
  | first e j _ eq => rw [eq]; exact (placed_sub p e j).1
  | deeper e j _ ih => exact ih (placed_sub p e j).2
end R5Z.Letter.SupportY
