import R5ZRaiseTagsYCap
import R5ZRaiseTagsYBook
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZRaiseTagsY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZTreeSY R5ZYZone R5ZRaisedY R5ZRaiseGridY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY (owner)
variable {p u v w d x z : Word} {ys xs ds bs es : Blocks} {n : ℕ}

theorem local_block (a : Stage w u v ys xs) (m : x ∈ xs) (p : Pair x d) :
    ∃ g, Legal false [1,2,4,7] g ∧ x = 7 :: render g ∧ Above 7 (render g) ∧ values g = names d := by
  obtain ⟨s,e,t⟩ := twin_block a m
  obtain ⟨b,q⟩ := t.project
  obtain ⟨_,rfl,y⟩ := a.seven _ m
  obtain ⟨z,f,k⟩ := q.double t e y
  have j := (raw_pair (a.seven _ m) e t q f k).2.1
  obtain rfl := Option.some.inj (j.symm.trans (grid_spec p.1 p.2).1)
  obtain ⟨g,l,rfl,h⟩ := local_names q t p.2 f e
  exact ⟨g,l,rfl,y,h⟩

theorem seven_scan (a : Stage w u v ys xs) (b : Pairs bs ds) (sub : bs ⊆ xs)
    (o : owner p 7 = some 4) (l : bs.flatten.length ≤ n) :
    values (sweep false n p bs.flatten) = ds.flatMap names := by
  induction b generalizing p n with
  | nil => cases n <;> rfl
  | @cons x d bs ds h _ ih =>
    obtain ⟨g,k,rfl,y,f⟩ := local_block a (sub List.mem_cons_self) h
    have sub' : bs ⊆ xs := fun _ m => sub (.tail _ m)
    have s := stop (xs:=bs) (fun _ m => a.seven _ (sub' m))
    have b : Shadow 7 0 [1,2,4,7] (p ++ [7]) := by
      intro x h m e
      have q : 7 = m := by simpa [owner,List.find?_cons,h] using e
      subst m;simp [owner,List.reverse_append,h]
    rw [List.flatten_cons,List.length_append,List.length_cons] at l
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨j,r,e⟩ := segment k y b s (n:=n) (by omega)
    simp only [Nat.add_zero,show (render g).map (fun x => x) = render g from List.map_id _] at e
    have next : owner (p ++ [7] ++ render g) 7 = some 4 := by
      rw [bypass y le_rfl];simpa [owner,List.reverse_append] using o
    rw [List.flatten_cons,List.cons_append,sweep_cons,o,List.flatMap_cons]
    change values (sweep false n (p ++ [7]) (render g ++ bs.flatten)) = _
    rw [e,f,ih sub' next r]

theorem price_list (a : Stage w u v ys xs) (b : Pairs xs ds) (i : Internal (4 :: v)) :
    ys = names (4 :: v) ++ ds.flatMap names := by
  obtain ⟨g,e,k,h⟩ := actual i false
  obtain rfl := (List.cons.inj h).2
  have r := a.high.1
  obtain ⟨j,l,f⟩ := segment k r (shadow [1,2] (by decide : 4 ≤ 7) 0) (stop a.seven) le_rfl
  simp only [Nat.add_zero,show (render g).map (fun x => x) = render g from List.map_id _,
    List.cons_append,List.nil_append] at f
  rw [←a.values_eq,a.eq,names,at_four,List.length_append,names,e]
  have o : owner ([1,2,4] ++ render g) 7 = some 4 := by rw [bypass r le_rfl];rfl
  change owner (1 :: 2 :: 4 :: render g) 7 = some 4 at o
  rw [seven_scan a b (List.Subset.refl _) o l] at f
  exact f

theorem price_mem (a : Stage w u v ys xs) (f : Frame u v xs ds) (i : Internal (4 :: v)) :
    z ∈ (topped v ds).flatMap names ↔ z ∈ ys := by
  rw [top_names f i,price_list a f.paired i]
end R5ZRaiseTagsY
