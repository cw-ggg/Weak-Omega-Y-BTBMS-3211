import R5ZZoneYRunScan
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}
variable {g : Zones}

theorem render_keep : render (.keep x :: g) = x :: render g := rfl
theorem render_hole : render (.hole m ds v :: g) = emit (.hole m ds v) ++ render g := rfl
theorem values_keep : values (.keep x :: g) = values g := rfl
theorem values_hole : values (.hole m ds v :: g) = v :: values g := rfl

theorem sweep_spec (i : R5ZYZone.Internal w) (eq : w = pre ++ t) (a : 4 ∈ pre)
    (b : Above 4 t) (l : t.length ≤ n) (p : Bool) :
    Legal p (fullHead pre) (sweep p n (fullHead pre) t) ∧
    render (sweep p n (fullHead pre) t) = t := by
  induction n generalizing pre t with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)
    exact ⟨.nil _,rfl⟩
  | succ n ih =>
    cases t with
    | nil => exact ⟨.nil _,rfl⟩
    | cons x t =>
      obtain ⟨m,_,o,k,u,v,f,h⟩ := owner_data a (b x List.mem_cons_self)
      rw [sweep_cons,o];simp only
      have bn : Above 4 t := fun _ y => b _ (.tail _ y)
      have d := Nat.le_of_succ_le_succ l
      split
      next z =>
        let c := x :: t.takeWhile (· > m)
        let r := t.dropWhile (· > m)
        have e : c ++ r = x :: t := by simp [c,r]
        have j : Above m c := by
          intro y s;rcases List.mem_cons.mp s with rfl|s
          · exact k
          exact above_take m _ _ s
        have eq' : w = pre ++ (c ++ r) := by rw [eq,e]
        obtain ⟨ds,y,g,q,yc⟩ := layer_spec i (f ▸ eq' : w = (u ++ m :: v) ++ (c ++ r)) h j z
        have lr : r.length ≤ n := by have := congrArg List.length e;simp [c] at this;omega
        have br : Above 4 r := by rw [← e] at b;exact fun _ u => b _ (List.mem_append_right c u)
        obtain ⟨q₁,q₂⟩ := ih (pre:=pre ++ c) (by rw [List.append_assoc];exact eq')
          (List.mem_append_left _ a) br lr
        have hx : leading m ds = x := by
          obtain ⟨_,k⟩ := q.data.2.1
          exact (List.cons.inj (k.symm.trans yc)).1
        rw [g,render_hole,yc]
        refine ⟨.hole q (by rw [hx,o]) ?_ ?_,?_⟩
        · rw [show fullHead pre ++ c = fullHead (pre ++ c) from rfl,q₂];exact stop_drop m t
        · rw [yc];exact q₁
        · rw [show fullHead pre ++ c = fullHead (pre ++ c) from rfl,q₂];exact e
      next z =>
        obtain ⟨q₁,q₂⟩ := ih (pre:=pre ++ [x]) (by rw [List.append_assoc];exact eq)
          (List.mem_append_left _ a) bn d
        exact ⟨.keep o (lt_of_not_ge z) q₁,congrArg (List.cons x) q₂⟩

theorem Legal.native (h : Legal p pre g) : Native Y (values g) := by
  induction h with
  | nil => simp [Native,values]
  | keep _ _ _ ih => exact ih
  | hole a _ _ _ ih =>
    rw [values_hole];exact List.forall_mem_cons.mpr ⟨a.point,ih⟩

theorem Legal.scan (h : Legal p pre g) (b : (render g).length ≤ n) :
    sweep p n pre (render g) = g := by
  induction h generalizing n with
  | nil => cases n <;> rfl
  | @keep pre g x m o l _ ih =>
    rw [render_keep,List.length_cons] at b
    cases n with
    | zero => omega
    | succ n =>
      rw [render_keep,sweep_cons,o];simp only [if_neg l.not_ge,ih (Nat.le_of_succ_le_succ b)]
  | @hole pre g m ds v a o s _ ih =>
    obtain ⟨l,⟨t,k⟩,f,z⟩ := a.data
    rw [k] at l z
    rw [render_hole,k,List.length_append,List.length_cons] at b
    obtain ⟨i,j⟩ := cut (v:=t) (fun _ h => l _ (.tail _ h)) s
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have q := ih (n:=n) (by omega)
    rw [k] at q
    rw [render_hole,k,List.cons_append,sweep_cons,o];simp only [if_pos f,i,j,z,q]

def front : Zones → Zones := fun g => .keep 1 :: .keep 2 :: .keep 4 :: g

theorem at_four (p : Bool) (t : Word) :
    atHead p (4 :: t) = front (sweep p t.length [1,2,4] t) := by
  cases p
  · change .keep 1 :: .keep 2 :: sweep false (t.length+1) [1,2] (4 :: t) = _
    rw [sweep_cons,show owner [1,2] 4 = some 2 from rfl];rfl
  rfl

theorem actual (h : R5ZYZone.Internal w) (p : Bool) :
    ∃ g, atHead p w = front g ∧ Legal p [1,2,4] g ∧ w = 4 :: render g := by
  obtain ⟨t,rfl,b⟩ := h.1
  obtain ⟨a,k⟩ := sweep_spec (pre:=[4]) (t:=t) h rfl List.mem_cons_self b le_rfl p
  exact ⟨_,at_four p t,a,congrArg (List.cons 4) k.symm⟩

theorem native (h : R5ZYZone.Internal w) (p : Bool) : Native Y (values (atHead p w)) := by
  obtain ⟨g,e,a,_⟩ := actual h p
  rw [e];exact a.native

theorem restore (h : R5ZYZone.Internal w) (p : Bool) :
    render (atHead p w) = fullHead w := by
  obtain ⟨g,e,_,k⟩ := actual h p
  rw [e,k];rfl

end R5ZZoneYRun
