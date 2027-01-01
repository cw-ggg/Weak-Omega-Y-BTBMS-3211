import R5ZSupportYOccurs
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
open R5Z.Cantor.Weak (Occurs)
variable {bs cs : Blocks}

theorem strict_placed (h : Witness s t d) (k : Placed d r) (u : Strong r) : Dynamics.Lex r s := by
  obtain ⟨m,v,z,y⟩ := k.zone u
  obtain ⟨w,b⟩ := h.strong.start
  have a : r.val ≤ s.val := by
    have q := z.upper h
    rw [b] at q
    rw [b,y];exact List.cons_le_cons _ (List.cons_le_cons _ q)
  exact a.lt_of_ne (by
    intro e
    obtain ⟨a,b,c,p,g,_⟩ := k
    have v := u.wide
    have l := h.wide
    rw [g,List.length_append,List.length_append,List.length_cons,List.length_append,List.length_map,List.length_tail] at l
    unfold len at *;rw [e] at l v;omega)

theorem chunk_witness (h : Strong s) (k : Relative s) (q : d ∈ chunks s) :
    ∃ u t : Expr, Witness u t d ∧ u.val <+: s.val := by
  obtain ⟨g,p,v,_⟩ := decompose h
  obtain ⟨l,r,w⟩ := List.append_of_mem q
  let a := (headWord s).val ++ l.flatten
  have b : s.val = (a ++ d) ++ r.flatten := by rw [v,w,List.flatten_append,List.flatten_cons];simp [a]
  let x := (a ++ d).length
  have e : x ≤ len s := by unfold len;rw [b,List.length_append];omega
  have z : 2 ≤ a.length := by simp [a,g]
  have y := p d q
  have l' : 2 < x := by obtain ⟨_,rfl,_⟩ := y;unfold x;rw [List.length_append,List.length_cons];omega
  have t : (Dynamics.take s x).val = a ++ d := by change s.val.take _ = _;rw [b];exact List.take_left
  have q : Relative (Dynamics.take s x) := by unfold Relative;rw [code_take];exact trim k _
  have u : (Dynamics.take s a.length).val = a := by
    change s.val.take _ = _;rw [b,List.append_assoc];exact List.take_left
  obtain ⟨_,f⟩ := raw_witness (r:=Dynamics.take s a.length) (h.take l' e) q y (by rw [u,t]) (by unfold len;rw [u];exact z)
  exact ⟨_,_,f,List.take_prefix _ _⟩

theorem any_witness (h : Strong s) (k : Relative s) (a : Letters s bs) (m : d ∈ bs) :
    ∃ u t : Expr, Witness u t d ∧ u.val <+: s.val := by
  unfold Letters at a;split at a
  · exact chunk_witness h k (a ▸ m)
  next y =>
    obtain ⟨e,g,rfl⟩ := a
    have v : d = e ∨ d ∈ chunks s := by
      cases w : chunks s with
      | nil => exact .inl (by simpa [w,addCap] using m)
      | cons i v => rw [w,addCap] at m;split at m;exact .inr m;exact List.mem_cons.mp m
    rcases v with rfl|b
    · obtain ⟨_,q⟩ := cap_witness ((decompose h).2.2.2.resolve_left y) (head_relative k) g
      exact ⟨_,_,q,List.take_prefix _ _⟩
    exact chunk_witness h k b

def InZone (d : Word) (s : Expr) := ∃ m v, (m,v) ∈ scan d ∧ ∃ t : Expr,
  t.val = 1 :: 2 :: unbias m v ∧ Occurs s t

def Used (bs : Blocks) (s : Expr) := ∃ d ∈ bs, InZone d s

theorem support_strict (h : Strong s) (k : Relative s) (a : Letters s bs) (j : Used bs r) :
    Dynamics.Lex r s := by
  obtain ⟨_,m,_,_,p,_,y,b⟩ := j
  obtain ⟨_,_,u,v⟩ := any_witness h k a m
  exact lt_of_lt_of_le (strict_placed u (placed_occurs (placed_scan u.block p y) b) b.bound.1) (pre_le v)

def Below (bs : Blocks) := ∀ ⦃s cs⦄, Used bs s → Letters s cs → Before cs bs

theorem necessary (a : Admissible bs) : Below bs := by
  obtain ⟨s,⟨e,g⟩,_⟩ := entry_image.mp a
  obtain ⟨t,z,f⟩ := g
  obtain ⟨h,k,_⟩ := (loop_inverse e).mp z
  have y := (direct_letters h).mp f
  intro r cs b l
  have m := support_strict h k y b
  obtain ⟨_,_,_,_,_,_,_,u⟩ := b
  exact letters_strict u.bound.1 u.bound.2.1 h l y m
end R5Z.Letter.SupportY
