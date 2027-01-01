import R5ZSupportYForecast
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}

def owner (pre : Word) (x : ℕ) := pre.reverse.find? (· < x)

def zoneStep (next : Word → Word → List (ℕ × Word)) (pre : Word) : Word → List (ℕ × Word)
  | [] => []
  | x :: tail =>
    match owner pre x with
    | none => []
    | some m =>
      if x = m+1 then
        let body := tail.takeWhile (· > m)
        (m,body) :: next (pre ++ x :: body) (tail.dropWhile (· > m))
      else next (pre ++ [x]) tail

def zones (n : ℕ) := zoneStep^[n] (fun _ _ => [])

theorem zones_succ (n : ℕ) : zones (n+1) = zoneStep (zones n) := Function.iterate_succ_apply' _ _ _

def scan (d : Word) := zones d.length (d.take 1) d.tail

def unbias (m : ℕ) (v : Word) := v.map (fun x => x-m+1)

def material (z : ℕ × Word) : Word := 1 :: 2 :: (unbias z.1 z.2).takeWhile (· ≥ 4)

def Zone (d : Word) (m : ℕ) (v : Word) := ∃ a b c : Word,
  d = (a ++ m :: b) ++ (m+1) :: (v ++ c) ∧ (∀ i ∈ b, m < i) ∧ (∀ i ∈ v, m < i)

theorem while_mem {f : ℕ → Bool} (h : i ∈ v.takeWhile f) : f i = true := by
  induction v with
  | nil => contradiction
  | cons a v ih =>
    rw [List.takeWhile_cons] at h;split at h
    · rcases List.mem_cons.mp h with rfl|h
      · assumption
      exact ih h
    contradiction

theorem zone_mem {pre tail : Word} (b : (m,v) ∈ zones n pre tail) : Zone (pre ++ tail) m v := by
  induction n generalizing pre tail with
  | zero => contradiction
  | succ n ih =>
    cases tail with
    | nil => rw [zones_succ,zoneStep] at b;contradiction
    | cons x tail =>
      rw [zones_succ,zoneStep] at b
      split at b
      · contradiction
      next y f =>
        split at b
        · next h =>
            subst x
            rcases List.mem_cons.mp b with eq|b
            · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
              obtain ⟨_,a,c,k,u⟩ := List.find?_eq_some_iff_append.mp f
              have z := congrArg List.reverse k
              simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at z
              refine ⟨c.reverse,a.reverse,tail.dropWhile (· > m),by rw [List.takeWhile_append_dropWhile,z],?_,?_⟩
              · intro i h;have t := u i (List.mem_reverse.mp h);simp at t;omega
              intro i h;exact of_decide_eq_true (while_mem h)
            have k := ih b
            rw [List.append_assoc,List.cons_append,List.takeWhile_append_dropWhile] at k
            exact k
        have k := ih b
        rwa [List.append_assoc,List.singleton_append] at k

theorem scan_zone (e : (m,v) ∈ scan d) : Zone d m v := by
  have z := zone_mem e
  rwa [←List.drop_one,List.take_append_drop] at z

theorem Zone.size (e : Zone d m v) : v.length + 2 ≤ d.length := by
  obtain ⟨_,_,_,rfl,_⟩ := e
  simp only [List.length_append,List.length_cons];omega

theorem Zone.positive (e : Zone d m v) (z : Double d) : 0 < m := by
  have y : m ∈ d := by obtain ⟨_,_,_,rfl,_⟩ := e;simp
  obtain ⟨a,rfl,u⟩ := z
  rcases List.mem_cons.mp y with rfl|k
  · decide
  exact Nat.zero_lt_of_lt (u _ k)

theorem at_append (e : t.val = v ++ m :: w) : num t.val v.length = m := by
  rw [e,num,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem weak_at (e : t.val = v ++ m :: w ++ (m+1) :: d) (k : ∀ i ∈ w, m < i)
    (u : Thin t) (a : 0 < v.length) : Flat (code t) ((v ++ m :: w).length-1) := by
  have h : v.length < (v ++ m :: w).length := by simp
  have z : (v ++ m :: w).length < len t := by unfold len;rw [e];simp
  have b := at_append e
  have c := at_append (t:=t) (v:=v) (w:=w ++ (m+1) :: d) (m:=m) (by rw [e,List.append_assoc];rfl)
  have p := weak_peak h z (by
    intro i l r
    rw [c,e,num,List.getElem?_append_left r,List.getElem?_append_right l.le]
    obtain ⟨j,y⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i-v.length ≠ 0)
    have w' : j < w.length := by rw [List.length_append,List.length_cons] at r;omega
    rw [y,List.getElem?_cons_succ,List.getElem?_eq_getElem w'];exact k _ (List.getElem_mem _))
    (by omega) u a
  intro g i y
  rw [Nat.add_sub_of_le (by omega : 1 ≤ (v ++ m :: w).length)] at y
  exact ((p.high y).1).antisymm (minG y)

theorem Zone.upper (e : Zone d m v) (g : Witness s t d) : unbias m v ≤ s.val.drop 2 := by
  have l := e.positive g.block
  obtain ⟨a,b,c,z,h,y⟩ := e
  let A := 1 :: 2 :: a
  let P := A ++ m :: b
  have eq : t.val = P ++ (m+1) :: (v ++ c) := by rw [g.raw,z];rfl
  have p : 2 ≤ P.length := by simp [P,A]
  have k : 1+(P.length-1) = P.length := Nat.add_sub_of_le (by omega)
  have f := weak_at (v:=A) eq h g.thin (by simp [A])
  have q := g.weak_bound (L:=P.length-1) (by omega) (by rw [k];unfold len;rw [eq];simp)
    f (by rw [k];exact at_append eq) l
  rw [k,eq,←List.drop_drop,List.drop_left,List.drop_succ_cons,List.drop_zero] at q
  have z : (unbias m v).map (· + (m-1)) = v := by
    rw [unbias,List.map_map]
    exact (List.map_congr_left (g:=id) (by intro i u;have := y _ u;dsimp;omega)).trans (List.map_id _)
  by_contra! r
  have w := (R5Z.Thin.lex_shift (m-1) _ _).mpr r
  rw [z] at w
  exact w.not_ge ((pre_le (List.prefix_append _ c)).trans q)
end R5Z.Letter.SupportY
