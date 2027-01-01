import R5ZRaiseGridYPlain
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseGridY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push pull)
open R5Series.Figure.Affine (num)
open R5Z R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5ZRenameYFull (Grip part slice_iff)
variable {s t a b : Expr} {i j r d k : ℕ} {x y z u v w : Word}
local notation "μ" => push 2 1
local notation "ν" => pull 2 1

theorem Projection.grip (q : Projection s t) (p : Twin t) (h : Grip s i j k) (l : 2 ≤ k) :
    Grip t (i+1) (j+1) (k+1) := by
  have g := h.peak.left;have v := h.end_lt;have a := q.1;have c := h.size
  have hi := push_right (d:=1) (by omega : 2 ≤ i)
  have hk := push_right (d:=1) l
  refine ⟨by omega,⟨?_,?_⟩,by omega,by omega,?_,?_⟩
  · rw [←hi,←hk];exact q.2.mp h.peak.bit
  · intro g' x f
    have y : (code t) g' (if x = 2 then 1 else x) (μ i) := by
      rw [hi];split
      next m => subst x;exact (p.same (by omega)).mpr f
      exact f
    have w := h.peak.high (q.back p (by split <;> omega) y)
    have m := (Addr.strict (pushMono 2 1)).monotone w.1
    rw [p.inv y] at m
    refine ⟨m,fun e => ?_⟩
    subst g'
    have m' := (pushMono 2 1).monotone (w.2 rfl)
    rw [unshift (by split <;> omega),hk] at m';split at m' <;> omega
  · intro n a b
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨g,u⟩ := h.hold r (by omega) (by omega)
    rw [ Nat.succ_eq_add_one,←hk,←push_right (by omega : 2 ≤ r)];exact touch (q.2.mp u)
  rintro ⟨g,u⟩
  rw [←push_right (by omega : 2 ≤ j)] at u
  have y := q.back p (by omega) u
  rw [show ν (k+1) = k by rw [pull_eq];split <;> omega] at y
  exact h.exit (touch y)

theorem Projection.slice {P Q : ℕ → Prop} (q : Projection s t) (l : 2 < i) (e : j ≤ len s)
    (u : Slice (code a) (code (Dynamics.take s j)) i P)
    (v : Slice (code b) (code (Dynamics.take t (j+1))) (i+1) Q) : a = b := by
  rw [code_take] at u v
  have m := q.1;have f := u.length;have g := v.length
  rw [take_n,code_n s,min_eq_left e] at f
  rw [take_n,code_n t,min_eq_left (by omega)] at g
  have w : (code a).n = (code b).n := by omega
  apply code_injective;apply Table.ext w
  intro h r x n
  by_cases b : r < x
  case neg => exact iff_of_false (fun y => b (lt y)) (fun y => b (lt y))
  rcases lt_or_ge r 1 with y|y
  · rw [u.low (Nat.zero_le _) y (by omega) n,v.low (Nat.zero_le _) y (by omega) (n.trans_eq w)]
  have c : (μ) ∘ push 1 (i-1) = push 1 (i+1-1) := by
    funext r;unfold Function.comp push;split_ifs <;> omega
  rw [←slice_iff u y b,←slice_iff v y b,←c,←Addr.map_map, take_bit,take_bit,q.2]
  simp only [Function.comp_apply,push_right (y.trans b.le),push_right (by omega : 2 ≤ x+(i-1))]
  simp

theorem Projection.piece (q : Projection s t) (p : Twin t) (a : Letter.Thin s)
    (h : Grip s i j k) (l : 2 ≤ k) (d : part s i j = lowOut (num s.val k) w) :
    part t (i+1) (j+1) = lowOut (num t.val (k+1)) w := by
  have y := q.grip p h l
  have b := p.input.strong.toThin
  obtain ⟨u,_,su,zu⟩ := h.read a
  obtain ⟨v,_,tv,zv⟩ := y.read b
  obtain rfl := q.slice (l.trans_lt h.peak.left) h.size su tv
  have ex (m : ℕ) (l : 0 < m) : lowOut m w = (unpack w).tail.map (· + (m-1)) := by
    unfold lowOut;apply List.map_congr_left;intro i _;omega
  have m := (Nat.zero_le _).trans_lt (larger (touch (a.link h.pos (h.peak.left.trans h.peak.bound))))
  have n := (Nat.zero_le _).trans_lt (larger (touch (b.link y.pos (y.peak.left.trans y.peak.bound))))
  rw [zu,ex _ m] at d
  have c := List.map_injective_iff.mpr (show Function.Injective (· + (num s.val k-1)) from
    fun _ _ h => Nat.add_right_cancel h) d
  rw [zv,c,ex _ n]
end R5ZRaiseGridY
