import R5ZRaisedInsideY
set_option autoImplicit false
namespace R5ZRaisedInsideY
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZZoneYRun R5ZYZone R5ZRaiseGridY

theorem nonterminal_head : RealHead [4,7,9,7] := by
  have sh : Double [4,7,9,7] := ⟨_,rfl,by simp⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  have h := input_raw e sh
  change s.val = [1,2,4,7,9,7] at e
  have n : len s = 6 := by rw [len,e];rfl
  have seven : num s.val 3 = 7 := by rw [e];rfl
  have nine : num s.val 4 = 9 := by rw [e];rfl
  have last : num s.val 5 = 7 := by rw [e];rfl
  have child : (code s).Child 3 4 := by
    refine ⟨under_digits (by decide) (by omega) ?_,?_⟩
    · intro i a b;rw [show i=4 by omega];omega
    intro i y t;have := t.lt;omega
  have cl : Clean s 3 := by intro i _ y z;omega
  have a := cl.keep h (pre:=[4]) (v:=[9,7]) List.mem_cons_self (by decide : 4 < 7) (m:=4) rfl (by decide) e
  refine ⟨⟨sh,s,e,?_⟩,_,rfl,by simp [Above]⟩
  intro r d j l y
  have k := y.bound_end;rw [code_n,n] at k
  have m := y.start;have w := y.width
  obtain ⟨X,p,_,q⟩ := y.failed
  have no (g : Addr) (i : ℕ) (v : i+1=j+d) (z : X g i (j+d)) (h : ¬ (code s) g i (j+d)) : False := by
    obtain ⟨_,_,y,z,_⟩ := q.1 (lt z) z h;omega
  rcases (show j=3 ∨ j=4 by omega) with rfl|rfl
  · have b := p.carry (Nat.lt_succ_self 3) a
    rw [show r=2 by omega,push_at,push_right (by decide : 2 ≤ 3),show second.map (push 2 d) = second from rfl] at b
    apply no _ _ (by omega) b
    intro f
    rcases (show d=1 ∨ d=2 by omega) with rfl|rfl
    · have pk := R5ZTreeY.plus_two h (by decide : 2 ≤ 3) (by decide : 3 < 4) (by omega)
        (by intro i a b;omega) (by
          intro i x y;have := y.lt
          rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
          · exact (slot_four h.strong h.first).1
          exact Table.trans (slot_four h.strong h.first).1 a) (by omega)
      exact (lt_irrefl second) (pk.above f (by decide))
    exact (larger (touch f)).not_ge (by change num s.val 5 ≤ num s.val 4;omega)
  obtain ⟨g,b⟩ := child.path
  have c := p.carry (Nat.lt_succ_self 4) b
  rw [push_right (by omega : r ≤ 3),push_right (by omega : r ≤ 4)] at c
  apply no _ _ (by omega) c
  intro f;obtain rfl : d=1 := by omega
  exact (larger (touch f)).not_ge (by change num s.val 5 ≤ num s.val 4;omega)

theorem nonterminal : atHead true [4,7,9,7] = R5ZZoneYRun.front [.keep 7,.hole 7 [[4]] [],.keep 7] ∧
    [4] ∈ (book [4,7,9,7]).high ∧
    ∃ ys u v xs ds, Stage [4,7,9,7] u v ys xs ∧ Internal (4 :: u) ∧ Frame u v xs ds ∧
      promote [4,7,9,7] = some (book [4,7,9,7],topped v ds) ∧ Admissible (topped v ds) ∧
      demote (book [4,7,9,7]) (topped v ds) = some [4,7,9,7] := by
  refine ⟨rfl,((R5ZTreeY.directory nonterminal_head.1).1.high _).mpr List.mem_cons_self,?_⟩
  obtain ⟨_,_,_,_,q⟩ := stage nonterminal_head
  obtain ⟨_,f,p,b,r,_⟩ := result q
  refine ⟨_,_,_,_,_,q,internal q,f,p,b.resolve_left ?_,r⟩
  intro e;have h := q.body;rw [f.empty.mp e] at h
  exact absurd (congrArg List.head? (List.append_cancel_left (as:=anchor) (show anchor ++ 7 :: _ = anchor ++ [] from h))) (by simp)

end R5ZRaisedInsideY
