import R5ZFrontGate

/-! The first starred example and the distinction between failure and bottom. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
namespace R5ZFrontGate
open R5Z R5Z.Cantor R5ZZoneYRun R5ZRaisedY R5ZTreeY
open R5Z.Letter (Word)
open R5ZHeadWF (yFace)

def trial : Word := [4,9,10,12,8,13,21,26]
def inner : Word := [4,9,11]

theorem bottom : q 0 [4] = some none ∧ run 0 0 [4] = none := by decide +kernel

theorem twice : read 2 [4,8,11] = some (some [4,8,10]) ∧
    q 2 [4,8,11] = some (some [4,8,9,11,11,11]) := by decide +kernel

theorem gap : q 0 inner = some (some [4,9,10,12]) ∧
    projection inner trial = some (some [4,9,10,12,12]) ∧
    [4,9,10,12] < trial ∧ trial < [4,9,10,12,12] ∧ trial < inner := by decide +kernel

open R5Z.Cantor.Codec (words)

theorem local_trial : Shape trial ∧ Queries.Tagged words (supportLeaves trial) := by
  let g : Zones := [.keep 9,.hole 9 [] (words.tag 0),.keep 8,.keep 13,.keep 21,.keep 26]
  obtain ⟨z,e,_⟩ := Small.nativeY 0
  have p : Point (words.tag 0) := ⟨z,e⟩
  have a : Legal true anchor g :=
    .keep (m:=4) (by decide +kernel) (by decide)
      (.hole ⟨by simp [Letter.Pieces],fun _ => rfl,p,fun _ => by decide +kernel⟩ rfl
        (by simp [Stop,render_keep])
        (.keep (m:=4) (by decide +kernel) (by decide) (.keep (m:=8) (by decide +kernel) (by decide)
          (.keep (m:=13) (by decide +kernel) (by decide) (.keep (m:=21) (by decide +kernel) (by decide) (.nil _))))))
  have l : trial = 4 :: render g := by decide +kernel
  have h : R5ZStableY.stable trial = true := by decide +kernel
  rw [l] at h
  refine ⟨⟨g,l,a,?_⟩,?_⟩
  · rw [l]; exact R5ZStableY.stable_iff.mp h
  rw [show supportLeaves trial = [words.tag 0] from by decide +kernel]
  exact fun _ m => ⟨0,List.mem_singleton.mp m⟩

open OmegaY.Normalization Scale OmegaY.Normalization.Scale.Table OmegaY.Expansion Dynamics
open R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZRaiseGridY
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)

theorem inner_valid : yFace.Fin inner := by
  have sh : Letter.Double inner := ⟨_,rfl,by simp⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  have h := input_raw e sh
  change s.val = [1,2,4,9,11] at e
  have n : len s = 5 := by rw [len,e];rfl
  have cl : Clean s 3 := by intro i _ y z;omega
  have a := cl.keep h (pre:=[4]) (v:=[11]) List.mem_cons_self (by decide : 4 < 9) (m:=4) rfl (by decide) e
  refine fin ⟨⟨sh,s,e,?_⟩,_,rfl,by simp [Above]⟩ (n:=0) ?_
  · intro r d j l y
    have k := y.bound_end;rw [code_n,n] at k
    have m := y.start;have w := y.width
    obtain rfl : r = 2 := by omega
    obtain rfl : d = 1 := by omega
    obtain rfl : j = 3 := by omega
    have pk := R5ZTreeY.plus_two h (by decide : 2 ≤ 3) (by decide : 3 < 4) (by omega)
      (by intro i a b;omega) (by
        intro i x y;have := y.lt
        rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
        · exact (slot_four h.strong h.first).1
        exact OmegaY.Normalization.Scale.Table.trans (slot_four h.strong h.first).1 a) (by rw [e];rfl)
    obtain ⟨X,p,_,q⟩ := y.failed
    have b := p.carry (Nat.lt_succ_self 3) a
    rw [push_at,push_right (by decide : 2 ≤ 3),show second.map (push 2 1) = second from rfl] at b
    have bad : ¬ (code s) second 3 4 := fun g => (lt_irrefl second) (pk.above g (by decide))
    obtain ⟨_,_,v,u,_⟩ := q.1 (lt b) b bad
    omega
  rw [show supportLeaves inner = [] from by decide +kernel];simp

def sparse : Word := [4,9,10,12,12,12,8,13,21,26]

theorem holes : supportLeaves sparse = [words.tag 2] ∧ width sparse = 3 ∧
    projection inner sparse = some (some [4,9,10,12,12,12,12]) ∧
    projection inner sparse (some [4,9,10,12,12,12,12,12]) =
      some (some [4,9,10,12,12,12,12,12,12]) := by decide +kernel

/-- The provisional comparison applies to the real inner head of this example. -/
theorem gap_test : inner < trial ↔ [4,9,10,12,12] < trial := by
  obtain ⟨w,e,_,k,_⟩ := projected (v:=none) inner_valid local_trial.1 local_trial.2 (by simp)
  obtain rfl := Option.some.inj (gap.2.1.symm.trans e)
  simpa using k
end R5ZFrontGate
