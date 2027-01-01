import R5ZCantorLiftFrontierScreen
/-! A successful probe at one budget keeps its value at every larger budget,
including a settled refusal. Both directions can use a common budget. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit success grow inner)
open R5ZTipOrder (Same)
variable {X Z : Type} {A : LiftRun X} {D : LiftRun Z}
  {P : Machine X Z} {Q : Machine Z X} {x u : X} {y v : Z} {n m : ℕ}

theorem ready_more (e : ready A D P n x = true) (h : n ≤ m) : ready A D P m x = true := by
  apply ready_iff.mpr
  intro z i
  obtain ⟨b,f⟩ := ready_iff.mp e z i
  exact ⟨b,grow h f⟩

theorem probe_more {r : Option Z} (s : A.stable x = true) (e : probe A D P n x = some r)
    (h : n ≤ m) : probe A D P m x = some r := by
  obtain ⟨a,b⟩ := (verdict s).mp e
  exact (verdict s).mpr ⟨ready_more a h,b⟩

theorem settled_some (s : A.stable x = true) (e : limit A D P x = some v) :
    ∃ n, probe A D P n x = some (some v) := by
  obtain ⟨n,t⟩ := success.mp e
  exact ⟨n,(probe_yes s).mpr (grow (Nat.le_succ n) t)⟩

variable [LinearOrder X] [LinearOrder Z] {F : Face X} {G : Face Z}

theorem Screen.earlier (a : Screen A D F G P Q m) (h : n ≤ m) : Screen A D F G P Q n where
  send x i r e := a.send x i r (probe_more (level_zero.mp i).2 e h)
  back y j r e := a.back y j r (probe_more (level_zero.mp j).2 e h)
  cross x i y j v u e f := a.cross x i y j v u (probe_more (level_zero.mp i).2 e h)
    (probe_more (level_zero.mp j).2 f h)

theorem Screen.flip (a : Screen A D F G P Q n) : Screen D A G F Q P n where
  send := a.back
  back := a.send
  cross y j x i u v f e := by
    have h := a.cross x i y j v u e f
    exact ⟨(swapOrder h).symm,⟨fun r => (h.2.mpr r.symm).symm,fun r => (h.2.mp r.symm).symm⟩⟩

theorem sampled (a : ∀ n, Screen A D F G P Q n) (i : A.Level F 0 x) (j : D.Level G 0 y)
    (e : limit A D P x = some v) (f : limit D A Q y = some u) :
    Same (· < ·) (· < ·) x u v y := by
  have s := (level_zero.mp i).2
  have t := (level_zero.mp j).2
  obtain ⟨n,c⟩ := settled_some s e
  obtain ⟨m,d⟩ := settled_some t f
  exact (a (max n m)).cross x i y j v u (probe_more s c (le_max_left _ _))
    (probe_more t d (le_max_right _ _))

theorem supplied {N : Names X} {M : Names Z} (c : F.c.Correct N) (d : G.c.Correct M)
    {U : X → Prop} {V : Z → Prop} (t : Paired A D F G P Q U V)
    (a : ∀ n, Screen A D F G P Q n) (h : First (A.Level F 0) U x)
    (r : ∃ n, ready A D P n x = true) :
    ∃ v, limit A D P x = some v ∧ Tracks F G x v ∧ Image (D.Level G 0) V v := by
  obtain ⟨n,r⟩ := r
  have s := (level_zero.mp h.live).2
  obtain ⟨z,e,b,g⟩ := (a n).send x h.live _ ((verdict s).mpr ⟨r,rfl⟩)
  refine ⟨z,e,g,⟨?_,?_⟩⟩
  · have l := e
    rw [R5ZTipDepth.equation,R5ZTipDepth.step,step,if_pos s,Option.filter_eq_some_iff] at l
    exact level_zero.mpr ⟨⟨b,(R5ZTipTails.move_indices c d h.live.fin.2 g).1⟩,l.2⟩
  intro y j
  obtain ⟨w,f,u,_⟩ := t.back.out y j
  exact (swapOrder (sampled a h.live (t.right.mem j) e f)).mp (h.above t.left u)
end R5Z.Cantor.Queries.LiftRun.Frontier
