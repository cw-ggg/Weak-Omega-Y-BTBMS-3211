import R5ZHistStartZero
/-! 按 physical_inverse.md (1) 核入场表。只在确有完整冠处，截后的比较无需再补全。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem port_exists (k : KeyOK x s) : ∃ g : Protect.Port, g.x = x ∧ g.s = s := by
  cases s using List.reverseRecOn with
  | nil => exact (List.not_lt_nil _ k.2.1).elim
  | append_singleton l a => exact ⟨⟨x,l,a,k.2.2,k.1,k.2.1⟩,rfl,rfl⟩

def Guarded (A : Stack) (b : Column) (D : Forest) (s : List Key) :=
  ∀ P R V, Draw A.length b s D P R V → ∀ g : Protect.Port, g.x = A.length → g.s = s →
    Protect.Protected g (A ++ [b]) (forest P) (forest P) ∧
    ∀ G, Closes (A ++ [b]) (project A.length V) G → Protect.beta g G ≤ forest P

theorem squeeze {g : Protect.Port} (fixed : Protect.Protected g A F F)
    (upper : Protect.beta g G ≤ F) (grow : F ≤ G) : Protect.Protected g A G F := by
  have le := Protect.beta_mono g upper
  rw [Protect.beta_fixed] at le
  unfold Protect.Protected
  rw [le_antisymm le (Protect.beta_mono g grow)]
  exact fixed

theorem can_read (o : Current A b D) (shape : Nested (A.length+1) D)
    (names : Borders A.length D) (k : KeyOK A.length s) (guard : Guarded A b D s) : CanRead A b s D := by
  refine ⟨names.draw k,?_,?_,?_⟩
  · intro P R V d
    rw [show (receive A b s).length=A.length+1+1 by simp [receive]]
    exact (read_nested d shape).weak (by omega)
  · intro P R V d G cl gt
    obtain ⟨g,y,r⟩ := port_exists k
    obtain ⟨fixed,cap⟩ := guard _ _ _ d g y r
    exact ⟨g,y,r,squeeze fixed (cap _ cl) gt.le⟩
  intro P R V d G _ _ trial _
  exact names.patch (t := ⟨s,D,P,R,V,G,trial,Tree.empty⟩) o.fit.1 k d

theorem attempt_exists (h : Host A b) (o : Current A b D) (k : KeyOK A.length s)
    (c : CanRead A b s D) : ∃ r, attempt A b D s = some r := by
  have q := can_tick h o c k
  rw [attempt,dif_pos q];exact ⟨_,rfl⟩

end R5Z.HistStart
