import R5ZPhysStroke

/-! 真正末降的唯一性与 (6.2)。两边实际补链用 `Closes`，只查本次闭合界。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {A B D H U W V T : Forest} {P R : Stack} {x z e p q : ℕ} {s : List Key}

theorem Nudge.unique (a : Nudge x s z D U) (b : Nudge x s z D V) : U = V := by
  obtain ⟨L,⟨i,j,r⟩,h,u,f⟩ := a.layout 0
  obtain ⟨K,⟨v,w,t⟩,k,y,g⟩ := b.layout 0
  change r = ↑x at h
  change t = ↑x at k
  subst r t
  obtain ⟨rfl,eq⟩ := List.append_singleton_inj.mp (u.symm.trans y)
  obtain ⟨rfl,e⟩ := Prod.mk.inj (show (i,j,(↑(shiftVal x 1 x) : WithBot ℕ)) = (v,w,↑(shiftVal x 1 x)) from eq)
  obtain ⟨rfl,_⟩ := Prod.mk.inj e
  exact gword_injective (f.trans g.symm)

/-- 两个分支互斥，在任意深度最多有一个适用末笔。 -/
def Drops (x : ℕ) (s : List Key) (z : ℕ) (D U : Forest) : Prop :=
  Nudge x s z D U ∨ (¬ ∃ V, Nudge x s z D V) ∧ U = D

theorem drop_unique (x : ℕ) (s : List Key) (z : ℕ) (D : Forest) : ∃! U, Drops x s z D U := by
  by_cases a : ∃ V, Nudge x s z D V
  · obtain ⟨V,v⟩ := a
    exact ⟨V,.inl v,fun _ t => (t.resolve_right fun y => y.1 ⟨V,v⟩).unique v⟩
  exact ⟨D,.inr ⟨a,rfl⟩,fun _ t => (t.resolve_left fun y => a ⟨_,y⟩).2⟩

theorem Drops.landing (d : Drops x s z (shift x 1 A) U) : Landing x A U := by
  rcases d with d|⟨_,rfl⟩
  · exact d.landing
  exact .plain

/-- `B` 可取实际去最低链所得材料。整个结论只用到补回的本次见证。 -/
theorem projected_interval (d : Drops x s P.length (shift x 1 B) U)
    (undo : Closes R B A) (after : Closes P U T)
    (projected : Closes R (project x V) W) (src : Sealed R A) (dst : Sealed R W)
    (lo : T ≤ V) (hi : V ≤ shift x 1 A) : W = A := by
  have e : W ≤ A := (projected.project_le src).mpr hi
  have y : B ≤ project x V := d.landing.cancel.symm.trans_le (project_mono _ (after.ext.trans lo))
  exact le_antisymm e ((undo.le_iff dst).mpr (y.trans projected.ext))

theorem land_upper (d : Drops x s P.length (shift x 1 B) U)
    (undo : Closes R B A) (after : Closes P U T) (upper : Sealed P (shift x 1 A)) :
    T ≤ shift x 1 A := by
  apply (after.le_iff upper).mpr
  exact (BT.project_le x U A).mp (d.landing.cancel.trans_le undo.ext)

theorem land_back (d : Drops x s P.length (shift x 1 B) U)
    (undo : Closes R B A) (after : Closes P U T) (upper : Sealed P (shift x 1 A))
    (projected : Closes R (project x T) W) (src : Sealed R A) (dst : Sealed R W) : W = A :=
  projected_interval d undo after projected src dst le_rfl (land_upper d undo after upper)

end R5Z.Phys
