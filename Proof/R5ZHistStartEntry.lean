import R5ZHistStartDomain
/-! 原生入口的 Domain 无需假设入口已满足 Current。另给原局部入口的直接推论。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

def Initial (x : ℕ) (D : Forest) (M : Menu) (F : Forest) := F = D ∧ M ⊆ menu x D

theorem initial (x : ℕ) (D : Forest) : Initial x D (menu x D) D := ⟨rfl,List.Subset.refl _⟩

private theorem fixed_domain (n : Nested (A.length+1) D)
    (u : ∀ F, F = D → Current A b F → ∀ s ∈ menu A.length D, Tick A b F s none) :
    Domain A b (Initial A.length D) := by
  constructor
  · rintro s K F ⟨rfl,sub⟩ h
    exact idle_read n (u F rfl h _ (sub List.mem_cons_self))
  · rintro s K F ⟨e,sub⟩ _ _
    exact ⟨e,fun _ m => sub (List.mem_cons_of_mem _ m)⟩
  rintro t K ⟨e,sub⟩ h w
  exact (idle_no_write (u _ e h _ (sub List.mem_cons_self)) w).elim

theorem domain_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Domain A b (Initial A.length (Phys.body E o)) := by
  apply fixed_domain (native_nested std st get)
  rintro _ rfl h _ m
  exact no_growth (execute_native std st get h.closed) m

theorem domain_local (h : Host A b) (n : Nested (A.length+1) D) (names : Borders A.length D)
    (m : Margin A b D) : Domain A b (Initial A.length D) := by
  apply fixed_domain n
  rintro F rfl o _ y
  exact no_growth (execute_local h o names m) y

theorem of_margins (h : Start A b D) (names : Borders A.length D) (old : Margins A (b::D.cols)) :
    execute A b D = some [] ∧ Finished A b D [] := by
  rw [margins_cons,unpack] at old
  exact restore_local h names (old.1 h.host.active)

/-- physical_inverse.md (1) 的两项比较，在相邻坐标只查实际匹配冠。 -/
def Shielded (A : Stack) (b : Column) (D : Forest) (s : List Key) :=
  ∀ P R V, Draw A.length b s D P R V → ∀ g : Protect.Port, g.x = A.length → g.s = s →
    Protect.Protected g (A ++ [b]) (forest P) (forest P) ∧ ∀ G H,
      Closes (A ++ [b]) (project A.length V) G → Protect.Protected g (A ++ [b]) G H → H ≤ forest P

theorem guard_iff (h : Host A b) (o : Current A b D) (n : Nested (A.length+1) D) (k : KeyOK A.length s) :
    Guarded A b D s ↔ Shielded A b D s := by
  constructor
  · intro a P R V d g x q
    obtain ⟨p,l⟩ := a _ _ _ d g x q
    refine ⟨p,fun G H cl y => (Closes.le_iff y ?_).mpr (l _ cl)⟩
    have se := o.closed
    rw [← unpack D] at se
    rw [d.first];exact high_closed se (by simp) s
  intro a P R V d g x q
  obtain ⟨p,l⟩ := a _ _ _ d g x q
  refine ⟨p,fun G cl => ?_⟩
  have weak : Weak A.length (receive A b s).length V := by
    rw [show (receive A b s).length=A.length+1+1 by simp [receive]]
    exact (read_nested d n).weak (by omega)
  have u := d.seal_projection h.sound k.2.2 k.1 k.2.1 o.closed o.fit.1 weak cl
  have f := d.fit o.fit
  rw [show (receive A b s).length = (A ++ [b]).length+1 by simp [receive]] at weak
  rw [show A.length+1=(A ++ [b]).length by simp] at f
  have good := fit_project (by simp) (d.formed o.fit.1) weak f cl u
  obtain ⟨H,y,_⟩ := Protect.protect_unique g (A ++ [b]) good.1
  exact (Closes.ext y).trans (l G H cl y)

/-- 只在本根以下的公用水平列查 Margins。本根单独查穿越比较。 -/
theorem ready_of_static (h : Start A b D) (e : Entrance A b D) (r : Ranked (A.length+1) D.cols)
    (s : Store A b D) (old : Margins (A ++ [b]) D.cols) (pass : Passing A b D)
    (o : Orderly (A.length+1) D) (g : ∀ q ∈ menu A.length D, Shielded A b D q) : Ready A b D := by
  refine ⟨⟨h,e,r,s,pass,?_⟩,o,fun _ m => (guard_iff h.host h.entry e.shape (menu_ok m)).mpr (g _ m)⟩
  intro q k P R V d
  have a := (margins_cons.mp (read_margins h.host d.selection k.2.2 old)).1
    (crown_public h.host k.2.2 k.1 k.2.1)
  rwa [unpack] at a

/-- 与上游 restore_native 同型的存在结论，另有 Zero 文件给出的全体实位严格界。 -/
theorem history_native (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (active : Public (A ++ [b]) A.length) (cap : ActualCap A.length b (Phys.body E o))
    (se : Sealed A (forest (b::(Phys.body E o).cols))) (top : Tops (A.length+1) (Phys.body E o)) :
    ∃ L, execute A b (Phys.body E o) = some L ∧ Finished A b (Phys.body E o) L ∧
      ∀ t ∈ L, Returns A b (Phys.body E o) (log A.length L) t.new := by
  obtain ⟨e,f,_⟩ := restore_native std st get active cap se top
  exact ⟨[],e,f,by simp⟩

namespace Bare

theorem static : Margins [[]] start.cols ∧ (∀ s ∈ menu 0 start, Shielded [] [] start s) ∧
    ¬ Margin [] [] start := by
  refine ⟨margins_cons.mpr ⟨?_,margins_cons.mpr ⟨?_,by simp [Margins]⟩⟩,
    fun _ m => (guard_iff base.host base.entry entrance.shape (menu_ok m)).mp (ready.guard _ m),?_⟩
  · intro _ B c H i v _
    obtain ⟨_,_,rfl⟩ := position v
    exact empty_le_D3 _
  · intro _ B c H i v
    exact (empty_no_place v).elim
  intro m
  obtain ⟨t,e,_⟩ := real_growth
  rw [execute_local base.host base.entry stack.borders m] at e
  cases e

end Bare
end R5Z.HistStart
