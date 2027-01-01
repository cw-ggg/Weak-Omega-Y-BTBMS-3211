import R5ZSelfPassBTExec
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace R5ZSelfPassBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5ZStableBT R5ZFullBTPair

theorem top_run : pushTop B₀ = some B₁ := by decide +kernel
theorem top_undo : popTop B₁ = some B₀ := by decide +kernel
theorem guard_run : pushGuard B₁ = some U := by decide +kernel
theorem guard_undo : popGuard U = some B₁ := by decide +kernel
theorem low_run : pushLow U = some T := by decide +kernel
theorem low_undo : popLow T = some U := by decide +kernel

theorem checked_spec {f g : Forest → Option Forest} {E J : Forest} :
    checked f g E = some J ↔ f E = some J ∧ g J = some E := by
  simp only [checked,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨K,v,y⟩;split at y
    · cases y;exact ⟨v,by assumption⟩
    contradiction
  rintro ⟨v,y⟩;exact ⟨J,v,by rw [if_pos y];rfl⟩

theorem inflate_original : inflate B₀ = some T := by
  simp only [inflate,Option.bind_eq_bind,Option.bind_eq_some_iff,checked_spec]
  exact ⟨B₁,⟨top_run,top_undo⟩,U,⟨guard_run,guard_undo⟩,low_run,low_undo⟩

variable {E J d : Forest}

theorem inverse : inflate E = some J ↔ deflate J = some E := by
  simp only [inflate,deflate,Option.bind_eq_bind,Option.bind_eq_some_iff,checked_spec]
  constructor <;> rintro ⟨X,⟨a,b⟩,Y,⟨c,e⟩,f,g⟩ <;> exact ⟨Y,⟨g,f⟩,X,⟨e,c⟩,b,a⟩

theorem deflate_table : deflate T = some B₀ := inverse.mp inflate_original

theorem head_in : inflateHead d = some J ↔ stable d = true ∧ encodeHead (decodeHead d) = d ∧
    inflate (decodeHead d) = some J := by
  simp [inflateHead,guard];split <;> simp_all

theorem head_out : deflateHead J = some d ↔ stable d = true ∧ encodeHead (decodeHead d) = d ∧
    deflate J = some (decodeHead d) := by
  simp only [deflateHead,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨F,u,q⟩
    simp [guard] at q
    obtain ⟨⟨v,e⟩,rfl⟩ := q
    rw [e];exact ⟨v,rfl,u⟩
  rintro ⟨v,e,g⟩;exact ⟨_,g,by simp [guard,e,v]⟩

theorem inverse_head : inflateHead d = some J ↔ deflateHead J = some d := by
  rw [head_in,head_out,inverse]

theorem inflate_head : inflateHead H = some T := by
  rw [head_in,decoded];exact ⟨stable_head,rfl,inflate_original⟩

theorem deflate_head : deflateHead T = some H := inverse_head.mp inflate_head

/-- 第一件价改为两列双宿主时，执行分支仍按实料产生同形的三步写入。 -/
theorem second_degree : inflate (forest [[],R5ZFullBTPair.row 0 1 true ++ [(0,Tree.empty)]]) = some
    (forest [[],firstRow 1,R5ZFullBTPair.row 1 1 true,[(2,Tree.empty),(1,pureH 3 1),(1,lastH 3 true)],
       R5ZFullBTPair.row 3 1 true ++ [(3,Tree.empty)]]) := by decide +kernel

/-- 把两件独立价合在一个附高中，以及改坏转交父，各自被对应方向拒绝。 -/
theorem reject_merged : inflate (.node [[],[(0,.node [[(1,.empty),(1,.empty)],[(1,.empty)]]),(0,.empty)]]) =
    none := by decide +kernel

theorem reject_parent : deflate (forest [[],cap,pairRow,[(2,.empty),(1,pureH 3 0),(0,lastH 3 true)],pay 3]) =
    none := by decide +kernel
end R5ZSelfPassBT
