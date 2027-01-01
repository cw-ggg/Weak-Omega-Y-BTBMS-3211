import R5ZTreeSBLeaves
import R5ZCantorCalls

/-! 实际单字母及空尾树的跨侧接口。 -/
set_option maxHeartbeats 1800000
namespace R5ZTreeSB
open BTBMS BTBMS.Scan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5Z.Cantor (Named B Codec b_score)
open R5Z.Cantor.Queries (Fixed)
variable {x h d : Forest} {n : ℕ} {s t : T}

theorem all_real (a : Supplied d) : ∀ h ∈ Named.heads (tree d), RealHead h :=
  R5ZTreeBT.all_real a

theorem all_fixed (a : Supplied d) (m : x ∈ supportLeaves d) : Fixed B x := by
  rw [support_exact] at m
  obtain ⟨c,rfl,e⟩ := sound (R5ZBTMaterial.standard a) m
  rw [Fixed,b_score c];exact (R5ZFan.leaf_iff c).mp e

theorem tail_fixed (a : Supplied d) (m : x ∈ Codec.forests.directory (Named.values (tree d))) :
    Fixed B x := all_fixed a ((support_iff a).mpr (.inl m))

theorem head_fixed (a : Supplied d) (k : h ∈ Named.heads (tree d)) (m : x ∈ supportLeaves h) :
    Fixed B x := all_fixed a ((support_iff a).mpr (.inr ⟨_,k,m⟩))

theorem height (a : Supplied d) : Named.height (tree d) ≤ width d+1 := height_tree a.1

theorem height_mu (a : Supplied d) : Named.height (tree d) ≤ mu d := by
  have le (cs : List Column) : cs.length ≤ mass cs := by
    induction cs with
    | nil => exact Nat.zero_le _
    | cons c cs ih => exact Nat.succ_le_of_lt (ih.trans_lt (rest_lt c cs))
  apply (height a).trans
  obtain ⟨cs,e⟩ := a.1.start
  rw [width,← mu_cols d,e,← mass,cons_mass,show mass [R5ZFan.doubleRoot] = 2 from rfl,List.length_cons]
  have := le cs
  omega

theorem single (a : Supplied d) : ∃ h s, tree d = Named.node h s (.tail .empty) :=
  ⟨_,_,tree_eq a.1⟩

theorem recover (a : Supplied d) (b : Named.height (tree d) ≤ n) :
    R5ZTreeBT.pack n (tree d) = d := by
  rw [tree_eq a.1] at b ⊢
  rw [pack_eq b,(data a).single]

theorem clean (a : RealHead h) : CleanHead h := by
  obtain ⟨cs,t⟩ := a.1.1.start
  refine ⟨a.1.1,?_⟩
  intro c m
  rw [t] at m
  rcases List.mem_cons.mp m with rfl|m
  · decide
  have u : c ∈ h.cols.tail := by rw [t,List.tail_cons];exact m
  exact decide_eq_true ⟨fun e => a.2.1 (e ▸ u),fun e => a.2.2 (e ▸ u)⟩

theorem shape (r : ∀ h ∈ Named.heads t, RealHead h) (v : Codec.Native B (Named.values t)) :
    Shape t := by
  induction t with
  | tail x =>
    obtain ⟨c,rfl⟩ := v x (.head _)
    exact .tail (or_iff_not_imp_left.mpr (native_pos c))
  | node h s t i j =>
    exact .node (clean (r h (.head _)))
      (i (fun _ m => r _ (.tail _ (List.mem_append_left _ m)))
        (fun _ m => v _ (List.mem_append_left _ m)))
      (j (fun _ m => r _ (.tail _ (List.mem_append_right _ m)))
        (fun _ m => v _ (List.mem_append_right _ m)))

/-- 对换名后仍为空尾单树、实头、原生值的结果回装再读。无需回装结果的供应。 -/
theorem restore (a : ∃ h s, t = Named.node h s (.tail .empty))
    (r : ∀ h ∈ Named.heads t, RealHead h) (v : Codec.Native B (Named.values t))
    (b : Named.height t ≤ n) : tree (R5ZTreeBT.pack n t) = t := by
  obtain ⟨h,s,rfl⟩ := a
  cases shape r v with
  | node c l _ => exact tree_pack c l b
end R5ZTreeSB
