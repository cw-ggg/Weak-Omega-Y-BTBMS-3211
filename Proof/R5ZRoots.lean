import R5ZRootsCut

/-! 外层算术 §6。首个 2 前为单点或标准 ε，后段只需相对许可。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Roots
open OmegaY.Normalization Scale Ordinal
open OmegaY.Expansion Dynamics
open OmegaY.PTO (rho)
open R5Global (Atom)
open R5ZCheck.Outer (chunks)
open scoped Ordinal
variable {x a : GeneratedExpr} {w : List ℕ}

theorem unit_iff (a : GeneratedExpr) : (raw a).length = 1 ↔ raw a = [1] :=
  ⟨fun e => single_word (s:=a.val) e,fun e => by rw [e];rfl⟩

/-- 首个 2 以前的单根头部。底词 [1] 的指数为 0。 -/
theorem head (h : Atom (raw a)) (n : 2 ∉ raw a) :
    (raw a = [1] ∨ Letter.Epsilon a.val) ∧
    rho a = ω ^ (if (raw a).length = 1 then (0 : Ordinal.{0}) else rank a.val) := by
  rw [← generated_rank]
  split
  · next e =>
    have q := single_word (s:=a.val) e
    exact ⟨.inl q,(Thin.Shape.power (.inl q)).trans (by rw [Thin.Shape.one q])⟩
  next e =>
    have t : 1 < len a.val := by
      have := List.length_pos_iff.mpr h.1
      change 1 < (raw a).length;omega
    have r : Letter.Epsilon a.val := Letter.NoTwo.epsilon ⟨t,h.2,n⟩ a.property
    exact ⟨.inr r,r.2.symm⟩

/-- 逐字对应 `exponent` 的两段。无 2 时后段就是 [1]。 -/
theorem split (h : Atom (raw x)) : ∃ (a : GeneratedExpr) (u : Expr),
    raw a = (raw x).takeWhile (· != 2) ∧ u.val = 1 :: (raw x).dropWhile (· != 2) ∧
    (raw a = [1] ∨ Letter.Epsilon a.val) ∧ Thin.Shape u ∧ Letter.Relative u ∧
    rho x = ω ^ ((if (raw a).length = 1 then 0 else rank a.val) + Thin.expo u) := by
  obtain ⟨l,y⟩ := R5Global.first_one (s:=x) h.1
  change raw x = 1 :: l at y
  obtain ⟨p,q,t,d,k,n,m⟩ := Thin.at_digit 2 l
  have e : raw x = (1 :: p) ++ q := by rw [y,k];rfl
  have b : 0 < (1 :: p).length := by simp
  have r : (1 :: p).length ≤ len x.val := by
    change _ ≤ (raw x).length;rw [e,List.length_append];omega
  have first : ∀ v : (1 :: p).length < len x.val, x.val.val[(1 :: p).length] = 2 := by
    intro v
    change (1 :: p).length < (raw x).length at v
    change (raw x)[(1 :: p).length] = 2
    revert v;rw [e];intro v
    rcases m with rfl|⟨_,rfl⟩
    · rw [List.append_nil] at v;exact (lt_irrefl _ v).elim
    rw [List.getElem_append_right le_rfl];simp
  obtain ⟨a,u,f,g,z,o,v⟩ := cut h b r first
  rw [e,List.take_left] at f
  rw [e,List.drop_left] at g
  have atom : Atom (raw a) := by
    have k' := h.2
    rw [e,List.cons_append,List.tail_cons] at k'
    rw [f];exact ⟨by simp,fun w => k' (List.mem_append_left _ w)⟩
  obtain ⟨a',s⟩ := head atom (by rw [f];simp [n])
  exact ⟨a,u,by rw [f,t,y];rfl,by rw [g,d,y];rfl,a',z,o,by rw [v,s,z.power,opow_add]⟩

/-- `chunks 1` 中的每个原始词均有原生标准见证和精确的式 (6)。 -/
theorem root (m : w ∈ chunks 1 (raw x)) : ∃ (s a : GeneratedExpr) (u : Expr),
    raw s = w ∧ Atom w ∧ raw a = w.takeWhile (· != 2) ∧ u.val = 1 :: w.dropWhile (· != 2) ∧
    (raw a = [1] ∨ Letter.Epsilon a.val) ∧ Thin.Shape u ∧ Letter.Relative u ∧
    rho s = ω ^ ((if raw a = [1] then 0 else rank a.val) + Thin.expo u) := by
  obtain ⟨xs,k,c,_,_⟩ := decompose x
  rw [← k] at m
  obtain ⟨s,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,u,f,g,y,z,r,t⟩ := split (c s i)
  exact ⟨s,a,u,rfl,c s i,f,g,y,z,r,by simpa only [unit_iff a] using t⟩

/-- 以任意索引列给出各根的实际数字和幂秩。单根性由幂秩推出。 -/
theorem write {α : Type} {xs : List α} (word : α → List ℕ) (value : α → Ordinal.{0})
    (each : ∀ i ∈ xs, ∃ y : GeneratedExpr, word i = raw y ∧ rho y = ω ^ value i)
    (sorted : xs.Pairwise fun i j => value j ≤ value i) :
    ∃ x : GeneratedExpr, xs.flatMap word = raw x ∧ chunks 1 (raw x) = xs.map word ∧
      rho x = (xs.map fun i => ω ^ value i).sum := by
  have r : ∃ ys : List GeneratedExpr, ys.map raw = xs.map word ∧
      ys.map rho = xs.map (fun i => ω ^ value i) ∧ ∀ y ∈ ys, Atom (raw y) := by
    clear sorted
    induction xs with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons i xs ih =>
      obtain ⟨y,e,t⟩ := each i (.head _)
      obtain ⟨ys,k,v,c⟩ := ih fun j m => each j (.tail _ m)
      have u : Atom (raw y) := (R5Global.atom_iff y).mpr (by
        rw [t];exact ⟨opow_pos _ omega0_pos,isPrincipal_add_omega0_opow _⟩)
      exact ⟨y::ys,by rw [List.map_cons,List.map_cons,k,e],
        by rw [List.map_cons,List.map_cons,t,v],List.forall_mem_cons.mpr ⟨u,c⟩⟩
  obtain ⟨ys,k,v,c⟩ := r
  have g : (ys.map rho).Pairwise (fun a b => b ≤ a) := by
    rw [v,List.pairwise_map]
    exact sorted.imp fun l => (opow_le_opow_iff_right one_lt_omega0).mpr l
  obtain ⟨x,e,s,t⟩ := assemble c (List.pairwise_map.mp g)
  exact ⟨x,(congrArg List.flatten k.symm).trans e,s.trans k,by rw [t,v]⟩
end R5Z.Roots
