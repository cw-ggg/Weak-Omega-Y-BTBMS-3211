import R5ZTreeBT

/-! 实头相等时，首孩子仍严格大于自己的每个孩子。由此推出挂接所需的严格母子界。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t : T} {es : List Forest}

theorem clean (a : RealHead h) : CleanHead h := by
  obtain ⟨xs,g⟩ := a.1.1.start
  refine ⟨a.1.1,?_⟩
  intro c m
  rw [g] at m
  rcases List.mem_cons.mp m with rfl|m
  · decide
  have k : c ∈ h.cols.tail := by rw [g,List.tail_cons];exact m
  exact decide_eq_true ⟨fun e => a.2.1 (e ▸ k),fun e => a.2.2 (e ▸ k)⟩

theorem base (a : Native v) : R5ZTreeBT.Base v := by
  obtain ⟨x,rfl⟩ := a;exact or_iff_not_imp_left.mpr (native_pos x)

structure Parts (h : Forest) (w : Layer) : Prop where
  real : RealHead h
  sorted : Desc w.kids
  last : Native w.val
  kids : ∀ e ∈ w.kids, Supplied e ∧ head e ≤ h

theorem Parts.blocks (a : Parts h w) : Blocks w := ⟨base a.last,fun e m => (a.kids e m).1.1⟩

theorem Parts.first (a : Parts h ⟨d::es,v⟩) : d < join h ⟨d::es,v⟩ := by
  obtain ⟨u,g⟩ := a.kids d (.head _)
  have q := data u
  have b : Blocks (layer d) := q.back ▸ q.shape.blocks
  rcases g.eq_or_lt with rfl|l
  · conv_lhs => rw [← q.join]
    apply join_lt
    generalize z : width (head d)+1 = r
    have t : 1 < r := by rw [← z];exact Nat.succ_lt_succ (R5ZTreeBT.pos q.clean.1)
    obtain ⟨xs,y,k⟩ : ∃ xs y, layer d = Layer.mk xs y := ⟨_,_,rfl⟩
    rw [k] at b ⊢
    cases xs with
    | nil =>
      rw [put_cons,List.cons_append,put_nil]
      rcases (show R5ZTreeBT.Base y from b.1) with rfl|⟨cs,f⟩
      · exact List.Lex.nil
      rw [f,paintAll,List.map_cons,paint_nil];exact List.Lex.rel (List.Lex.cons List.Lex.nil)
    | cons e xs =>
      have m : e ∈ (layer d).kids := by rw [k];exact .head _
      exact child_lt (w:=⟨xs,y⟩) (u:=⟨es,v⟩) t (kids_double m) u.1 b.1 ((children u).2.2 _ m).2.2.1
  exact q.join.symm.trans_lt (head_lt q.clean (clean a.real) b a.blocks l)

theorem Parts.smaller (a : Parts h w) (m : e ∈ w.kids) : e < join h w := by
  obtain ⟨xs,v⟩ := w
  cases xs with
  | nil => contradiction
  | cons d es =>
    rcases List.mem_cons.mp m with rfl|m
    · exact a.first
    exact lt_of_le_of_lt ((List.pairwise_cons.mp a.sorted).1 _ m) a.first

theorem Parts.block (a : Parts h w) : DoubleBlock (join h w) := join_double a.real.1.1 a.blocks

theorem Parts.split (a : Parts h w) : head (join h w) = h ∧ layer (join h w) = w :=
  split_join (clean a.real) a.blocks

theorem Parts.read (a : Parts h w) : Data (join h w) := by
  have t := ready a.sorted a.last (fun e m => data (a.kids e m).1)
  refine ⟨⟨a.block,?_,?_,?_⟩,?_,?_,?_⟩ <;> rw [a.split.2]
  · exact t.shape
  · exact t.back
  · rw [a.split.1]
  · exact t.ordered
  · intro k m;obtain ⟨d,g,b⟩ := t.bound k m;rw [a.split.1];exact b.trans (a.kids d g).2
  exact t.native
end R5ZGraftBT
