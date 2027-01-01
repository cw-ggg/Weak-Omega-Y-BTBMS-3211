import R5ZSiteTwoPair

/-! 在两侧实际 ε 叶及正规式上读取准确端点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZSiteTwo
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open Weak (Word)
open BTBMS (Forest)

private theorem leaf {α : Type} [LinearOrder α] {q : Queries α} {N : Names α} {S P : α → Prop}
    {read : List α → α} {x y m : α} (a : q.Alphabet N S read) (h : Fixed N x) (e : Fixed N y)
    (eq : q.blocks y = [m]) (k : ∀ {d}, S d → (P d ↔ d < m)) :
    (∀ d ∈ q.blocks x, P d) ↔ N.score x < N.score y := by
  rw [a.lt _ _ h e,eq]
  have v := a.valid h
  generalize q.blocks x = ds at v ⊢
  obtain ⟨n,u,o,_⟩ := v
  cases ds with
  | nil => contradiction
  | cons b bs =>
    constructor
    · intro all
      exact List.Lex.rel ((k (u _ List.mem_cons_self)).mp (all _ List.mem_cons_self))
    intro l
    have z : b < m := (List.cons_lt_cons_iff.mp l).resolve_right (fun p => List.not_lt_nil _ p.2)
    intro t i
    apply (k (u _ i)).mpr
    rcases List.mem_cons.mp i with rfl|j
    · exact z
    exact lt_of_le_of_lt ((List.pairwise_cons.mp o).1 _ j) z

theorem right_edge : B.score endB = bound := by
  obtain ⟨s,t,i,j,k⟩ := edge
  rw [bound,← i,← j,y_score,b_score,k]

theorem cut_leaf {x : Word} (h : Fixed Y x) :
    (∀ d ∈ weak.blocks x, SY d) ↔ Y.score x < bound :=
  leaf words h edge_fixed edge_blocks cut_letter

theorem cut_leafB {x : Forest} (h : Fixed B x) :
    (∀ d ∈ ordinary.blocks x, SB d) ↔ B.score x < bound := by
  rw [← right_edge]
  exact leaf forests h (right_fixed edge edge_fixed) edge_blocksB cut_letterB

private theorem raw_cut {α : Type} {N : Names α} {C : Codec α} {q : Queries α}
    {P : α → Prop} {y : α} (c : C.Correct N) (e : Fixed N y)
    (g : ∀ {z}, Fixed N z → ((∀ d ∈ q.blocks z, P d) ↔ N.score z < N.score y)) (x : N.point) :
    Restricted q C P (N.raw x) ↔ N.rank x < N.score y := by
  obtain ⟨h,k⟩ := c.read x
  rw [← k]
  constructor
  · intro p
    by_contra! l
    obtain ⟨z,t,i⟩ := h.find e l
    exact ((g (supported h _ (first_mem t)).1).mp (p z (first_mem t))).not_ge i
  intro p z t
  obtain ⟨f,v⟩ := supported h _ t
  exact (g f).mpr (v.trans_lt p)

theorem cut_raw (x : Y.point) : Restricted weak Codec.words SY (Y.raw x) ↔ Y.rank x < bound :=
  raw_cut Codec.words_ok edge_fixed cut_leaf x

theorem cut_rawB (x : B.point) : Restricted ordinary Codec.forests SB (B.raw x) ↔ B.rank x < bound := by
  rw [← right_edge]
  exact raw_cut Codec.forests_ok (right_fixed edge edge_fixed) (by intro z h;rw [right_edge];exact cut_leafB h) x

theorem leaves_lt {α : Type} [LinearOrder α] {N : Names α} {C : Codec α} {y : α}
    (c : C.Correct N) (order : Named.RawOrder N) (e : Fixed N y) (x : N.point) :
    (∀ z ∈ leaves (C.read (N.raw x)).term, z < y) ↔ N.raw x < y := by
  obtain ⟨a,rfl,_⟩ := N.fixed e
  obtain ⟨h,k⟩ := c.read x
  rw [← order,← k,← N.read a]
  have zlt {z : α} (f : Fixed N z) : z < N.raw a ↔ N.score z < N.score (N.raw a) := by
    obtain ⟨b,rfl,_⟩ := N.fixed f
    rw [N.read,N.read,order]
  constructor
  · intro p
    by_contra! l
    obtain ⟨z,t,i⟩ := h.find e l
    exact ((zlt (supported h _ (first_mem t)).1).mp (p z (first_mem t))).not_ge i
  intro p z t
  obtain ⟨f,v⟩ := supported h _ t
  exact (zlt f).mpr (v.trans_lt p)

theorem eight_fixed : Fixed Y [1,2,4,8] := by
  obtain ⟨s,t,j,k,e⟩ := R5Z.Confirmed.row_26.2.2
  have v : R5ZFan.leaf t.val.val := by
    dsimp only at k
    rw [k,R5ZFan.leaf,R5ZFan.Strong,R5Global.Level.RawClean,R4Validity.enc_node]
    simp only [R4Validity.col,R4Validity.cell,List.map_cons,List.map_nil]
    decide +kernel
  have idx : Y.score [1,2,4,8] = R5TriProbe.R t := by dsimp only at j;rw [← j,y_score];exact e
  rw [Fixed,idx];exact (R5ZFan.leaf_iff t).mp v

theorem eight_blocks : weak.blocks [1,2,4,8] = [[4,8]] := by
  change R5Z.LetterRun.entry [1,2,4,8] = _
  rw [R5Z.LetterRun.entry,R5Z.StrongRun.strong,if_pos (.inl (by simp))];rfl

theorem eight_leaf {x : Word} (h : Fixed Y x) :
    (∀ d ∈ weak.blocks x, ∀ a ∈ Named.heads (ySite.tree d), a < [4,8]) ↔ Y.score x < Y.score [1,2,4,8] := by
  have v := (words.valid eight_fixed).2.1
  rw [eight_blocks] at v
  apply leaf words h eight_fixed eight_blocks
  intro d w
  exact (and_iff_right w).symm.trans (tree_cut (P:=fun a => a < [4,8]) weak_source w
    (v _ List.mem_cons_self) rfl (fun _ => List.not_lt_nil _) (fun _ => Iff.rfl))

theorem eight_raw (x : Y.point) :
    (∀ z ∈ leaves (Codec.words.read (Y.raw x)).term, z < [1,2,4,8]) ↔
    ∀ z ∈ leaves (Codec.words.read (Y.raw x)).term, ∀ d ∈ weak.blocks z,
      ∀ a ∈ Named.heads (ySite.tree d), a < [4,8] := by
  rw [leaves_lt Codec.words_ok Named.words_order eight_fixed x]
  obtain ⟨a,k,_⟩ := Y.fixed eight_fixed
  have h : Y.raw x < [1,2,4,8] ↔ Y.rank x < Y.score [1,2,4,8] := by rw [← k,Y.read,Named.words_order]
  exact h.trans (raw_cut (q:=weak) (P:=fun d => ∀ a ∈ Named.heads (ySite.tree d), a < [4,8])
    Codec.words_ok eight_fixed eight_leaf x).symm

theorem counterexample : Fixed Y endY ∧
    (∀ z ∈ leaves (Codec.words.read endY).term, z < [1,2,4,8]) ∧
    ¬ Restricted weak Codec.words SY endY := by
  obtain ⟨s,k,_⟩ := Y.fixed edge_fixed
  refine ⟨edge_fixed,?_,?_⟩
  · rw [← k,leaves_lt Codec.words_ok Named.words_order eight_fixed,k];exact earlier
  rw [← k,cut_raw,bound,← k,Y.read];exact lt_irrefl _

end R5ZSiteTwo
