import R5ZBTMaterialShield

/-! 在任意挂点拆出付回所在的独立分量并夹住材料。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

open R5TriProbe (R)
open R5Global.Ordinary (Clean)
variable {r p i n : ℕ} {s t : Stack} {c a : Column} {F E d : Forest} {m : Mark} {v : Visible}
  {bs cs ds es ts : List Column} {x y b : Cut}

theorem on_zone (eq : paintAll (s.length+1) p ds = bs ++ c :: ts)
    (h : (∃ es q G t w, c = es ++ (q,G) :: t ∧ w ∈ visits n G ∧
       m = w.extend (bs.map R5ZSupportBT.whole ++ [active es q])) ∨
      (cs ≠ [] ∧ m = ⟨bs.map R5ZSupportBT.whole,c,.node cs⟩)) (y : (m.extend s).pays = true) :
    c = bare p ∧ m = ⟨bs.map R5ZSupportBT.whole,c,.node cs⟩ := by
  have b : ∀ v ∈ bs.map R5ZSupportBT.whole, Shield (s.length+1) v := by
    intro v u;obtain ⟨a,t,rfl⟩ := List.mem_map.mp u
    have t' := List.mem_append_left (c::ts) t
    rw [← eq] at t';obtain ⟨a,_,rfl⟩ := List.mem_map.mp t';exact shield_paint _ _ _
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (show c ∈ paintAll (s.length+1) p ds by rw [eq];simp)
  rcases h with ⟨es,q,G,t,w,u,k,rfl⟩|⟨_,rfl⟩
  · have nz : a ≠ [] := by
      intro z;subst a;rw [paint_nil] at u
      have m : (q,G) ∈ bare p := by rw [u];simp
      exact visit_nonempty k (Prod.mk.inj (List.mem_singleton.mp m)).2
    rw [paint_ne nz] at u
    obtain ⟨v,H,rfl⟩ := raised_active u
    obtain ⟨l,j⟩ := raised_visit k
    exfalso;apply shield_stop _ y j
    simp only [Mark.extend,List.forall_mem_append,List.forall_mem_singleton];exact ⟨⟨b,v⟩,l⟩
  by_cases z : a = []
  · subst a;exact ⟨rfl,rfl⟩
  exfalso;apply shield_stop _ y
  · dsimp only;rw [paint_ne z];exact raised_high _ _
  exact b

theorem paint_split (f : First b y x) (r p : ℕ) :
    paintAll r p x.val.val.cols = bare p :: (interior r b.val.val ++
      paintAll (r+b.val.val.cols.length) p y.val.val.cols) := by
  obtain ⟨ds,g,k⟩ := clean_cols f.clean
  rw [f.raw,R5Global.plus,Tree.cols,paintAll,List.map_append,g,List.map_cons,paint_nil,List.cons_append,
    interior,g,List.tail_cons,ker_shift_node,Tree.cols,shift,ker_map_cols,paintAll,List.map_map]
  congr 2
  · exact List.map_congr_left (fun c m => paint_ne (fun z => k (z ▸ m)) _ _)
  apply List.map_congr_left;intro a _
  by_cases z : a = []
  · subst a;rfl
  rw [Function.comp_apply,paint_ne z,paint_ne (by simp [treeMapCol_eq_map,z])]
  unfold raiseCol;rw [treeMapCol_map]
  congr 1;funext i;simp [push,shiftVal];omega

theorem no_port (l : p < r) (F : Forest) : bare p ∉ interior r F := by
  rw [interior,ker_shift_node,Tree.cols];intro h
  obtain ⟨a,_,e⟩ := List.mem_map.mp h
  have t := raised_high r a;rw [show raiseCol r a = _ from e] at t
  exact l.not_ge (t (p,.empty) (.head _))

theorem paint_start (r p : ℕ) (x : Cut) : paintAll r p x.val.val.cols = [] ∨
    ∃ cs, paintAll r p x.val.val.cols = bare p :: cs := by
  rcases (show 0 ≤ R x from bot_le).eq_or_lt with h|h
  · rw [empty.mpr h.symm];exact .inl rfl
  obtain ⟨_,e⟩ := start h;rw [e];exact .inr ⟨_,rfl⟩

theorem component (l : p < r) (e : paintAll r p x.val.val.cols = bs ++ bare p :: cs) :
    ∃ a : Cut, Clean a ∧ R a ≤ R x ∧ ∃ t, cs = interior (r+bs.length) a.val.val ++ t ∧
      (t = [] ∨ ∃ u, t = bare p :: u) := by
  induction x using R5WEqualityWindow.orderF.wf.induction generalizing r bs with
  | h x ih =>
    have v : 0 < R x := by
      apply nonempty.mp;intro k;rw [k] at e
      change [] = _ at e;simp at e
    obtain ⟨a,y,f⟩ := first v
    rw [paint_split f] at e
    cases bs with
    | nil => exact ⟨a,f.clean,f.left,_,(List.cons.inj e).2.symm,paint_start _ _ y⟩
    | cons c bs =>
      have g := (List.cons.inj e).2
      have go (ds : List Column) (eq : bs = interior r a.val.val ++ ds)
          (t : paintAll (r+a.val.val.cols.length) p y.val.val.cols = ds ++ bare p :: cs) :
          ∃ z : Cut, Clean z ∧ R z ≤ R x ∧ ∃ t, cs = interior (r+(c::bs).length) z.val.val ++ t ∧
          (t = [] ∨ ∃ u, t = bare p :: u) := by
        obtain ⟨z,k,v,w,h,b⟩ := ih y ((R5TriProbe.compare _ _).mp f.small) (by omega) t
        refine ⟨z,k,v.trans f.small.le,w,?_,b⟩
        have q := inside_len f.clean r
        rw [eq,List.length_cons,List.length_append,show r+((interior r a.val.val).length+ds.length+1) =
          r+a.val.val.cols.length+ds.length by omega,h]
      rcases List.append_eq_append_iff.mp g with ⟨ds,k,v⟩|⟨ds,k,v⟩
      · exact go ds k v
      cases ds with
      | nil => rw [List.append_nil] at k;exact go [] (by simp [k]) v.symm
      | cons d ds =>
        have w := (List.cons.inj v).1
        exact (no_port l a.val.val (by rw [k,← w];simp)).elim

theorem piece_bounds (h : Clean x) (l : cs = [] ∨ ∃ c ds, cs = c::ds ∧ stays r c = false) :
    x.val.val ≤ material r (.node (interior r x.val.val ++ cs)) ∧
    material r (.node (interior r x.val.val ++ cs)) ≤ extra x.val.val := by
  obtain ⟨ds,k,_⟩ := clean_cols h
  constructor
  · conv_lhs => rw [← root_tail (head_empty h)]
    rw [material,rooted_le,← not_lt,← shift_lt_shift 0 r,not_lt]
    apply le_trans _ (remove_le.mp le_rfl)
    have id (G : Forest) : Tree.node G.cols = G := by cases G;rfl
    rw [← id (shift _ _ _),board_le,board,board,List.map_append]
    exact le_of_not_gt (List.prefix_append _ _).le
  rw [material_le (by rw [extra,Tree.cols,k];rfl),extra,Tree.cols,k,List.cons_append,List.tail_cons,
    interior,k,List.tail_cons,ker_shift_node,ker_shift_node,Tree.cols,List.map_append,board_le]
  apply le_of_lt;apply prepend_columns
  rw [List.map_cons,List.map_nil]
  rcases l with rfl|⟨c,t,rfl,b⟩
  · exact List.Lex.nil
  apply List.Lex.rel
  by_contra! z
  have y := stays_mono z (show stays r (Tree.mapCol (shiftVal 0 r) lowRoot) = true from decide_eq_true
    (by simp [shiftVal] : r ≤ shiftVal 0 r 0))
  exact Bool.noConfusion (b.symm.trans y)
end R5ZBTMaterial
