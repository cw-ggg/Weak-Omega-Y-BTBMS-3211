import R5ZHistoryHigh
/-! 任意长度的保留高段之前、之后使用同一笔历史。
    同额改查新冠时，由字数直接截去新冠的低段。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w d p z i : ℕ} {A B P R T U S : Stack} {a b c : Column} {s Q : List Key} {L : Log}
    {D H F V E G J : Forest} {o y r : ColAddr}

theorem place_space (v : Place (receive A b s).length V U c J) (P : Stack) :
    Place (installed A b s P).length (shift (A.length+1) P.length V)
      (U.map (move (A.length+1) P.length)) (move (A.length+1) P.length c) (shift (A.length+1) P.length J) := by
  rw [space_size];exact v.moveMany (by simp [receive]) _

theorem formed_back (h : Formed (shift w d V)) : Formed V := by
  generalize e : shift w d V = K at h
  induction h generalizing V with
  | node nz _ ih =>
    cases V with
    | node R =>
      rw [Phys.shift_cols] at e
      obtain rfl := Tree.node.inj e
      refine .node ?_ ?_
      · intro a m e
        subst a; exact nz _ (List.mem_map_of_mem m) (by simp [move,mapCol_eq_map])
      intro a m v k
      have p : (shiftVal w d v.1,shift w d v.2) ∈ move w d a := by
        rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,k,rfl⟩
      exact ih _ (List.mem_map_of_mem m) _ p rfl

theorem space_archive (std : IsStd E) (s0 : StackAt E y (A ++ [b] ++ P))
    (get : E.colAt y = some (crown A.length b s P))
    (high : (shift (A.length+1) P.length V).cols <+: (Phys.body E y).cols) (old : y.resolve 0 x = some o)
    (steps : Schedule B a (Phys.body E o) L H) (len : B.length = x) (le : x ≤ A.length) (er : Early A.length s) :
    Archive x (Phys.body E o) L A b s V := by
  subst x
  have sound := sound_prefix (s0.sound (std_inL std).1 get)
    ((List.prefix_append (A ++ [b]) P).trans (List.prefix_append _ _))
  constructor
  · intro U c J i v e
    obtain ⟨z,t,h,l,q⟩ := actual_place s0 get high (place_space v P)
    have g := push_exit sound er P e
    rw [shiftVal,if_neg (by omega)] at g
    exact strip_space sound er le steps.early
      (q.trans (source_history std t h (prefix_resolution (.inl old) s0 l) g steps.undo))
  intro _ U c J i v e
  have p := place_space v P
  obtain ⟨z,t,h,l,q⟩ := actual_place s0 get high p
  have g := push_exit sound er P e
  rw [shiftVal,if_pos le_rfl] at g
  rw [List.length_append,List.length_append,List.length_singleton] at l
  have k := strip_own p high (q.trans (exits std t h l g).le)
  exact ⟨[],by rw [List.append_nil];cases V;exact k⟩

theorem band_below (h : Band x s V.cols) (d : ℕ) :
    ∀ c ∈ (shift x d V).cols, PhysBT.below (x+d) c = true := by
  intro c m
  rw [PhysBT.shift_cols] at m
  obtain ⟨b,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨P,R,r⟩ := List.mem_iff_append.mp k
  obtain ⟨_,p,y,l,_⟩ := h _ _ _ r
  cases b with
  | nil => contradiction
  | cons a b =>
    change some a.1 = some p at y
    rw [← Option.some.inj y] at l
    simp [PhysBT.below,move,mapCol_eq_map,shiftVal,l]

/-- 读取 C++ 的 j 起完整冠和 j+1 至 k 的实际高段。 -/
structure Selection (A : Stack) (b : Column) (s : List Key) (P : Stack) (V D : Forest) : Prop where
  run : Scanned (A.length+1+P.length) s (shift (A.length+1) P.length V).cols
  tree : P ++ [crown A.length b s P] ++ (shift (A.length+1) P.length V).cols <+: D.cols

theorem Selection.at_source (sel : Selection A b s P V (Phys.body E r))
    (s0 : StackAt E r A) (get : E.colAt r = some b) :
    ∃ y, StackAt E y (A ++ [b] ++ P) ∧ E.colAt y = some (crown A.length b s P) ∧
      y.resolve 0 A.length = some r ∧ (shift (A.length+1) P.length V).cols <+: (Phys.body E y).cols := by
  have f : (Phys.body E r).cols <+: follow E r := List.takeWhile_prefix _
  obtain ⟨T,u⟩ := sel.tree.trans f
  rw [List.append_assoc,List.append_assoc,List.singleton_append] at u
  obtain ⟨y,a,g,v,k⟩ := follow_place s0 get u.symm
  refine ⟨y,a,g,v,?_⟩
  rw [k,PhysBT.body,Tree.cols,List.length_append,List.length_singleton,
    List.takeWhile_append_of_pos (high_below sel.run)]
  exact List.prefix_append _ _

end R5Z.History
