import R5ZBTMaterial
import R5ZBTAdmit
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

/-! 由紧凑词描述的末笔条件，向任意深度的附高和同层后缀传递。 -/
abbrev labels (F : Forest) := (gword F).map R5Z.BT.parent
abbrev LC (a : Column) := (gwordCol 0 a).map R5Z.BT.parent
abbrev LL (a : Column) := (gwordLater 0 a).map R5Z.BT.parent
abbrev Fresh (r : ℕ) (w : List (WithBot ℕ)) := ∀ p : ℕ, ↑p ∈ w → r ≤ p
def Final (r : ℕ) (w : List (WithBot ℕ)) := ∀ l t, w = l ++ t → t ≠ [] → Fresh r l
abbrev Last (r : ℕ) (F : Forest) := Final r (labels F)
variable {u v w : List (WithBot ℕ)}

theorem Final.left (h : Final r (u ++ v)) : Final r u := by
  rintro l t rfl z;exact h l (t ++ v) (List.append_assoc ..) (by simp [z])

theorem Final.right (h : Final r (u ++ v)) : Final r v := by
  rintro l t rfl z p m;exact h (u ++ l) t (List.append_assoc ..).symm z p (List.mem_append_right _ m)

theorem Final.tail {x : WithBot ℕ} (h : Final r (x::u)) : Final r u :=
  Final.right (u:=[x]) h

theorem labels_at (e : ℕ) (F : Forest) : (gwordAt e F).map R5Z.BT.parent = labels F := by
  rw [labels,gword,gwordAt_eq_map_wordAt,gwordAt_eq_map_wordAt]
  conv_lhs => rw [← Nat.zero_add e,wordAt_add]
  simp only [List.map_map,Function.comp_def,R5Z.BT.parent,toGAtom,ofLex_toLex]
  apply List.map_congr_left;intro z _;simp [Nat.add_mod]

theorem labels_app (cs ds : List Column) : labels (.node (cs ++ ds)) = labels (.node cs) ++ labels (.node ds) := by
  simp only [labels,gword,gwordAt,gwordCols_append_E3,List.map_append]

theorem labels_cons (a : Column) (cs : List Column) : labels (.node (a::cs)) = LC a ++ labels (.node cs) := by
  simp only [labels,gword,gwordAt,gwordCols,List.map_append,LC]

theorem labels_ne : labels F ≠ [] ↔ F.cols ≠ [] := by
  obtain ⟨cs⟩ := F
  cases cs with
  | nil => simp [labels,gword,gwordAt,gwordCols,Tree.cols]
  | cons a cs => rw [labels_cons];cases a <;> simp [LC,gwordCol,Tree.cols]

theorem LC_cons (p : ℕ) (F : Forest) (a : Column) : LC ((p,F)::a) = ↑p :: (labels F ++ LL a) := by
  rw [LC,gwordCol,List.map_cons,List.map_append,labels_at];rfl

theorem LL_cons (p : ℕ) (F : Forest) (a : Column) : LL ((p,F)::a) = ↑p :: (labels F ++ LL a) := by
  rw [LL,gwordLater,List.map_cons,List.map_append,labels_at];rfl

theorem LL_ne : LL a ≠ [] ↔ a ≠ [] := by cases a <;> simp [LL,gwordLater]

theorem LC_ne (a : Column) : LC a ≠ [] := by cases a <;> simp [LC,gwordCol]

theorem LC_eq (h : a ≠ []) : LC a = LL a := by
  obtain ⟨⟨p,F⟩,b,rfl⟩ := List.exists_cons_of_ne_nil h;rw [LC_cons,LL_cons]

theorem LL_app (a b : Column) : LL (a ++ b) = LL a ++ LL b := by
  rw [LL,gwordLater_append_E3,List.map_append]

theorem Final.height (h : Final r (LC a)) (m : (p,F) ∈ a) : Last r F := by
  obtain ⟨l,t,e⟩ := List.append_of_mem m
  rw [LC_eq (List.ne_nil_of_mem m),e,LL_app,LL_cons] at h
  exact h.right.tail.left

theorem Last.outer (h : Last r F) (m : F.cols[i]? = some a) : Final r (LC a ++ labels (.node (F.cols.drop (i+1)))) := by
  obtain ⟨l,e,_⟩ := R5ZBTAdmit.list_split m
  have k : Last r (.node F.cols) := by rw [node_cols];exact h
  rw [Last,e,labels_app,labels_cons] at k
  exact k.right

theorem Last.atLevel (h : Last r F) {π : List (ℕ × ℕ)} (m : F.forestAt π = some G) : Last r G := by
  induction π generalizing F with
  | nil => obtain rfl := Option.some.inj m;exact h
  | cons u π ih =>
    obtain ⟨i,j⟩ := u
    rw [ker_forestAt_cons] at m
    obtain ⟨⟨p,H⟩,z,t⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨a,f,g⟩ := Option.bind_eq_some_iff.mp z
    exact ih ((h.outer f).left.height (List.mem_of_getElem? g)) t

theorem Last.atCol (h : Last r F) (m : c ∈ F.colAddrs) :
    Final r (LC (R5Z.Phys.raw F c) ++ labels (after F c)) := by
  obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp m)
  rw [R5Z.Phys.raw,e,after,follow]
  rw [Tree.colAt] at e
  obtain ⟨G,f,g⟩ := Option.bind_eq_some_iff.mp e
  rw [f];exact (h.atLevel f).outer g

theorem Final.root (h : Final r u) : Final r (⊥::u) := by
  rintro (_|⟨a,l⟩) v eq ne p z
  · contradiction
  obtain ⟨rfl,eq'⟩ := List.cons.inj eq
  exact h _ _ eq' ne _ ((List.mem_cons.mp z).resolve_left WithBot.coe_ne_bot)

theorem Last.suffix (h : Last r F) (m : c ∈ F.colAddrs) (k : ℕ) : Last r (R5Z.Phys.suffix F c k) := by
  have t := h.atCol m
  rw [Last,R5Z.Phys.suffix,labels_cons]
  change Final r (_ ++ labels (after F c))
  by_cases e : (R5Z.Phys.raw F c).drop k = []
  · rw [e];exact t.right.root
  have g : R5Z.Phys.raw F c ≠ [] := by intro b;rw [b,List.drop_nil] at e;contradiction
  rw [LC_eq g] at t
  have f := List.take_append_drop k (R5Z.Phys.raw F c)
  rw [← f,LL_app,List.append_assoc] at t
  rw [LC_eq e];exact t.right
end R5ZBTFirst
