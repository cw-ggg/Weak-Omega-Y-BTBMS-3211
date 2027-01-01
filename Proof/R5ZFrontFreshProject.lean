import R5ZFrontFreshRows

/-! 上取和末路闭合。保留列撤号，末槽用闭合的双裸上界，补链逐槽核对来源。 -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace R5ZFrontFresh
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5ZFrontBTWindow (height)
open R5ZRaisedBT (twice)
variable {A P R T : Stack} {a b l c : Column} {z n w p q : ℕ} {F G H J K V : Forest}

theorem sealed_height (A : Stack) (z n : ℕ) : Sealed A (height z n) := by
  have h : ∀ a ∈ List.replicate n (twice z), a = pair z z := fun _ m => (List.mem_replicate.mp m).2
  refine .node ?_ ?_
  · intro P a R d e _ j
    obtain rfl := h a (by rw [e];simp)
    rw [pair_none] at j;contradiction
  intro P a R e y g
  obtain rfl := h a (by rw [e];simp)
  simp [pair] at g;subst y;exact seal_empty _

theorem last_capped (lo : w ≤ z) (k : Last w l p J q H c R) (e : Finish A J K)
    (h : Capped (z+1) H) : Capped z K := by
  by_cases off : J = Tree.empty
  · subst J
    obtain rfl := e.elim id (fun a => Protect.close_same a .empty)
    exact bare _
  have u := (last_nonempty k off).2.1
  obtain ⟨n,b⟩ := h
  rw [← shifted lo] at b
  have v : J ≤ height z n := by rw [← u,project_le];exact b
  exact ⟨n,e.elim (fun j => j.trans_le v) (fun cl => (cl.le_iff (sealed_height _ _ _)).mpr v)⟩

theorem chain (h : Prices z a) : Table (z+1) (closeLevel z a) := by
  intro P b T e p F m
  have r : (closeLevel z a)[P.length]? = some b := by
    rw [e,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [show z+1+P.length = z+(P.length+1) by omega]
  rcases chain_height r m with ⟨u,G,k,rfl⟩|⟨q,j,_,_,v⟩
  · exact (capped_shift le_rfl).mpr (h u G k)
  exact capped_iff.mpr ⟨_,v.trans_lt (floor_less q j)⟩

theorem project_table (lo : w ≤ A.length) (v : Formed V) (f : Finish A (project w V) G)
    (h : Table (A.length+1) V.cols) : Table A.length G.cols := by
  by_cases off : G = Tree.empty
  · rw [off];exact .nil _
  obtain ⟨P,l,p,J,q,H,c,R,rfl,k,u⟩ := last_origin v f off
  obtain ⟨K,e,_,fin⟩ := finish_split u
  obtain ⟨T,rfl,t⟩ := fin.split
  rw [original,forest,Tree.cols,table_append,List.length_map,Nat.add_right_comm A.length 1,
    table_cons,table_map lo] at h
  obtain ⟨pre,old,_⟩ := h
  have endrow : Prices (A.length+P.length) (l ++ [(p,K)]) := by
    have left : Prices (A.length+P.length) l := by
      apply (prices_move (w:=w) (d:=1) (by omega)).mp
      exact fun _ _ m => old _ _ (List.mem_append_left _ m)
    intro x Y m
    rcases List.mem_append.mp m with m|m
    · exact left _ _ m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
    exact last_capped (by omega) k e (old q H (by simp))
  refine table_append.mpr ⟨pre,table_cons.mpr ⟨endrow,?_⟩⟩
  rcases t with rfl|rfl
  · exact .nil _
  exact chain endrow

variable {t : Patch} {L : List Patch} {M : Menu}

theorem read_table (r : Write A b t) (h : Table (A.length+1) t.before.cols) :
    Table (A.length+1+1) t.read.cols := by
  rw [r.read.layout,table_append,table_cons] at h
  have g := h.2.2.prefix (show top (A.length+1+t.kept.length) t.fee t.rest <+: t.rest from (read_high _ _ _ _).1)
  rw [←r.read.high,Nat.add_right_comm (A.length+1) t.kept.length 1] at g
  exact (table_shift (by omega)).mp g

theorem write_table (r : Write A b t) (f : Formed t.before) (h : Table (A.length+1) t.before.cols) :
    Table (A.length+1) (t.result A.length).cols := by
  have g := read_table r h
  rw [r.tail,table_split] at h
  refine table_split.mpr ⟨?_,h.2⟩
  have a := project_table (by simp : A.length ≤ (A ++ [b]).length) (r.read.formed f) (.inr r.close)
  rw [List.length_append,List.length_singleton] at a
  exact a g

end R5ZFrontFresh
