import R5ZHistLocalNest
/-! 首遇截口的首父投影，及单裸宿主起首的反射。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem last_frame (l0 : w ≤ z) (k : Last w l p J q H c R)
    (u : PhysBT.below (z+1) (move w 1 l ++ (q,H)::c) = true) :
    PhysBT.below z (l ++ [(p,K)]) = true := by
  cases l with
  | nil =>
    have h : z+1 ≤ q := of_decide_eq_true u
    have y : q = shiftVal w 1 p := by
      cases k with
      | found _ v => exact (v.resolve_left (fun a => by omega)).1
      | whole e _ _ _ => exact e
    change decide (z ≤ p) = true
    rw [decide_eq_true_eq]
    unfold shiftVal at y;split at y <;> omega
  | cons a l => exact (below_move l0 1 [a]) ▸ u

theorem project_frame (lt : w ≤ z) (l : z < A.length) (form : Formed V)
    (fr : ∀ a ∈ V.cols, PhysBT.below (z+1) a = true) (f : Finish A (project w V) G) :
    ∀ a ∈ G.cols, PhysBT.below z a = true := by
  by_cases off : G = Tree.empty
  · simp [off,Tree.empty,Tree.cols]
  obtain ⟨P,a,r,J,q,H,c,R,rfl,k,u⟩ := last_origin form f off
  obtain ⟨K,_,_,fin⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := fin.split
  intro b y
  rcases List.mem_append.mp y with m|m
  · rw [← below_move lt 1]
    exact fr _ (List.mem_append.mpr (.inl (List.mem_map_of_mem m)))
  rcases List.mem_cons.mp m with rfl|m
  · exact last_frame lt k (fr _ (List.mem_append.mpr (.inr List.mem_cons_self)))
  rcases tail with rfl|rfl
  · contradiction
  obtain ⟨U,W,e⟩ := List.mem_iff_append.mp m
  exact test_below (new_high (by omega : z < A.length+P.length) two e)

theorem close_single (f : Closes A J K) (e : K.cols.head? = some [(z,Tree.empty)]) :
    J.cols.head? = some [(z,Tree.empty)] := by
  cases f with
  | empty => exact e
  | @flat A P l p H G _ r =>
    obtain ⟨T,rfl,_⟩ := Ended.split (.inr r)
    cases P <;> exact e
  | @deep A P l p H K G _ cl r =>
    obtain ⟨T,rfl,_⟩ := Ended.split (.inr r)
    cases P with
    | cons => exact e
    | nil =>
      obtain ⟨rfl,t⟩ := List.append_singleton_inj.mp (show l ++ [(p,K)] = [] ++ [(z,Tree.empty)] from Option.some.inj e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
      obtain rfl := le_antisymm cl.ext (empty_le_D3 _)
      rfl

theorem finish_last (h : Closes A (lastBit P l p J) G) :
    ∃ K, ((Skip (A.length+P.length) J ∧ K = J) ∨
      (¬ Skip (A.length+P.length) J ∧ Closes (A ++ P ++ [l ++ [(p,K)]]) J K)) ∧
        Horizontal A P (l ++ [(p,K)]) G := by
  generalize t : lastBit P l p J = F at h
  cases h with
  | empty => simp [lastBit,forest,Tree.empty] at t
  | flat off r =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Protect.bit_same t
    exact ⟨_,.inl ⟨off,rfl⟩,r⟩
  | deep off a r =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := Protect.bit_same t
    have k := public_send (A ++ P).length p l [] (Forest.empty_lt (fun e => off (.inl e))) a.ext
    exact ⟨_,.inr ⟨off,same_close ((Agree.refl _).snoc k) a⟩,r⟩

end R5Z.HistLocal
