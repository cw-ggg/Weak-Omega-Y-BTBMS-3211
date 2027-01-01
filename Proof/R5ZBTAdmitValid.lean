import R5ZBTAdmitLocal
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

theorem zero_addr (l : a.num 0 = 0) : a = outer 0 := by
  obtain ⟨π,j⟩ := a
  cases π with
  | nil => simp [ColAddr.num] at l;rw [l]
  | cons r π => simp [ColAddr.num] at l

theorem first_col (p : DoubleBlock d) (A : Forest) :
    (adjoin A d).colAt (outer A.cols.length) = some doubleRoot := by
  obtain ⟨cs,e⟩ := (p.shifted (off A)).start
  change (A.cols ++ (shift 1 (off A) d).cols)[A.cols.length]? = _
  rw [e];simp

theorem first_spot (A : Forest) : spot A (outer 0) = outer A.cols.length := by
  simp [spot,underCol]

theorem transfer_path {W : List (WithTop Key)} (e : ∀ o, c.OnStack o → E.colAt o = A.colAt o)
    (r : Path E (actualKeys E) c W p q) : Path A (actualKeys A) c W p q := by
  induction r with
  | refl => exact .refl
  | tail _ z ih =>
    obtain ⟨o,m,t⟩ := z
    apply ih.tail
    refine ⟨_,m,?_⟩
    simpa only [resp,actualKeys,e o ((ColAddr.resolve_spec _ _ _ _).mp m).1] using t

theorem outer_left (s : (outer A.cols.length).OnStack o) : Left A o := by
  rcases s with ⟨i,j,k,t,_⟩|⟨e,l⟩
  · simp at t
  rw [Left,e];exact l

theorem begin_path (s : Strong x.val.val) :
    Along (adjoin x.val.val d) (outer x.val.val.cols.length) 0 0 := by
  obtain ⟨z,e,_⟩ := successor s
  have h : InL (double x.val.val) := e.symm ▸ std_inL z.val.property
  have f : (parents (double x.val.val) (outer x.val.val.cols.length))[0]? = some 0 := by
    rw [parents,show (double x.val.val).colAt (outer x.val.val.cols.length) = some doubleRoot by
      change (x.val.val.cols ++ [doubleRoot])[x.val.val.cols.length]? = _;simp];rfl
  have b := h.2.2.2.1 _ (mem_colAddrs_of_parents f) _ _ f
  apply transfer_path (E:=double x.val.val) _ (show Path _ _ _ [] _ _ from b)
  intro o m
  rw [(outer_left m).col d]
  have a : double x.val.val = adjoin x.val.val (Tree.node [doubleRoot]) := by
    rw [adjoin,ker_shift_node,List.map_singleton,double_shift];rfl
  rw [a,(outer_left m).col]

theorem transferA (s : Strong x.val.val) (p : DoubleBlock d) (g : Present B)
    (w : InL (adjoin B d)) : CondA (adjoin x.val.val d) := by
  intro c _ i q t
  change Along _ _ _ _
  rcases side x.val.val c with l|⟨a,rfl⟩
  · have u := (std_inL x.val.property).2.2.2.1
    rw [parents,l.col,← parents] at t
    have b := u _ (mem_colAddrs_of_parents t) _ _ t
    rw [Along,cutStart,parents,actualKeys,l.col]
    exact transfer_path (fun _ m => ((l.stack m).col d).symm) b
  by_cases r : a.num 0 = 0 → i ≠ 0
  · rw [spot_parents,List.getElem?_map] at t
    obtain ⟨j,m,rfl⟩ := Option.map_eq_some_iff.mp t
    have n : (parents (adjoin B d) (spot B a))[i]? = some (ren B j) := by
      rw [spot_parents,List.getElem?_map,m];rfl
    obtain ⟨u,e,b⟩ := lower_along g w.1 r (w.2.2.2.1 _ (mem_colAddrs_of_parents n) _ _ n)
    obtain rfl := (ren_ord B).injective e
    exact raise_along (positive s) r b
  push Not at r
  obtain ⟨e,rfl⟩ := r
  rw [zero_addr e,first_spot] at t ⊢
  rw [parents,first_col p] at t
  obtain rfl := Option.some.inj t
  exact begin_path s

theorem original (e : Admission x y d) : IsStd (adjoin x.val.val d) := by
  rw [← e.2.2];exact y.val.property

theorem valid (s : Strong x.val.val) (t : Supplied d) : InL (adjoin x.val.val d) := by
  obtain ⟨p,a,b,e⟩ := supplied_iff.mp t
  have v := std_inL x.val.property
  have w := std_inL (original e)
  have h := positive s
  have g := positive e.1
  exact ⟨transferV h g v.1 w.1,transferI h g v.2.1 w.2.1,transferH _ v.2.2.1 w.2.2.1,
    transferA s p g w,transferS h g v.2.2.2.2 w.2.2.2.2⟩
end R5ZBTAdmit
