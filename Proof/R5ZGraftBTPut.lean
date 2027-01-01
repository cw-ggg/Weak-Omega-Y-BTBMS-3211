import R5ZGraftBTChild

/-! 按孩子数归纳取得真实接入，统一选择覆盖有限材料的起点。 -/
set_option maxHeartbeats 1800000
namespace R5ZGraftBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5ZTreeBT
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
open R5ZBTAdmit
variable {d e h v A F G E : Forest} {b : Column} {cs ds bs ts : List Column} {r p n q i j k : ℕ}
variable {c o a z : ColAddr} {x y : Cut} {es : List Forest}

theorem extend (u : DoubleBlock d) (a : Admission (anchor n) x d) (w : Barrier x.val.val cs)
    (ok : InL (add x.val.val cs))
    (go : ∀ a o k q, IsUpward (add x.val.val cs) (spot x.val.val a) k q →
      Along (add x.val.val cs) (spot x.val.val a) k q → (spot x.val.val a).resolve 0 q = some o →
      test (add x.val.val cs) (spot x.val.val a) o k q) : Native (add x.val.val cs) := by
  apply native_of_order (x:=anchor (n+1)) ok
  · intro c o k q b l f r
    rcases side x.val.val c with t|⟨z,rfl⟩
    · exact old_test u a w t b l f r
    exact go _ _ _ _ b f r
  rw [a.2.2,adjoin,add,Tree.cols,List.append_assoc]
  exact (higher _ _).le

theorem mounted (n : ℕ) (h : Forest) (w : Layer) :
    adjoin (anchor n).val.val (join h w) = add (adjoin (anchor n).val.val h) (putLayer (width h+2) 2 w) := by
  rw [adjoin,adjoin,length_two,add,Tree.cols,join,ker_shift_node,shift,ker_map_cols,Tree.cols,List.map_append,
    ← List.append_assoc]
  have b := shift_put (Nat.succ_pos (width h)) 1 1 w
  rw [show width h+2=width h+1+1 by omega,show 2 = raised 1 1 from rfl,b];rfl

theorem put_more (u : ∀ e ∈ es, DoubleBlock e) (p r : ℕ) (w : Layer) :
    putLayer r p ⟨es ++ w.kids,w.val⟩ = putLayer r p ⟨es,.empty⟩ ++
    putLayer (r+(putLayer r p ⟨es,.empty⟩).length) p w := by
  induction es generalizing r with
  | nil => rw [List.nil_append,put_nil];rfl
  | cons d es ih =>
    obtain ⟨b,t⟩ := List.forall_mem_cons.mp u
    have l := chunk_len b r
    rw [chunk,List.length_cons] at l
    rw [List.cons_append,put_cons,put_cons,ih t,List.append_assoc,List.length_append,List.length_cons]
    unfold rem R5ZTreeBT.width at l; rw [l, Nat.add_assoc]

theorem put_split (u : ∀ e ∈ es, DoubleBlock e) (n : ℕ) (h : Forest) (w : Layer) :
    let F := adjoin (anchor n).val.val (join h ⟨es,.empty⟩)
    adjoin (anchor n).val.val (join h ⟨es ++ w.kids,w.val⟩) = add F (putLayer (width F) 2 w) := by
  dsimp only;rw [mounted,mounted,put_more u,add,add,add,Tree.cols,List.append_assoc]
  have k : width (adjoin (anchor n).val.val h) = width h+2 := by
    rw [R5ZTreeBT.width,adjoin,Tree.cols,List.length_append,length_two,shift,cols_length_map_E3,Nat.add_comm]
  rw [show width (Tree.node ((adjoin (anchor n).val.val h).cols ++ putLayer (width h+2) 2 ⟨es,.empty⟩)) =
      width h+2+(putLayer (width h+2) 2 ⟨es,.empty⟩).length by rw [← k];exact List.length_append]

theorem star_step (e : Forest) (b : Parts h ⟨es,.empty⟩)
    (g : Admission (anchor n) x (join h ⟨es,.empty⟩)) :
    star x.val.val e = adjoin (anchor n).val.val (join h ⟨es ++ [e],.empty⟩) := by
  rw [g.2.2,put_split (es:=es) (w:=⟨[e],.empty⟩) b.blocks.2,put_cons,put_nil]
  simp only [Tree.empty,Tree.cols,paintAll,List.map_nil,List.append_nil];rfl

theorem tall (u : DoubleBlock d) (a : Admission (anchor n) x d) : 2 < width x.val.val := by
  rw [R5ZTreeBT.width,initial u a];simp

theorem many (a : Parts h ⟨es,.empty⟩) (g : Admission (anchor n) x h)
    (b : ∀ e ∈ es, best e ≤ (anchor n).val.val) :
    ∃ y, Admission (anchor n) y (join h ⟨es,.empty⟩) ∧ History y.val.val es := by
  induction es using List.reverseRecOn with
  | nil =>
    have z : join h ⟨[],.empty⟩ = h := by rw [join,put_nil];change Tree.node (h.cols ++ []) = _;rw [List.append_nil,node_cols]
    rw [z];exact ⟨x,g,first_history a.real g⟩
  | append_singleton es e ih =>
    have sub : Parts h ⟨es,.empty⟩ := ⟨a.real,(List.pairwise_append.mp a.sorted).1,zero_native,
      fun _ m => a.kids _ (List.mem_append_left _ m)⟩
    obtain ⟨y,f,hist⟩ := ih sub (fun _ m => b _ (List.mem_append_left _ m))
    have m : e ∈ es ++ [e] := by simp
    have u := (a.kids _ m).1
    have t := tall sub.block f
    have s := f.2.1.1
    have l : best e ≤ y.val.val := (b _ m).trans (by rw [f.2.2];exact R5ZPaste.prefix_le (List.prefix_append _ _))
    have w : Barrier y.val.val (chunk (width y.val.val) e) := by
      apply hist.barrier (fun _ _ h => by rw [← (List.cons.inj h).1])
      exact fun d r => chunk_le u.1 (sub.kids _ r).1.1 ((List.pairwise_append.mp a.sorted).2.2 d r e (.head _)) _
    have eq := star_step e sub f
    have p := star_legal (stripe sub.block f) s t u
    have z : Native (star y.val.val e) := by
      apply extend sub.block f w p
      intro a' o k q up path res
      by_cases c : a'.num 0 = 0
      · rw [zero_addr c,first_spot] at up path res ⊢
        exact gate s t u w l a.block eq (a.smaller m) up path res
      exact child_test s t u l c up path res
    obtain ⟨v,r⟩ := z
    exact ⟨v,(R5ZPaste.install g.1 a.block (eq.symm.trans r)).1,by rw [← r];exact hist.more t u.1⟩

theorem cap_list (x : Cut) (u : ∀ e ∈ es, Supplied e) : ∃ y : Cut, x.val.val ≤ y.val.val ∧
    ∀ e ∈ es, best e ≤ y.val.val := by
  induction es with
  | nil => exact ⟨x,le_rfl,by simp⟩
  | cons e es ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp u
    obtain ⟨y,l,g⟩ := ih b
    obtain ⟨_,_,z,f⟩ := R5ZPaste.supplied_iff.mp a
    rcases le_total y.val.val z.val.val with k|k
    · exact ⟨z,l.trans k,List.forall_mem_cons.mpr ⟨best_admitted f,fun e m => (g e m).trans k⟩⟩
    exact ⟨y,l,List.forall_mem_cons.mpr ⟨(best_admitted f).trans k,g⟩⟩

theorem assemble (a : Parts h ⟨es,v⟩) : ∃ n x, Admission (anchor n) x (join h ⟨es,.empty⟩) ∧
    History x.val.val es ∧ v < x.val.val := by
  obtain ⟨z,r⟩ := a.last
  obtain ⟨y,l,g⟩ := cap_list (es:=es) z (fun e m => (a.kids _ m).1)
  obtain ⟨n,b,t,m⟩ := choose a.real.1 y
  obtain ⟨x,u,p⟩ := many ⟨a.real,a.sorted,zero_native,a.kids⟩ t (fun e k => (g e k).trans m.le)
  refine ⟨n,x,u,p,?_⟩;change v = _ at r;rw [r,u.2.2]
  exact (l.trans_lt m).trans_le (R5ZPaste.prefix_le (List.prefix_append _ _))
end R5ZGraftBT
