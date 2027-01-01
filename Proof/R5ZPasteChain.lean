import R5ZPasteDecide

/-! 可从已有末字母接入该字母的任一双裸列前缀。单字母时兼顾实际块与帽。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste
open R5WReselectReview (Cut)
open BTBMS BTBMS.Scan BTBMS.Closure R5ZFan R5ZSupportBT
variable {x y a b : Cut} {d t : Forest} {ws ds : List Forest}

theorem cut_back (h : Admission x y d) (p : DoubleBlock t) (r : t.cols <+: d.cols) :
    ∃ z, Admission x z t := by
  have k (F : Forest) : (shift 1 (x.val.val.cols.length-1) F).cols =
      F.cols.map (Tree.mapCol (shiftVal 1 (x.val.val.cols.length-1))) := by
    cases F;rw [ker_shift_node];rfl
  obtain ⟨u,v⟩ := r.map (Tree.mapCol (shiftVal 1 (x.val.val.cols.length-1)))
  have e : y.val.val.cols = (adjoin x.val.val t).cols ++ u := by
    rw [h.2.2,adjoin,adjoin,Tree.cols,Tree.cols,List.append_assoc,k,k,v]
  obtain ⟨z,j,_⟩ := prefix_cut e
  rw [node_cols] at j
  exact ⟨z,(install h.1 p j.symm).1⟩

theorem last_again (h : Image (ws ++ [d])) : ∃ x y, letters x.val.val = ws ++ [d] ∧ Admission x y d := by
  by_cases n : ws = []
  · subst ws
    obtain ⟨x,s,t⟩ := h
    rw [scan_letters ((strong_raw _).mp s.1).1] at t
    have p := letters_block s.1 (d:=d) (by rw [t];simp)
    obtain ⟨a,⟨e,⟨⟨b,g⟩,_⟩⟩,_⟩ := first_least s.1 t
    have f := join_letters s.1
    rw [t,List.nil_append,joinLetters,e,joinAt] at f
    split at f
    · change Tree.node (a.val.val.cols ++ []) = x.val.val at f
      rw [List.append_nil,node_cols] at f
      obtain rfl := raw_injective f;exact ⟨_,_,t,g⟩
    rw [emit_cons,show ∀ i, emit i [] = [] from fun _ => rfl,List.append_nil] at f
    have j : b = x := raw_injective (g.2.2.trans f)
    subst b
    obtain ⟨z,k⟩ := repeat_block p g
    exact ⟨x,z,t,k⟩
  obtain ⟨x,s,t⟩ := h
  have q := join_scan s.1
  rw [t,join_snoc n] at q
  have u := image_of_prefix (ds:=[d]) (ws:=ws) (by rw [← t];exact ⟨_,s,rfl⟩) n
  obtain ⟨v,j,k⟩ := u
  have m := join_scan j.1
  rw [k] at m
  rw [m] at q
  rw [scan_letters ((strong_raw _).mp s.1).1] at t
  obtain ⟨z,l⟩ := repeat_block (letters_block s.1 (d:=d) (by rw [t];simp)) (x:=v) (y:=x) ⟨j.1,s,q.symm⟩
  exact ⟨x,z,t,l⟩

theorem add_prefix (h : Image (ws ++ [d])) (p : DoubleBlock t) (r : t.cols <+: d.cols) :
    Image ((ws ++ [d]) ++ [t]) := by
  obtain ⟨x,y,k,g⟩ := last_again h
  obtain ⟨z,f⟩ := cut_back g p r
  have n : ws ++ [d] ≠ [] := by simp
  have j : Native (joinLetters ((ws ++ [d]) ++ [t])) := by
    rw [join_snoc n,← k,join_letters g.1];exact ⟨z,f.2.2.symm⟩
  obtain ⟨a,b,v⟩ := List.exists_cons_of_ne_nil n
  have u : Desc (ws ++ [d]) := by rw [← k];exact letters_order ((strong_raw _).mp g.1).1
  have l : Desc ((ws ++ [d]) ++ [t]) := by
    refine List.pairwise_append.mpr ⟨u,by simp,?_⟩
    intro c m b w
    obtain rfl := List.mem_singleton.mp w
    rcases List.mem_append.mp m with q|q
    · exact (prefix_le r).trans ((List.pairwise_append.mp u).2.2 _ q _ (.head _))
    obtain rfl := List.mem_singleton.mp q;exact prefix_le r
  rw [v] at h j l ⊢
  obtain ⟨u,_,b',k',_⟩ := image_native.mp h
  refine image_native.mpr ⟨?_,l,b',k',j⟩
  intro e m
  change e ∈ (a :: b) ++ [t] at m
  rcases List.mem_append.mp m with q|q
  · exact u _ q
  obtain rfl := List.mem_singleton.mp q;exact p

def Nested (ws : List Forest) := ws.Pairwise (fun e f => f.cols <+: e.cols)

theorem nested_iff (o : Nested (d :: ws)) : Image (d :: ws) ↔ Image [d] ∧ Word (d :: ws) := by
  refine ⟨fun h => ⟨image_of_prefix (ws:=[d]) (ds:=ws) h (by simp),(image_native.mp h).1⟩,?_⟩
  induction ws using List.reverseRecOn with
  | nil => exact fun t => t.1
  | append_singleton ws t ih =>
    rw [← List.cons_append] at o ⊢
    rintro ⟨h,p⟩
    obtain ⟨v,_,k⟩ := List.pairwise_append.mp o
    have a := ih v ⟨h,fun _ m => p _ (List.mem_append_left _ m)⟩
    have ex : ∃ u e, d :: ws = u ++ [e] := by
      generalize g : d :: ws = ys
      induction ys using List.reverseRecOn with
      | nil => contradiction
      | append_singleton a b => exact ⟨a,b,rfl⟩
    obtain ⟨u,e,f⟩ := ex
    have r := k e (by rw [f];simp) t (.head _)
    have q := p t (by simp)
    rw [f] at a ⊢;exact add_prefix a q r

theorem bottom_paste : Pasting (lift rootBT) := by
  intro a s _ _
  obtain ⟨z,e,_⟩ := R5ZFan.successor s
  exact ⟨z,e⟩

theorem cap_one (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols) : Image [lift x.val.val] := by
  by_cases v : x.val.val = rootBT
  · rw [v]
    have p : Supplied (lift rootBT) := ⟨v ▸ lift_block ((strong_raw _).mp s).1,.inr ⟨x,s,u,by rw [v]⟩⟩
    have e : support (lift rootBT) = x.val.val := by rw [← v];exact cap_support s u
    exact start_image p ⟨_,e⟩ bottom_paste ((strict_nil p e).mpr ⟨s,u,by rw [v]⟩)
  refine ⟨x,⟨s,v⟩,?_⟩
  rw [scan_letters ((strong_raw _).mp s).1,letters,if_pos ((high_trivial s).mp (by rw [high_self u];exact v)),
    high_self u,cut_doubles s,cut,List.idxOf_eq_length_iff.mpr u,List.drop_length];rfl

theorem cap_nested (s : Strong x.val.val) (u : doubleRoot ∉ x.val.val.cols)
    (o : Nested (lift x.val.val :: ws)) (w : Word (lift x.val.val :: ws)) : Image (lift x.val.val :: ws) :=
  (nested_iff o).mpr ⟨cap_one s u,w⟩
end R5ZPaste
