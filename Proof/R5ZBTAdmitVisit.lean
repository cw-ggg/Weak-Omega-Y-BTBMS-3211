import R5ZBTAdmitCap
set_option maxHeartbeats 1600000
namespace R5ZBTAdmit
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZPaste
open R5WReselectReview (Cut)
variable {A B d E : Forest} {a c o : ColAddr} {x y : Cut} {i j k n p q : ℕ} {u : Column}

theorem list_split {α : Type} {xs : List α} {v : α} (h : xs[i]? = some v) :
    ∃ b, xs = b ++ v :: xs.drop (i+1) ∧ i = b.length := by
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨xs.take i,by rw [← List.drop_eq_getElem_cons l,List.take_append_drop],by simp [l.le]⟩

theorem find_mark {π ρ : List (ℕ × ℕ)} (e : E.forestAt π = some d)
    (eq : a.path = π ++ ρ) (m : E.colAt a = some u) (t : follow E a ≠ []) :
    ∃ n b, Mark.mk b u (after E a) ∈ visits n d ∧ level π + b.length = a.num 0 ∧
      R5ZSupportBT.Covers E a (level π) b := by
  induction ρ generalizing π d with
  | nil =>
    rw [List.append_nil] at eq
    have r := m
    rw [Tree.colAt,eq,e,Option.bind_some] at r
    obtain ⟨b,f,l⟩ := list_split r
    have j : follow E a = d.cols.drop (a.col+1) := by rw [follow,eq,e];rfl
    refine ⟨1,b.map whole,visit_iff.mpr ⟨_,_,_,f,.inr ⟨j ▸ t,by rw [after,j]⟩⟩,?_,
      prior e f (.inl (by rw [← l,← eq]))⟩
    rw [List.length_map,← l,ColAddr.num,zero_add,eq]
  | cons v ρ ih =>
    obtain ⟨i,j⟩ := v
    have h := m
    rw [Tree.colAt,eq,Tree.forestAt_append,e,Option.bind_some,Tree.forestAt] at h
    cases r : d.cols[i]? with
    | none => simp [r] at h
    | some c =>
      cases f : c[j]? with
      | none => simp [r,f] at h
      | some v =>
        obtain ⟨q,G⟩ := v
        obtain ⟨b,z,rfl⟩ := list_split r
        obtain ⟨s,y,rfl⟩ := list_split f
        let σ := π ++ [(b.length,s.length)]
        have w : E.forestAt σ = some G := by
          rw [Tree.forestAt_append,e,Option.bind_some,Tree.forestAt,r,Option.bind_some,f];rfl
        have a0 : a.path = σ ++ ρ := by simp [eq,σ]
        obtain ⟨n,L,W,num,V⟩ := ih w a0
        have pref : σ <+: a.path := ⟨_,a0.symm⟩
        have pr := prior (c:=a) e z (.inr ⟨_,pref⟩)
        let o : ColAddr := ⟨π,b.length⟩
        have act : R5ZSupportBT.Covers E a (level π + (b.map whole).length) [active s q] := by
          intro k v g
          cases k with
          | succ k => simp at g
          | zero =>
            obtain rfl := Option.some.inj g
            rw [Nat.add_zero,List.length_map]
            have num : o.num 0 = level π + b.length := by simp [o,ColAddr.num,level]
            refine ⟨o,num ▸ EntryAddr.resolve_host (e:=⟨o,s.length⟩) pref,
              (ColAddr.container_spec _ _ _).mpr ⟨rfl,pref⟩ ,G,c.drop (s.length+1),?_⟩
            change R5Z.Phys.raw E ⟨π,b.length⟩ = _
            rw [R5Z.Phys.raw,Tree.colAt,e,Option.bind_some,r,Option.getD_some];exact y
        have len : level π + (b.map whole ++ [active s q]).length = level σ := by
          simp [level,σ]
        refine ⟨n+1,(b.map whole ++ [active s q]) ++ L,
          visit_iff.mpr ⟨_,_,_,z,.inl ⟨_,_,_,_,_,y,W,rfl⟩⟩,?_,(pr.append act).append (len.symm ▸ V)⟩
        rw [List.length_append,← Nat.add_assoc,len,num]

theorem visible_spot (A : Forest) {v : Visible} (l : VisibleAt d a i v) :
    VisibleAt (adjoin A d) (spot A a) (A.cols.length+i) (move (ren A) v) := by
  obtain ⟨o,w,z⟩ := l
  refine ⟨_,spot_resolve A w,?_⟩
  obtain ⟨s,t⟩ := v
  cases t with
  | none =>
    change R5Z.Phys.raw d o = s at z
    change R5Z.Phys.raw (adjoin A d) (spot A o) = Tree.mapCol _ s
    rw [spot_raw,z]
  | some q =>
    obtain ⟨h,G,t,r⟩ := z
    change o.container a = some ⟨o,s.length⟩ at h
    change R5Z.Phys.raw d o = s ++ (q,G)::t at r
    refine ⟨?_,Tree.map (ren A) G,Tree.mapCol (ren A) t,?_⟩
    · simp only [spot,container_underCol,h,move,treeMapCol_eq_map,List.length_map];rfl
    rw [spot_raw,r,ker_mapCol_append];rfl
end R5ZBTAdmit
