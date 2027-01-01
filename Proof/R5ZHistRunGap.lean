import R5ZHistRunClosed
/-! 低段横移经过已经退出的同胞。改号前后的公用性及最低要求相同。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {w d p : ℕ} {A B P U R T : Stack} {a b c : Column} {D V : Forest}

structure Gap (w d : ℕ) (A B : Stack) : Prop where
  start : w ≤ A.length
  len : B.length = A.length+d
  active : ∀ P c, Active A P c ↔ Active B (P.map (move w d)) (move w d c)

theorem Gap.append (h : Gap w d A B) (P : Stack) : Gap w d (A ++ P) (B ++ P.map (move w d)) := by
  refine ⟨by simp;have := h.start;omega,by simp [h.len];omega,?_⟩
  intro Q c
  simpa only [Active,List.map_append,List.length_map,List.length_append,Nat.add_assoc,
    List.append_assoc] using h.active (P ++ Q) c

theorem Gap.swap (h : Gap w d A B) (r : Agree B T) : Gap w d A T := by
  refine ⟨h.start,r.size.symm.trans h.len,?_⟩
  intro P c
  rw [h.active]
  exact ⟨same_active r,same_active (agree_converse r)⟩

theorem public_back (s : Sound A) (pos : 0 < A.length) (l : p < (A ++ U).length)
    (f : Public (insert A P U) (shiftVal A.length P.length p)) : Public (A ++ U) p := by
  generalize e : shiftVal A.length P.length p = r at f
  induction f generalizing p with
  | stop =>
    have h : p = 0 := (ker_shiftVal_strictMono _ _).injective
      (e.trans (show 0 = shiftVal A.length P.length 0 by rw [shiftVal,if_neg pos.not_ge]))
    subst p;exact .stop
  | @next u v lt k _ ih =>
    subst u
    rw [insert_read s _ l,← fees_two A.length P.length,moved_send] at k
    obtain ⟨q,m,rfl⟩ := Option.map_eq_some_iff.mp k
    have t := (ker_shiftVal_strictMono A.length P.length).lt_iff_lt.mp lt
    exact .next t m (ih (t.trans l) rfl)

theorem gap_insert (s : Sound A) (pos : 0 < A.length) (P : Stack) :
    Gap A.length P.length A (A ++ P) := by
  refine ⟨le_rfl,List.length_append,?_⟩
  intro R c
  have l : A.length+R.length < (A ++ (R ++ [c])).length := by simp
  rw [Active,Active,List.append_assoc,List.append_assoc (A ++ P),
    ← List.map_singleton (f := move A.length P.length),← List.map_append,
    List.length_append,List.length_map,show A.length+P.length+R.length =
      shiftVal A.length P.length (A.length+R.length) by rw [shiftVal,if_pos (by omega)];omega]
  refine ⟨fun v => ?_,public_back s pos l⟩
  have k := insert_walk s P l v
  rw [fees_two,shiftVal,if_neg pos.not_ge] at k
  exact k

theorem local_iff : Local A R ↔ ∀ P c T, R = P ++ c::T → Next (A ++ P) c T := by
  constructor
  · intro h P c T e b u v
    rw [List.length_append] at u v
    apply h _ _ _ _ e _ v
    rw [e,← List.append_assoc]
    simpa using (Agree.refl _).public_tail (by simp) u T
  intro h P c T b e u v
  apply h P c T e b _ (by rwa [List.length_append])
  apply public_pop (B := T) (by simp)
  simpa [e] using u

theorem single_moved (w d : ℕ) (a b : Column) :
    single (move w d a) ≤ single (move w d b) ↔ single a ≤ single b := by
  rw [← not_lt,← not_lt]
  have e := shift_lt_shift w d (X := single b) (Y := single a)
  rw [single,single,Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton] at e
  exact e.not

theorem Gap.next (h : Gap w d A B) : Next B (move w d a) (T.map (move w d)) ↔ Next A a T := by
  have p : Public (A ++ [a]) A.length ↔ Public (B ++ [move w d a]) B.length := by
    simpa [Active] using h.active [] a
  have y : nextMin B.length (move w d a) = (nextMin A.length a).map (move w d) := by
    rw [h.len,moved_next d h.start]
  constructor
  · intro n b u g
    obtain ⟨r,U,q,m⟩ := n (move w d b) (p.mp u) (by rw [y,g];rfl)
    cases T with
    | nil => contradiction
    | cons v T =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj q
      exact ⟨_,_,rfl,(single_moved _ _ _ _).mp m⟩
  intro n b u g
  rw [y] at g
  obtain ⟨v,k,rfl⟩ := Option.map_eq_some_iff.mp g
  obtain ⟨r,U,rfl,m⟩ := n _ (p.mpr u) k
  exact ⟨_,_,rfl,(single_moved _ _ _ _).mpr m⟩

theorem Gap.local_iff' (h : Gap w d A B) : Local B (R.map (move w d)) ↔ Local A R := by
  rw [local_iff,local_iff]
  constructor
  · intro r P c T eq
    exact (h.append P).next.mp (r _ _ _ (by rw [eq,List.map_append,List.map_cons]))
  intro r P c T eq
  obtain ⟨U,b,Y,f,rfl,rfl,rfl⟩ := split_map eq
  exact (h.append U).next.mpr (r _ _ _ f)

theorem Gap.seal (h : Gap w d A B) : Sealed B (shift w d V) ↔ Sealed A V := by
  induction n : sizeOf V using Nat.strongRecOn generalizing A B V with
  | ind m ih =>
    cases V with
    | node R =>
      have smaller (P : Stack) (c : Column) (T : Stack) (e : R = P ++ c :: T)
          (a : ℕ × Forest) (u : a ∈ c) : sizeOf a.2 < m := by
        have k := List.sizeOf_lt_of_mem (show c ∈ R by rw [e];simp)
        have l := List.sizeOf_lt_of_mem u
        cases a;rw [Tree.node.sizeOf_spec] at n;rw [Prod.mk.sizeOf_spec] at l;simp;omega
      change Sealed B (shift w d (forest R)) ↔ _
      rw [Phys.shift_cols]
      constructor
      · rintro ⟨l,t⟩
        refine .node (h.local_iff'.mp l) ?_
        intro P c T e v u
        have y : (shiftVal w d v.1,shift w d v.2) ∈ move w d c := by
          rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨v,u,rfl⟩
        exact (ih _ (smaller _ _ _ e v u) ((h.append P).append [c]) rfl).mp
          (t _ _ _ (by rw [e,List.map_append,List.map_cons]) _ y)
      rintro ⟨l,t⟩
      refine .node (h.local_iff'.mpr l) ?_
      intro P c T e v u
      obtain ⟨Q,b,Y,f,rfl,rfl,rfl⟩ := split_map e
      rw [move,mapCol_eq_map] at u
      obtain ⟨a,k,rfl⟩ := List.mem_map.mp u
      exact (ih _ (smaller _ _ _ f a k) ((h.append Q).append [b]) rfl).mpr (t _ _ _ f _ k)

end R5Z.HistRun
