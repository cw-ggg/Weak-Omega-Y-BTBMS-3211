import R5ZStableManyBTGap
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

theorem avoid_walk (len : R.length = A.length+d) (lo : A.length ≤ x) (hi : x < R.length)
    (k : p < (A ++ B).length) (v : Walk (R ++ B.map (move A.length d)) (fees A.length d Q) x
      (shiftVal A.length d p)) : False := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have l : A.length ≤ p := by
      have u := walk_le v
      rw [shiftVal] at u;split at u <;> omega
    generalize e : shiftVal A.length d p = j at v
    cases v with
    | stop => rw [shiftVal,if_pos l] at e;omega
    | next t s v =>
      rw [← e,stack_read le_rfl len l k,moved_send] at s
      obtain ⟨q,u,rfl⟩ := Option.map_eq_some_iff.mp s
      rw [← e] at t
      have lt := (ker_shiftVal_strictMono A.length d).lt_iff_lt.mp t
      exact ih q lt (lt.trans k) v

theorem avoid_exit (len : R.length = A.length+d) (lo : A.length ≤ x) (hi : x < R.length)
    (e : Exit (R ++ B.map (move A.length d)) (move A.length d c) i x) : False := by
  have z : (R ++ B.map (move A.length d)).length = (A ++ B).length+d := by simp [len];omega
  rw [Exit,z,moved_inner d (by simp : A.length ≤ (A ++ B).length)] at e
  simp only [moved_due,moved_parent] at e
  obtain ⟨_,m,l,v,_⟩ := e
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp m
  exact avoid_walk len lo hi (by rw [List.length_append] at l ⊢;rw [shiftVal] at l;split at l <;> omega) v

theorem body_no_extend (off : ∀ a, T.head? = some a → Earlier x a) (l : x ≤ z) (P : Stack) :
    PhysBT.body z (P ++ T) = PhysBT.body z P := by
  induction P with
  | nil =>
    cases T with
    | nil => rfl
    | cons a T =>
      cases a with
      | nil => rfl
      | cons y a =>
        have h := (off _ rfl y List.mem_cons_self).trans_le l
        rw [List.nil_append,PhysBT.body,List.takeWhile_cons,if_neg (by simp [PhysBT.below,h.not_ge])];rfl
  | cons a P ih =>
    rw [List.cons_append,PhysBT.body,PhysBT.body,List.takeWhile_cons,List.takeWhile_cons];split
    · exact congrArg (fun U => forest (a::U)) (Tree.node.inj ih)
    rfl

theorem place_append (v : Place z (forest (P ++ T)) B c H)
    (off : ∀ a, T.head? = some a → Earlier z a) :
    Place z (forest P) B c H ∨ ∃ U, B = P ++ U ∧ Place (z+P.length) (forest T) U c H := by
  rcases v.cases' with ⟨R,y,rfl⟩|⟨R,a,S,p,V,U,y,k,t,rfl⟩
  · rcases List.append_eq_append_iff.mp y with ⟨W,rfl,e⟩|⟨W,e,f⟩
    · right;refine ⟨_,rfl,?_⟩;rw [e,List.length_append,← Nat.add_assoc];exact here _ _ _ _
    cases W with
    | nil =>
      rw [List.append_nil] at e
      subst P;right;rw [List.nil_append] at f;refine ⟨[],by simp,?_⟩;rw [← f];exact here _ [] _ _
    | cons a W =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj f
      left;rw [e];change Place _ _ _ _ (PhysBT.body (z+B.length) (W ++ T));rw [body_no_extend off (by omega)];exact here _ _ _ _
  rcases List.append_eq_append_iff.mp y with ⟨W,rfl,e⟩|⟨W,e,f⟩
  · right;rw [List.length_append,← Nat.add_assoc] at t
    rw [e];exact ⟨_,by simp,inside _ k t⟩
  cases W with
  | nil =>
    rw [List.append_nil] at e
    subst P;right;rw [List.nil_append] at f;rw [← f];exact ⟨_,by simp,inside (P:=[]) _ k t⟩
  | cons b W =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj f
    left;rw [e];exact inside _ k t

theorem fourth_append (old : Fourth X a (forest T)) (l : A.length ≤ X.length)
    (sz : X.length+1+T.length=A.length+d) (fit : Fit A.length F) :
    Fourth X a (forest (T ++ (shift A.length d F).cols)) := by
  intro B c H i v e k
  have off : ∀ b, (shift A.length d F).cols.head? = some b → Earlier (X ++ [a]).length b := by
    intro b u
    rw [PhysBT.shift_cols,List.head?_map] at u
    obtain ⟨b,m,rfl⟩ := Option.map_eq_some_iff.mp u
    obtain ⟨R,rfl⟩ := first_of m
    intro y mem
    rw [move,mapCol_eq_map] at mem
    obtain ⟨j,t,rfl⟩ := List.mem_map.mp mem
    have q := (fit_cons.mp fit).1.ear j t
    change shiftVal A.length d j.1 < _
    rw [shiftVal,if_neg q.not_ge];simp;omega
  rcases place_append v off with v0|⟨U,rfl,m⟩
  · exact (old _ _ _ i v0 e k).trans (shift_le_shift_D3 _ _ (forest_prefix (List.prefix_append _ _)))
  rw [unpack,List.length_append,List.length_singleton,sz] at m
  obtain ⟨W,b,G,_,rfl,rfl,_⟩ := place_back le_rfl m
  have v1 := e.1
  rw [← List.append_assoc] at v1
  exact (avoid_exit (by simp;omega) l (by simp) v1).elim

theorem join_fourths (sound : Sound A) (pos : 0 < A.length) (left : FourthRows A P)
    (right : FourthRows A F.cols) (fit : Fit A.length F) :
    FourthRows A (P ++ (shift A.length P.length F).cols) := by
  have more := (fourths_move (gap_insert sound pos P)).mpr right
  rw [← PhysBT.shift_cols] at more
  intro U c T e pub
  rcases List.append_eq_append_iff.mp e with ⟨W,rfl,y⟩|⟨W,r,y⟩
  · rw [← List.append_assoc] at pub ⊢;exact more _ _ _ y pub
  cases W with
  | nil => rw [List.append_nil] at r;subst U;simpa using more [] c T y.symm (by simpa using pub)
  | cons a W =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj y
    exact fourth_append (left _ _ _ r pub) (by simp) (by simp [r];omega) fit
end R5ZStableManyBT
