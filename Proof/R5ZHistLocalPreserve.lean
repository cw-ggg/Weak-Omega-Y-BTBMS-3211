import R5ZHistLocalPlain
/-! 读入件的附高形状沿末路递归、整列抄入、低段写回保持。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem last_inside (lt : w ≤ z) (u : Inside (z+1) (move w 1 l ++ (q,H)::c))
    (v : Attachment z K ∧ Nested (z+1) K) : Inside z (l ++ [(p,K)]) := by
  rintro ⟨m,F⟩ y
  rcases List.mem_append.mp y with e|e
  · have h := u (shiftVal w 1 m,shift w 1 F) (List.mem_append.mpr (.inl
      (by rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,e,rfl⟩)))
    exact ⟨(attach_move lt).mp h.1,(nested_move (lt.trans (Nat.le_succ z))).mp h.2⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp e)
  exact v

theorem project_nested (lt : w < A.length) (v : Formed V)
    (u : Nested (A.length+1) V) (cl : Closes A (project w V) G) : Nested A.length G := by
  induction v generalizing A G with
  | @node X ne ok ih =>
    by_cases empty : G = Tree.empty
    · rw [empty];exact nested_empty _
    obtain ⟨P,l,p,J,q,H,c,R,e,k,_⟩ := last_origin (.node ne ok) (.inr cl) empty
    rw [e,k.project] at cl
    rw [e] at u
    obtain ⟨K,inner,hor⟩ := finish_last cl
    obtain ⟨T,rfl,tail⟩ := Ended.split (.inr hor)
    let a := move w 1 l ++ (q,H)::c
    have r : a ∈ X := by rw [Tree.node.inj e];simp [a]
    have m : (q,H) ∈ a := by simp [a]
    have o := (nested_cons.mp (nested_append.mp u).2).1
    rw [List.length_map,show A.length+1+P.length = A.length+P.length+1 by omega] at o
    have old := o _ m
    have base : w < A.length+P.length := by omega
    have good : Attachment (A.length+P.length) K ∧ Nested (A.length+P.length+1) K := by
      by_cases off : K = Tree.empty
      · rw [off];exact ⟨attach_empty _,nested_empty _⟩
      have t0 : J ≠ Tree.empty := by
        rintro rfl;rcases inner with y|y
        · exact off y.2
        exact off (Protect.close_same y.2 .empty)
      have y := (last_nonempty k t0).2.1
      rcases inner with ⟨sk,rfl⟩|⟨n,g⟩
      · have eq := skipped base (ok _ r _ m) (by rw [y];exact sk)
          (fun f e t z => (by have := old.1.plain f _ t w z;omega))
        rw [y] at eq
        change H = shift w 1 K at eq
        change Attachment _ H ∧ Nested _ H at old
        rw [eq] at old
        exact ⟨(attach_move base.le).mp old.1,(nested_move (d := 1) (w := w) (by omega)).mp old.2⟩
      have len : (A ++ P ++ [l ++ [(p,K)]]).length = A.length+P.length+1 := by simp [Nat.add_assoc]
      rw [← y] at g
      refine ⟨⟨project_frame base.le (by rw [len];omega) (ok _ r _ m) old.1.frame (.inr g),?_⟩,?_⟩
      · intro h;exact (n (.inr (by rw [← y];exact close_single g h))).elim
      rw [← len]
      exact ih _ r _ m (by rw [len];omega) (by rw [len];exact old.2) g
    have line := last_inside (p := p) base.le o good
    rw [nested_append]
    refine ⟨(nested_move (w := w) (d := 1) lt.le).mp ?_,?_⟩
    · rw [Phys.shift_cols];exact (nested_append.mp u).1
    rcases tail with rfl|rfl
    · exact nested_cons.mpr ⟨line,nested_empty _⟩
    exact min_nested line

theorem read_nested (g : Draw x b s D P R V) (h : Nested (x+1) D) : Nested (x+1+1) V := by
  have e : D = forest (P ++ crown x b s P :: ((shift (x+1) P.length V).cols ++ bottom (x+1+P.length) s R)) :=
    cols_inj (by rw [g.layout,g.high,divide];rfl)
  rw [e] at h
  have k := (nested_append.mp (nested_cons.mp (nested_append.mp h).2).2).1
  rw [unpack,show x+1+P.length+1=x+1+1+P.length by omega] at k
  exact (nested_move (Nat.le_succ _)).mp k

theorem write_nested (k : Write A b t) (h : Nested (A.length+1) t.before)
    (form : Formed t.before) :
    Nested (A.length+1) t.new ∧ Nested (A.length+1) (t.result A.length) := by
  have y := read_nested k.read h
  rw [show A.length+1=(A ++ [b]).length by simp] at y
  have n := project_nested (by simp) (k.read.formed form) y k.close
  rw [List.length_append,List.length_singleton] at n
  refine ⟨n,?_⟩
  rw [Patch.result,nested_append,unpack,unpack,nested_move le_rfl]
  rw [← unpack t.before,k.tail,nested_append,unpack,nested_move le_rfl] at h
  exact ⟨n,h.2⟩

theorem read_framed (k : Write A b t) (h : Nested (A.length+1) t.before) :
    Framed (anchor A.length t+1) (area A.length t) := by
  rw [HistRun.anchor,area,show A.length+1+t.kept.length+1=A.length+1+1+t.kept.length by omega]
  exact ((nested_move (Nat.le_succ _)).mpr (read_nested k.read h)).frame

end R5Z.HistLocal
