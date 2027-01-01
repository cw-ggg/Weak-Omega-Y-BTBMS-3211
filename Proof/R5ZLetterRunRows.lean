import R5ZLetterRunRead

/-! `capY` 的初值和逐行搬移。`G`、`second` 分别对应 L、B。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.LetterRun
open OmegaY.Normalization Scale Table Machine R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Z.Letter R5Z.StrongRun

variable {A B : Table} {R S : Sheet} {j x : ℕ} {s t : Expr}

def clip : Option Addr → Option Addr
  | none => some G
  | some k => if second ≤ k then some second else some G

def capRow (c : Line) : Line :=
  some G :: clip (c.tail.headD none) :: c.tail.map (Option.map (Addr.map (push 1 1)))

def capTable (a : Grid) : Grid :=
  [] :: [some G] :: [some G,some second] :: (a.drop 2).map capRow

theorem clip_eq (a : Option Addr) : clip a = inserted 1 a := by
  cases a <;> simp [inserted,clip]

theorem capRow_eq (c : Cells A B 1 x) (u : Records A R) (v : Records B S)
    (m : A.n = x+1) (n : B.n = x+1+1) (l : 1 < j) (b : j ≤ x) :
    capRow (row R j) = row S (j+1) := by
  have p := u.shows (j:=j) (by rw [m];omega)
  have q := v.shows (j:=j+1) (by rw [n];omega)
  have zero := strength_of_slot q (c.early l b Nat.one_pos)
  have one := strength_of_slot q (c.middle l b (strength_slot p 1))
  have head : (row R j).tail.headD none = strength (R.cols j) 1 := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [row,List.range_succ_eq_map,List.range_succ_eq_map]
    rfl
  rw [capRow,head,clip_eq,←one]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  simp only [row,List.range_succ_eq_map,List.map_cons,List.tail_cons,List.map_map,
    zero]
  congr 2
  apply List.map_congr_left
  intro i h
  exact (strength_of_slot q (c.late l b (Nat.succ_pos i)
    (Nat.succ_lt_succ (List.mem_range.mp h)) (strength_slot p (i+1)))).symm

theorem capTable_eq (c : Cells A B 1 x) (u : Records A R) (v : Records B S)
    (m : A.n = x+1) (n : B.n = x+1+1) (l : 1 < x)
    (a : Slot B 0 1 (some G)) (b : Slot B 0 2 (some G)) (d : Slot B 1 2 (some second)) :
    capTable (rows R) = rows S := by
  have p := v.shows (j:=1) (by rw [n];omega)
  have q := v.shows (j:=2) (by rw [n];omega)
  have first : row S 1 = [some G] := congrArg (fun h => [h]) (strength_of_slot p a)
  have next : row S 2 = [some G,some second] :=
    congrArg₂ (fun h k => [h,k]) (strength_of_slot q b) (strength_of_slot q d)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  rw [capTable,rows,rows,u.len,v.len,m,n]
  simp only [List.range_succ_eq_map,List.map_cons,List.map_map,List.drop_succ_cons,List.drop_zero,
    first,next]
  change [] :: [some G] :: [some G,some second] :: _ = [] :: [some G] :: [some G,some second] :: _
  congr 3
  apply List.map_congr_left
  intro i h
  exact capRow_eq c u v m n (by omega : 1 < i+1+1) (Nat.succ_le_succ (List.mem_range.mp h))

theorem cap_predecessors (h : AllHigh s) (z : RowSplit (code s) (code t) 1 second x) :
    ∃ (m n : ℕ) (r v : Expr),
      s.val = s.val.take x ++ [m+2] ∧ r.val = s.val.take x ++ [m+1] ∧
      capTable (rows (quickInput r)) = rows (quickInput v) ∧
      v.val = t.val.take (x+1) ++ [n+1] ∧ t.val = t.val.take (x+1) ++ [n+2] := by
  obtain ⟨_,_,_,_,p,q,c⟩ := z.lower
  obtain ⟨r,m,b,y,f⟩ := R5Global.last_peak ((code_n _).symm.trans z.left) p
  obtain ⟨v,n,d,w,e⟩ := R5Global.last_peak ((code_n _).symm.trans z.width) q
  refine ⟨m,n,r,v,f,y,?_,w,e⟩
  have u := quickInput_ok r
  have g := quickInput_ok v
  rw [←b] at u
  rw [←d] at g
  have l := z.cut
  have a : Slot (code t) 0 1 (some G) := by
    have eq := z.same.trans h.pre
    exact ⟨(eq (by decide : 1 < 2)).mpr (base_peak 0).bit,
      fun _ r => ((base_peak 0).high ((eq (by decide : 1 < 2)).mp r)).1⟩
  refine capTable_eq c u g p.down_n q.down_n l ⟨?_,?_⟩ ⟨?_,?_⟩ ⟨?_,?_⟩
  · exact (q.down_same (by omega : 1 < x+1)).mpr a.1
  · exact fun k r => a.2 k ((q.down_same (by omega : 1 < x+1)).mp r)
  · exact (q.down_same (by omega : 2 < x+1)).mpr ((z.early Nat.one_pos).mpr a.1)
  · exact fun k r => a.2 k ((z.early Nat.one_pos).mp ((q.down_same (by omega : 2 < x+1)).mp r))
  · exact (q.down_same (by omega : 2 < x+1)).mpr z.init.1
  exact fun k r => z.init.2 k ((q.down_same (by omega : 2 < x+1)).mp r)

end R5Z.LetterRun
