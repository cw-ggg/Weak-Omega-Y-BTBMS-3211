import R5TriStartTiles

namespace R5TriStart
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.Tiles YNext YNext.Band

/-- The actual last staircase after the last group of K rows is removed. -/
structure StartRows (K : ℕ) (X : Diagram) (f g : ℕ → ℕ) : Prop where
  valid : Path D X
  base : BaseRows K X f
  front : Track X f 16
  side : Track X g 15
  joint : f 16 = g 0
  tail : g 15 = X.length
  thin : (line X (f 15)).count ≤ 2
  blue : (line X (g 0)).count ≤ 2
  faces : ∀ i, 0 < i → i ≤ 15 → Vertical X f g i

namespace Tiles
noncomputable section
variable {d i n j : ℕ}

theorem twig (x y z : ℕ) (h : i<d) :
    (twigs x y z d)[i]? = some (quad x y z (z+1+i)) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [twigs]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
    · rw [List.getElem?_append_right (by rw [twigs_len]),twigs_len,Nat.sub_self];rfl
    rw [List.getElem?_append_left (by rw [twigs_len];exact l),ih l]

theorem base_thin (d : ℕ) (l : i<n) : (line (floor d n) (b d i)).count ≤ 2 := by
  have s : floor d i <+: floor d n :=
    (prefix_next d i).trans ((earlier d (show i+1≤n from l)).trans (prefix_floor d n))
  have e := (side d i).edge 0 (by omega)
  change Qedge (floor d i) (a d i) (b d i) at e
  rw [lineInitial s e.bound (Nat.zero_lt_of_lt e.lt)]
  have u : line (floor d i) (b d i) = _ := record (d:=d) (n:=i) (i:=0) (Nat.zero_le _)
  rw [u,(data d i).count (Nat.zero_le _)]
  exact le_rfl

theorem firstLine (d : ℕ) (l : i<n) :
    line (floor d n) (a d (i+1)) = three (a d i) (b d i) (a d (i+1)) := by
  have s := (earlier d (show i+1≤n from l)).trans (prefix_floor d n)
  rw [lineInitial s (road d (i+1)).ends.2 (Nat.zero_lt_of_lt (road d (i+1)).ends.1),step]
  have e := lineApp (floor d i) (three (a d i) (b d i) (a d (i+1)) ::
    twigs (a d i) (b d i) (a d (i+1)) d) rfl 0
  rw [Nat.add_zero,floor_len] at e
  exact e

theorem branch (l : i<n) (h : j<d) :
    line (floor d n) (a d (i+1)+(j+1)) =
    quad (a d i) (b d i) (a d (i+1)) (a d (i+1)+(j+1)) := by
  have s := (earlier d (show i+1≤n from l)).trans (prefix_floor d n)
  have bound := after d i
  unfold b at bound
  rw [lineInitial s (by omega) (by omega),step]
  have e := lineApp (floor d i) (three (a d i) (b d i) (a d (i+1)) ::
    twigs (a d i) (b d i) (a d (i+1)) d) rfl (j+1)
  rw [floor_len,List.getElem?_cons_succ,twig _ _ _ h,Option.getD_some,
    show a d (i+1)+1+j=a d (i+1)+(j+1) by omega] at e
  exact e

theorem base (d : ℕ) : BaseRows (d+1) (floor d 7) (left d 7) := by
  have s : root2 <+: floor d 7 := (earlier d (Nat.zero_le 7)).trans (prefix_floor d 7)
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · intro i h
    cases i with
    | zero =>
      change (line (floor d 7) 1).count ≤ 2
      rw [lineInitial s (by decide) (by decide)];decide
    | succ i =>
      rw [show 2*(i+1)+1=2*i+3 by omega,odd (by omega)]
      exact base_thin _ (by omega)
  · rw [show 2=2*0+2 by rfl,even (by decide),a,lineInitial s (by decide) (by decide)];decide
  · intro i l
    rw [show 2*i+4=2*(i+1)+2 by omega,even (by omega),even (by omega),odd (by omega)]
    exact firstLine _ (by omega)
  · intro i l
    rw [show 2*i+4=2*(i+1)+2 by omega,show 2*i+5=2*(i+1)+3 by omega,
      even (by omega),odd (by omega),after];omega
  intro i l t p q
  rw [show 2*i+4=2*(i+1)+2 by omega,even (by omega),even (by omega),odd (by omega)]
  cases t with
  | zero => omega
  | succ j => exact branch (by omega) (by omega)

theorem cut (d : ℕ) : floor d 7 <+: op (F (d+1)) 8 := by
  rw [←raw]; exact prefix_next d 7

theorem beginRows (d : ℕ) : StartRows (d+1) (floor d 7) (left d 7) (right d 7) := by
  have v := F_path (d+1)
  have z := v.next 8 ((sound030.ofPath v).always _)
  refine ⟨z.trans (Path.ofPrefix (cut d)),base d,(front d 7).extend (prefix_floor d 7),
    side d 7,top d 7,terminal d 7,?_,?_,?_⟩
  · rw [show 15=2*6+3 by rfl,odd (by decide)]
    exact base_thin d (by decide)
  · rw [right,firstLine d (show 6<7 by decide)]
    exact le_rfl
  intro i p q
  cases i with
  | zero => omega
  | succ i => exact vertical d (by omega)

theorem read (K : ℕ) (p : 0 < K) :
    ∃ X f g, Path (op (F K) 8) X ∧ StartRows K X f g := by
  cases K with
  | zero => omega
  | succ d => exact ⟨_,_,_,Path.ofPrefix (cut d),beginRows d⟩

#print axioms read
end
end Tiles
end R5TriStart
