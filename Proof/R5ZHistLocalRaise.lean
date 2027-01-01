import R5ZHistLocalLedger
/-! 公用首段的上界向上一层传递。每个保留根都只使用自己原先的第一列。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem fees_grow (w d : ℕ) (Q : List Key) : Q ≤ fees w d Q := by
  apply pointwise
  intro i b g
  exact ⟨_,by rw [fees,List.getElem?_map,g];rfl,key_le_kappa_G6 _ _ _ _⟩

theorem front_mono (h : Front x V) (e : V ≤ G) (g : G.cols.head? = some a)
    (ear : Earlier (x+1) a) : Limit x (x+1) V (budget x a) := by
  cases m : V.cols.head? with
  | none =>
    have y : V = Tree.empty := cols_inj (List.head?_eq_none_iff.mp m)
    rw [y];exact limit_empty _ _ _
  | some b =>
    obtain ⟨c,y,k⟩ := first_le e m
    obtain rfl := Option.some.inj (y.symm.trans g)
    exact limit_mono (h _ m) (budget_mono ear k)

theorem project_front (le : w ≤ x) (pub : Public A x) (len : A.length=x+1) (f : Formed V)
    (old : Front (x+1) V) (cl : Finish A (project w V) G) (s : Sealed A G)
    (n : Fit (x+1) G) (back : x = w → ∀ a, G.cols.head? = some a → Limit w (x+1+1) V (budget x a)) :
    Front x G := by
  intro a m
  obtain ⟨U,rfl⟩ := first_of m
  have r := (fit_cons.mp n).1
  have u := funded_first pub len r.ord (seal_cons.mp s).1
  rw [← len]
  apply project_limit le (by omega) f u _ _ cl
  · rw [len,← budget_shift le]
    apply front_mono old ((project_le _ _ _).mp (cl.elim Eq.ge Closes.ext))
    · rw [PhysBT.shift_cols];rfl
    intro v h
    rw [move,mapCol_eq_map] at h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    have e := r.ear b hb
    change shiftVal w 1 b.1 < _
    rw [shiftVal];split <;> omega
  intro y
  rw [len];exact limit_mono (back y _ m) (fees_grow _ _ _)

theorem lift_ledger (g : Gap w 1 A B) (lt : w < A.length) (k : Last w l p J q H c R)
    (f : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)))
    (old : Ledger B (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R))
    (form : Formed (original w P l q H c R))
    (s : Sealed A (forest (P ++ (l ++ [(p,K)])::T)))
    (n : Fit A.length (forest (P ++ (l ++ [(p,K)])::T)))
    (endcap : Ledger (A ++ P) ((l ++ [(p,K)])::T)) :
    Ledger A (P ++ (l ++ [(p,K)])::T) := by
  induction P generalizing A B with
  | nil => simpa using endcap
  | cons a P ih =>
    have r := remove_pre (B := [a]) (P := P) f
    obtain ⟨u,t⟩ := ledger_cons.mp old
    have y := (seal_cons.mp s).2.2
    have v := (fit_cons.mp n).2
    have m : Formed (original w P l q H c R) :=
      Protect.shorter_formed form (fun _ h => List.mem_cons_of_mem _ h)
    refine ledger_cons.mpr ⟨?_,ih (g.append [a]) (by simp;omega) r t m y (by simpa using v)
      (by simpa using endcap)⟩
    intro pub
    have pub' : Public (B ++ [move w 1 a]) B.length := by
      simpa [Active] using (g.active [] a).mp (by simpa [Active] using pub)
    have v0 := u pub'
    rw [g.len] at v0
    refine project_front lt.le pub (by simp) m v0 ?_ y v (fun h => (lt.ne' h).elim)
    rw [k.project];exact r

theorem project_ledger (g : Gap w 1 A B) (lt : w < A.length) (v : Formed V)
    (old : Ledger B V.cols) (f : Closes A (project w V) G) (s : Sealed A G) (n : Fit A.length G) :
    Ledger A G.cols := by
  by_cases off : G = Tree.empty
  · rw [off];simp [Tree.empty,Tree.cols,Ledger]
  obtain ⟨P,l,p,J,q,H,c,R,rfl,k,u⟩ := last_origin v (.inr f) off
  obtain ⟨K,_,_,fin⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := fin.split
  apply lift_ledger g lt k u old v s n
  rcases tail with rfl|rfl
  · rw [ledger_cons];simp [Ledger,Front,forest,Tree.cols]
  have y := (fit_cons.mp (fit_append.mp n).2).1
  rw [← List.length_append] at y ⊢
  exact min_ledger y

end R5Z.HistLocal
