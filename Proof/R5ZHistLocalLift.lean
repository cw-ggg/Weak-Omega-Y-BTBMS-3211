import R5ZHistLocalMinimum
/-! 所有留下的水平根同时取得严格早于首欠的同出口比较。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem lift_margins (g : Gap w 1 A B) (base : Sound A) (k : Last w l p J q H c R)
    (f : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)))
    (old : Margins B (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R))
    (form : Formed (original w P l q H c R))
    (s : Sealed A (forest (P ++ (l ++ [(p,K)])::T)))
    (n : Fit A.length (forest (P ++ (l ++ [(p,K)])::T)))
    (paid : Paid [] A.length (forest (P ++ (l ++ [(p,K)])::T)))
    (cost : Ledger A (P ++ (l ++ [(p,K)])::T))
    (tail : T = [] ∨ T = closeLevel (A.length+P.length) (l ++ [(p,K)])) :
    Margins A (P ++ (l ++ [(p,K)])::T) := by
  induction P generalizing A B with
  | nil =>
    rcases tail with rfl|rfl
    · rw [List.nil_append,margins_cons]
      exact ⟨fun _ _ _ _ _ v => (empty_no_place v).elim,by simp [Margins]⟩
    exact minimum_margins base n paid
  | cons a P ih =>
    have r := remove_pre (B := [a]) (P := P) f
    obtain ⟨u,t⟩ := margins_cons.mp old
    obtain ⟨sl,_,y⟩ := seal_cons.mp s
    obtain ⟨o,v⟩ := fit_cons.mp n
    obtain ⟨l0,l1⟩ := ledger_cons.mp cost
    have m : Formed (original w P l q H c R) :=
      Protect.shorter_formed form (fun _ h => List.mem_cons_of_mem _ h)
    have sound := sound_head base (fit_cons.mpr ⟨o,v⟩)
    have z := (paid_cons.mp paid).2
    have eq : (A ++ [a]).length+P.length=A.length+(a::P).length := by simp;omega
    refine margins_cons.mpr ⟨?_,ih (g.append [a]) sound r t m y (by simpa using v) (by simpa using z) l1
      (by rw [eq];exact tail)⟩
    intro pub
    have pub' : Public (B ++ [move w 1 a]) B.length := by
      simpa [Active] using (g.active [] a).mp (by simpa [Active] using pub)
    refine project_margin (V := original w P l q H c R) g (u pub') m ?_ (paid_limits (by simpa using z)) ⟨sound,o.ord,pub,sl⟩ s
      (l0 pub) (by simpa using v.2)
    rw [k.project];exact r

theorem project_margins (g : Gap w 1 A B) (base : Sound A) (v : Formed V)
    (old : Margins B V.cols) (f : Closes A (project w V) G) (s : Sealed A G) (n : Fit A.length G)
    (paid : Paid [] A.length G) (cost : Ledger A G.cols) : Margins A G.cols := by
  by_cases off : G = Tree.empty
  · rw [off];simp [Tree.empty,Tree.cols,Margins]
  obtain ⟨P,l,p,J,q,H,c,R,rfl,k,u⟩ := last_origin v (.inr f) off
  obtain ⟨K,_,_,fin⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := fin.split
  exact lift_margins g base k u old v s n paid cost tail

theorem write_margins (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (n : Fit (A.length+1) t.new) (c : Check A b t)
    (sel : Selection A b t.fee t.kept t.read D) (old : Margins (A ++ [b]) D.cols)
    (ch : Limits (A.length+1) t.new) (st : Store A b t.new) :
    Margin (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read ∧ Margins (A ++ [b]) t.new.cols := by
  obtain ⟨r,l⟩ := margins_cons.mp (read_margins h sel w.key.1 old)
  have f := w.read.formed o.fit.1
  have s := w.read.seal_projection h.sound w.key.1 w.key.2.1 w.key.2.2 o.closed o.fit.1 c.weak w.close
  have g := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have d := r (crown_public h w.key.1 w.key.2.1 w.key.2.2)
  rw [unpack] at d
  exact ⟨d,project_margins ⟨g.size.le,g.len,g.active⟩ h.sound f l w.close s (by simpa using n)
    (pay_iff.mpr (by simpa using ch)) st.later⟩

theorem all_margins (h : Host A b) (p : Physical A b D L) (e : execute A b D = some L)
    (old : Margins (A ++ [b]) D.cols) : ∀ t ∈ L,
    Margin (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read ∧ Margins (A ++ [b]) t.new.cols := by
  have ord := List.isChain_iff_getElem.mp (ordered_writes (menu_order _ _) e)
  intro t m
  obtain ⟨i,k,rfl⟩ := List.mem_iff_getElem.mp m
  induction i with
  | zero =>
    obtain ⟨w,o,n,_⟩ := p.finished.trace.each _ m
    have d : L[0].before = D := by
      cases L with
      | nil => contradiction
      | cons a L => exact first e
    have z := w.read.selection
    rw [d] at z
    exact write_margins h w o n (p.each _ m).1 z old (p.finished.limits _ m) (p.each _ m).2.1
  | succ i ih =>
    have a := Nat.lt_of_succ_lt k
    have b := List.getElem_mem a
    obtain ⟨w,o,n,_⟩ := p.finished.trace.each _ m
    have z := ord i k
    exact write_margins h w o n (p.each _ m).1 (selection_previous w z.1 z.2 (p.each _ b).2.2.2.1)
      (ih a b).2 (p.finished.limits _ m) (p.each _ m).2.1

end R5Z.HistLocal
