import R5ZHistLocalSibling
/-! 投影保留水平同胞序，补链首父永远晚于此前的任何同胞。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem lift_ranked (base : Sound A) (lt : w < A.length) (k : Last w l p J q H c R)
    (f : Finish A (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)))
    (tail : T = [] ∨ T = closeLevel (A.length+P.length) (l ++ [(p,K)]))
    (fr : PhysBT.below (w+1) (move w 1 l ++ (q,H)::c) = true)
    (old : Ranked (A.length+1) (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R))
    (s : Sealed A (forest (P ++ (l ++ [(p,K)])::T)))
    (n : Fit A.length (forest (P ++ (l ++ [(p,K)])::T))) :
    Ranked A.length (P ++ (l ++ [(p,K)])::T) := by
  induction P generalizing A with
  | nil =>
    rcases tail with rfl|rfl
    · rw [List.nil_append,ranked_cons];simp [Later,Ranked]
    exact ranked_min (fit_cons.mp n).1
  | cons a P ih =>
    obtain ⟨u,t⟩ := ranked_cons.mp old
    obtain ⟨o,_,y⟩ := seal_cons.mp s
    obtain ⟨v,r⟩ := fit_cons.mp n
    have step := remove_pre (B := [a]) (P := P) f
    have g : T = [] ∨ T = closeLevel ((A ++ [a]).length+P.length) (l ++ [(p,K)]) := by
      rw [show (A ++ [a]).length+P.length=A.length+(a::P).length by simp;omega];exact tail
    have ext : Sound (A ++ [a]) := by
      have e := column_sound base n.2 (here _ [] _ _)
      simpa using e
    refine ranked_cons.mpr ⟨project_later base lt o v.ear k step g fr u,?_⟩
    have z := ih ext (by simp;omega) step g (by simpa using t) y (by simpa using r)
    simpa using z

theorem project_ranked (base : Sound A) (lt : w < A.length) (v : Formed V)
    (old : Ranked (A.length+1) V.cols) (fr : ∀ c ∈ V.cols, PhysBT.below (w+1) c = true)
    (f : Closes A (project w V) G) (s : Sealed A G) (n : Fit A.length G) :
    Ranked A.length G.cols := by
  by_cases off : G = Tree.empty
  · rw [off];simp [Tree.empty,Tree.cols,Ranked]
  obtain ⟨P,l,p,J,q,H,c,R,rfl,k,u⟩ := last_origin v (.inr f) off
  obtain ⟨K,_,_,fin⟩ := finish_split u
  obtain ⟨T,rfl,tail⟩ := fin.split
  apply lift_ranked base lt k u tail _ old s n
  exact fr _ (List.mem_append.mpr (.inr List.mem_cons_self))

theorem write_ranked (h : Host A b) (w : Write A b t) (o : Current A b t.before)
    (n : Fit (A.length+1) t.new) (c : Check A b t)
    (sel : Selection A b t.fee t.kept t.read D) (ord : Ranked (A.length+1) D.cols) :
    Ranked (A.length+1) t.new.cols := by
  have m := ranked_drop (ranked_prefix ord sel.tree)
  rw [PhysBT.shift_cols,List.length_append,List.length_singleton,
    show A.length+1+(t.kept.length+1)=A.length+1+1+t.kept.length by omega] at m
  have f := w.read.formed o.fit.1
  have s := w.read.seal_projection h.sound w.key.1 w.key.2.1 w.key.2.2 o.closed o.fit.1 c.weak w.close
  have r := ranked_unmove (Nat.le_succ _) m
  have fr := high_below sel.run
  rw [PhysBT.shift_cols,List.forall_mem_map] at fr
  have good := project_ranked h.sound (by simp) f (by simpa using r)
    (fun a y => by rw [← below_move le_rfl t.kept.length];exact fr a y) w.close s (by simpa using n)
  simpa using good

end R5Z.HistLocal
