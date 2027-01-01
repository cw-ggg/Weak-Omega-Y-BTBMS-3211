import R5ZHistRunTicket
/-! 封口之后逐槽传回早父、内件成形和非增性。无需在生成段检查这些条件。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x w z : ℕ} {A P R : Stack} {b : Column} {D H G V : Forest} {s : List Key} {t : Patch}

theorem fit_project (lt : w < A.length) (v : Formed V) (u : Weak w (A.length+1) V)
    (f : Fit (A.length+1) V) (cl : Closes A (project w V) G) (closed : Sealed A G) : Fit A.length G := by
  induction v generalizing A G with
  | @node X ne ok ih =>
    by_cases empty : G = Tree.empty
    · rw [empty];exact fit_empty _
    obtain ⟨P,l,p,J,q,H,c,R,e,k,_⟩ := last_origin (.node ne ok) (.inr cl) empty
    rw [e,k.project] at cl
    rw [e] at u f
    obtain ⟨K,inner,hor⟩ := final_split cl
    obtain ⟨T,rfl,tail⟩ := Ended.split (.inr hor)
    let a := move w 1 l ++ (q,H)::c
    have r : a ∈ X := by rw [Tree.node.inj e];simp [a]
    have m : (q,H) ∈ a := by simp [a]
    have o := (fit_cons.mp (fit_append.mp f).2).1
    rw [List.length_map,show A.length+1+P.length = (A ++ P).length+1 by simp;omega] at o
    have old := o.inner _ m
    have fresh := (seal_cons.mp (seal_drop closed)).1
    have finish : Finish (A ++ P ++ [l ++ [(p,K)]]) J K := inner.imp_left And.right
    have len : (A ++ P ++ [l ++ [(p,K)]]).length = (A ++ P).length+1 := by rw [List.length_append,List.length_singleton]
    have good : Fit ((A ++ P).length+1) K := by
      by_cases off : K = Tree.empty
      · rw [off];exact fit_empty _
      have t0 : J ≠ Tree.empty := by
        rintro rfl;rcases finish with y|y
        · exact off y
        exact off (Protect.close_same y .empty)
      have y := (last_nonempty k t0).2.1
      have sz : A.length+1+(P.map (move w 1)).length = (A ++ P).length+1 := by simp;omega
      rcases inner with ⟨sk,rfl⟩|g
      · have l0 := u _ _ _ (here _ _ _ _) _ _ m
        rw [sz] at l0
        rw [← List.length_append] at sk
        have eq := skipped (by simp;omega : w < (A ++ P).length) (ok _ r _ m) (by rw [y];exact sk) l0
        rw [y] at eq
        exact (fit_shift (d := 1) (w := w) (by simp;omega)).mp (by rw [← eq];exact old)
      have h := weak_inner (P := P.map (move w 1)) u m
      rw [sz,← len] at h
      rw [← len]
      exact ih _ r _ m (by rw [len];simp;omega) h (by rw [len];exact old) (by rw [y];exact g)
        (fresh (p,K) (by simp))
    have line := last_line (by simp;omega : w < (A ++ P).length) k o fresh finish good
    rw [fit_append]
    refine ⟨(fit_shift (w := w) (d := 1) lt.le).mp ?_,?_⟩
    · rw [Phys.shift_cols];exact (fit_append.mp f).1
    rw [List.length_append] at line
    rcases tail with rfl|rfl
    · exact fit_cons.mpr ⟨line,fit_empty _⟩
    exact min_fit line

theorem unpack (D : Forest) : forest D.cols = D := by cases D;rfl

theorem Draw.fit (d : Draw x b s D P R V) (h : Fit (x+1) D) : Fit (x+1+1) V := by
  have e : D = forest (P ++ crown x b s P :: ((shift (x+1) P.length V).cols ++ bottom (x+1+P.length) s R)) :=
    cols_inj (by rw [d.layout,d.high,divide];rfl)
  rw [e] at h
  have k := (fit_append.mp (fit_cons.mp (fit_append.mp h).2).2).1
  rw [unpack,show x+1+P.length+1=x+1+1+P.length by omega] at k
  exact (fit_shift (Nat.le_succ _)).mp k

theorem Write.fit (k : Write A b t) (h : Fit (A.length+1) t.before) (s0 : Sound (A ++ [b]))
    (old : Sealed (A ++ [b]) t.before) (weak : Weak A.length (receive A b t.fee).length t.read) :
    Fit (A.length+1) t.new := by
  have y := k.read.seal_projection s0 k.key.1 k.key.2.1 k.key.2.2 old h.1 weak k.close
  have v := k.read.fit h
  have eq : A.length+1 = (A ++ [b]).length := by simp
  rw [show (receive A b t.fee).length = (A ++ [b]).length+1 by simp [receive]] at weak
  rw [eq] at v ⊢
  exact fit_project (by simp) v.1 weak v k.close y

theorem Write.fit_result (k : Write A b t) (f : Fit (A.length+1) t.before) (n : Fit (A.length+1) t.new) :
    Fit (A.length+1) (t.result A.length) := by
  rw [Patch.result,fit_append,unpack,unpack,fit_shift le_rfl]
  rw [← unpack t.before,k.tail,fit_append,unpack,fit_shift le_rfl] at f
  exact ⟨n,f.2⟩

end R5Z.HistRun
