import R5ZHistRunTotal
/-! 严格较高的下一次实际选段完全位于本次上取段。只在本次低段非空时检查其真实首列。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x y z i : ℕ} {A B P R T U : Stack} {a b c : Column} {D G V E F : Forest} {s Q : List Key}
    {t u : Patch}

theorem crown_high (lt : Q < s) (n : Noninc s) (er : Early x s) (b : Column) (P : Stack) :
    TestHigh x Q (x+1+P.length) (crown x b s P) := by
  right
  rw [charge_over,History.crown,head_relative (by omega) _ er,reply]
  have len : 0 < (bill x s).length := by
    simp [bill];exact List.length_pos_iff.mpr (fun e => List.not_lt_nil _ (e ▸ lt))
  refine ⟨(bill x s).length-1,fun j h => bill_at _ _ _ (by simpa [bill] using (show j < (bill x s).length by omega)),?_⟩
  rw [due,Nat.sub_add_cancel len,cutQuery,keys_append,← keys_length (bill x s),List.take_left,keys_bill,nu_of_noninc n]
  exact lt

theorem more_high (lt : Q < s) (e : Early x s) (n : Noninc s) (p : Scanned x s P)
    (g : Scanned (x+1+P.length) s U) : Scanned x Q (P ++ crown x b s P :: U) := by
  intro B c T k
  rcases locate k with ⟨W,d,_⟩|⟨rfl,rfl,_⟩|⟨W,rfl,r⟩
  · exact (p _ _ _ d).imp_right (lt.trans ·)
  · exact crown_high lt n e _ _
  have t := g _ _ _ r
  rw [show x+1+(P ++ [crown x b s P] ++ W).length=x+1+P.length+1+W.length by simp;omega]
  left
  rcases t with ⟨a,m,h⟩|u
  · exact ⟨_,m,by omega⟩
  exact ⟨_,((charge_over _).mp u).choose_spec.1 0 (Nat.zero_le _),by omega⟩

def Low (x : ℕ) (t : Patch) := ∀ c T, (t.result x).cols = t.new.cols ++ c :: T →
    ¬ TestHigh x t.fee (x+1+t.new.cols.length) c

theorem selection_previous (w : Write A b u) (f : u.before = t.result A.length) (lt : t.fee < u.fee)
    (stop : Low A.length t) : Selection A b u.fee u.kept u.read t.new := by
  have sel := w.read.selection
  have high := more_high (b := b) lt w.key.1 w.key.2.1 w.read.earlier sel.run
  refine ⟨sel.run,?_⟩
  rw [f] at sel
  have v := sel.tree
  rw [List.append_assoc,List.singleton_append] at v ⊢
  have r := v.trans (List.prefix_refl _)
  rcases List.prefix_or_prefix_of_prefix r (t.starts _) with h|h
  · exact h
  obtain ⟨T,k⟩ := h
  cases T with
  | nil => rw [List.append_nil] at k;rw [k]
  | cons c T =>
    obtain ⟨U,e⟩ := v
    refine (stop c (T ++ U) ?_ (high _ _ _ k.symm)).elim
    rw [← e,← k,List.append_assoc,List.cons_append]

theorem in_segment (h : P ++ V.cols <+: D.cols) (v : Place (z+P.length) V U c F) :
    ∃ G, Place z D (P ++ U) c G ∧ F ≤ G := by
  obtain ⟨T,t⟩ := h
  rw [← unpack D,← t]
  rw [← unpack V] at v
  rcases v.cases' with ⟨R,r,rfl⟩|⟨R,a,W,p,H,Y,r,m,f,rfl⟩
  · rw [r,← List.append_assoc P U,List.append_assoc,List.cons_append]
    refine ⟨_,here _ _ _ _,?_⟩
    rw [List.length_append,← Nat.add_assoc]
    exact body_prefix _ _ _
  rw [r,← List.append_assoc P R,List.append_assoc,List.cons_append,← List.append_assoc P,← List.append_assoc P]
  rw [show z+P.length+R.length=z+(P ++ R).length by simp [Nat.add_assoc]] at f
  exact ⟨F,inside _ m f,le_rfl⟩

theorem selected_place (sel : Selection A b s P V D) (v : Place (receive A b s).length V U c F) :
    ∃ H, Place (A ++ [b]).length D
      (P ++ [crown A.length b s P] ++ U.map (move (A.length+1) P.length)) (move (A.length+1) P.length c) H ∧
      shift (A.length+1) P.length F ≤ H := by
  apply in_segment sel.tree
  have t := place_space v P
  rw [show (installed A b s P).length = (A ++ [b]).length + (P ++ [crown A.length b s P]).length by
    simp [installed,Nat.add_assoc];omega] at t
  exact t

end R5Z.HistRun
