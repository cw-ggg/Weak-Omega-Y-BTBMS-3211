import R5ZHistEntryFace
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o : ColAddr}

theorem pastRoot (st : StackAt E o A) (get : E.colAt o = some b)
    (h : Host A b) (fit : Fit (A.length+1) (Phys.body E o)) (e : (Phys.body E o).cols = B ++ T) :
    ∃ r S l U, A ++ [b] ++ B = S ++ [l] ∧ StackAt E r S ∧ E.colAt r = some l ∧
      (r = o ∨ r.resolve 0 A.length = some o) ∧ Earlier S.length l ∧ Noninc (tokens (priceRow S.length l)) ∧
      Phys.body E r = PhysBT.body S.length (T ++ U) := by
  obtain ⟨W,w⟩ := show (Phys.body E o).cols <+: follow E o from List.takeWhile_prefix _
  rw [e,List.append_assoc] at w
  rcases List.eq_nil_or_concat B with rfl|⟨P,c,rfl⟩
  · refine ⟨o,A,b,W,by simp,st,get,.inl rfl,h.ear,h.sorted,?_⟩
    rw [List.nil_append] at w
    have y : stays A.length = PhysBT.below A.length := by
      funext a;cases a with
      | nil => rfl
      | cons a W => cases a;rfl
    rw [w,Phys.body,segment,← st.len,y];rfl
  rw [List.concat_eq_append,List.append_assoc,List.singleton_append] at w e
  obtain ⟨r,atR,col,loc,body⟩ := follow_place st get w.symm
  have ord := row_at fit.2 e
  rw [show A.length+1+P.length=(A ++ [b] ++ P).length by simp;omega] at ord
  rw [← List.length_append] at body
  exact ⟨r,_,c,W,by simp only [List.concat_eq_append,List.append_assoc],atR,col,.inr loc,ord.1,ord.2,body⟩

theorem moreEarly (er : Early w s) (base : w ≤ x) : Early x s := by
  intro v m
  obtain ⟨F,rfl⟩ := er _ m
  exact ⟨_,(key_remount base F).symm⟩

/-- 只在原地址及仍能回指它的公用根查两项。 -/
def Surface (E : Forest) (o : ColAddr) (s : List Key) : Prop :=
  ∀ r S l, StackAt E r S → E.colAt r = some l → (r = o ∨ r.resolve 0 (o.num 0) = some o) →
    Public (S ++ [l]) S.length → KeyOK S.length s →
    FirstPure S.length l (Phys.body E r) s ∧ GuardedAt (S ++ [l]) S.length l (Phys.body E r) s

theorem actualExact (st : StackAt E o A) (get : E.colAt o = some b)
    (h : Host A b) (fit : Fit (A.length+1) (Phys.body E o)) (k : KeyOK A.length s)
    (u : Surface E o s) : Exact (A ++ [b]) (Phys.body E o) s := by
  intro B x P c R len eq pub link sc bill _ _ _ _ _ _
  obtain ⟨r,S,l,U,y,t,a,loc,ear,ord,body⟩ := pastRoot st get h fit eq
  have pos : A.length+1+B.length=x+1 := by simpa only [List.length_append,List.length_singleton] using len
  rw [y,List.length_append,List.length_singleton] at len
  obtain rfl : x=S.length := by omega
  rw [y] at pub link ⊢
  rw [st.len] at loc
  have v : KeyOK S.length s := ⟨k.1,k.2.1,moreEarly k.2.2 (by omega)⟩
  obtain ⟨pure,guard⟩ := u _ _ _ t a loc pub v
  rw [← HistRun.unpack (Phys.body E o),eq] at fit
  have f := (fit_append.mp fit).2
  rw [pos] at f
  have lay : (Phys.body E r).cols = P ++ c :: (PhysBT.body S.length (R ++ U)).cols := by
    rw [body,List.append_assoc,List.cons_append,PhysBT.body,Tree.cols,List.takeWhile_append_of_pos (high_below sc),
      List.takeWhile_cons,if_pos (payBelow (bill.pays k.2.1))];rfl
  refine fromFace lay link ear ord v sc ?_ f pure guard
  simp only [PhysBT.body,Tree.cols,List.takeWhile_append]
  split
  · exact (List.takeWhile_prefix _).trans (List.prefix_append _ _)
  exact List.prefix_refl _

theorem surfaceTotal (path : InL E) (st : StackAt E o A) (get : E.colAt o = some b)
    (start : Start A b (Phys.body E o)) (en : Entrance A b (Phys.body E o))
    (rank : Ranked (A.length+1) (Phys.body E o).cols)
    (u : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    ∃ L, execute A b (Phys.body E o) = some L ∧ Finished A b (Phys.body E o) L :=
  exactTotal start en rank (path_order path st get)
    (fun _ m => actualExact st get start.host start.entry.fit (menu_ok m) (u _ m))
end R5Z.HistEntry
