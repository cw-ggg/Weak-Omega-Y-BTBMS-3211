import R5ZSupportYGuard
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}

theorem val_num (h : x < len s) : num s.val x = s.val[x] := by
  rw [num,List.getElem?_eq_getElem h];rfl

theorem same_num (e : Same (code s) (code t) n) (l : n ≤ len s) (b : n ≤ len t) (y : i < n) :
    num s.val i = num t.val i := by
  have eq : Dynamics.take s n = Dynamics.take t n := code_injective (by
    rw [code_take,code_take];exact e.cuts (by rwa [code_n]) (by rwa [code_n]))
  rw [←num_take _ y,←num_take t.val y,show s.val.take n = t.val.take n from congrArg Subtype.val eq]

theorem num_short (e : Same (code s) (code t) x) (l : x < len s) (b : x < len t)
    (h : (code s).Short x (code t) x x) : num s.val x < num t.val x := by
  have z := short_lex (s:=Dynamics.take s (x+1)) (t:=Dynamics.take t (x+1)) (j:=x)
    (by change x < (s.val.take (x+1)).length;rw [List.length_take];unfold len at l;omega)
    (by change x < (t.val.take (x+1)).length;rw [List.length_take];unfold len at b;omega)
    (by rw [code_take,code_take];exact ((take_same _ _).restrict (Nat.le_succ _)).trans (e.trans ((take_same _ _).symm.restrict (Nat.le_succ _))))
    (by rw [code_take,code_take];exact (take_same _ _).symm.short (h.trans_dom ((take_same _ _).symm.match_col (Nat.lt_succ_self _) _).dom))
  have eq : Dynamics.take s x = Dynamics.take t x := code_injective (by
    rw [code_take,code_take];exact e.cuts (by rw [code_n];omega) (by rw [code_n];omega))
  change Earlier (s.val.take (x+1)) (t.val.take (x+1)) at z
  rw [List.take_succ_eq_append_getElem l,List.take_succ_eq_append_getElem b,
    show s.val.take x = t.val.take x from congrArg Subtype.val eq,append_iff] at z
  rw [val_num l,val_num b]
  rcases List.cons_lt_cons_iff.mp z with z|⟨_,z⟩
  · exact z
  exact (lt_irrefl _ z).elim

theorem repeat_at (h : Under (code s) p x) (l : p < x) (b : x < len s) :
    ∃ r : Expr, Same (code r) (code s) x ∧ len r = x+1 ∧ num r.val x = num s.val p ∧
      col (code r) x = col (code s) p := by
  let t := Dynamics.take s x
  have a : len t = x := List.length_take.trans (min_eq_left b.le)
  have e : Same (code t) (code s) x := by unfold t;rw [code_take];exact take_same _ _
  obtain ⟨r,k,y⟩ := under_copy (s:=t) (p:=p) (by rw [a];exact fun ⦃_⦄ z v => (h z v).change e v) (by omega)
  have u := code_front (s:=r) (t:=t) k (tail':=[]) (List.append_nil _).symm
  rw [show t.val.length = x from a] at u
  have g : len r = x+1 := by unfold len;rw [k,List.length_append,List.length_singleton];exact congrArg Nat.succ a
  refine ⟨_,u.trans e,g,?_,by rw [←a,y,e.colEq l]⟩
  rw [←same_num e a.ge b.le l,val_num (by omega : p < len t)]
  have w := List.take_left (l₁:=t.val) (l₂:=[t.val[p]'(by change p < len t;omega)])
  rw [←k,show t.val.length = x from a] at w
  exact R5Z.Thin.last_num g (by rw [w];exact k)

theorem num_cmp (e : Same (code s) (code t) x) (l : x < len s) (b : x < len t)
    (h : num s.val x < num t.val x) : (code s).Short x (code t) x x := by
  rcases e.tri with f|f|f
  · exact f
  · exact (h.ne (same_num (e.column f) l b (Nat.lt_succ_self _))).elim
  exact (h.asymm (num_short e.symm b l f)).elim

theorem larger (h : (code s).Touch p x) : num s.val p < num s.val x := by
  have l := h.lt
  have b : x < len s := h.bound.trans_eq (code_n _)
  obtain ⟨r,e,y,k,c⟩ := repeat_at (fun ⦃_⦄ a t => code_order s |>.interval h a t.le) l b
  rw [←k]
  apply num_short e (by omega) b
  unfold Short;rw [c]
  obtain ⟨g,z⟩ := h
  exact ⟨fun ⦃_ _⦄ _ u _ => ⟨_,_,lt u,l,z,fun w => lt_irrefl _ (lt w)⟩,
    fun t => lt_irrefl _ (lt ((t l).mpr z))⟩

theorem under_digits (l : p < x) (b : x < len s)
    (k : ∀ i, p < i → i ≤ x → num s.val p < num s.val i) : (code s).Touch p x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have z : Under (code s) p x := fun ⦃i⦄ a t => ih i t a (t.trans b) (fun j f y => k j f (y.trans t.le))
    obtain ⟨r,e,y,g,c⟩ := repeat_at z l b
    have f := num_cmp e (by omega) b (g.trans_lt (k x l le_rfl))
    unfold Short at f;rw [c] at f
    obtain ⟨i,_,_,t,u,f'⟩ := f.witness
    rcases lt_trichotomy i p with v|rfl|v
    · obtain ⟨j,_,d,w,o,g'⟩ := code_order s l v t u
      exact (g' ((f' _ d (w.trans l) _).mp o)).elim
    · exact touch t
    exact (z v (lt t)).trans (touch t)

theorem weak_peak (l : p < x) (b : x < len s)
    (k : ∀ i, p < i → i < x → num s.val p < num s.val i)
    (m : num s.val x = num s.val p + 1) (u : Thin s) (a : 0 < p) : (code s).Peak x G p := by
  have z := under_digits l b (by
    intro i a v;rcases v.eq_or_lt with rfl|v
    · omega
    exact k _ a v)
  have y : Under (code s) p x := fun ⦃_⦄ a t => (code_order s).interval z a t.le
  obtain ⟨r,e,w,g,c⟩ := repeat_at y l b
  let t := Dynamics.take s (x+1)
  have k' : Same (code t) (code s) (x+1) := by unfold t;rw [code_take];exact take_same _ _
  have w' : len t = x+1 := List.length_take.trans (min_eq_left b)
  obtain ⟨h,i,v⟩ := (split_last (code t) x).resolve_left (by
    obtain ⟨_,d⟩ := z;exact fun f => f ((k' (Nat.lt_succ_self _)).mpr d))
  obtain ⟨a',w'',eq,n,r'⟩ := Figure.Affine.reduce w' v
  have s' := (v.down_same.trans (k'.restrict (Nat.le_succ _))).trans e.symm
  rw [←eq] at s'
  have b' : a' = r := by
    apply code_injective
    apply Same.eq _ ((code_n _).trans w'') ((code_n _).trans w)
    have r'' := same_num k' w'.ge b (Nat.lt_succ_self _)
    rcases s'.tri with f|f|f
    · have := num_short s' (by omega) (by omega) f;omega
    · exact s'.column f
    have := num_short s'.symm (by omega) (by omega) f;omega
  obtain ⟨rfl,rfl⟩ := peak_at_parent v (code_order _) (p:=p)
    (fun ⦃_⦄ g w => (y g w).change k' (by omega)) l
    (Loc.of_bit ((k' (by omega : p < x+1)).mpr (u.link a (by rw [code_n];omega))))
    (by rw [←eq,b',c,k'.colEq (by omega : p < x+1)])
  exact v.transport (k' (Nat.lt_succ_self _))
end R5Z.Letter.SupportY
