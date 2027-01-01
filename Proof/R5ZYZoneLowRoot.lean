import R5ZYZoneLoss
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem low_predict (h : Strong t) (f : Flat (code t) L) (b : 1+L < len t)
    (e : num t.val (1+L) = m+1) (p : 0 < m) (z : (code t).Over 1 L i) :
    (t.val.drop 2).map (· + (m-1)) ≤ t.val.drop (1+L+1) := by
  obtain ⟨r,q⟩ := prediction (code_order _) z.width (by rw [code_n];exact b) (R5Z.Thin.over_return z)
  have k := q.slide
  have w := q.width;rw [code_n,code_n] at w
  have u := q.pre
  have a : Dynamics.take t (1+L+1) = Dynamics.take r (1+L+1) := code_injective (by
    rw [code_take,code_take];exact u.symm.cuts (by rw [code_n];omega) (by rw [code_n];omega))
  apply le_trans _ (drop_le (congrArg Subtype.val a).symm (q.fails.mp ⟨_,z⟩).le)
  apply le_of_eq;apply Eq.symm
  have w' : r.val.length = t.val.length+L := w
  apply List.ext_getElem (by rw [List.length_map,List.length_drop,List.length_drop];omega)
  intro j u' v
  rw [List.length_map,List.length_drop] at v
  have x : 2+j < len t := by unfold len;omega
  have x' : 2+j+L < len r := by omega
  have e' := same_num u (by omega) b (Nat.lt_succ_self _)
  have l := flat_digit k h (fun ⦃_ _⦄ a => f ((u (Nat.lt_succ_self _)).mp a)) (by omega)
    (by rw [code_n];exact x) x x'
  rw [List.getElem_drop,List.getElem_map,List.getElem_drop,←val_num (by omega),←val_num x,
    show 1+L+1+j = 2+j+L by omega]
  omega

theorem take_eq_self {f : ℕ → Bool} (h : ∀ i ∈ w, f i = true) : w.takeWhile f = w := by
  simpa using List.takeWhile_append_of_pos (l₁:=w) (l₂:=[]) h

theorem low_safe (h : Strong t) (f : Flat (code t) L) (b : 1+L < len t)
    (e : num t.val (1+L) = m+1) (p : 0 < m) (l₀ : t.val.drop (1+L+1) = l)
    (g : material (m,l.takeWhile (· > m)) < t.val) : ∀ i, ¬(code t).Over 1 L i := by
  intro i z
  have k := low_predict h f b e p z
  obtain ⟨v,y,a⟩ := high_base (.inr h)
  rw [l₀,y] at k
  change v.map (· + (m-1)) ≤ l at k
  have r := take_mono k (fun j => decide (m < j)) (by simp only [decide_eq_true_eq];exact fun _ _ x y => x.trans_le y)
  rw [take_eq_self (by
    intro j u;obtain ⟨x,q,rfl⟩ := List.mem_map.mp u;have := a _ q;exact decide_eq_true (by omega))] at r
  have u : (unbias m (l.takeWhile (· > m))).map (· + (m-1)) = l.takeWhile (· > m) := by
    rw [unbias,List.map_map]
    exact (List.map_congr_left (g:=id) (by
      intro j u;have : j > m := of_decide_eq_true (while_mem u);dsimp;omega)).trans (List.map_id _)
  have k' : v ≤ unbias m (l.takeWhile (· > m)) := by
    apply le_of_not_gt;intro b;have y := (R5Z.Thin.lex_shift (m-1) _ _).mpr b;rw [u] at y;exact r.not_gt y
  have h' := take_mono k' (fun j => decide (4 ≤ j)) (by simp only [decide_eq_true_eq];exact fun _ _ x y => x.trans y)
  rw [take_eq_self (by simpa using a : ∀ i ∈ v, decide (4 ≤ i) = true)] at h'
  rw [y] at g
  exact g.not_ge (List.cons_le_cons _ (List.cons_le_cons _ h'))

theorem clear_body (y : Clear t j) (u : t.val = z ++ (m+1) :: l) (e : j = z.length) :
    Clear t (j+1+(l.takeWhile (· > m)).length) := by
  let v := l.takeWhile (· > m)
  let b := l.dropWhile (· > m)
  let c := z ++ (m+1) :: v
  have n : c.length = j+1+v.length := by simp only [c,List.length_append,List.length_cons];omega
  have r : t.val = c ++ b := by rw [u];simp [c,b,v]
  rw [←n]
  intro i x k a f g
  rcases lt_or_ge i j with l'|l'
  · exact y k l' (by omega) g
  have bound := g.lt;have h := g;obtain ⟨_,q⟩ := h;have p := Table.bound q;rw [code_n,len,r,List.length_append] at p
  have d : m < num t.val i := by
    have h : i < len t := by rw [len,r,List.length_append];omega
    rw [val_num h];have f : t.val[i] ∈ c.drop j := by
      rw [List.mem_drop_iff_getElem];refine ⟨i-j,by omega,?_⟩
      simp only [Nat.add_sub_of_le l'];simp [r,List.getElem_append_left a]
    rw [e,show c = z ++ (m+1) :: v from rfl,List.drop_left] at f
    rcases List.mem_cons.mp f with y|y
    · omega
    exact of_decide_eq_true (while_mem y)
  have low : num t.val c.length ≤ m := by
    have h := List.head?_dropWhile_not (fun x => decide (x > m)) l
    generalize hb : List.dropWhile (fun x => decide (x > m)) l = b₀ at h
    change b = b₀ at hb;subst b₀
    cases r' : b with
    | nil => rw [r'] at p;simp at p;omega
    | cons x l => rw [r'] at r h;rw [at_append r];simpa using h
  exact (no_touch _ a f (low.trans d.le) g).elim

end R5ZYZone
