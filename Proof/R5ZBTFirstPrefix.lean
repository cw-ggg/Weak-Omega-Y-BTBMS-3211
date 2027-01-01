import R5ZBTFirstRoot
set_option maxHeartbeats 1700000
namespace R5ZBTFirst
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {r p q i j k n : ℕ} {F G E T B d : Forest} {a b : Column} {c o : ColAddr}
  {cs ds : List Column} {x y : Cut}

/-! 紧凑前缀中有后文的每一次付款也是原字母的付款。 -/
theorem prefix_col (h : (safePrefix F n).cols = cs ++ a::ds) :
    ∃ b es k, F.cols = cs ++ b::es ∧ a = (spCol k b).1 ∧ 1 ≤ k ∧
      (ds ≠ [] → a = b) ∧ Tree.node ds ≤ Tree.node es := by
  obtain ⟨ts⟩ := F
  change (spCols n ts).1 = cs ++ a::ds at h
  induction cs generalizing ts n with
  | nil =>
    cases ts with
    | nil => contradiction
    | cons b ts =>
      rw [spCols] at h;split at h
      · contradiction
      next z =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        refine ⟨b,ts,n,rfl,rfl,by omega,?_,safePrefix_le (.node ts) _⟩
        intro g;exact spx_spCol_full_of z (by intro y;rw [y,spx_spCols_zero] at g;contradiction)
  | cons c cs ih =>
    cases ts with
    | nil => contradiction
    | cons b ts =>
      rw [spCols] at h;split at h
      · contradiction
      next z =>
        obtain ⟨rfl,t⟩ := List.cons.inj h
        have eq := spx_spCol_full_of (col:=b) z (by
          intro y;rw [y,spx_spCols_zero] at t;simp at t)
        obtain ⟨u,es,k,v,w⟩ := ih _ t
        exact ⟨u,es,k,by rw [eq];exact congrArg (b :: ·) v,w⟩

theorem prefix_slot {t : Column} (l : 1 ≤ k) (h : (spCol k b).1 = a ++ (p,F)::t) :
    ∃ G u n, b = a ++ (p,G)::u ∧ F = safePrefix G n := by
  have e : (spCol k b).1[a.length]? = some (p,F) := by simp [h]
  have z := spx_spCol_prefix (List.getElem?_eq_some_iff.mp e).1
  rw [h,List.take_left] at z
  obtain ⟨G,n,u,f,_⟩ := spx_spCol_get l e
  obtain ⟨v,hv⟩ := List.getElem?_eq_some_iff.mp u
  refine ⟨G,b.drop (a.length+1),n,?_,f⟩
  conv_lhs => rw [← List.take_append_drop a.length b,List.drop_eq_getElem_cons v,hv,← z]

theorem prefix_visit {m : Mark} (h : m ∈ visits i (safePrefix F n)) :
    ∃ a ∈ visits i F, m.before = a.before ∧ m.current = a.current ∧ m.rest ≤ a.rest := by
  induction i generalizing m F n with
  | zero => contradiction
  | succ i ih =>
    obtain ⟨cs,b,ds,e,v⟩ := visit_iff.mp h
    obtain ⟨c,es,k,t,l,y,f,g⟩ := prefix_col e
    rcases v with ⟨a,p,G,u,m,q,w,rfl⟩|⟨z,rfl⟩
    · rw [l] at q
      obtain ⟨H,d,j,z,rfl⟩ := prefix_slot y q
      obtain ⟨a',s,w,b,h⟩ := ih w
      exact ⟨a'.extend (cs.map R5ZSupportBT.whole ++ [active a p]),visit_iff.mpr ⟨_,_,_,t,.inl ⟨_,_,_,_,_,z,s,rfl⟩⟩,
        by rw [Mark.extend,Mark.extend,w],b,h⟩
    have n : es ≠ [] := by intro x;subst es;exact z (Tree.node.inj (spx_le_empty g))
    exact ⟨_,visit_iff.mpr ⟨_,_,_,t,.inr ⟨n,rfl⟩⟩,rfl,f z,g⟩

theorem best_prefix (F : Forest) (n : ℕ) : best (safePrefix F n) ≤ best F := by
  apply best_le.mpr
  refine ⟨(best_le.mp (le_refl (best F))).1,?_⟩
  intro m g p
  obtain ⟨a,t,k,v,l⟩ := prefix_visit g
  rw [Mark.pays,k,v] at p
  apply le_trans _ (best_ge (fuel_enough (Nat.lt_succ_self _) t) p)
  rw [Mark.value,Mark.value,k,material,material,rooted_le,remove_le]
  exact l.trans (remove_le.mp le_rfl)

theorem cut_block (p : DoubleBlock d) (F : Forest) (e : d.cols = doubleRoot :: F.cols) (n : ℕ) :
    DoubleBlock (.node (doubleRoot :: (safePrefix F n).cols)) := by
  refine ⟨rfl,?_⟩
  intro a m
  obtain ⟨b,t,h⟩ := List.append_of_mem m
  obtain ⟨c,es,k,g,rfl,l,_⟩ := prefix_col (F:=F) (n:=n) h
  have u := p.2 c (by rw [e,List.tail_cons,g];simp)
  cases c with
  | nil => contradiction
  | cons x c => obtain ⟨q,H⟩ := x;exact u
end R5ZBTFirst
