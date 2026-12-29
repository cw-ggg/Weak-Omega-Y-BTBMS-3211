import R5SeriesRebuild

/-! 闭段内的末空列暴露后，复制从共同公开支点至当前表末的全部列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series.Layer
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor
open R5WReselectReview (Cut)
noncomputable section
variable {e r x n a i j k d v u : ℕ} {P Q : Points} {cs b : List TBMS.Native.Column} {y : Cut}

mutual
  theorem addRaise (u d k : ℕ) (x : Expr) :
      raise u k (raise u d x) = raise u (d+k) x := by
    cases x with
    | nil => rfl
    | snoc x c => rw [raise,raise,raise,addRaise _ _ _ x,addRaised _ _ _ c]
  theorem addRaised (u d k : ℕ) (c : Column) :
      raiseColumn u k (raiseColumn u d c) = raiseColumn u (d+k) c := by
    cases c with
    | nil => rfl
    | snoc c p x =>
      rw [raiseColumn,raiseColumn,raiseColumn,addRaised _ _ _ c,addRaise _ _ _ x]
      congr 1; unfold bump; split_ifs <;> omega
end

def red (u d j : ℕ) (cs : List Column) := (cs.drop u).map (raiseColumn (u+1) ((j+1)*d))

theorem red_shift (u d n : ℕ) (cs : List Column) :
    ((List.range n).flatMap fun j => red u d j cs).map (raiseColumn (u+1) d) =
      (List.range' 1 n).flatMap fun j => red u d j cs := by
  rw [List.map_flatMap]
  have q : List.range' 1 n = (List.range n).map (fun i => i+1) := by
    apply List.ext_getElem <;> simp [Nat.add_comm]
  rw [q,List.flatMap_map]
  simp only [Function.comp_def,red,List.map_map,addRaised,Nat.add_mul,one_mul]

theorem rep (u d n : ℕ) (cs : List Column) (t : u ≤ cs.length) (_s : d=cs.length-u) :
    cs ++ ((List.range (n+1)).flatMap fun j => red u d j cs) =
      moved cs (cs ++ ((List.range n).flatMap fun j => red u d j cs)) u d := by
  rw [moved,List.drop_append_of_le_length t,List.map_append,red_shift,
    List.range_eq_range',List.range'_succ,List.flatMap_cons]
  simp [red]

theorem child_red (w : (code y).columns = cs ++ [bare (u+1)]) (l : 0 < u)
    (p : cs[u]? = some (paircol v)) (k : v < u) (n : ℕ) :
    (code (child y n)).columns = cs ++ (List.range n).flatMap fun j => red u (cs.length-u) j cs := by
  have q : code y = (Expr.ofColumns cs).snoc (Column.nil.snoc (u+1) .nil) := by
    apply Scope.cols_inj;rw [w,Expr.columns,TBMSY.Band.list_columns];rfl
  have h := public_child (p:=u) (c:=paircol v) q
    (by simp [Naked,paircol,bare,Column.entries]) (by simp [Naked,Column.entries])
    (by rw [TBMSY.Band.list_columns];exact p) n
  rw [TBMSY.Band.list_columns] at h
  rw [h]
  apply congrArg (List.append _);apply congrArg (fun f => (List.range n).flatMap f);funext j
  rw [pieceAt,red,List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp p).1,
    (List.getElem?_eq_some_iff.mp p).2,List.map_cons,new_pair l,bump,if_pos k]
  rfl

open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
variable {A : Table}

theorem Trace.expose (t : Trace (A.take x) cs P) (site : P a u) (z : 2 < a) (c : Cross A 2 1)
    (p : A.Peak x G a) (f : (code y).columns = cs ++ [R5PointAnchor.bare (u+1)]) (n : ℕ) :
    ∃ R, Trace (term p n) (code (child y n)).columns R ∧ (∀ {i k}, P i k → R i k) ∧
      (∀ {i k}, R i k → i < a → P i k) := by
  obtain ⟨_,q,w⟩ := t.info site
  obtain ⟨_,l,v,b,k⟩ := w.resolve_left (fun r => z.ne' r.1)
  rw [child_red f l b k]
  induction n with
  | zero => simp only [List.range_zero,List.flatMap_nil,List.append_nil,term_zero];exact ⟨P,t,fun i => i,fun i _ => i⟩
  | succ n ih =>
    obtain ⟨R,r,s,m⟩ := ih
    have eq : (term p (n+1)).take (a+(x-a)) = A.take x := by
      rw [Nat.add_sub_of_le p.left.le,term_cut _ _ le_rfl]
    have b0 : Trace ((term p (n+1)).take (a+(x-a))) cs P := eq.symm ▸ t
    rw [rep _ _ _ _ q.le rfl]
    obtain ⟨S,h,g,t',_⟩ := r.rebuild (s site) (c.next p z.le _) (insertion p z n) b0
      (show cs.length=u+(cs.length-u) by omega) m
    exact ⟨S,h,g,t'⟩

end
end R5Series.Layer
