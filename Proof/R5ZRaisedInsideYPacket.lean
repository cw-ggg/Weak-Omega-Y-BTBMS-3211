import R5ZRaisedInsideYChild
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZRaisedInsideY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5ZRaisedY R5Z.Letter R5Z.Letter.SupportY R5ZYZone R5ZZoneYRun R5ZRenameYFull R5ZTreeY R5ZRaiseGridY
open R5Z.Thin (Prediction prediction)
variable {s t u v : Expr} {r d j i x y m n b e k a l : ℕ} {f g : ℕ → ℕ}
variable {w z pre post tail : Word} {ds : Blocks} {book : Books}

theorem part_join (s : Expr) (a : i ≤ j) (k : j ≤ x) : part s i x = part s i j ++ part s j x := by
  apply List.append_cancel_left (as:=s.val.take i)
  rw [←List.append_assoc,split_pre a,split_pre k,split_pre (a.trans k)]

structure Region (s : Expr) (i x b : ℕ) : Prop where
  pos : 2 < b
  first : (code s).Child b i
  live : i < x
  stop : x ≤ len s
  hold : ∀ j, i ≤ j → j < x → (code s).Touch b j
  exit : ¬ (code s).Touch b x

theorem Region.free (h : Region s i x b) (l : i ≤ a) (k : a < x) (m : x ≤ j) : ¬ (code s).Touch a j := by
  intro y;exact h.exit ((code_order _).interval ((h.hold _ l k).trans y) (h.first.path.lt.trans h.live) m)

theorem region (l : 2 < b) (e : s.val = pre ++ (a::w) ++ tail) (k : b < pre.length)
    (m₀ : num s.val b = m) (q : ∀ i, b < i → i < pre.length → a ≤ num s.val i)
    (u : Above m (a::w)) (z : R5ZZoneYRun.Stop m tail) : Region s pre.length (pre ++ a::w).length b := by
  have h : pre.length < (pre ++ a::w).length := by simp
  have y : (pre ++ a::w).length ≤ len s := by rw [len,e];simp
  have hold (j) (v : pre.length ≤ j) (r : j < (pre ++ a::w).length) : (code s).Touch b j := by
    apply under_digits (k.trans_le v) (r.trans_le y)
    intro i i' j';rw [m₀];rcases lt_or_ge i pre.length with g|g
    · exact (u _ List.mem_cons_self).trans_le (q _ i' g)
    rw [e,num,List.getElem?_append_left (j'.trans_lt r),List.getElem?_append_right g,
      List.getElem?_eq_getElem (by rw [List.length_append] at r;omega)]
    exact u _ (List.getElem_mem _)
  refine ⟨l,⟨hold _ le_rfl h,?_⟩,h,y,hold,?_⟩
  · intro i f v;apply (larger v).not_ge
    rw [List.append_assoc,List.cons_append] at e
    rw [at_append e];exact q _ f v.lt
  intro v;have u₀ := larger v
  cases tail with
  | nil => have := v.bound;rw [code_n,len,e,List.append_nil] at this;omega
  | cons => rw [at_append e] at u₀;have := z _ rfl;omega

/-- 逐孩子搬移，同胞列结束后接普通尾。保留片内相对数字，只改变挂点。 -/
theorem packet_copy (h : Input s) (p : Prediction (code s) (code t) r d) (l : 2 ≤ r)
    (b₀ : 2 < b) (m₀ : num s.val b = m) (m₁ : 7 ≤ m)
    (m₂ : 7 ≤ num t.val (push r d b)) (v : Point z) (z₀ : R5ZZoneYRun.Stop m tail)
    (k : r < pre.length) (b₁ : b < pre.length)
    (clear : ∀ i x, 2 ≤ i → i ≤ b → pre.length ≤ x → (code s).Touch i x → (code s) second 1 i)
    (ps : Pieces ds) (q : ∀ i, b < i → i < pre.length → leading m ds ≤ num s.val i)
    (e : s.val = pre ++ emit (.hole m ds z) ++ tail) :
    part t (pre.length+d) ((pre ++ emit (.hole m ds z)).length+d) = emit (.hole (num t.val (push r d b)) ds z) := by
  induction ds generalizing pre with
  | nil =>
    change s.val = pre ++ lowOut m z ++ tail at e
    change part _ _ ((pre ++ lowOut m z).length+d) = lowOut _ z
    by_cases y : z = []
    · rw [(empty_iff v m).mpr y,(empty_iff v _).mpr y,List.append_nil,part,List.drop_take,Nat.sub_self,List.take_zero]
    obtain ⟨w,f⟩ := R5ZRenameY.start v y m
    have u := (low_out v m).1
    rw [f] at u e
    have g := region b₀ e b₁ m₀ q u z₀
    have a : (code s).Peak pre.length G b := by
      rw [List.append_assoc,List.cons_append] at e
      exact weak_peak b₁ (g.live.trans_le g.stop) (fun i a k => by rw [m₀];exact q i a k)
        ((at_append e).trans (by rw [m₀])) h.strong.toThin (by omega)
    have G₀ : Grip s pre.length (pre ++ lowOut m z).length b := by
      rw [f];exact ⟨by omega,a,g.live,g.stop,g.hold,g.exit⟩
    apply G₀.piece h.strong.toThin p (by omega) k
    rw [m₀,f];exact part_eq e
  | cons w ds ih =>
    let c := w.map (· + (m-2))
    have shape := ps w List.mem_cons_self
    have w₀ : ∃ u, c = (m+2)::u := by obtain ⟨u,rfl,_⟩ := shape;exact ⟨_,by unfold c;rw [List.map_cons,show 4+(m-2)=m+2 by omega]⟩
    have ex (n) (a : 7 ≤ n) : emit (.hole n (w::ds) z) = w.map (· + (n-2)) ++ emit (.hole n ds z) := by
      rw [emit,kidsOut,List.flatten_cons,List.map_append,List.append_assoc,emit,kidsOut]
      congr 1;apply List.map_congr_left;intro i _;omega
    rw [ex m m₁,←List.append_assoc] at e
    have e' : s.val = pre ++ c ++ (emit (.hole m ds z) ++ tail) := by rw [←List.append_assoc];exact e
    have y : num s.val pre.length = m+2 := by
      obtain ⟨u,g⟩ := w₀;rw [g,List.append_assoc,List.cons_append] at e';exact at_append e'
    have len₀ : pre.length < len s := by obtain ⟨u,g⟩ := w₀;rw [len,e',g];simp
    change ∀ i, b < i → i < pre.length → m+2 ≤ num s.val i at q
    have peak := plus_two h b₀.le b₁ len₀ (fun i a h => by have := q _ a h;omega)
      (fun i v u => clear _ _ v (le_of_not_gt (fun j => by have := q _ j u.lt;have := larger u;omega)) le_rfl u) (by omega)
    have parent : (code s).Child b pre.length := by
      refine ⟨under_digits b₁ len₀ ?_,?_⟩
      · intro i r a;rcases a.eq_or_lt with rfl|a
        · omega
        have := q _ r a;omega
      intro i j t;have := larger t;have := q _ j t.lt;omega
    have piece := child_copy h p l k peak parent shape (by rw [m₀,e',List.append_assoc,List.drop_left];exact List.prefix_append _ _)
    have mid : ∀ i, b < i → i < (pre ++ c).length → leading m ds ≤ num s.val i := by
      intro i g j;apply (lead_range m ds).2.trans
      rcases lt_or_ge i pre.length with y|y
      · exact q _ g y
      rw [e',num,List.getElem?_append_left j,List.getElem?_append_right y,List.getElem?_eq_getElem (by rw [List.length_append] at j;omega)]
      have M : i-pre.length < c.length := by rw [List.length_append] at j;omega
      change m+2 ≤ c[i-pre.length]
      obtain ⟨a,r,h⟩ := List.mem_map.mp (show _ ∈ c from List.getElem_mem M)
      obtain ⟨_,rfl,w⟩ := shape
      rcases List.mem_cons.mp r with rfl|r
      · change 4+(m-2)=_ at h;omega
      have := w _ r;change a+(m-2)=_ at h;omega
    have j : pre.length ≤ (pre ++ c).length := by simp
    have rest := ih (k.trans_le j) (b₁.trans_le j) (fun i x a b h => clear i x a b (j.trans h))
      (fun _ h => ps _ (.tail _ h)) mid e
    rw [ex m m₁,←List.append_assoc,ex _ m₂,part_join t (Nat.add_le_add_right j d)
      (by simp : (pre++c).length+d ≤ (pre++c++emit (.hole m ds z)).length+d),rest]
    rw [List.length_append,show c.length = w.length from List.length_map _,piece]

end R5ZRaisedInsideY
