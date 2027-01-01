import R5ZHZYPhysScan

/-! 相对字母只在未标记的父地址上变动。两个半列可用不同的位移。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5ZHZYPhys
open BTBMS BTBMS.Scan BTBMS.Closure
variable {m b a r : ℕ} {xs ys : List Key} {E : Forest}

private theorem shift_part (h : Fits m b (xs ++ ys)) (r d i : ℕ) :
    Fits m b (xs.map (kappa r d i) ++ ys) := by
  induction xs generalizing m b with
  | nil => exact h
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append]
    rw [List.cons_append] at h
    cases m with
    | zero =>
      rw [Fits.bare] at h ⊢
      exact ⟨by rw [h.1];rfl,h.2.1,ih h.2.2⟩
    | succ m =>
      rcases h.head.lt_or_eq with l|l
      · have t : kappa r d i x < cap := kappa_strictMono r d i l
        rw [Fits.low t]; exact ih ((Fits.low l).mp h)
      subst x
      rw [show kappa r d i cap = cap by rfl,Fits.full]
      exact ih (Fits.full.mp h)

private theorem shift_tail (h : Fits m b (xs ++ ys)) (r d i : ℕ) :
    Fits m b (xs ++ ys.map (kappa r d i)) := by
  induction xs generalizing m b with
  | nil => simpa using shift_part (xs:=ys) (ys:=[]) (by simpa using h : Fits m b (ys ++ [])) r d i
  | cons x xs ih =>
    rw [List.cons_append] at h ⊢
    cases m with
    | zero => rw [Fits.bare] at h ⊢; exact ⟨h.1,h.2.1,ih h.2.2⟩
    | succ m =>
      rw [Fits,if_neg (Nat.succ_ne_zero m)] at h ⊢
      exact ⟨h.1,ih h.2⟩

theorem shifted (C : Column) (hr : r ≤ a) (i d : ℕ) :
    letters (a+i*d) (Tree.mapCol (shiftVal r (i*d)) C) = (letters a C).map (kappa r d i) := by
  simp only [letters,treeMapCol_eq_map,List.map_map]
  exact List.map_congr_left fun x _ => relKey_shift r d i a hr x.2

def donor (r δ : ℕ) (x : ℕ × Forest) : ℕ × Forest := (x.1,shift r δ x.2)

theorem shifted_seam {t : ℕ} {Q U : Column} (h : Fits m b (letters t Q ++ letters r U))
    (hrt : r < t) (k : ℕ) (hk : 1 ≤ k) :
    Fits m b (letters (r + k*(t-r))
      (Tree.mapCol (shiftVal r ((k-1)*(t-r))) Q ++ U.map (donor r (k*(t-r)))) ) := by
  have e : r + k*(t-r) = t + (k-1)*(t-r) := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.succ_mul,Nat.add_sub_cancel];omega
  have a := shifted Q hrt.le (k-1) (t-r)
  rw [← e] at a
  have c : letters (r + k*(t-r)) (U.map (donor r (k*(t-r)))) =
      (letters r U).map (kappa r (t-r) k) := by
    simp only [letters,List.map_map]
    exact List.map_congr_left fun x _ => relKey_shift r (t-r) k r le_rfl x.2
  rw [show ∀ j l l', letters j (l ++ l') = letters j l ++ letters j l' from
    fun _ _ _ => List.map_append,a,c]
  exact shift_part (shift_tail h r (t-r) k) r (t-r) (k-1)

theorem All.shifted (h : All m b a E) (hr : r ≤ a) (i d : ℕ) :
    All m b (a+i*d) (shift r (i*d) E) := by
  intro c C hc
  rw [shift,colAt_map_D3] at hc
  obtain ⟨L,hl,rfl⟩ := Option.map_eq_some_iff.mp hc
  have hr' : r ≤ c.num a := by simp only [ColAddr.num]; omega
  rw [num_add_D3,R5ZHZYPhys.shifted _ hr']
  simpa using shift_part (ys:=[]) (xs:=letters (c.num a) L)
    (show Fits m b (letters (c.num a) L ++ []) by simpa using h c L hl) r d i

def Good (m b j : ℕ) (C : Column) :=
  Fits m b (letters j C) ∧ ∀ x ∈ C, All m b (j+1) x.2

theorem node {L : List Column} : All m b a (.node L) ↔
    ∀ j C, L[j]? = some C → Good m b (a+j) C := spxAll_node

theorem all_empty (m b a : ℕ) : All m b a .empty := by
  rw [Tree.empty,node]; intro j C hj; simp at hj

theorem all_cons {C : Column} {L : List Column} :
    All m b a (.node (C::L)) ↔ Good m b a C ∧ All m b (a+1) (.node L) := by
  rw [node,node]
  constructor
  · intro h
    refine ⟨h 0 _ rfl, fun j D e => ?_⟩
    rw [show a+1+j = a+(j+1) by omega]
    exact h (j+1) D e
  rintro ⟨h,g⟩ (_|j) D e
  · cases e;exact h
  rw [show a+(j+1) = a+1+j by omega]
  exact g j D e

theorem all_one {C : Column} : All m b a (.node [C]) ↔ Good m b a C := by
  rw [all_cons];exact and_iff_left (all_empty _ _ _)

theorem all_append {L M : List Column} : All m b a (.node (L ++ M)) ↔
    All m b a (.node L) ∧ All m b (a+L.length) (.node M) := by
  induction L generalizing a with
  | nil => simp only [List.nil_append,List.length_nil,Nat.add_zero]; exact (and_iff_right (all_empty _ _ _)).symm
  | cons C L ih =>
    rw [List.cons_append,all_cons,ih,all_cons,and_assoc,List.length_cons,
      show a+1+L.length = a+(L.length+1) by omega]

theorem All.drop (h : All m b a E) (k : ℕ) : All m b (a+k) (.node (E.cols.drop k)) := by
  rw [spx_eta E,node] at h
  rw [node]
  intro j C e
  rw [List.getElem?_drop] at e
  rw [Nat.add_assoc]; exact h _ C e

theorem All.inside (h : All m b a E) {π : List (ℕ × ℕ)} {G : Forest} (e : E.forestAt π = some G) :
    All m b (a + (π.map (·.1 + 1)).sum) G := by
  rintro ⟨p,j⟩ C hc
  have z : E.colAt ⟨π ++ p,j⟩ = some C := by
    rw [Tree.colAt,Tree.forestAt_append,e]; exact hc
  have t := h _ C z
  simp only [ColAddr.num,List.map_append,List.sum_append,Nat.add_assoc] at t ⊢
  exact t

theorem lower {L : Column} {p : ℕ} {F : Forest}
    (h : Fits m b (letters a (L ++ [(p,E)]))) (l : F ≤ E) :
    Fits m b (letters a (L ++ [(p,F)])) := by
  simp only [letters,List.map_append,List.map_cons,List.map_nil] at h ⊢
  exact h.lower (not_lt.mp fun t => l.not_gt ((relKey_lt_iff a _ _).mp t))

theorem Good.lower {L : Column} {p : ℕ} {F : Forest} (h : Good m b a (L ++ [(p,E)]))
    (l : F ≤ E) (f : All m b (a+1) F) : Good m b a (L ++ [(p,F)]) := by
  refine ⟨R5ZHZYPhys.lower h.1 l, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx|hx
  · exact h.2 x (List.mem_append_left _ hx)
  rw [List.mem_singleton.mp hx];exact f

/-- 插入所替代的真实停止列以下的字，嵌套返回时每一层的最后一个附高只会下降。 -/
theorem put {Z : Forest} (k : ℕ) (hr : RouteOK_D3 k E) (h : All m b a E)
    (hz : All m b (a + routeNum_D3 k E) Z) (hl : Z ≤ .node [routeCol_D3 k E]) :
    All m b a (replaceAt 0 0 Z k E) := by
  induction k generalizing E a with
  | zero =>
    obtain ⟨L⟩ := E
    rw [put_zero_D3 Z (show L ≠ [] from hr),all_append,List.length_dropLast]
    exact ⟨spxAll_dropLast h,(spx_eta Z) ▸ hz⟩
  | succ k ih =>
    obtain ⟨cs,es,q,H,rfl,hr'⟩ := hr
    rw [put_succ_D3,all_append,all_one]
    rw [all_append,all_one] at h
    simp only [routeCol_D3,skipLayers,nextLayer_snoc_D3] at hl
    simp only [routeNum_D3,nextLayer_snoc_D3,Tree.cols,List.length_append,List.length_singleton] at hz
    rw [show a + (cs.length + 1 + routeNum_D3 k H) = a+cs.length+1+routeNum_D3 k H by omega] at hz
    exact ⟨h.1,h.2.lower (put_le_D3 hr' hl) (ih hr' (h.2.2 (q,H) (by simp)) hz hl)⟩
end R5ZHZYPhys
