import R5HighCheckScan

/-! 所有列上的闭界。搬运保持取等次数，填洞使容器的次数不增。 -/
set_option autoImplicit false
namespace R5HighCheck
open BTBMS BTBMS.Scan BTBMS.Closure R5WColors
variable {k m b r d : ℕ} {c : Column} {F Z : Forest} {cs ds : List Column}

theorem Good.empty : Good k m b Tree.empty := spxAll_node.mpr (by simp)

theorem node : Good k m b (.node cs) ↔ ∀ j c, cs[j]? = some c → Whole k m (b+j) c :=
  spxAll_node

theorem append : Good k m b (.node (cs ++ ds)) ↔
    Good k m b (.node cs) ∧ Good k m (b + cs.length) (.node ds) := by
  rw [node,node,node]
  constructor
  · intro h
    refine ⟨fun j a hj => h j a (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]; exact hj),?_⟩
    intro j a hj
    rw [Nat.add_assoc]
    exact h _ _ (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact hj)
  · rintro ⟨h,g⟩ j a hj
    by_cases l : j < cs.length
    · rw [List.getElem?_append_left l] at hj
      exact h _ _ hj
    · rw [List.getElem?_append_right (by omega)] at hj
      simpa only [show b + cs.length + (j - cs.length) = b+j by omega] using g _ _ hj

theorem single : Good k m b (.node [c]) ↔ Whole k m b c := by
  rw [node]
  exact ⟨fun h => h 0 _ rfl,fun h j a hj => by cases j <;> simp_all⟩

theorem cons (h : Whole k m b c) (g : Good k m (b+1) F) : Good k m b (.node (c :: F.cols)) := by
  cases F
  exact (append (cs := [c])).mpr ⟨single.mpr h,g⟩

theorem Good.col (h : Good k m b F) {a : ColAddr} (hc : F.colAt a = some c) :
    Whole k m (a.num b) c := ⟨h _ _ hc,spxAll_height h hc⟩

theorem Good.body (h : Good k m 0 F) {a : ColAddr} {G : Forest} (hg : F.forestAt a.path = some G) :
    Good k m (a.num 0+1) (.node (G.cols.drop (a.col+1))) := by
  apply node.mpr
  intro j v hj
  rw [List.getElem?_drop] at hj
  have ha : F.colAt ⟨a.path,a.col+1+j⟩ = some v := by rw [Tree.colAt,hg]; exact hj
  simpa only [ColAddr.num,Nat.add_assoc] using h.col ha

def move (r d : ℕ) (f : ℕ → ℕ) (c : Column) : Column := c.map fun x => (f x.1,shift r d x.2)

theorem Row.move_eq (h : Row k m b c) (l : r ≤ b) (d : ℕ) (f : ℕ → ℕ) :
    Row k m (b+d) (move r d f c) ∧ tops k (b+d) (move r d f c) = tops k b c := by
  have eq (X : Forest) : relKey (b+d) (shift r d X) = kappa r d 1 (relKey b X) := by
    simpa only [one_mul] using (kappa_eq_E3 r d 1 b (.inr l) X).symm
  have fix : kappa r d 1 (cap k) = cap k := kappa_fix _ _ _ 0 (Nat.zero_le _) _
  have same (v : Column) : tops k (b+d) (move r d f v) = tops k b v := by
    induction v with
    | nil => rfl
    | cons x xs ih =>
      have iff : kappa r d 1 (relKey b x.2) = cap k ↔ relKey b x.2 = cap k :=
        ⟨fun e => (kappa_strictMono r d 1).injective (e.trans fix.symm),fun e => by rw [e,fix]⟩
      simp only [tops,keys,move,List.map_cons,List.count_cons,beq_iff_eq,eq,iff] at ih ⊢
      rw [ih]
  refine ⟨⟨?_,(same c).trans_le h.2⟩,same c⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact (eq _).trans_le (((kappa_strictMono r d 1).monotone (h.1 _ hy)).trans_eq fix)

theorem Good.shifted (h : Good k m b F) (l : r ≤ b) (d : ℕ) : Good k m (b+d) (shift r d F) := by
  intro a c hc
  rw [shift,colAt_map_D3] at hc
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hc
  rw [num_add_D3,treeMapCol_eq_map]
  exact ((h.col hv).1.move_eq (l.trans (num_ge_E3 b a)) d (shiftVal r d)).1

theorem Whole.moved (h : Whole k m b c) (l : r ≤ b) (d : ℕ) (f : ℕ → ℕ) :
    Whole k m (b+d) (move r d f c) := by
  refine ⟨(h.1.move_eq l d f).1,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [show b+d+1 = b+1+d by omega]
  exact (h.2 _ hy).shifted (by omega) d

theorem Whole.last {q : ℕ} {X Y : Forest} (h : Whole k m b (c ++ [(q,X)]))
    (le : Y ≤ X) (g : Good k m (b+1) Y) :
    Whole k m b (c ++ [(q,Y)]) ∧ tops k b (c ++ [(q,Y)]) ≤ tops k b (c ++ [(q,X)]) := by
  obtain ⟨u,v⟩ := Row.lower le h.1
  refine ⟨⟨u,?_⟩,v⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h.2 _ (List.mem_append_left _ hx)
  · obtain rfl := List.mem_singleton.mp hx; exact g

theorem Good.put (h : Good k m b F) {i : ℕ} (hr : RouteOK_D3 i F)
    (g : Good k m (b + routeNum_D3 i F) Z) (le : Z ≤ .node [routeCol_D3 i F]) :
    Good k m b (replaceAt 0 0 Z i F) := by
  induction i generalizing b F with
  | zero =>
    obtain ⟨cs⟩ := F
    rw [put_zero_D3 Z (show cs ≠ [] from hr)]
    apply append.mpr
    refine ⟨spxAll_dropLast h,?_⟩
    rw [List.length_dropLast,eta_E3]
    exact g
  | succ i ih =>
    obtain ⟨cs,es,q,X,rfl,hr⟩ := hr
    have l : Z ≤ .node [routeCol_D3 i X] := by
      simpa only [routeCol_D3,skipLayers,nextLayer_snoc_D3] using le
    simp only [routeNum_D3,nextLayer_snoc_D3,Tree.cols,List.length_append,List.length_singleton,
      ← Nat.add_assoc] at g
    rw [put_succ_D3,append,single]
    rw [append,single] at h
    exact ⟨h.1,(h.2.last (put_le_D3 hr l) (ih (h.2.2 (q,X) (by simp)) hr g l)).1⟩

end R5HighCheck
