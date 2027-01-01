import R5ZHZYPhysOrd

/-! 首裸头来自 V、I 与局部附高界。特殊展开在截短后才复制。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5ZHZYPhys
open BTBMS BTBMS.Scan BTBMS.Closure
variable {m b n : ℕ} {E F : Forest}

theorem height {j : ℕ} {C : Column} (h : Fits m b (letters j C)) (x : ℕ × Forest)
    (hx : x ∈ C) : x.2 ≤ S j := by
  have he := h.le (relKey j x.2) (List.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [←rel_S j] at he
  exact not_lt.mp fun e => he.not_gt ((relKey_lt_iff j _ _).mpr e)

private theorem naked {j : ℕ} {H : Forest} {L : Column} (h : E ≤ S j)
    (e : E.cols.head? = some ((j,H)::L)) : H = .empty := by
  by_contra ne
  apply h.not_gt
  obtain ⟨(_|⟨c,cs⟩)⟩ := E
  · cases e
  cases e
  show Tree.cmp compare _ _ = .lt
  have t : Tree.cmp compare Tree.empty H = .lt := Forest.empty_lt ne
  simp only [S,Tree.cmp,Tree.cmpCols,Tree.cmpCol,spx_compare_self,t]
  rfl

theorem first (he : InL E) (h : All m b 0 E) : First E := by
  intro c C hc x hx hn
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  have ex : E.entryAt ⟨c,i⟩ = some x := by rw [Tree.entryAt,hc];exact hi
  have mem := (Tree.mem_entryAddrs_iff E ⟨c,i⟩).mpr (by rw [ex]; rfl)
  obtain ⟨H,L,e⟩ := firstParent_host he.1 he.2.1 mem (by rw [Tree.heightAt,ex];rfl) hn
  exact ⟨L,by rw [naked (height (h _ _ hc) x hx) e] at e; exact e⟩

theorem special (he : InL E) (h : All m b 0 E) (k : stepKind E = some .special)
    (e : expand E n = some F) : All m b 0 F := by
  obtain ⟨π,G,cs,L,p,H,N,route,hG,hc,hn,_,rfl⟩ := spx_special_shape he k e
  have addr : E.colAt ⟨π,cs.length⟩ = some (L ++ [(p,H)]) := by
    simp [Tree.colAt,hG,hc]
  refine (spxAll_replace (φ:=fun j C => Fits m b (letters j C)) (fun x y => x ≤ y)
    ?_ (fun ys zs q _ _ l => spx_le_last ys zs q l) (fun _ _ _ _ _ l g => lower g l)
    π E G cs 0 route hG hc h ?_ ?_).1
  · intro ds
    apply spx_le_lastCol
    rw [spx_cmpCol_append]
    cases N with
    | zero => simp [Tree.cmpCol]
    | succ N =>
      simp only [List.replicate_succ,Tree.cmpCol,spx_compare_self]
      rw [show Tree.cmp compare (Tree.node H.cols.dropLast) H = .lt from spx_dropLast_lt hn]
      simp
  · have g := h _ _ addr
    simp only [letters,List.map_append,List.map_cons,List.map_nil,List.map_replicate] at g ⊢
    exact g.copies ((relKey_lt_iff _ _ _).mpr (spx_dropLast_lt hn)) N
  · intro x hx
    rcases spx_mem_special hx with hx|rfl
    · exact spxAll_height h addr x (List.mem_append_left _ hx)
    exact spxAll_dropLast (spxAll_height h addr (p,H) (by simp))

theorem deletion (he : InL E) (h : All m b 0 E) (k : stepKind E = some .deletion)
    (e : expand E n = some F) : All m b 0 F := by
  rw [expand_eq_paperOp (ne_empty_of_stepKind_D3 k) he.1 he.2.1,paperOp_deletion k] at e
  cases e;exact spxAll_dropLast h

theorem preserve (he : InL E) (h : All m b 0 E) (e : expand E n = some F) : P m b F := by
  suffices g : All m b 0 F from ⟨first (inL_expand he e) g,g⟩
  by_cases z : E = .empty
  · rw [z,expand_empty] at e;cases e; exact all_empty _ _ _
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (stepKind_isSome z he.1 he.2.1)
  cases k with
  | deletion => exact deletion he h hk e
  | special => exact special he h hk e
  | ordinary => exact ordinary he h hk e

theorem step (h : IsStd E) (p : P m b E) (e : expand E n = some F) : P m b F :=
  preserve (std_inL h) p.2 e
end R5ZHZYPhys
