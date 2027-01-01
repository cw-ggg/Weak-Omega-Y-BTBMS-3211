import R5ZHistRunHigh
/-! 逆保护每个真实根只收一次清单。按各实际列及其附高宿主重新定价。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z p i n : ℕ} {A B P U R T : Stack} {a b c : Column} {D V : Forest} {s : List Key}

abbrev Menu := List (List Key)

def slotFees (r : Row Key) (v : (ℕ × Key) × ℕ) : Menu :=
  let h := v.1.2
  let d := degree h
  let w := due r v.2
  if h.cols[d]?.any (fun t => decide (2 ≤ t.length)) then
    [w,nu (w.dropLast ++ [pureFee (d+1)])]
  else [w]

def rowFees (z : ℕ) (c : Column) :=
  let r := priceRow z c
  r.zipIdx.flatMap (slotFees r)

def gather (n : ℕ) : ℕ → Forest → Menu :=
  (List.replicate n ()).foldr (fun _ (k : ℕ → Forest → Menu) z H =>
    H.cols.zipIdx.flatMap fun u => rowFees (z+u.2) u.1 ++ u.1.flatMap (fun v => k (z+u.2+1) v.2))
    (fun _ _ => [])

theorem gather_cons (n z : ℕ) (D : Forest) : gather (n+1) z D =
    D.cols.zipIdx.flatMap fun u => rowFees (z+u.2) u.1 ++ u.1.flatMap (fun v => gather n (z+u.2+1) v.2) := by
  rw [gather,List.replicate_succ,List.foldr_cons];rfl

theorem row_noninc (h : s ∈ rowFees z c) : Noninc s := by
  obtain ⟨u,_,g⟩ := List.mem_flatMap.mp h
  simp only [slotFees] at g
  split at g
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl <;> exact nu_noninc _
  rw [List.mem_singleton.mp g];exact nu_noninc _

theorem gather_spec (h : sizeOf D ≤ n) : s ∈ gather n z D ↔
    ∃ B c F, Place z D B c F ∧ s ∈ rowFees (z+B.length) c := by
  induction n generalizing z D with
  | zero => cases D;rw [Tree.node.sizeOf_spec] at h;omega
  | succ n ih =>
    cases D with
    | node R =>
      have smaller {c : Column} {v : ℕ × Forest} (m : c ∈ R) (u : v ∈ c) : sizeOf v.2 ≤ n := by
        have a := List.sizeOf_lt_of_mem m
        have b := List.sizeOf_lt_of_mem u
        cases v;rw [Tree.node.sizeOf_spec] at h;rw [Prod.mk.sizeOf_spec] at b;simp;omega
      rw [gather_cons,List.mem_flatMap]
      constructor
      · rintro ⟨⟨a,i⟩,m,r⟩
        have e : R[i]? = some a := List.mem_zipIdx_iff_getElem?.mp m
        have l := (List.getElem?_eq_some_iff.mp e).1
        rcases List.mem_append.mp r with u|u
        · refine ⟨_,_,_,⟨_,_,.here e⟩,?_⟩
          rw [Tree.cols,List.length_take,min_eq_left l.le];exact u
        obtain ⟨⟨p,H⟩,y,k⟩ := List.mem_flatMap.mp u
        obtain ⟨B,c,F,v,g⟩ := (ih (z := z+i+1) (smaller (List.mem_of_getElem? e) y)).mp k
        obtain ⟨t,j,b⟩ := v
        rw [Nat.add_assoc] at b
        obtain ⟨q,d⟩ := List.mem_iff_getElem?.mp y
        refine ⟨_,_,_,⟨_,_,.down (F := forest R) e d b⟩,?_⟩
        rw [Tree.cols,List.length_append,List.length_take,min_eq_left (Nat.succ_le_of_lt l),← Nat.add_assoc]
        exact g
      rintro ⟨B,c,F,v,u⟩
      change Place _ (forest R) _ _ _ at v
      rcases v.cases' with ⟨T,rfl,_⟩|⟨P,a,T,p,H,U,rfl,k,f,rfl⟩
      · refine ⟨(c,B.length),List.mem_zipIdx_iff_getElem?.mpr ?_,List.mem_append.mpr (.inl u)⟩
        simp [Tree.cols]
      refine ⟨(a,P.length),List.mem_zipIdx_iff_getElem?.mpr ?_,List.mem_append.mpr (.inr ?_)⟩
      · simp [Tree.cols]
      apply List.mem_flatMap.mpr
      refine ⟨(p,H),k,(ih (z := z+P.length+1) (smaller (by simp) k)).mpr ⟨U,c,F,f,?_⟩⟩
      rw [show z+P.length+1+U.length=z+(P ++ [a] ++ U).length by simp;omega];exact u

noncomputable def candidates (x : ℕ) (D : Forest) : Menu :=
  (((gather (sizeOf D) (x+1) D).filter fun t => decide (two < t) && t.all (early x)).dedup).mergeSort
    (fun s t => decide (s ≤ t))

theorem candidates_sorted (x : ℕ) (D : Forest) : (candidates x D).Pairwise (· < ·) := by
  unfold candidates
  have u := List.pairwise_mergeSort (le := fun a b : List Key => decide (a ≤ b))
    (fun _ _ _ h k => decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k)))
    (fun a b => by simp [le_total a b])
  generalize (List.filter _ (gather _ _ _)) = L
  have n := (List.mergeSort_perm L.dedup (fun s t => decide (s ≤ t))).nodup_iff.mpr (List.nodup_dedup _)
  exact ((u L.dedup).and n).imp fun h => (of_decide_eq_true h.1).lt_of_ne h.2

theorem candidate_iff : s ∈ candidates x D ↔
    (∃ B c F, Place (x+1) D B c F ∧ s ∈ rowFees (x+1+B.length) c) ∧ two < s ∧ Early x s := by
  rw [candidates,List.mem_mergeSort,List.mem_dedup,List.mem_filter,gather_spec le_rfl,
    Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  simp only [early_represented,Early]

theorem candidate_ok (u : s ∈ candidates x D) : Noninc s ∧ two < s ∧ Early x s := by
  obtain ⟨⟨_,_,_,_,y⟩,v⟩ := candidate_iff.mp u
  exact ⟨row_noninc y,v⟩

theorem actual_key {h : Key} (v : Place (x+1) D B c V) (m : (priceRow (x+1+B.length) c)[i]? = some (p,h))
    (hi : two < due (priceRow (x+1+B.length) c) i) (er : Early x (due (priceRow (x+1+B.length) c) i)) :
    due (priceRow (x+1+B.length) c) i ∈ candidates x D := by
  refine candidate_iff.mpr ⟨⟨_,_,_,v,List.mem_flatMap.mpr ⟨(_,i),List.mem_zipIdx_iff_getElem?.mpr m,?_⟩⟩,hi,er⟩
  simp only [slotFees];split <;> exact List.mem_cons_self

end R5Z.HistRun
