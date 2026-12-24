import R5WHistoryViews

/-! Identify each table row with its actual address and preceding visible stack. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WInternal R5WCode Encodable OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank
noncomputable section
abbrev Route := List (Nat × Nat)
abbrev Line := List TBMS.Native.Column

structure Context (E : Forest) (π : Route) (p : Line) (F : Forest) : Prop where
  atF : E.forestAt π = some F
  size : ColAddr.num 0 ⟨π,0⟩ = p.length
  old : ∀ i o, ColAddr.resolve 0 ⟨π,0⟩ i = some o → p[i]? = some (col ((E.colAt o).getD []))

variable {E F : Forest} {π : Route} {p : Line} {j : Nat} {c : Col}

theorem Context.number (v : Context E π p F) (i : Nat) :
    ColAddr.num 0 ⟨π,i⟩ = p.length + i := by
  rw [← v.size];simp only [ColAddr.num,Nat.add_zero]

theorem Context.current (v : Context E π p F) (h : F.cols[j]? = some c) :
    E.colAt ⟨π,j⟩ = some c := by rw [Tree.colAt,v.atF];exact h

theorem Context.look (_v : Context E π p F) (h : F.cols[j]? = some c) :
    (p ++ (enc F).columns)[p.length+j]? = some (col c) := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,columns,List.getElem?_map,h];rfl

theorem Context.read (v : Context E π p F) (j i : Nat) (o : ColAddr)
    (res : ColAddr.resolve 0 ⟨π,j⟩ i = some o) (bound : j ≤ F.cols.length) :
    (p ++ (enc F).columns)[i]? = some (col ((E.colAt o).getD [])) := by
  have l := ColAddr.resolve_lt res
  rw [v.number] at l
  by_cases u : i < p.length
  · rw [List.getElem?_append_left u]
    apply v.old
    by_cases z : j = 0
    · subst j;exact res
    have host : ColAddr.resolve 0 ⟨π,j⟩ p.length = some ⟨π,0⟩ :=
      (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,Nat.pos_of_ne_zero z⟩,v.size⟩
    rw [ColAddr.resolve_of_resolve_lt host u];exact res
  let k := i-p.length
  have eq : p.length + k = i := by unfold k;omega
  have h : ColAddr.resolve 0 ⟨π,j⟩ i = some ⟨π,k⟩ :=
    (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,show k < j by omega⟩,(v.number k).trans eq⟩
  obtain rfl := Option.some.inj (res.symm.trans h)
  have g := List.getElem?_eq_getElem (show k < F.cols.length by omega)
  have d := v.look g
  rw [eq] at d
  rw [v.current g,Option.getD_some];exact d

theorem Context.child (v : Context E π p F) (h : F.cols[j]? = some c) {k : Nat} {e : Cell}
    (he : c[k]? = some e) : Context E (π ++ [(j,k)]) (p ++ (enc F).columns.take (j+1)) e.2 := by
  have l := (List.getElem?_eq_some_iff.mp h).1
  let f : EntryAddr := ⟨⟨π,j⟩,k⟩
  have size : (p ++ (enc F).columns.take (j+1)).length = p.length+j+1 := by
    rw [List.length_append,List.length_take,columns,List.length_map,min_eq_left (by omega),Nat.add_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [Tree.forestAt_append,v.atF,Option.bind_some,Tree.forestAt,h,Option.bind_some,he];rfl
  · change ColAddr.num 0 ⟨f.heightPath,0⟩ = _
    rw [num_heightPath,Nat.add_zero,size];exact congrArg Nat.succ (v.number j)
  intro i o res
  have host : ColAddr.resolve 0 ⟨f.heightPath,0⟩ (p.length+j) = some f.col := by
    rw [← v.number j];exact EntryAddr.resolve_host (e := f) (List.prefix_refl _)
  have le : i ≤ p.length+j := by
    have b := ColAddr.resolve_lt res
    change i < ColAddr.num 0 ⟨f.heightPath,0⟩ at b
    rw [num_heightPath,Nat.add_zero,show f.col = ⟨π,j⟩ from rfl,v.number] at b;omega
  have cut : p ++ (enc F).columns.take (j+1) = (p ++ (enc F).columns).take (p.length+j+1) := by
    rw [List.take_append,List.take_of_length_le (l := p) (by omega),show p.length+j+1-p.length = j+1 by omega]
  rw [cut,List.getElem?_take_of_lt (by omega)]
  rcases le.eq_or_lt with rfl|lt
  · obtain rfl := Option.some.inj (res.symm.trans host)
    rw [show f.col = ⟨π,j⟩ from rfl,v.current h,Option.getD_some];exact v.look h
  exact v.read j i o ((ColAddr.resolve_of_resolve_lt host lt).trans res) l.le

theorem Context.each {π : Route} {p : Line} {F : Forest} (v : Context E π p F) {u : View} (m : u ∈ views (enc F)) :
    ∃ ρ q G, Context E ρ q G ∧ push p u = (q.length,q ++ (enc G).columns) := by
  rw [views_eq,List.mem_cons] at m
  rcases m with rfl|m
  · exact ⟨π,p,F,v,by simp [push]⟩
  obtain ⟨⟨c,i⟩,hc,m⟩ := List.mem_flatMap.mp m
  have h : (enc F).columns[i]? = some c := List.mem_zipIdx_iff_getElem?.mp hc
  rw [columns,List.getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨c,hi,rfl⟩ := h
  obtain ⟨e,he,m⟩ := List.mem_flatMap.mp m
  rw [entries] at he
  obtain ⟨e,hec,rfl⟩ := List.mem_map.mp he
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hec
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
  rw [push_assoc]
  exact Context.each (v.child hi hk) hw
termination_by sizeOf F
decreasing_by
  have a := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
  have b := List.sizeOf_lt_of_mem hec
  cases e;cases F;simp [Tree.cols] at a b ⊢;omega

theorem realized {u : View} (m : u ∈ views (enc E)) :
    ∃ ρ q G, Context E ρ q G ∧ u = (q.length,q ++ (enc G).columns) := by
  have v : Context E [] [] E := ⟨rfl,rfl,fun i o e => (Nat.not_lt_zero i (ColAddr.resolve_lt e)).elim⟩
  simpa [push] using v.each m
end
end R5WHistory
