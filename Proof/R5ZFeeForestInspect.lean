import R5ZFeeForestHigh
/-! 给出压紧后的切口等式，及沿各高孩子进入真实较小区间的依据。 -/
set_option autoImplicit false
set_option maxHeartbeats 2650000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {u v m i j x y z k d : ℕ} {σ : Atlas} {s t : Symbol} {U V : Word}

def Anchored (σ : Atlas) := ∀ k, σ.name k 0 = 0

theorem anchored (q d : ℕ) (l : 2 ≤ q) : Anchored original ∧ Anchored (left q d) ∧ Anchored (right q d) := by
  have p : 0 < q := by omega
  refine ⟨fun _ => rfl,fun _ => push_left p,?_⟩
  intro k
  simp only [right]
  split
  · exact push_left p
  rfl

theorem fence_map (f : ℕ → ℕ) (l : f 0 = 0) (i : ℕ) :
    (fence i).map (renameItem f) = fence (f i) := by
  have y : ground.map f = ground := by rw [ground,Addr.map_tip,l];rfl
  simp only [fence,List.map_cons,List.map_nil,renameItem,entry,ofLex_toLex,y]

theorem symbol_mono {f : ℕ → ℕ} (p : StrictMono f) : StrictMono (List.map (renameItem f)) := by
  intro a b h
  exact (List.cons_lt_cons_iff.mp (show rename f [a] < rename f [b] from
    rename_mono p (List.Lex.rel h))).resolve_right (fun y => lt_irrefl _ y.2)

theorem Stem.fence_iff (p : Stem A u i j k) (r : Anchored σ) (h : t ∈ rows A i j) :
    fence (σ.name k k+2) < t.map (renameItem (σ.coding u i k)) ↔ fence i < t := by
  have w := p.expansion (q:=2) (d:=0) (.inr rfl) (.inr rfl)
  rw [run_zero,show push 2 0 u = u by simp [push],Nat.add_zero,rename,rename,List.map_map] at w
  have c := congrArg (fun (L : Word) => L.map id) w
  rw [List.map_id] at c
  have e := List.map_inj_left.mp c t h
  have z : renameItem (σ.coding u i k) = renameItem (σ.extend k) ∘ renameItem (compact u i k) := by
    funext a;simp only [renameItem,entry,ofLex_toLex,Function.comp_apply,Atlas.coding,Addr.map_map]
  have f0 : σ.extend k 0 = 0 := by simp [Atlas.extend,r k]
  have g0 : restore u i k 0 = 0 := by simp [restore]
  have f1 : σ.extend k (k+2) = σ.name k k+2 := by unfold Atlas.extend;split <;> omega
  have g1 : restore u i k (k+2) = i := by unfold restore;split_ifs <;> omega
  rw [z,← List.map_map,← f1,← fence_map _ f0,(symbol_mono (σ.mono k)).lt_iff_lt,
    ← (symbol_mono (restore_strict p.before p.direct.1.left)).lt_iff_lt (a:=fence (k+2)),
    fence_map _ g0,g1]
  rw [Function.comp_apply,id_eq] at e
  rw [e]

theorem Stem.inspect (p : Stem A u i j k) (o : A.Ordered) (r : Anchored σ) :
    ∃ z, i < z ∧ z ≤ j ∧ (∀ a ∈ rows A (i+1) z, fence i < a) ∧ Exit (fence i) (rows A z j) ∧
      (∀ x, Direct A i x → x < j → (Elevated A i x ↔ x < z)) ∧
      σ.read A i = toLex (rename (σ.coding u i k) (rows A i z),rename (σ.coding u i k) (rows A z j)) := by
  obtain ⟨z,b,l,h,e,a⟩ := actual_cut o p.block
  refine ⟨z,b,l,h,e,a,?_⟩
  rw [p.read,Atlas.tree,rows_split _ b.le l,rows_cons b]
  simp only [rename,List.map_append,List.map_cons,List.cons_append]
  apply separate
  · intro t e
    obtain ⟨t,c,rfl⟩ := List.mem_map.mp e
    exact (p.fence_iff r (by rw [rows_split _ b.le l,rows_cons b];simp [c])).mpr (h _ c)
  intro t W q
  cases g : rows A z j with
  | nil => rw [g] at q;contradiction
  | cons y V =>
    rw [g,List.map_cons] at q
    rw [← (List.cons.inj q).1]
    apply le_of_not_gt
    exact mt (p.fence_iff r (by rw [rows_split _ b.le l,g];simp)).mp (e _ _ g).not_gt

theorem inner_size (o : A.Ordered) (p : RootRange A s i j) (r : Direct A i x) (h : x < j) :
    ∃ z ≤ j, RootRange A (records A x) x z ∧ z-x < j-i := by
  obtain ⟨z,a,b⟩ := find_root o p r.1.left h
  exact ⟨z,a,b,by have := r.1.left;omega⟩

end
end R5Z.Fee.Pieces.Forest
