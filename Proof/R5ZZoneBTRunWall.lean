import R5ZZoneBTRunCodec
import R5ZBTMaterialProper

/-! 双裸的底子树。非空查询可到达旧零，但不能到达其余旧列。
    递归沿用 R5ZBTMaterialInside.Wall.fix 的列地址归纳。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
variable {r i j k p q : ℕ} {E F : Forest} {c o : ColAddr} {a : Column} {f : ℕ → ℕ}
    {π : List (ℕ × ℕ)} {cs ds : List Column}

def Above (r p : ℕ) := p = 0 ∨ r ≤ p

def Fence (E : Forest) (r : ℕ) (c : ColAddr) := ∀ i o, r ≤ i → c.resolve 0 i = some o →
  (∃ p, E.colAt o = some (pair p)) ∨ (∀ p ∈ parents E o, Above r p)

theorem Fence.next (h : Fence E r c) (v : (∃ p, E.colAt c = some (pair p)) ∨
    (∀ p ∈ parents E c, Above r p)) {d : ColAddr} (n : d.num 0 = c.num 0 + 1)
    (t : d.resolve 0 (c.num 0) = some c) : Fence E r d := by
  intro i o l e
  have u := ColAddr.resolve_lt e
  rcases (show i ≤ c.num 0 by omega).eq_or_lt with eq|lt
  · rw [eq] at e;obtain rfl := Option.some.inj (e.symm.trans t);exact v
  exact h i o l ((ColAddr.resolve_of_resolve_lt t lt).trans e)

theorem Fence.path (h : Fence E r c) (ok : InL E) {W : List Key} (ne : W ≠ [])
    (v : Above r p) (g : GPath E c W p j) : Above r j := by
  induction g with
  | refl => exact v
  | @tail i j _ e ih =>
    have l := ih.resolve_left (Nat.ne_of_gt (Nat.zero_le j |>.trans_lt (edge_lt ok.1 e)))
    obtain ⟨o,u,a⟩ := (read_edge _ _ _ _ _).mp e
    rcases h _ _ l u with ⟨_,t⟩|t
    · exact .inl (zero_send ne t a).1
    rw [read_g] at a;exact t _ (List.mem_of_getElem? a)

theorem Fence.high (h : Fence E r c) (std : IsStd E) (a : (parents E c)[0]? = some p)
    (s : r ≤ p) : ∀ q ∈ parents E c, Above r q := by
  intro q m
  obtain ⟨k,g⟩ := List.mem_iff_getElem?.mp m
  clear m
  induction k generalizing q with
  | zero => rw [← Option.some.inj (a.symm.trans g)];exact .inr s
  | succ k ih =>
    have l := (List.getElem?_eq_some_iff.mp g).1
    have j : k < (parents E c).length := by omega
    have w := List.getElem?_eq_getElem j
    have path := to_along ((std_inL std).2.2.2.1 c (mem_colAddrs_of_parents g) _ _ g) rfl
    rw [cutStart,if_neg (by omega),Nat.add_sub_cancel,w,Option.getD_some] at path
    exact h.path (std_inL std) (query_nonempty (by omega) l.le) (ih _ w) path

theorem Fence.succ (h : Fence E r (atCol π i)) (v : (∃ p, E.colAt (atCol π i) = some (pair p)) ∨
    (∀ p ∈ parents E (atCol π i), Above r p)) : Fence E r (atCol π (i+1)) :=
  h.next v (by simp [ColAddr.num,Nat.add_assoc]) (same_resolve _ (Nat.lt_succ_self _))

theorem Fence.inner (h : Fence E r c) (v : ∀ p ∈ parents E c, Above r p) (i : ℕ) :
    Fence E r (atCol (EntryAddr.mk c i).heightPath 0) :=
  h.next (.inr v) (by simp [ColAddr.num,EntryAddr.heightPath,Nat.add_assoc])
    (EntryAddr.resolve_host (e:=⟨c,i⟩) (List.prefix_refl _))

theorem Fence.fix {ts : List Column} (std : IsStd E) (fix : ∀ p, Above r p → f p = p)
    (h : Fence E r (atCol π ds.length)) (g : r ≤ (atCol π ds.length).num 0)
    (e : E.forestAt π = some F) (k : F.cols = ds ++ (cs ++ ts))
    (hi : ∀ a ∈ cs, stays r a = true) : Tree.map f (.node cs) = .node cs := by
  induction cs using (measure mass).wf.induction generalizing π ds F ts with
  | h cs ih =>
    cases cs with
    | nil => rfl
    | cons a cs =>
      rw [List.cons_append] at k
      have l := hi a (.head _)
      have y := address e k
      have t : ∀ p ∈ parents E (atCol π ds.length), Above r p := by
        cases a with
        | nil => contradiction
        | cons u v =>
          exact h.high std (p:=u.1) (by rw [parents,y];rfl) (of_decide_eq_true l)
      have colEq : Tree.mapCol f a = a := by
        rw [treeMapCol_eq_map];conv => rhs;rw [← List.map_id a]
        apply List.map_congr_left
        intro u m
        refine Prod.ext (fix _ (t u.1 (by rw [parents,y];exact List.mem_map_of_mem m))) ?_
        obtain ⟨j,b⟩ := List.mem_iff_getElem?.mp m
        let z : EntryAddr := ⟨atCol π ds.length,j⟩
        have ht : E.forestAt z.heightPath = some u.2 := by
          rw [EntryAddr.heightPath,Tree.forestAt_append]
          change (E.forestAt π).bind _ = _
          rw [e,Option.bind_some];simp [z,Tree.forestAt,k,b]
        have high : ∀ a ∈ u.2.cols, stays r a = true := by
          intro d m
          obtain ⟨i,n⟩ := List.mem_iff_getElem?.mp m
          obtain ⟨q,H,ts,rfl,v⟩ := condI_col_D7 (std_inL std).2.1 (e:=z) (j:=i)
            (col:=d) (by rw [Tree.colAt,ht];exact n)
          exact decide_eq_true (g.trans v)
        have len : r ≤ (atCol z.heightPath 0).num 0 := by
          simp [z,ColAddr.num,EntryAddr.heightPath] at g ⊢;omega
        have sub := ih _ (inner_lt m cs) (ds:=[]) (h.inner t j) len ht (ts:=[]) (by simp) high
        change Tree.map f u.2 = u.2
        generalize u.2 = U at sub ⊢;cases U;exact sub
      have next : F.cols = (ds ++ [a]) ++ (cs ++ ts) := by simp [k]
      have hn : Fence E r (atCol π (ds ++ [a]).length) := by
        rw [List.length_append,List.length_singleton];exact h.succ (.inr t)
      have len : r ≤ (atCol π (ds ++ [a]).length).num 0 := by
        simp [ColAddr.num] at g ⊢;omega
      have tailEq := ih cs (rest_lt a cs) hn len e next (List.forall_mem_cons.mp hi).2
      rw [Tree.map,Tree.node.injEq] at tailEq
      rw [Tree.map,Tree.mapCols,colEq,tailEq]

end R5ZZoneBTRun
