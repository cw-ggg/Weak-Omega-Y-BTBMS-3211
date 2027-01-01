import R5ZHistEntryTick
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g : Port} {j : ℕ} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem Blocks.level (h : Blocks x n k R) (l : n ≤ j) (hi : j < n+k) :
    ∃ P y T, R = P ++ bar y (j+3) :: T := by
  induction k generalizing x n R with
  | zero => omega
  | succ k ih =>
    obtain ⟨U,rfl,u⟩ := blocks_step.mp h
    rcases l.eq_or_lt with rfl|l
    · exact ⟨[_],x,U,rfl⟩
    obtain ⟨P,y,T,e⟩ := ih u l (by omega)
    rw [e];exact ⟨_::_::P,y,T,rfl⟩

theorem Blocks.key (h : Blocks 0 n (k+1) R) (l : n ≤ j) (hi : j ≤ n+k) :
    fee (j+3) ∈ menu 0 (forest R) := by
  have f : ((forest R).cols.head?.bind fun a => PhysBT.parent (priceRow 1 a) 0) = some 0 := by
    obtain ⟨_,rfl,_⟩ := blocks_step.mp h;rfl
  rw [menu,if_pos f]
  obtain ⟨P,y,T,rfl⟩ := h.level l (by omega)
  let z := 1+P.length
  have last : (priceRow z (bar y (j+3)))[j+2]? = some (y,Tree.empty) := by
    rw [row_eq,bill,List.getElem?_map,fee,List.getElem?_replicate];simp
  have full : due (priceRow z (bar y (j+3))) (j+2) = fee (j+3) := by
    rw [due,cutQuery,row_eq,keys_bill,fee,List.take_replicate,min_self];exact nu_of_noninc (sorted_fee _)
  rw [← full]
  exact actual_key (here _ P _ T) last (full.symm ▸ high_fee j) (full.symm ▸ early_fee _ _)

/-- 每个增长键都有对应写入，且没有别的写入。 -/
def Full (n k : ℕ) (L : List Patch) : Prop := L.length = k ∧
  (∀ t ∈ L, ∃ j, n ≤ j ∧ j < n+k ∧ Written j (n+k-j) t) ∧
  (∀ j, n ≤ j → j < n+k → ∃ t ∈ L, Written j (n+k-j) t)

theorem Blocks.run (h : Blocks 0 n (k+1) R) (ord : M.Pairwise (· < ·))
    (key : ∀ s ∈ M, KeyOK 0 s) (all : ∀ j, n ≤ j → j < n+k → fee (j+3) ∈ M) :
    ∃ L, exec [] [] M (forest R) = some L ∧ Full n k L := by
  induction M generalizing n k R with
  | nil =>
    obtain rfl : k=0 := by by_contra! y;exact List.not_mem_nil (all n le_rfl (by omega))
    exact ⟨[],rfl,by simp [Full]⟩
  | cons s M ih =>
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp ord
    have kp := key s List.mem_cons_self
    have ks : ∀ q ∈ M, KeyOK 0 q := fun q m => key _ (List.mem_cons_of_mem _ m)
    by_cases act : s = fee (n+3) ∧ 0<k
    · obtain ⟨rfl,more⟩ := act
      cases k with
      | zero => omega
      | succ k =>
        obtain ⟨t,eq,r⟩ := h.tick
        have rest : ∀ j, n+1 ≤ j → j < n+1+k → fee (j+3) ∈ M := by
          intro j l b
          exact (List.mem_cons.mp (all j (by omega) (by omega))).resolve_left
            ((strictMono_nat_of_lt_succ Bare.gt) (show n+3 < j+3 by omega)).ne'
        obtain ⟨L,y,a,v,c⟩ := ih r.2.2.2 sorted ks rest
        rw [HistRun.unpack] at y
        rw [show n+1+k=n+k.succ by omega] at v c
        refine ⟨t::L,?_,by simp [a],?_,?_⟩
        · rw [exec_step,eq]
          change (exec [] [] M (t.result 0)).bind (fun W => some (t::W)) = _
          rw [r.2.2.1,y];rfl
        · intro u m
          rcases List.mem_cons.mp m with rfl|m
          · exact ⟨n,le_rfl,by omega,by rw [Nat.add_sub_cancel_left];exact r⟩
          obtain ⟨j,l,b,w⟩ := v _ m
          exact ⟨_,by omega,b,w⟩
        intro j l b
        rcases l.eq_or_lt with rfl|l
        · exact ⟨_,List.mem_cons_self,by rw [Nat.add_sub_cancel_left];exact r⟩
        obtain ⟨u,m,w⟩ := c _ l b
        exact ⟨_,List.mem_cons_of_mem _ m,w⟩
    have rest : ∀ j, n ≤ j → j < n+k → fee (j+3) ∈ M := by
      intro j l b
      have first := (List.mem_cons.mp (all n le_rfl (by omega))).resolve_left (fun y => act ⟨y.symm,by omega⟩)
      rcases List.mem_cons.mp (all j l b) with v|v
      · exact ((less _ first).not_ge (((strictMono_nat_of_lt_succ Bare.gt).monotone (by omega : n+3 ≤ j+3)).trans_eq v)).elim
      exact v
    obtain ⟨L,y,r⟩ := ih h sorted ks rest
    exact ⟨L,by rw [exec_step,h.idle kp act];exact y,r⟩
end R5Z.HistEntry
