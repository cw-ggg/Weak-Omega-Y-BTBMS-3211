import R5ZHistEntryForward
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

open R5Z.HistStart.Bare
variable {m : ℕ} {L : List Patch}

theorem leafKeep (n : ℕ) :
    let D := forest [[(0,forest [bar 1 1])],bar 0 (n+3)]
    Put [] [] [relKey 1 (forest [bar 1 1])] D D ∧ Put [] [] (fee (n+3)) D D := by
  intro D
  let r := [relKey 1 (forest [bar 1 1])]
  have key : KeyOK 0 r := ⟨List.pairwise_singleton _ _,leafBig 1,by
    intro a m;rw [List.mem_singleton.mp m];exact ⟨forest [bar 0 1],rfl⟩⟩
  constructor
  · obtain ⟨g,x,s⟩ := port_exists key
    have gate : Allowed 0 [] D r := by
      refine ⟨?_,by intro _ e;contradiction⟩
      rw [port,if_neg (by simp [hit,priceRow,cutQuery,keys,nu,r])];simp [BT.g,rest,priceRow]
    have off : test 0 r 1 [(0,forest [bar 1 1])] = false := by decide
    have e : top 0 r D.cols = [] := by simp [D,top,spanHigh,Tree.cols,forest,off]
    refine ⟨gate,g,x,s,.inl ⟨rfl,?_⟩⟩
    rw [List.length_nil,e];exact empty_fixed _ _
  obtain ⟨g,x,s⟩ := port_exists (key_fee 0 n)
  have z := (Blocks.draw (n := n) (k := 0) (R := []) (T := []) rfl rfl).first
  refine ⟨leafGate _ _,g,x,s,.inl ⟨rfl,?_⟩⟩
  rw [List.length_nil,show top 0 (fee (n+3)) D.cols = _ from z.symm]
  exact leafFixed rfl g x s

theorem portUnique (p : g.x=j.x) (s : g.s=j.s) : g=j := by
  cases g;cases j
  dsimp only [Port.s] at s
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp s
  cases p;rfl

theorem putUnique (d : Formed D) (f : Put A b s D F) (h : Put A b s D H) : F = H := by
  obtain ⟨_,g,x,e,t⟩ := f
  obtain ⟨_,j,y,r,u⟩ := h
  obtain rfl := portUnique (x.trans y.symm) (e.trans r.symm)
  rcases t with ⟨rfl,t⟩|⟨a,P,U,i,t,m,rfl⟩ <;> rcases u with ⟨rfl,u⟩|⟨c,R,V,k,u,n,rfl⟩
  · rfl
  · rw [c,HistRun.unpack] at t
    exact (k.ne (close_same u t)).elim
  · rw [a,HistRun.unpack] at u
    exact (i.ne (close_same t u)).elim
  have z := close_same t u
  obtain rfl : P=R := Tree.node.inj z
  obtain rfl := (introduce_unique _ _ _ d).unique m n
  rfl

theorem Blocks.down (h : Blocks 0 n (k+1) R) (ord : M.Pairwise (· < ·))
    (spec : ∀ s, s ∈ M ↔ s = [relKey 1 (forest [bar 1 1])] ∨ ∃ j, n ≤ j ∧ j ≤ n+k ∧ s = fee (j+3)) :
    ∀ F, Down [] [] (forest [[(0,forest [bar 1 1])],bar 0 (n+k+3)]) M F ↔ F = forest R := by
  induction k generalizing n R M with
  | zero =>
    have e : M = [fee (n+3),[relKey 1 (forest [bar 1 1])]] := by
      apply List.Pairwise.eq_of_mem_iff ord (by simp [leafBig])
      intro s
      rw [spec];simp only [List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro (rfl|⟨j,l,u,rfl⟩)
        · exact .inr rfl
        exact .inl (by rw [show j=n by omega])
      rintro (rfl|rfl)
      · exact .inr ⟨n,le_rfl,le_rfl,rfl⟩
      exact .inl rfl
    rw [e,h.unique (blocks_step.mpr ⟨[],rfl,rfl⟩)]
    have f := h.good.1.1
    rw [h.unique (blocks_step.mpr ⟨[],rfl,rfl⟩)] at f
    intro F
    constructor
    · rintro ⟨G,⟨H,a,b⟩,c⟩
      change H = _ at a
      subst H
      obtain rfl := putUnique f b (leafKeep n).1
      exact putUnique f c (leafKeep n).2
    rintro rfl
    exact downCons (downCons (M := []) rfl (leafKeep n).1) (leafKeep n).2
  | succ k ih =>
    have mem := (spec _).mpr (.inr ⟨n,le_rfl,by omega,rfl⟩)
    cases M with
    | nil => contradiction
    | cons s M =>
      obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ord
      have le : fee (n+3) ≤ s := by
        rcases (spec _).mp List.mem_cons_self with rfl|⟨j,l,_,rfl⟩
        · exact (leafBig _).le
        exact (strictMono_nat_of_lt_succ Bare.gt).monotone (by omega)
      obtain rfl := (List.mem_cons.mp mem).resolve_right (fun m => (lt _ m).not_ge le)
      obtain ⟨U,rfl,u⟩ := blocks_step.mp h
      obtain ⟨T,t⟩ := existsBlocks 0 (n+1) (k+1)
      rw [show n+k.succ=n+1+k by omega]
      have rest : ∀ q, q ∈ M ↔ q = [relKey 1 (forest [bar 1 1])] ∨ ∃ j, n+1 ≤ j ∧ j ≤ n+1+k ∧ q = fee (j+3) := by
        intro q
        constructor
        · intro m
          rcases (spec _).mp (List.mem_cons_of_mem _ m) with e|⟨j,l,b,rfl⟩
          · exact .inl e
          have := (strictMono_nat_of_lt_succ Bare.gt).lt_iff_lt.mp (lt _ m)
          exact .inr ⟨j,by omega,by omega,rfl⟩
        rintro (rfl|⟨j,l,b,rfl⟩)
        · exact (List.mem_cons.mp ((spec _).mpr (.inl rfl))).resolve_left (leafBig _).ne'
        exact (List.mem_cons.mp ((spec _).mpr (.inr ⟨j,by omega,by omega,rfl⟩))).resolve_left
          ((strictMono_nat_of_lt_succ Bare.gt) (by omega : n+3<j+3)).ne'
      intro F
      constructor
      · rintro ⟨G,v,w⟩
        rw [(ih t sorted rest _).mp v] at w
        exact putUnique t.good.1.1 w (blockPut t u)
      rintro rfl
      exact downCons ((ih t sorted rest _).mpr rfl) (blockPut t u)

theorem Blocks.canonical (h : Blocks 0 0 (k+1) R) :
    let D := forest [[(0,forest [bar 1 1])],bar 0 (k+3)]
    ∀ F, Down [] [] D (menu 0 D) F ↔ F = forest R := by
  intro D
  have y := h.down (menu_order 0 D) (by intro s;unfold D;rw [sourceMenu];simp)
  rw [Nat.zero_add] at y;exact y
theorem Blocks.forward (h : Blocks 0 0 (k+1) R) :
    let D := forest [[(0,forest [bar 1 1])],bar 0 (k+3)]
    Down [] [] D (menu 0 D) (forest R) := (h.canonical _).mpr rfl
end R5Z.HistEntry
