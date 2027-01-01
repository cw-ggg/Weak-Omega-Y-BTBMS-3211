import R5ZFrontBTReturnTop

/-! 低遍可改变附高。至首个外号前，非空槽保证两裸发送已停在本槽或更早。 -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
open R5ZStableProtectBT (LiftSlots LowPost CanLow match_slot stays_empty Unwrap)
open R5ZSupportBT (shrink word_remove removeBase)
open R5Z.HistRun (Fit fit_append fit_cons fit_shift unpack cols_inj)
variable {A B P R T U : Stack} {n z p u i : ℕ} {a b c l : Column} {F G H V X : Forest}

def Stops (z : ℕ) (b c : Column) := ∃ l p H K a d, b = l ++ (p,H)::a ∧ c = l ++ (p,K)::d ∧ p < z

theorem stops (st : Stops z b c) (e : ℕ) (R T : Stack) (s t : List Atom) :
    shrink z (gwordCols e (b::R) ++ s) = shrink z (gwordCols e (c::T) ++ t) := by
  obtain ⟨l,p,H,K,a,d,rfl,rfl,h⟩ := st
  obtain ⟨L,r⟩ := final_layout e [] l
  have k (H : Forest) (a : Column) (R : Stack) (s : List Atom) :
      shrink z (gwordCols e ((l ++ (p,H)::a)::R) ++ s) = shrink z (L ++ [finalAtom e l p]) := by
    change shrink z (gwordAt e (forest ([] ++ (l ++ (p,H)::a)::R)) ++ s) = _
    rw [full_layout,r];simp only [List.append_assoc,List.cons_append]
    exact saturated h (final_parent _ _ _) _ _
  rw [k,k]

def Within (z r : ℕ) (b : Column) := ∀ q, PhysBT.send (priceRow r b) two = some q → z ≤ q

theorem within (r : ℕ) (a : ∀ e ∈ b, z ≤ e.1) : Within z r b := by
  intro q e
  rw [PhysBT.send,if_neg (lt_irrefl _),g,rest,List.head?_drop] at e
  obtain ⟨v,m,rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨d,b,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? m)
  exact a d b

theorem Blocked.push (a : Blocked z A) (v : Within z A.length b) : Blocked z (A ++ [b]) := by
  refine ⟨a.1,by simp;have := a.2.1;omega,?_⟩
  intro i h l q e
  rcases lt_or_ge i A.length with k|k
  · rw [PhysBT.read,List.getElem?_append_left k] at e;exact a.2.2 i h k q e
  have eq : i = A.length := by simp at l;omega
  subst i
  rw [PhysBT.read,List.getElem?_append_right le_rfl,Nat.sub_self] at e
  exact v q e

theorem slots_stop (r : ℕ) (a : LiftSlots A b c) (h : ∀ e ∈ l, z ≤ e.1) :
    Stops z (l ++ b) (l ++ c) ∨ Within z r (l ++ b) := by
  induction b generalizing c l with
  | nil => rw [List.append_nil];exact .inr (within _ h)
  | cons v b ih =>
    obtain ⟨p,H⟩ := v
    obtain ⟨K,m⟩ := match_slot (i:=0) (p:=p) (H:=H) a.1 rfl
    obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp (show c.head? = some (p,K) by rw [List.head?_eq_getElem?];exact m)
    by_cases k : p < z
    · exact .inl ⟨_,_,_,_,_,_,rfl,rfl,k⟩
    have j : ∀ e ∈ l ++ [(p,H)], z ≤ e.1 := by
      intro e g
      rcases List.mem_append.mp g with g|g
      · exact h e g
      obtain rfl := List.mem_singleton.mp g;exact le_of_not_gt k
    by_cases empty : H = Tree.empty
    · have f : H = K := cols_inj (by rw [show H.cols = [] by rw [empty];rfl,← (stays_empty (a.2 0 p H K rfl rfl)).mp (by rw [empty];rfl)])
      subst K
      have t := ih (c:=T) ⟨(List.cons.inj a.1).2,fun i => a.2 (i+1)⟩ j
      rw [List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append] at t;exact t
    right;intro q e
    rw [low_common (by simp [Noninc,two]) le_rfl r p l b [] empty empty] at e
    exact within r j q e

def Same (z : ℕ) (a b : List Atom) :=
  ∀ s t, shrink z s = shrink z t → shrink z (a ++ s) = shrink z (b ++ t)

theorem Same.append {r t x y : List Atom} (a : Same z r t) (b : Same z x y) : Same z (r ++ x) (t ++ y) := by
  intro s u e;rw [List.append_assoc,List.append_assoc];exact a _ _ (b _ _ e)

theorem Same.cons {r t : List Atom} (a : Same z r t) (u : Atom) : Same z (u::r) (u::t) := by
  intro s t' e;rw [List.cons_append,List.cons_append,shrink_cons,shrink_cons,a _ _ e]

theorem same_slots (e : ℕ) (g : b.map Prod.fst = c.map Prod.fst)
    (h : ∀ (i p : ℕ) (H K : Forest), b[i]? = some (p,H) → c[i]? = some (p,K) →
      Same z (gwordCols (e+1) H.cols) (gwordCols (e+1) K.cols)) :
    Same z (gwordCol e b) (gwordCol e c) ∧ Same z (gwordLater e b) (gwordLater e c) := by
  induction b generalizing c with
  | nil =>
    have q : c = [] := List.map_eq_nil_iff.mp g.symm
    subst c;exact ⟨fun _ _ y => shrink_congr y _,fun _ _ y => shrink_congr y _⟩
  | cons v b ih =>
    obtain ⟨p,H⟩ := v
    obtain ⟨K,m⟩ := match_slot (i:=0) (p:=p) (H:=H) g rfl
    obtain ⟨T,rfl⟩ := List.head?_eq_some_iff.mp (show c.head? = some (p,K) by rw [List.head?_eq_getElem?];exact m)
    have t := (ih (c:=T) (List.cons.inj g).2 (fun i => h (i+1))).2
    have j := h 0 p H K rfl rfl
    rw [←gwordAt.eq_1,←gwordAt.eq_1,R5ZPaste.node_cols,R5ZPaste.node_cols] at j
    rw [gwordCol,gwordCol,gwordLater,gwordLater]
    exact ⟨(j.append t).cons _,(j.append t).cons _⟩

theorem low_same (v : Blocked z A) (m : LowPost A R T) (e : ℕ) :
    Same z (gwordCols e R) (gwordCols e T) := by
  induction m generalizing e with
  | nil => exact fun _ _ a => shrink_congr a _
  | @cons A R T U b c f h t k ih it =>
    have g : LiftSlots (A ++ [b]) b c := ⟨f,h⟩
    rcases slots_stop (l:=[]) A.length g (by simp) with d|d
    · exact fun _ _ _ => stops d _ _ _ _ _
    have y := v.push (b:=b) d
    have a : Within z A.length c := by
      intro q a
      apply d q
      rw [g.send _ []];exact a
    have zc := v.push a
    have eq : U = T := (k.resolve_right (fun ⟨_,flag,_⟩ => zc.off v.2.1 (by simp) flag.1)).2
    subst U
    rw [gwordCols,gwordCols]
    exact (same_slots e f (fun i p H K r s => ih i p H K r s y (e+1))).1.append (it zc _)

theorem low_block (v : Blocked z A) (m : LowPost A R T) : cutBody z (forest T) = cutBody z (forest R) := by
  have y := low_same v m 0 [] [] rfl
  rw [List.append_nil,List.append_nil] at y
  apply congrArg top;apply gword_injective
  rw [word_remove,word_remove];exact y.symm

theorem slots_duo (g : LiftSlots A (duo u p) c) : c = duo u p := by
  apply R5ZStableProtectBT.slot_eq g.1 rfl
  intro i q H K V a b d
  obtain rfl := (Prod.mk.inj (Option.some.inj (a.symm.trans d))).2
  have y : H = Tree.empty := by
    have m := List.mem_of_getElem? a
    simp [duo] at m
    rcases m with m|m <;> exact m.2
  exact (stays_empty (g.2 i q H K a b)).mp (by rw [y];rfl) |>.trans (by rw [y];rfl)

theorem unwrap {v : Bool} (f : Fit (n+1) (forest R)) (m : Unwrap n b v T R) :
    Contains (n+1) (forest R) (forest T) := by
  unfold Unwrap at m
  split at m
  · rename_i h
    dsimp only at m
    split at m
    · subst R;exact .refl _ _
    obtain ⟨P,W,j,y,rfl⟩ := m
    have k := (R5ZStableProtectBT.split_fit f rfl).2
    intro X a _
    rcases a.separate k with v|v
    · have g := v.moveMany (Nat.le_succ n) 1
      have pre : (shift n 1 (forest P)).cols <+: T.tail := by rw [j];exact (HistRun.read_high _ _ _ _).1
      obtain ⟨Y,h',q⟩ := g.extend (G:=forest T.tail) pre
      obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp h
      exact ⟨_,at_cons.mpr (.inr (.inr h')),q⟩
    split at y
    · obtain ⟨L,rfl⟩ := List.head?_eq_some_iff.mp h
      rw [List.tail_cons] at y
      rw [show lowColumn n b::L = (lowColumn n b :: HistRun.top (n+1) R5ZStableProtectBT.one L) ++
        (shift (n+1) ((HistRun.top (n+1) R5ZStableProtectBT.one L).length+1) W).cols from congrArg _ y]
      exact ⟨_,(v.moveMany le_rfl (lowColumn n b::HistRun.top (n+1) R5ZStableProtectBT.one L).length).prepend,
        List.prefix_refl _⟩
    subst W;exact ⟨_,v,List.prefix_refl _⟩
  rw [m.2];exact .refl _ _

theorem low_from (h : CanLow n A R) (v : LowPost A R T) (pos : 0 < A.length) :
    Contains A.length (forest R) (forest T) := by
  induction h generalizing T with
  | nil => cases v;exact .refl _ _
  | @cons n A R b _ _ test ih it =>
    cases v with
    | @cons _ _ T U _ c f slots t action =>
      have g : LiftSlots (A ++ [b]) b c := ⟨f,slots⟩
      intro X m ne
      rcases at_cons.mp m with ⟨u,p,rfl,rfl⟩|⟨p,Y,a,y⟩|y
      · obtain rfl := slots_duo g
        have b := block_duo pos u p
        obtain rfl := (action.resolve_right (fun ⟨_,flag,_⟩ => b.off le_rfl (by simp) flag.1)).2
        exact ⟨_,at_cons.mpr (.inl ⟨u,p,rfl,(low_block b t).symm⟩),List.prefix_refl _⟩
      · obtain ⟨i,r⟩ := List.mem_iff_getElem?.mp a
        obtain ⟨Z,k⟩ := match_slot f r
        have step := ih (p,Y) a (slots i p Y Z r k) (by simp)
        change Contains (A ++ [b]).length (forest Y.cols) (forest Z.cols) at step
        rw [List.length_append,List.length_singleton,unpack,unpack] at step
        obtain ⟨W,l,e⟩ := step X y ne
        exact ⟨_,at_cons.mpr (.inr (.inl ⟨_,_,List.mem_of_getElem? k,l⟩)),e⟩
      have prev := it c g t (by simp)
      rw [List.length_append,List.length_singleton] at prev
      have last : Contains (A.length+1) (forest T) (forest U) := by
        rcases action with ⟨_,rfl⟩|⟨v,flag,w⟩
        · exact .refl _ _
        obtain ⟨fit,_,bound⟩ := (test c g).2 T t v flag
        exact unwrap fit (R5ZStableProtectBT.wrap_back fit bound w)
      obtain ⟨W,i,e⟩ := prev.trans last X y ne
      exact ⟨_,at_cons.mpr (.inr (.inr i)),e⟩


theorem low_root (h : CanLow 0 [[]] R) (v : LowPost [] ([]::R) T) :
    Contains 1 (forest R) (forest T.tail) := by
  cases v with
  | @cons _ _ _ _ _ c eq _ rest action =>
    have zero : c = [] := List.map_eq_nil_iff.mp eq.symm
    subst c
    have off : ¬∃ b, R5ZStableProtectBT.Flag [] [] b := by
      rintro ⟨b,a⟩;exact (List.not_lt_nil _ a.pos)
    obtain rfl := (action.resolve_right (fun ⟨_,flag,_⟩ => off ⟨_,flag⟩)).2
    exact low_from h rest (by simp)

theorem three_from {D K : Forest} {L : List HistRun.Patch}
    (p : R5ZFrontBTGate.Provisional H) (seed : R5ZStableProtectBT.Seed [] [] D)
    (low : CanLow 0 [[]] D.cols) (post : LowPost [] ([]::D.cols) V.cols)
    (e : HistRun.execute [] [] D = some L) (rows : R5ZStableManyBT.RowsOK [[]] (HistRun.finalBody 0 D L))
    (pre : R5ZStableProtectBT.Pre R5ZStableProtectBT.ReadGuard [[]] (HistRun.finalBody 0 D L).cols K.cols)
    (r : R5ZStableCrownBT.UndoRoot (forest ([]::K.cols)) (R5ZStableBT.decodeHead H)) :
    Contains 1 (tail (R5ZStableBT.decodeHead H)) (tail V) := by
  have f := low_root low post
  rw [unpack] at f
  exact (restore_from p seed e rows pre r).trans f
end R5ZFrontBTReturn
