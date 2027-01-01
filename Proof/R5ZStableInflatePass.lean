import R5ZStableInflateSlots

/-! 无附高表上的双向遍历。最高档两门均关，低接在首槽前返回，保护遍只在根上改表。 -/
set_option maxHeartbeats 1600000
namespace R5ZStableInflate
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
variable {x z n k i : ℕ} {R B T : Stack} {c : Column} {D F : Forest} {L : List Patch}

/-- 前 k 槽裸且 k≤2，首次超额即 addPath 取位处。 -/
theorem send_at (z p : ℕ) (b : Column) (h : b.length ≤ 2)
    (nil : ∀ e ∈ b, e.2 = Tree.empty) (Y : Forest) (T : Column)
    (stop : b.length = 2 ∨ Y ≠ Tree.empty) :
    send (priceRow z (b ++ (p,Y)::T)) two = some p := by
  let r := priceRow z (b ++ (p,Y)::T)
  have keys0 : keys (priceRow z b) = fee b.length := by
    rw [keys,priceRow,List.map_map]
    conv_rhs => rw [fee,← List.map_const' (l:=b)]
    apply List.map_congr_left
    intro a m;change relKey z a.2 = _;rw [nil _ m];rfl
  have e : keys r = fee b.length ++ relKey z Y :: keys (priceRow z T) := by
    rw [show r = priceRow z b ++ (p,relKey z Y)::priceRow z T by simp [r,priceRow],keys_append,keys0];rfl
  have fl : (fee b.length).length = b.length := List.length_replicate
  have l : b.length < (keys r).length := by simp [e,fl]
  have low : cutQuery (keys r) b.length ≤ two := by
    rw [cutQuery,e,List.take_append_of_le_length fl.ge,List.take_of_length_le fl.le,
      nu_of_noninc (sorted_fee _)]
    exact (strictMono_nat_of_lt_succ gt).monotone h
  have high : two < cutQuery (keys r) (b.length+1) := by
    rw [cutQuery,e,List.take_append,List.take_of_length_le (by omega),fl,Nat.add_sub_cancel_left]
    change two < nu (fee b.length ++ [relKey z Y])
    by_cases y : Y = Tree.empty
    · rw [stop.resolve_right (not_not.mpr y),y];exact high_fee 0
    have y' : Tree.empty < relKey z Y := relKey_empty_lt (a:=0) (Forest.empty_lt y)
    rw [nu_append_singleton,nu_of_noninc (sorted_fee _),nuStep]
    have drop : (fee b.length).reverse.dropWhile (fun y => decide (y < relKey z Y)) = [] := by
      rcases (show b.length = 0 ∨ b.length = 1 ∨ b.length = 2 by omega) with t|t|t <;>
        simp [t,fee,List.replicate_succ,y']
    rw [drop];exact List.Lex.rel y'
  have n2 : Noninc two := sorted_fee 2
  have eq : pos r two = b.length := by
    refine le_antisymm (cursor_le_of_lt_cutQuery n2 l high) (le_of_not_gt ?_)
    intro a
    exact ((cursor_spec _ _ n2).2 (a.trans l)).not_ge ((cutQuery_mono _ a).trans low)
  change send r two = _
  rw [PhysBT.send,if_neg (lt_irrefl _),BT.g,rest,eq]
  simp [r,priceRow]

theorem send_bar (x z n : ℕ) : send (priceRow z (bar x (n+3))) two = some x :=
  send_at z x (bar x 2) (by simp [bar]) (fun _ m => congrArg Prod.snd (List.mem_replicate.mp m).2)
    Tree.empty (bar x n) (.inl rfl)

theorem public_chain (a : Ladder 0 z R) (l : i ≤ R.length) : Public ([]::R) i := by
  induction i with
  | zero => exact .stop
  | succ i ih =>
    have s := split_get (List.getElem?_eq_getElem (l := R) (i := i) l)
    have m := (a.slot s).1
    rw [List.length_take,min_eq_left (Nat.le_of_lt l),Nat.zero_add] at m
    apply Walk.next (Nat.lt_succ_self i) _ (ih (Nat.le_of_lt l))
    rw [PhysBT.read,List.getElem?_cons_succ,List.getElem?_eq_getElem l,Option.getD_some,m]
    exact send_bar _ _ _

def TopIdle (E : Forest) : Prop := ∀ P c T, E.cols = P ++ c::T →
  (∀ e ∈ c, e.2 = Tree.empty) ∧ mark (priceRow P.length c) = none ∧ pureTop P.length c (forest T) = none

def LowIdle (E : Forest) : Prop := ∀ c ∈ E.cols, ∀ e ∈ c, e.2 = Tree.empty

theorem top_idle (k : ℕ) : TopIdle (original k) := by
  rintro (_|⟨b,P⟩) c T e
  · obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨by simp,rfl,no_pure k []⟩
  have h := (List.cons.inj e).2
  cases P with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    refine ⟨fun _ m => congrArg Prod.snd (List.mem_replicate.mp m).2,unmarked _ _ _,?_⟩
    simp [pureTop,unmarked,Tree.cols]
  | cons => simp at h

theorem low_idle (a : Ladder x z R) : LowIdle (forest ([]::R)) := by
  intro c m e v
  rcases List.mem_cons.mp m with rfl|m
  · contradiction
  obtain ⟨P,T,h⟩ := List.mem_iff_append.mp m
  rw [(a.slot h).1] at v
  exact congrArg Prod.snd (List.mem_replicate.mp v).2

/-- 保护正向自末列向前，逆向先还原根再访问余列。二者在非根处都查原件。 -/
def TailIdle (R : Stack) : Prop := ∀ P c T, R = P ++ c::T →
  (∀ e ∈ c, e.2 = Tree.empty) ∧ menu (1+P.length) (forest T) = []

theorem tail_idle (k : ℕ) : TailIdle [bar 0 (k+3)] := by
  rintro (_|⟨b,P⟩) c T e
  · obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨fun _ m => congrArg Prod.snd (List.mem_replicate.mp m).2,by simp [menu,Tree.cols]⟩
  simp at e

/-- 这里只定义物理三遍在上述分支上的图。输入和输出都是含真实空根的表。 -/
def Inflate (E J : Forest) : Prop := ∃ R T,
  E = forest ([]::R) ∧ J = forest ([]::T) ∧ TopIdle E ∧ TailIdle R ∧
  PhysBT.body 0 R = forest R ∧ Descend (forest R) (menu 0 (forest R)) (forest T) ∧ LowIdle J

def Deflate (J E : Forest) (L : List Patch) : Prop := ∃ R T,
  J = forest ([]::T) ∧ E = forest ([]::R) ∧ LowIdle J ∧ PhysBT.body 0 T = forest T ∧
  execute [] [] (forest T) = some L ∧ finalBody 0 (forest T) L = forest R ∧ TailIdle R ∧ TopIdle E

theorem inflate (a : Ladder 0 0 R) (l : R.length = k+1) :
    Inflate (decodeHead (letter k)) (forest ([]::R)) := by
  rw [decoded]
  exact ⟨[bar 0 (k+3)],R,rfl,rfl,top_idle _,tail_idle _,
    (Ladder.step (Ladder.nil (x:=1) (n:=k+1))).body,a.image l,low_idle a⟩

theorem deflate (a : Ladder 0 0 R) (l : R.length = k+1)
    (run : execute [] [] (forest R) = some L) : Deflate (forest ([]::R)) (decodeHead (letter k)) L := by
  obtain ⟨_,g,_,_,_,eq,_⟩ := a.native_result (by intro y;rw [y] at l;contradiction)
  obtain rfl := Option.some.inj (g.symm.trans run)
  rw [Nat.zero_add,l] at eq
  rw [decoded];exact ⟨[bar 0 (k+3)],R,rfl,rfl,low_idle a,a.body,g,eq,tail_idle _,top_idle _⟩

end R5ZStableInflate
