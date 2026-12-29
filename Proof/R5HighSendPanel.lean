import R5HighSendFrame

/-! 后切成员只需来自首切选集。扫描沿用完整高及身体的原生相对比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace R5HighSend
open OmegaY.PTO.Gap Thin Reduct HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WBranches R5WFreeze R5WHistory R5WCode R5KProgram
open R5WCrossStep (Below depth)
open R5WChanges (Copy lookup used query count Boundary Diff)
open R5WReselectSend (Record Check Bill Scan)
open R5WRender (entire originAt)
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {u : Num V → Old V} {L : Old V → Prop} {n : ℕ} {D : Decoder n}
  {x y f h : Old V} {z w s t v i j k r : Num V}
theorem Facts.row (X : Facts R H D u L) (p : L x) (load : Load R H x z f) : R5WKeys.Row R D H x z := by
  obtain ⟨j,s,v,m⟩ := frame X p load
  have val := m.valid
  have eq := m.src
  have ls := m.listed
  have att := m.attached
  obtain ⟨u,v,_,a,b⟩ := R5WCrossStep.Valid.walk R val
  rw [eq] at v
  have ok := X.cert R _ (X.src.marked j).1
  have t := R5WKeys.walk_at R ok v
  rw [← a,← b] at t
  have w := ok.2.2 _ t.1 _ t.2.1 t _ val.2.1
  have l (i) (e : R.S i < len R (head R z)) :=
    (w i (((R5WBlocks.lt_next R).mpr le_rfl).trans e)).2 e
  refine ⟨?_,fun i _ e => le_of_not_gt (fun r => l i e (.inl r)),fun i _ e q r => l i e (.inr ⟨q.symm,r⟩)⟩
  intro i lo hi
  have lt : phys R z < len R s := by rw [att.1];exact R5WBlocks.shift_strict R _ val.2.1
  have layer := (((X.src.inspect j).layer ls).2 _ lt (base_le R _ _)).1
  have atZ : get R s (phys R z) = head R z := att.2.2 _ val.2.1
  obtain ⟨k,kl,h,_,_,reg,_⟩ := layer.2.2 i (by rw [atZ];exact hi)
  rw [atZ] at h reg
  have old : Prior R s (phys R z) (phys R z) k := by
    apply reg
    by_cases t : R.right (get R (head R z) R.zero) = R.zero
    · rw [R5WFreeze.start,if_pos t] at lo;exact .inl ((R5WBlocks.next R).mp lo)
    exact .inr t
  obtain ⟨b,e⟩ := X.toStock.prior X.src X.pool p load m.lines
    ((X.src.simple j).simple ls lt) layer.2.1 kl le_rfl old
  exact ⟨k,b,h,e⟩


open R5WKeys (lengthAt suffix cell Parts TextOrder Complete)
variable {E A B K : Type} [LinearOrder E] [LinearOrder A] [LinearOrder B] [LinearOrder K]
  {X : Facts R H D u L} {T : E → Fibre H (WithBot K) (O H)}
  {p : Parts H A B} {cut : E → Old V → Num V} {g e : E}

/-- `cut` 是物理长度。转为全前缀价格时才归约。 -/
structure Panel (X : Facts R H D u L) (p : Parts H A B)
    (T : E → Fibre H (WithBot K) (O H)) (cut : E → Old V → Num V) where
  ord : TextOrder R H A
  top : Complete R ord p
  scale : R5WRender.Scale R ord K
  first : ∀ g e, g < e → ∀ x, (T e).member x → L x
  lower : ∀ e x, (T e).member x → L x → R5WFreeze.start R (address R H x) ≤ cut e x
  bound : ∀ e x, (T e).member x → L x → cut e x ≤ lengthAt R H x
  name : ∀ e x, (T e).name x = R5WFreeze.label R H x (cut e x)
  key : ∀ e x, (T e).key x = ↑(scale.value (x,.cut (cut e x)))
  size : ∀ e x, (T e).size x = HeadClock.cast H (R5WCrossSize.weight R (address R H x))

abbrev reduced (R : RawModel (Tests V)) (D : Decoder n) (p : Parts H A B) :=
  R5WPrices.normal R D H p.height

/-- 相邻切的左右阈值规则。若整个交集没有付费，规则为空。 -/
def Pulse (R : RawModel (Tests V)) (D : Decoder n) (p : Parts H A B)
    (T : E → Fibre H (WithBot K) (O H)) (cut : E → Old V → Num V) :=
  ∀ g e, Adjacent g e → ∀ x, (T e).member x → cut g x ≠ cut e x →
    cut g x < lengthAt R H x ∧ ∀ y, (T e).member y → ∀ i, i < lengthAt R H y →
      (i < cut g y ↔ Diff (reduced R D p y (R.S i)) (reduced R D p x (R.S (cut g x)))) ∧
      (i < cut e y ↔ ¬ Diff (reduced R D p x (R.S (cut g x))) (reduced R D p y (R.S i)))

namespace Panel
variable (M : Panel X p T cut)
include M

theorem read (q : L x) : R5WPrices.Reads R D (R5WPrices.col R H x) (p.height x) (lengthAt R H x) := by
  obtain ⟨z,f,load⟩ := X.toStock.loaded q
  obtain ⟨_,_,_,a⟩ := frame X q load
  obtain ⟨ok,laws,_⟩ := R5WLinkPrices.checked_layers R X.names X.history.finalCheck X.old X.fall
  exact R5WLinkPrices.row (X.ordered q) ok.sound laws M.top (a.support q load)

theorem lowerAt (m : (T e).member x) (q : L x) (l : Load R H x z f) :
    R5WFreeze.start R z ≤ cut e x := by
  have t := M.lower _ _ m q
  rwa [address_eq R l] at t

theorem consult (m : (T e).member x) (q : L x) (l : cut e x < lengthAt R H x) :
    ∃ a, R5WFreeze.consult R H x (cut e x) a := by
  obtain ⟨z,f,load⟩ := X.toStock.loaded q
  rw [lengthAt,address_eq R load] at l
  obtain ⟨a,h,_⟩ := R5WKeys.logged load (X.row q load) (M.lowerAt m q load) l
  exact ⟨a,h⟩

theorem nameAt (m : (T e).member x) (q : L x) : (T e).name x =
    R5WChanges.label (suffix R H p.height x (cut e x) R.zero) := by
  rw [M.name,R5WKeys.now]
  exact R5WKeys.label_at R _ (M.consult m q)

theorem keyAt (e : E) (x y : Old V) : (T e).key x < (T e).key y ↔
    R5WChanges.Before (suffix R H p.height x (cut e x)) (suffix R H p.height y (cut e y))
      (p.body x) (p.body y) := by
  rw [M.key,M.key,WithBot.coe_lt_coe,R5WRender.cut_lt M.top]

/-- 条件 H 在冻结重标后仍给整个首头的不增。 -/
theorem decrease (m : (T e).member x) (q : L x) (l : cut e x < lengthAt R H x) :
    cell R H p.height x (R.S (cut e x)) ≤ cell R H p.height x (cut e x) := by
  unfold R5WKeys.cell
  rw [if_pos l]
  split
  · rename_i r
    obtain ⟨z,f,load⟩ := X.toStock.loaded q
    have t := M.read q
    rw [lengthAt,R5WPrices.col,address_eq R load] at t
    rw [lengthAt,address_eq R load] at r
    exact WithBot.coe_le_coe.mpr (R5WKeys.row_order load (X.row q load) (X.ordered q) t
      (M.lowerAt m q load) r)
  exact bot_le

variable (pay : Pulse R D p T cut) (adj : Adjacent g e)
include pay adj

theorem changed (m : (T e).member x) (ne : cut g x ≠ cut e x) :
    cut e x = R.S (cut g x) := by
  obtain ⟨lt,q⟩ := pay _ _ adj _ m ne
  have t := q x m
  have l : cut g x < cut e x := (t _ lt).2.mpr (R5WKeys.diff_irrefl _)
  refine le_antisymm (le_of_not_gt fun h => ?_) ((R5WBlocks.next R).mpr l)
  have v := M.first _ _ adj.1 _ m
  have a := h.trans_le (M.bound _ _ m v)
  exact (t _ a).2.mp h (((M.read v).short ((R5WBlocks.next R).mpr a)).rise
    ((R5WBlocks.lt_next R).mpr le_rfl))

variable (sub : ∀ x, (T e).member x → (T g).member x)
include sub

def edit (M : Panel X p T cut) (pay : Pulse R D p T cut) (adj : Adjacent g e)
    (sub : ∀ x, (T e).member x → (T g).member x) : R5WChanges.Edit R (T g) (T e) A B where
  row x := suffix R H p.height x (cut g x)
  new x := suffix R H p.height x (cut e x)
  body := p.body
  before x y _ _ := M.keyAt _ x y
  after x y _ _ := M.keyAt _ x y
  oldName x m := M.nameAt (sub _ m) (M.first _ _ adj.1 _ m)
  name x m := M.nameAt m (M.first _ _ adj.1 _ m)
  weak x m := by
    rw [R5WKeys.now,R5WKeys.now]
    by_cases h : cut g x = cut e x
    · rw [h]
    rw [M.changed pay adj m h]
    exact M.decrease (sub _ m) (M.first _ _ adj.1 _ m) (pay _ _ adj _ m h).1

theorem shift {C : Events V E} (data : R5WChoose.TableData C T) (b : Label H) :
    Shift (T g) (T e) b := by
  apply R5WModelReview.Change.shift _ data
  apply (M.edit pay adj sub).change
  by_cases moves : ∃ x, (T e).member x ∧ cut g x ≠ cut e x
  case neg =>
    left
    intro x m
    have eq := not_not.mp (fun h => moves ⟨x,m,h⟩)
    simp only [edit,eq]
  obtain ⟨x,m,ne⟩ := moves
  obtain ⟨l,q⟩ := pay _ _ adj _ m ne
  let W := reduced R D p x (R.S (cut g x))
  refine .inr ⟨W,⟨?_⟩⟩
  intro y my
  have v := M.first _ _ adj.1 _ my
  by_cases fixed : cut g y = cut e y
  · refine .inl ⟨by simp only [edit,fixed],?_⟩
    intro z hz
    simp only [edit,R5WKeys.now] at hz
    have ly := (R5WKeys.live R p.height y (cut g y)).mp (hz ▸ WithBot.coe_ne_bot)
    rw [R5WKeys.second R _ hz]
    refine ⟨_,_,_,((M.read v).short ((R5WBlocks.next R).mpr ly)).push,?_,?_⟩
    · rcases R.cases_num (cut g y) with h|⟨j,h⟩
      · rw [h,R5WPrices.zero_word]
        have t := ((M.read (M.first _ _ adj.1 _ m)).short ((R5WBlocks.next R).mpr l)).rise
          (i := R.zero) ((R5WBlocks.lt_next R).mpr (R5WBlocks.zero_le R _))
        rwa [R5WPrices.zero_word] at t
      rw [h]
      have jg : j < cut g y := by rw [h,R5WBlocks.lt_next]
      exact (q _ my _ (jg.trans ly)).1.mp jg
    exact not_not.mp (fun h => ((q _ my _ ly).2.mpr h).ne fixed)
  obtain ⟨ly,_⟩ := pay _ _ adj _ my fixed
  have rising : cut g y < cut e y := by rw [M.changed pay adj my fixed,R5WBlocks.lt_next]
  have eq : reduced R D p y (R.S (cut g y)) = W := by
    rcases R5WPrices.tri R D X.names p y x (R.S (cut g y)) (R.S (cut g x)) with lt|eq|lt
    · exact ((q _ my _ ly).1.mpr lt).false.elim
    · exact eq
    exact ((q _ my _ ly).2.mp rising lt).elim
  obtain ⟨z,hz⟩ := WithBot.ne_bot_iff_exists.mp ((R5WKeys.live R p.height y _).mpr ly)
  refine .inr ⟨by simp only [edit,M.changed pay adj my fixed,R5WKeys.next],z,reduced R D p y (cut g y),
    R5WPrices.count R D (R5WPrices.col R H y) (R.S (cut g y)) (cut g y),
    (R5WKeys.now R _ _ _).trans hz.symm,?_⟩
  rw [R5WKeys.second R _ hz.symm,← eq]
  exact ((M.read v).short ((R5WBlocks.next R).mpr ly)).push

#print axioms shift
end Panel
end
end R5HighSend
