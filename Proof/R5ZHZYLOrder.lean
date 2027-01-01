import R5ZHZYLEqual
/-! 在 Ground 的同一预执行上改写 R5WReselectOrder。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5ZHZYL.Order
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WFreeze (smallLt)
open HeadClock R4Forest R5WDescent R5WRegister R5WLogic R5WChoose
open R5WInternal R5WPool R5WBranches R5WCode R5WHistory R5WRebase R5WGoodPart
open R5WLetterRows (Root Store input mother height Frame)
open R5ZHZYL.Front (Data Located dataAt finger)
open R5WLetterOrder (extra query)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : Nat → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : Nat} {D : Decoder n} {Q : Extra n}
  {M : Bare.Ground V} {ℓ : ℕ}
  (X : Request M R D Q ℓ) (u : Fin (n+1)) (B : Data X.audit X.letters u)
local notation "H₀" => M.toHeadData

def Represents (c : X.C) (z : X.rows.Occ) (k v : Num V) :=
    X.audit.tails z u k = ↑c ∧ Frame R (mother H₀ R z.val.1) (finger X.audit u z.val.1 z.val.2 k) v ∧
    let q := dataAt X.audit u z.val.1 z.val.2 k v
    B.len c = R5WLetterRows.count R q ∧ ∀ j, j < R5WLetterRows.count R q →
      Store R H₀ z.val.1 (numeral H₀ (R5WLetterRows.child R q j)) (B.kid c j)

structure Row (c : X.C) where
  o : X.rows.Occ
  k : Num V
  v : Num V
  read : Represents X u B c o k v
  ok : ∀ i, R5WLetterRows.Check R n (X.d i)
  cut : R5WLetterRows.Cut R (num H₀ (n-u.val)) (phys R (mother H₀ R o.val.1))
    (height R (mother H₀ R o.val.1) (finger X.audit u o.val.1 o.val.2 k))

theorem of_located (ok : ∀ i, R5WLetterRows.Check R n (X.d i)) (h : Located X.audit X.letters u B)
    {c : X.C} (a : Used X.audit u c) : Nonempty (Row X u B c) := by
  obtain ⟨z,k,v,t⟩ := h c a
  exact ⟨z,k,v,t,ok,Rows.cut X u ok z t.1⟩

local notation "ma" => X.mat
local notation "ph" => X.ph
local notation "run₀" => X.run
open R5WTerminal (Transfer Script Tapes Scale)
namespace Row
variable {X u B} {c d : X.C} (A : Row X u B c) (E : Row X u B d)
  {j k f g b : Num V}
abbrev z := mother H₀ R A.o.val.1
abbrev t := finger X.audit u A.o.val.1 A.o.val.2 A.k
abbrev q := dataAt X.audit u A.o.val.1 A.o.val.2 A.k A.v
abbrev atCol (j : Num V) := R5WLetterRows.pos R A.q j
abbrev w (j : Num V) := R5WLetterRows.child R A.q j
abbrev arg (f j : Num V) := R5WLetterOrder.pack R (A.w j) (phys R A.z) f

theorem size : B.len c = R5WLetterRows.count R A.q := A.read.2.2.1

theorem loc_eq (j : Num V) : loc R (A.w j) = site R (height R A.z A.t) (R.S (phys R A.z)) (A.atCol j) :=
  A.read.2.1.loc R (Rows.source X A.o).2.2.1 _ _

theorem root (h : j < B.len c) : Root R A.z A.t (num H₀ (n-u.val)) (A.atCol j) :=
  R5WLetterRows.atRoot R (h.trans_eq A.size)

theorem under : ∃ a : O H₀, R5WTerminal.Under R H₀ A.o.val.1 a := by
  exact R5WCrossOpen.under ma ph run₀ (X.picked A.o)

theorem covers (fall : ∀ i j, i < j → Earlier R (X.d j) (X.d i)) (h : j < B.len c) :
    Covered R X.d (R5WLetterOrder.place R (A.arg f j)) := by
  obtain ⟨i,src⟩ := (Rows.source X A.o).2.1
  have walk := A.read.2.1.1
  rw [src] at walk
  have seen := walk_layer R (X.src.inspect i) walk
  rw [A.read.2.1.2.2.2.2.1,R.left_pair,A.read.2.1.2.2.2.2.2] at seen
  simp only [arg,R5WLetterOrder.place,R5WLetterOrder.pack,R.left_pair,Covered,R5WBranches.word,R5WBranches.base,col,A.loc_eq,
    site,layer,R5WPool.bottom,R.right_pair]
  exact ⟨(A.root h).2.1,i,nonzero X.src fall i,seen⟩
theorem direct (h : j < B.len c) (cap : Cap R A.z f b) : R5WLetterOrder.Direct R (A.arg f j) b := by
  simp only [R5WLetterOrder.Direct,R5WLetterOrder.index,arg,R5WLetterOrder.place,R5WLetterOrder.par,R5WLetterOrder.tab,R5WLetterOrder.pack,R.left_pair,R.right_pair,R5WBranches.base,
    R5WBranches.word,col,A.loc_eq,site,layer,R5WPool.bottom]
  exact ⟨trivial,(A.root h).2.2,cap⟩

theorem cell (h : j < B.len c) (film : Tapes R X.d) {a : O H₀} (low : R5WTerminal.Under R H₀ A.o.val.1 a) :
    let y := B.kid c j
    Point R a (first X).name (fun _ => false) (loc R (A.w j)) y ∧
    ((first X).name y = ⊥ → InPool R X.d (A.w j) ∧ y = numeral H₀ (A.w j)) ∧
    ((first X).name y ≠ ⊥ → Transfer R H₀ A.o.val.1 a y (loc R (A.w j)) ∧
      ∀ f b, Script R H₀ y (cursor X y) f (R.S b)) := by
  intro y
  have hj := h.trans_eq A.size
  have real := Rows.real X u A.ok A.o A.read.1 A.read.2.1 hj (A.read.2.2.2 _ hj)
  have root := A.root h
  have hd : head R (A.w j) = get R (height R A.z A.t) (A.atCol j) := by
    simp only [head,R5WBranches.word,col,A.loc_eq,site,layer,R.left_pair,R.right_pair]
  have bare : R5WMixed.Bare R (loc R (A.w j)) := by
    change R.right (get R (head R (A.w j)) R.zero) = R.zero
    rw [hd];exact (A.cut.2.2.2 _ root.2.1 root.1 root.2.2).1
  rcases real.2.2 with ⟨_,e,m,t⟩|⟨p,_,r,_,v⟩
  · have ip : InPool R X.d (A.w j) := (inPool_iff H₀ R X.d _).mpr (by rw [e] at m;exact m)
    exact ⟨⟨iff_of_true (X.src.atRoot R ip).closed t,iff_of_true bare rfl,fun _ => rfl,
      t.trans_le bot_le,by simp⟩,fun _ => ⟨ip,e⟩,fun no => (no t).elim⟩
  obtain ⟨f,l⟩ := (Rows.source X A.o).1
  have loc' := A.loc_eq j
  have pick := X.picked A.o
  obtain ⟨val,_,_,eq,_⟩ := R5WCrossStep.layer_of ma ph run₀ X.src X.pool pick l
  have down := R5WCrossStep.frame_below R val A.read.2.1 (num H₀ (n-u.val)) root.2.1
  obtain ⟨live,b,t,_,_,_,_,slot,path,sel,_,_,_,_,_,_,_,ld,ly,_,_,tag⟩ :=
    R5WCrossStep.open_source ma ph run₀ pick l down r v
  have nt : (first X).name y ≠ ⊥ := by rw [show (first X).name y = _ from tag];exact WithBot.coe_ne_bot
  have no : ¬ R5WMixed.Shut R (loc R (A.w j)) := by
    intro s
    rw [R5WMixed.Shut,loc',site,layer,R.left_pair,R.left_pair,R.right_pair] at s
    have ip := (inPool_iff H₀ R X.d _).mpr (Rows.closed_member X pick l A.read.2.1 s).2
    have id : A.w j = R5WLetterPay.child R A.z A.v (A.atCol j) := R5WLetterRows.address_eq R _ _ _ _ _
    exact Rows.pool_shut X ip p (id ▸ (show Reply R (head R (A.w j)) p from r))
  refine ⟨⟨iff_of_false no nt,iff_of_true bare rfl,fun _ => rfl,tag.trans_le
    (WithBot.coe_le_coe.mpr (low _ _ slot).le),by simp⟩,fun d => (nt d).elim,
    fun _ => ?_⟩
  obtain ⟨_,zero⟩ := R5WCrossOpen.zero_slot ma ph run₀ sel
  refine ⟨⟨by rw [R5WFreeze.address_eq R ly];rfl,by rw [R5WFreeze.address_eq R ly];exact down.2.1.2.1,
    ⟨_,(R5WFreeze.Load.slot R ly).mpr ((R5WFreeze.Load.slot R ld).mp zero)⟩,
    fun _ _ h => .inl (R5WCrossStep.prefix_slot ma ph run₀ pick path
      ((R5WFreeze.Load.slot R ld).mpr ((R5WFreeze.Load.slot R ly).mp h)))⟩,?_⟩
  exact R5WCrossOpen.script ma ph run₀ X.src X.pool film live ly down.2.1 (down.2.2.1.symm.trans eq)

include A in
theorem member (film : Tapes R X.d) (h : j < B.len c) (t : (first X).name (B.kid c j) = ⊥) :
    (pool X).member (B.kid c j) := by
  obtain ⟨_,low⟩ := A.under
  obtain ⟨ip,e⟩ := (A.cell h film low).2.1 t
  rw [e];exact (inPool_iff H₀ R X.d _).mp ip

theorem byName {x y : Old V} (l : (first X).name x ≠ ⊥) (r : (first X).name y ≠ ⊥) :
    ((first X).name x < (first X).name y → (first X).key x < (first X).key y) ∧
    ((first X).key x < (first X).key y → (first X).name x ≤ (first X).name y) := by
  obtain ⟨a,hx⟩ := WithBot.ne_bot_iff_exists.mp l
  obtain ⟨b,hy⟩ := WithBot.ne_bot_iff_exists.mp r
  rw [← hx,← hy,WithBot.coe_lt_coe,WithBot.coe_le_coe]
  unfold first at hx hy ⊢
  rw [X.mat.table] at hx hy ⊢
  exact named_key R X.read (i := cursor X x) (j := cursor X y)
    ((R5WFreeze.label_iff R).mp hx.symm) ((R5WFreeze.label_iff R).mp hy.symm)

theorem mixed (film : Tapes R X.d) (colors : Colours R D X.d) (hj : j < B.len c) (hk : k < B.len d)
    {a : O H₀} (l : R5WTerminal.Under R H₀ A.o.val.1 a) (r : R5WTerminal.Under R H₀ E.o.val.1 a)
    {s : O H₀ → Num V} (v : Scale R H₀ A.o.val.1 a f b s) (w : Scale R H₀ E.o.val.1 a g b s) :
    R5WLetterOrder.priced R D (A.arg f j) (E.arg g k) b ↔ key X (B.kid c j) < key X (B.kid d k) := by
  obtain ⟨x,p,m⟩ := A.cell hj film l
  obtain ⟨y,q,t⟩ := E.cell hk film r
  simp only [R5WLetterOrder.priced,R5WLetterOrder.atSite,arg,R5WLetterOrder.pack,R5WLetterOrder.place,R5WLetterOrder.tab,R.left_pair,R.right_pair]
  refine letter_mixed R x y ⟨?_,?_,fun u h _ =>
    byName (X := X) u h⟩
  · intro h u
    obtain ⟨aa,e⟩ := p h
    obtain ⟨bb,d⟩ := q u
    rw [e,d];exact (X.cmp _ _ aa bb).symm
  intro h u _
  obtain ⟨i,o⟩ := m h
  obtain ⟨n,z⟩ := t u
  have inc := i.inc n v w
  have ls := R5WTerminal.spelling i v (o f b)
  have rs := R5WTerminal.spelling n w (z g b)
  have cols := columns_of_printed R colors inc ls.body rs.body X.ord
  have price := cols.open_key R X.top X.read (Spelling.roots R X.top colors inc ls rs) i.real n.real
  rw [i.atSite,n.atSite] at price
  unfold first
  rw [X.mat.table]
  exact price
end Row
variable {X u B}
theorem equalAt (film : Tapes R X.d) {c d : X.C} (A : Row X u B c) (E : Row X u B d) {j : Num V}
    (h : smallLt H₀ j (B.len c)) (l : smallLt H₀ j (B.len d)) :
    same X (B.kid c j) (B.kid d j) ↔ key X (B.kid c j) = key X (B.kid d j) := by
  exact eq X (A.member film ((R5WKeys.num_order X.names _ _ R.less).mp h))
    (E.member film ((R5WKeys.num_order X.names _ _ R.less).mp l))

variable {X : Request M R D ((R5WLetterOrder.extra D).and Q) ℓ} {B : Data X.audit X.letters u}
  (fall : ∀ i j, i < j → Earlier R (X.d j) (X.d i))
include fall

theorem weak {c : X.C} (A : Row X u B c) {i j : Num V} (l : i ≤ j) (h : j < B.len c) :
    key X (B.kid c j) ≤ key X (B.kid c i) := by
  obtain ⟨f,cap,inc,idt⟩ := R5WRebase.identity R X.names (append_of R X.names X.cert X.src X.old fall) A.z
  have hi := l.trans_lt h
  obtain ⟨_,film,_⟩ := R5WTapes.checked X.names X.history X.old fall X.src.marked
  have colors := (R5WRebase.checked R X.names (R5WTapes.terminal X.history) X.old fall X.src.marked).2.2.2.1
  obtain ⟨_,low⟩ := A.under
  obtain ⟨_,scale⟩ := R5WCrossOpen.scale X.mat (X.ph) X.run (Rows.picked X A.o) low (i := f) le_rfl idt
  have w := (R5WLetterOrder.checked X.names X.history X.old fall X.src.marked (A.covers fall hi) (A.direct hi cap)
    (A.covers fall h) (A.direct h cap)).2
  refine le_of_not_gt (mt (A.mixed A film colors hi h low low scale scale).mpr ?_)
  simp only [Row.arg,R5WLetterOrder.pack,R5WLetterOrder.place,R5WLetterOrder.tab,R5WLetterOrder.index,R5WLetterOrder.par,R.left_pair,R.right_pair,R5WBranches.word,col,A.loc_eq,
    site,layer] at w
  have p : A.atCol i ≤ A.atCol j := by
    rcases l.eq_or_lt with rfl|lt
    · exact le_rfl
    exact (R5WLetterRows.strict R lt (h.trans_eq A.size)).le
  exact w trivial trivial trivial p.not_gt inc
end
end R5ZHZYL.Order
