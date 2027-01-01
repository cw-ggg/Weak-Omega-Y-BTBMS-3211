import R5TranslatorSeeds

/-! 统一译码器的双侧空隙。参数与森林父号均从零起。 -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace R5ZCheckCross
open R5Series R5Series.Figure R5Translator
open R5Global.Power (low)
open BTBMS (Forest Column Tree)
variable {s : List ℕ} {x : Forest} {p q : Data} {K k : ℕ}

def edge (K : ℕ) : Forest := .node (Program.header K ++ [[(0,.empty),(0,.empty),(0,.empty)]])

def limitY (K : ℕ) := [1,K+4,2,K+6,4,10]

def Bound (K : ℕ) (p : Data) : Prop :=
  p.1 < low (K+1) → p.1 < limitY K ∧ p.2 < edge K

theorem beforeNine (K : ℕ) : Nine.ordinary K .mother < edge K := by
  change Tree.cmpCols compare (Nine.ordinary K .mother).cols (edge K).cols = .lt
  simp only [Nine.ordinary,edge,Program.header,R5TriProbe.L,Tree.cols,List.cons_append,List.nil_append]
  rw [Tree.cmpCols,Tree.cmpCol_self,Tree.cmpCols,Tree.cmpCol_self]
  rfl

theorem atMost (e : EqualRank p.1 p.2) (b : low k ≤ p.1) (u : p.1 ≤ Nine.weak k .mother) : Bound K p := by
  intro t
  have l : k ≤ K := by
    by_contra! d
    have h : low (K+1) ≤ low k := by
      rcases (show K+1 ≤ k from d).eq_or_lt with rfl|j
      · exact le_rfl
      exact (show low (K+1) < low k from .cons (.rel (by omega : K+1+4 < k+4))).le
    exact t.not_ge (h.trans b)
  have v : p.1 ≤ Nine.weak K .mother := by
    rcases l.eq_or_lt with rfl|j
    · exact u
    exact u.trans (show Nine.weak k .mother < Nine.weak K .mother from .cons (.rel (by omega : k+4 < K+4))).le
  exact ⟨v.trans_lt (.cons (.cons (.cons (.cons (.cons (.rel (by decide : 9 < 10))))))),
    ((Gate.le e (Nine.equalRank Nine.ranks K .mother)).mp v).trans_lt (beforeNine K)⟩

theorem window (e : EqualRank p.1 p.2) (w : R5Global.Power.Window k p.1) : Bound K p :=
  atMost e w.2.1 (w.2.2.le.trans (le_of_not_gt (List.prefix_append (R5Global.Power.high k) [9]).le))

theorem underEight (e : EqualRank p.1 p.2) (b : R5Global.Power.high k ≤ p.1)
    (u : p.2 < (Ord.V (k+1) 2).val.val) : Bound K p :=
  atMost e ((le_of_not_gt (List.prefix_append (low k) [2,k+6,4]).le).trans b)
    (((Gate.lt e (Gate.eight k)).mpr u).trans
      (show R5PointWeak.A (k+4) ++ [8] < Nine.weak k .mother from
        List.Lex.append_left _ (.rel (by decide : 8 < 9)) _)).le

theorem archBound (h : Gate.Arch.Shape k false p) : Bound K p := by
  apply underEight h.outer.rank (Integration.above h)
  cases h with
  | good a => exact (All.double a).below
  | power a b c => exact (Gate.Zero.point a b.short.1 c).2.2.2.trans (All.double a.good).below
  | high a g d l u => exact ((Gate.Arch.high (Gate.Fall.marked a g d.short l) u).short
      (Gate.Fall.marked a g d.short l)).2
  | point v _ _ n => exact (v.short n).2
  | @lower _ _ _ n _ _ _ _ _ v _ _ d l =>
    exact (Gate.Fall.point (v.floor n) (v.cap_four n) d.short.1 l).2.2.2.trans (v.cap_four n)

theorem nestedBound (h : Nest.Inside k p) : Bound K p := by
  have a : R5Global.Power.high k ≤ p.1 := h.matched.header.symm.trans_le (le_of_not_gt (List.take_prefix _ _).le)
  apply underEight h.rank a
  cases h with
  | start v => exact (All.double v.good).below
  | attach m f z l =>
    obtain ⟨j,r⟩ := m.path
    obtain rfl : j = k := r.good.tier.1.symm.trans f
    exact (Nest.insert m f z.matched l).2.trans (All.double r.good).below

open OmegaY.PTO (rho child)
open OmegaY.Expansion.Dynamics (GeneratedExpr)

theorem childBound {y : GeneratedExpr} (v : y.val.val ≠ []) (n : ℕ) :
    (child y n).val.val < y.val.val := (R5Global.less _ _).mp (OmegaY.PTO.child_lt _ v n)

theorem rowBound (k n : ℕ) : (wrow (k+1) n).val.val < Nine.weak k .mother := by
  rw [Program.w_val,Program.w,List.replicate_succ]
  cases n with
  | zero => exact .cons (.cons (.cons (.cons (.cons .nil))))
  | succ n => rw [List.replicate_succ];exact .cons (.cons (.cons (.cons (.cons (.rel (by decide : 4 < 9))))))

theorem low_le {t : List ℕ} (h : t.take 2 = low k) : low k ≤ t :=
  h.symm.trans_le (le_of_not_gt (List.take_prefix _ _).le)

theorem programBound (a : Program.Key) : Bound K (Program.weak a,Program.ordinary a) := by
  have e := program_rank (Program.yb a)
  cases a with
  | seed k => exact atMost e (k:=k) le_rfl (le_of_not_gt (List.prefix_append (low k) [2,k+6,4,9]).le)
  | five k => exact atMost e (k:=k) (low_le rfl) (show Program.weak (.five k) < Nine.weak k .mother from
      .cons (.cons (.cons (.cons (.cons (.rel (by decide : 5 < 9))))))).le
  | row k n =>
    apply atMost e (k:=k) (low_le rfl)
    exact (Program.w_val k n).symm.trans_le (rowBound k n).le
  | first k n =>
    cases n with
    | zero => exact atMost e (k:=k) (low_le rfl) (le_of_not_gt (List.prefix_append (Program.v k) [4,9]).le)
    | succ n =>
      obtain ⟨_,l⟩ := Program.bridge_pre k n
      apply atMost e (k:=k) (low_le (by dsimp only;rw [l];rfl))
      change Program.weak (.first k (n+1)) ≤ _
      rw [← Program.weak_val]
      refine (childBound (y:=three (k+1) (n+1)) (by rw [val_three];simp) 1).le.trans ?_
      rw [val_three,stem,List.replicate_succ]
      apply le_of_lt
      cases n with
      | zero => exact .cons (.cons (.cons (.cons (.cons (.rel (by decide : 3 < 9))))))
      | succ n => rw [List.replicate_succ];exact .cons (.cons (.cons (.cons (.cons (.rel (by decide : 4 < 9))))))
  | inner k n m =>
    obtain ⟨_,l⟩ := Program.inner_pre k n m
    apply atMost e (k:=k) (low_le (by dsimp only;rw [l];rfl))
    change Program.weak (.inner k n m) ≤ _
    rw [← Program.weak_val]
    exact ((childBound (y:=wrow (k+1) n) (by rw [Program.w_val];simp [Program.w,Program.v]) (m+1)).trans (rowBound k n)).le

theorem ladderBound {t : ℕ} (v : 1 ≤ t ∧ t ≤ 9) (a : Option ℕ)
    (e : EqualRank (Ladder.weak t k a) x) : Bound K (Ladder.weak t k a,x) := by
  have r := R5Global.Layers.ladder (k:=k) (t:=t) (by omega) a
  apply atMost e (k:=k) (low_le (by
    change (Ladder.weak t k a).take 2 = _
    have g := congrArg (List.take 2) r;rw [List.take_take] at g;exact g))
  have l : Ladder.word t k ≤ Nine.weak k .mother := by
    rcases v.2.eq_or_lt with rfl|m
    · exact le_rfl
    exact (show Ladder.word t k < Nine.weak k .mother from .cons (.cons (.cons (.cons (.cons (.rel m)))))).le
  cases a with
  | none => exact l
  | some n =>
    let y := R5Series.high (k+1) t (by omega)
    have z : y.val.val = Ladder.word t k := high_val _
    change Ladder.weak t k (some n) ≤ _
    rw [Ladder.weak,← z,OmegaY.Expansion.Dynamics.next_run]
    exact (childBound (y:=y) (by rw [z];simp [Ladder.word,R5PointWeak.X]) n).le.trans (z.trans_le l)

theorem singleBound (k : ℕ) (a : Option ℕ) : Bound K (Single.weak k a, Single.ordinary k a) := by
  have e := single_rank ((Single.graph _ _).mpr ⟨k,a,rfl,rfl⟩)
  have h : (Single.weak k a).take 2 = low k := by
    cases a with
    | none => rfl
    | some n =>
      obtain ⟨_,v⟩ := OmegaY.Expansion.Dynamics.next_prefix (Single.W k).val (Nat.zero_le n)
      rw [OmegaY.Expansion.Dynamics.next_zero,Single.W_val] at v
      rw [← Single.y_eq];change (OmegaY.Expansion.Dynamics.next (Single.W k).val n).val.take 2 = _
      rw [← v];rfl
  apply atMost e (low_le h)
  have l : (Single.W k).val.val ≤ Nine.weak k .mother := by
    rw [Single.W_val];exact le_of_not_gt (List.prefix_append [1,k+4,2] [k+6,4,9]).le
  change Single.weak k a ≤ _
  rw [← Single.y_eq];cases a with
  | none => exact l
  | some n => exact (childBound (y:=Single.W k) (by rw [Single.W_val];simp) n).le.trans l

theorem peaksBound (h : peaks.toOrdinary s = some x) : Bound K (s,x) := by
  have e := peaks.sound h
  rw [peaks_iff,rows_iff,combined_iff,R5Translator.graph] at h
  rcases h with ((((⟨a,rfl,rfl⟩|⟨k,a,rfl,rfl⟩)|⟨k,a,rfl,rfl⟩)|⟨k,a,rfl,rfl⟩|⟨k,a,rfl,rfl⟩)|⟨k,a,rfl,rfl⟩)
  · exact programBound _
  · exact singleBound _ _
  · rw [show Six.weak k a = Ladder.weak 6 k a by cases a <;> rfl] at e ⊢
    exact ladderBound (k:=k) (t:=6) (by decide) a e
  · exact ladderBound (k:=k) (t:=7) (by decide) a e
  · exact ladderBound (k:=k) (t:=8) (by decide) a e
  cases a with
  | mother => exact ladderBound (k:=k) (t:=9) (by decide) none e
  | base => exact atMost e (k:=k) (low_le rfl) (le_of_not_gt (List.prefix_append (R5PointWeak.A (k+4)) [9]).le)
  | row n =>
    apply atMost e (k:=k) (low_le (by
      have g := congrArg (List.take 2) (R5Global.Layers.nine k (.row n))
      rw [List.take_take] at g;exact g))
    change Nine.weak k (.row n) ≤ _
    rw [← Nine.y_eq,← Nine.y_eq k .mother,← R5Global.le,Nine.rank_pair Nine.ranks]
    exact (nine_strict k n).le

theorem liftBound (r : R5Global.Layers.Reader) (h : (R5Global.Layers.lift r).toOrdinary s = some x) : Bound K (s,x) := by
  obtain ⟨k,p,z,b,u⟩ := (R5Global.Layers.fwd r (w:=s) (f:=x)).mp h
  rw [z];obtain ⟨e,w,_⟩ := R5Global.Layers.transfer (p:=p) (r.sound u) b
  exact window e w

theorem archesBound (h : arches.toOrdinary s = some x) : Bound K (s,x) := by
  obtain ⟨_,a⟩ := (Gate.Arch.graph s x).mp h;exact archBound a

theorem fallsBound (h : falls.toOrdinary s = some x) : Bound K (s,x) :=
  archesBound (Gate.Arch.extends_cycles (Gate.Cycle.extends_waves (Gate.Wave.extends_falls h).1).1).1

theorem nilBound (h : R5Global.nil.toOrdinary s = some x) : Bound K (s,x) := by
  simp [R5Global.nil] at h
  obtain ⟨rfl,rfl⟩ := h
  exact fun _ => ⟨.nil,rfl⟩

open R5Global.Layers in
theorem baseBound (h : Integration.source.toOrdinary s = some x) : Bound K (s,x) := by
  rw [Integration.source,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff] at h
  rcases h with (e|e|e)|h
  · exact archesBound e
  · exact peaksBound e
  · exact nilBound e
  rw [Beyond.source,Higher.source,Beyond.extra,Beyond.edges] at h
  simp only [Translation.merge_iff] at h
  rcases h with ((e|e)|e)|(e|e)|e|e
  · obtain ⟨_,g⟩ := (Nest.graph _ _).mp e;exact nestedBound g
  · exact liftBound _ e
  · exact fallsBound (Gate.Fall.extends_chambers e).1
  · exact liftBound _ e
  · exact liftBound _ e
  · exact liftBound _ e
  exact fallsBound e

end R5ZCheckCross
