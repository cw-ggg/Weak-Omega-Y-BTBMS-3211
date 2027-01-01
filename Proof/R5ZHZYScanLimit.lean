import R5ZHZYScanTrace
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}
open Fusion
variable {n : ℕ} {C : Events V E}
theorem recover (M : Bare.Ground V) (levels : Bare.Global M.toHeadData n) (large : 1 < n) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (T : Fibre M.toHeadData K S) (a : Label M.toHeadData)
    (v : Num V → Old V) (w : Eval V {nat} old v)
    (edge : Square V (Edge T a))
    (step : ∀ i, Edge T a (v i) (v (A.S i)) ∧
      ∀ z, Edge T a (v i) z → z ≠ v (A.S i) → T.key z < T.key (v (A.S i))) :
    Admissible M.toHeadData v := by
  obtain ⟨b,k⟩ := collect M levels large names (fun i y => v i = y) w (fun _ => ⟨_,rfl⟩)
  have inside (i) : Mem (part V) (v i) b := by
    obtain ⟨y,m,e⟩ := k i
    exact e.symm ▸ m
  obtain ⟨s,q⟩ := edge.restrict M.toHeadData b
  obtain ⟨f,r⟩ := R5WLimits.consecutive M.toHeadData s
  apply of_edges names h w f
  intro i y
  rw [r]
  have next := (q _ _).mpr ⟨inside i,inside _,(step i).1⟩
  constructor
  · rintro ⟨l,c⟩
    by_contra ne
    exact ((step i).2 _ ((q _ _).mp l).2.2 (Ne.symm ne)).not_ge
      ((q _ _).mp (c _ next ne)).2.2.2.le
  rintro rfl
  refine ⟨next,fun z e ne => ?_⟩
  obtain ⟨_,mz,t⟩ := (q _ _).mp e
  exact (q _ _).mpr ⟨inside _,mz,t.1,(step i).2 _ t ne⟩


variable {M : Bare.Ground V} {P : Plan M.toHeadData A E K S} {W : E → Row M.toHeadData}
theorem settles (run : P.Runs W) (cuts : Cursors M.toHeadData (P.T W))
    (t : E) (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t)
    (x : Old V) (mx : (P.T W t).member x) :
    let T := P.T W
    ∃ i : Set.Iio t, ∀ j : Set.Iio t, i ≤ j →
      (T j.val).name x = (T t).name x ∧ (T j.val).key x = (T t).key x := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let T := P.T W
  have finite : cuts.cut t x = ⊥ ∨ ∃ i, ∀ j, j < cuts.cut t x ↔ j ≤ i := by
    rcases P.h.pred (cuts.cut t x) with e|⟨i,q⟩
    · exact .inl e
    exact .inr ⟨i,fun j => by rw [← q,P.h.lt_succ]⟩
  have prev (j : Set.Iio t) : (T j.val).member x := by
    exact Plan.present run (mx.1.2 _ j.property)
  obtain ⟨i,s⟩ := final_cut (cut := fun j : Set.Iio t => cuts.cut j.val x) finite
    (fun _ j le => cuts.mono _ _ _ le (prev j)) (fun j => cuts.mono _ _ _ j.property.le mx)
    (fun k l => by
      obtain ⟨u,a,b⟩ := cuts.hit _ ne many x mx k l
      exact ⟨⟨u,a⟩,b⟩)
  exact ⟨i,fun j l => cuts.read _ _ j.property.le x mx (s j l)⟩

variable (names : BareRun.Named M.toHeadData) (table : TableData C (P.T W))
variable (adm : letI := numOrder M.toHeadData; letI := numBot (H := M.toHeadData) P.h; P.D.admissible = Admissible M.toHeadData)
include names table adm
theorem rows (run : P.Runs W) (b : E → Label M.toHeadData) (d : E → Num V → Old V) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
      let T := P.T W
    (∀ e, (∃ y, (T e).candidate P.D (b e) y) → (T e).leastBad P.D (b e) ∨
      ∃ a, (W e).keep a ∧ b e = ↑a) →
    Output P.D P.p A T b d → ∀ e,
    (∀ i, d e i = NatPlus.wObj M.toHeadData) ∨
    (StrictAnti ((T e).key ∘ d e) ∧ (∀ i, (W e).take (d e i) ∧ (T e).name (d e i) = b e) ∧
      ∀ z, (W e).take z → (T e).name z = b e → ∃ i, d e i = z) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let T := P.T W
  intro _ ok out e
  by_cases haveRow : ∃ y, (T e).candidate P.D (b e) y
  swap
  · exact .inl (fun i => (out e i _).mpr (.inr ⟨haveRow,rfl⟩))
  obtain ⟨u,_,q,_,fall,_⟩ := (Sheet.fixed (table.pool (b e))).column names P.h P.p e P.D adm haveRow
  have hit (i y) : d e i = y ↔ (greedy P.D P.p (T e) (b e)).Reach H A i y :=
    (out e i y).trans (or_iff_left fun z => z.1 haveRow)
  have eq : d e = u := funext fun i => (hit _ _).mpr ((q _ _).mpr rfl)
  refine .inr ⟨eq.symm ▸ fall,fun i => ?_,fun z sel nm => ?_⟩
  · have r : Occurs P.D P.p A (T e) (b e) (d e i) := ⟨i,(hit _ _).mp rfl⟩
    obtain ⟨v,c,ev⟩ := hit_bad P.h P.p _ _ _ P.D r
    refine ⟨?_,ev ▸ (c.2.1 ⊥).2⟩
    apply (Plan.picked run _ _).mpr
    rcases ok e haveRow with l|⟨a,k,t⟩
    · exact .inl ⟨_,l,r⟩
    exact .inr ⟨a,k,t ▸ r⟩
  have same (a) (r : Occurs P.D P.p A (T e) a z) : ∃ i, d e i = z := by
    obtain ⟨v,c,ev⟩ := hit_bad P.h P.p _ _ _ P.D r
    have s : b e = a := nm.symm.trans (ev ▸ (c.2.1 ⊥).2)
    obtain ⟨i,u⟩ := r
    exact ⟨i,(hit _ _).mpr (s.symm ▸ u)⟩
  exact ((Plan.picked run _ _).mp sel).elim (fun ⟨_,_,r⟩ => same _ r) (fun ⟨_,_,r⟩ => same _ r)
theorem fusion (levels : Bare.Global M.toHeadData n) (large : 1 < n) (run : P.Runs W) (m : Stamped C)
    (cuts : Cursors M.toHeadData (P.T W)) (edge : ∀ e a, (∃ x, (P.T W e).member x ∧ (P.T W e).name x = a) → Square V (Edge (P.T W e) a))
    (b : E → Label M.toHeadData) (d : E → Num V → Old V) (w : R5WDescent.Readable C d) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
      let T := P.T W
    (∀ e, (∃ y, (T e).candidate P.D (b e) y) → (T e).leastBad P.D (b e) ∨
      ∃ a, (W e).keep a ∧ b e = ↑a) →
    Output P.D P.p A T b d → ClosedAtLimits M.toHeadData d := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let T := P.T W
  intro _ ok out
  have law := rows names table adm run b d ok out
  intro t ne many oldRows v read
  obtain ⟨_,r⟩ := w.before H m t
  have ev : Eval V {nat} old v := r.graph.congr fun z =>
    ⟨fun q => graph_unique (read z.1) q,fun e => e ▸ read z.1⟩
  by_cases blank : ∀ i, v i = NatPlus.wObj H
  · obtain ⟨j,s⟩ := read ⊥
    obtain ⟨l,u⟩ := read (A.S ⊥)
    let k := max j l
    have eq : d k.val = v := by
      rcases law k.val with a|⟨a,_⟩
      · exact funext fun i => (a i).trans (blank i).symm
      have lt : (T k.val).key (d k.val (A.S ⊥)) < (T k.val).key (d k.val ⊥) := a (P.h.step _)
      dsimp only at s u
      rw [s k (le_max_left ..),u k (le_max_right ..),blank,blank] at lt
      exact (lt_irrefl _ lt).elim
    exact eq ▸ oldRows _ k.property
  push Not at blank
  obtain ⟨o,no⟩ := blank
  obtain ⟨start,s⟩ := read o
  have success (j : Set.Iio t) (l : start ≤ j) :=
    (law j.val).resolve_left (fun a => no ((s j l).symm.trans (a o)))
  have mem (i) : (T t).member (v i) := by
    obtain ⟨u,q⟩ := read i
    apply (Plan.inter t ne _).mpr
    intro e l
    let k := max start (max u (⟨e,l⟩ : Set.Iio t))
    have hit := ((success k (le_max_left ..)).2.1 i).1
    dsimp only at q
    rw [q k (le_max_of_le_right (le_max_left ..))] at hit
    have le : e ≤ k.val := show (⟨e,l⟩ : Set.Iio t) ≤ k from le_max_of_le_right (le_max_right ..)
    rcases le.eq_or_lt with eq|lt
    · rw [eq];exact hit
    exact (Plan.present run hit).1.2 _ lt
  have stable (i) : ∃ j : Set.Iio t, ∀ k : Set.Iio t, j ≤ k → start ≤ k ∧
      d k.val i = v i ∧ b k.val = (T t).name (v i) ∧
      (T k.val).key (d k.val i) = (T t).key (v i) := by
    obtain ⟨u,p⟩ := settles run cuts t ne many _ (mem i)
    obtain ⟨j,q⟩ := read i
    refine ⟨max start (max j u),fun k l => ?_⟩
    obtain ⟨a,r⟩ := max_le_iff.mp l
    obtain ⟨c,f⟩ := max_le_iff.mp r
    have label := ((success k a).2.1 i).2
    dsimp only at q
    rw [q k c] at label ⊢
    exact ⟨a,rfl,label.symm.trans (p k f).1,(p k f).2⟩
  have nm (i) : (T t).name (v i) = (T t).name (v ⊥) := by
    obtain ⟨j,r⟩ := stable i
    obtain ⟨k,p⟩ := stable ⊥
    exact (r (max j k) (le_max_left ..)).2.2.1.symm.trans (p _ (le_max_right ..)).2.2.1
  have drop : StrictAnti ((T t).key ∘ v) := by
    intro i j lt
    obtain ⟨k,p⟩ := stable i
    obtain ⟨l,q⟩ := stable j
    simp only [comp_apply]
    rw [← (p (max k l) (le_max_left ..)).2.2.2,← (q (max k l) (le_max_right ..)).2.2.2]
    exact (success _ (p _ (le_max_left ..)).1).1 lt
  apply recover M levels large names P.h (T t) ((T t).name (v ⊥)) v ev
    (edge t _ ⟨_,mem ⊥,rfl⟩)
  intro i
  obtain ⟨j,p⟩ := stable i
  obtain ⟨k,q⟩ := stable (A.S i)
  refine ⟨⟨⟨mem _,nm _⟩,drop (P.h.step i)⟩,?_⟩
  rintro z ⟨⟨mz,nz⟩,lt⟩ diff
  obtain ⟨u,f⟩ := settles run cuts t ne many z mz
  let l := max (max j k) u
  have a : j ≤ l := le_max_of_le_left (le_max_left ..)
  have c : k ≤ l := le_max_of_le_left (le_max_right ..)
  obtain ⟨nz',kz⟩ := f l (le_max_right ..)
  obtain ⟨fall,_,all⟩ := success l (p l a).1
  obtain ⟨m',eq⟩ := all z ((Plan.inter t ne _).mp mz _ l.property)
    (nz'.trans (nz.trans ((nm i).symm.trans (p l a).2.2.1.symm)))
  have im : i < m' := by
    rw [← (p l a).2.2.2,← kz,← eq] at lt
    exact fall.lt_iff_gt.mp lt
  have sm : A.S i ≤ m' := le_of_not_gt fun h => im.not_ge ((P.h.lt_succ _ _).mp h)
  have sm' : A.S i < m' := sm.lt_of_ne fun e => diff
    (eq.symm.trans (e ▸ (q l c).2.1))
  rw [← kz,← eq,← (q l c).2.2.2]
  exact fall sm'
end
end R5ZHZYScan
