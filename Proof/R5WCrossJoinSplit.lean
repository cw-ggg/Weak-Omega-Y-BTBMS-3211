import R5WCrossJoinGap
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WCrossJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra)
open R5WCrossStep (Below Valid)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x y t f h : Old V} {z w i j p q : Num V}
local notation "H₀" => M.toHeadData
open R5WGoodPart (Used Blocks)
open R5WLetterRows (Data Located)

/-- 对闭格下降列保留全部原母。每个位置以前都已有一次真实的优先序反转。 -/
def ClosedGap (d : Num V → Old V) :=
  ∃ (a : Ranking H₀) (v : Num V → Old V), R5WCrossSize.Priced R H₀ a ∧ a.code = X.r.code ∧
    (let T := closed X a
     let F := X.F
     let nums := X.h
     letI := numOrder H₀
     letI := numBot (H := H₀) nums
     Best T F a.rank () v) ∧
    ∀ j i p w, Root X (d j) i p w →
      CleanLT R D (loc R w) (loc R p) ∧ X.key (d j) < X.key (X.u i) ∧
      X.r.size (X.u i) ≤ X.r.size (d j) ∧ a.size (d j) < a.size (X.u i) ∧
      (∀ k, X.key (d j) < X.key (v k) → a.size (v k) ≤ a.size (d j)) ∧
      ∃ k, k ≤ i ∧ (∀ l, l < k → X.u l = v l) ∧ a.rank (v k) < a.rank (X.u k) ∧
        X.r.rank (X.u k) < X.r.rank (v k)

theorem closed_gap (strict : R5WCrossClosed.Strict R D X.d) {d : Num V → Old V}
    (ad : Admissible H₀ d) (s : Shut X d) : ClosedGap X d := by
  obtain ⟨a,cost,eq,v,b⟩ := reclose X
  refine ⟨a,v,cost,eq,b,?_⟩
  have mem (j) : (closed X a).member (d j) := by
    obtain ⟨_,_,_,m⟩ := s.1 j
    exact (m.stored a cost).2.1
  intro j i p w h
  have size := (h.stored a cost).2.2
  obtain ⟨e,ip,m,z⟩ := h
  obtain ⟨lt,key⟩ := R5WCrossClosed.same_mother X.pool strict X.cmp ip m z
  rw [← e] at key
  have old := X.best
  have pr := R5WDescent.priority a X.h X.F (fun _ l => by rwa [← X.adm])
  have adm := X.adm
  have order := X.r.sizeFirst
  have inj := X.r.injective
  have vlt := fun i j => R5WKeys.num_order X.names i j R.less
  have le (k) (h : ¬smallLt H₀ i k) : k ≤ i := le_of_not_gt (fun l => h ((vlt _ _).mpr l))
  let F := X.F
  let T := closed X a
  let nums := X.h
  letI := numOrder H₀
  letI := numBot (H := H₀) nums
  have cand : T.candidate F () d := ⟨by rwa [← adm] at ad,fun j => ⟨mem j,rfl⟩,fun {_ _} l => s.2 _ _ l⟩
  have cap := fun k => bound b a.sizeFirst cand j k
  have diff := diverges b pr (show T.candidate F () _ from old.valid) (i := i)
  obtain ⟨k,kb,pre,rev⟩ := diff (by
    intro eq
    exact size.not_ge (by rw [eq] at key ⊢;exact cap i key))
  have rev' := (old.improves b.valid k pre).lt_of_ne (fun e => rev.ne (congrArg a.rank (inj e).symm))
  exact ⟨lt,key,bound old order cand j i key,size,cap,k,
    le k kb.not_gt,fun l h => pre l ((vlt _ _).mpr h),rev,rev'⟩

variable (u : Fin (n+1)) (B : Data X u)
local notation "W₀" => X.pre.raw X.pre.first

def OpenLT := ∀ y t w, Cell X u B y → Payer X y t w → (W₀).key y < (W₀).key t

def Readable (r : Ranking H₀) :=
  OnSquares M (fun x y => (R5WCrossSize.rank R X.names r).rank x ≤ (R5WCrossSize.rank R X.names r).rank y)

theorem readable : ∃ r, Readable X r := R5WCrossSize.priority R M X.names

/-- 对同一实槽和任意可读优先序取得一列新 `Best`。只考察该列与旧列在付款位置或以前的首差。 -/
def OpenGap (d : Num V → Old V) := ∀ r, Readable X r → ∃ v : Num V → Old V,
  let Z := expanded X r
  let W := W₀
  let F := X.F
  let cost := (aux X r).p
  let init := X.pre.p
  let pay := Payer X
  let nums := X.h
  letI := numOrder H₀
  letI := numBot (H := H₀) nums
  Best Z F cost.rank (Z.name (d ⊥)) v ∧
    (∀ j k, Z.key (d j) < Z.key (v k) → Z.size (v k) ≤ Z.size (d j)) ∧
    ∀ j t w, pay (d j) t w → Z.key (d j) < Z.key t ∧ Z.size (d j) < Z.size t ∧
      ∃ e i, e i = t ∧ Best W F init.rank (W.name t) e ∧ Z.candidate F (Z.name t) e ∧
        ∃ k, k ≤ i ∧ (∀ l, l < k → e l = v l) ∧ cost.rank (v k) < cost.rank (e k) ∧
          (init.rank (e k) < init.rank (v k) ∨ ¬ W.bad F (W.name t) (v k))

theorem open_gap (lt : OpenLT X u B) {d : Num V → Old V} (trace : ChainOf X u B d)
    (s : Sent X d) : OpenGap X d := by
  intro r pr
  obtain ⟨t,w,pay⟩ := s.1 A₀.zero
  obtain ⟨v,b,_⟩ := reopen X r pr pay.1.1
  let Z := expanded X r
  let W := W₀
  let F := X.F
  let cost := (aux X r).p
  have first := R5WDescent.priority cost X.h X.F (fun _ l => by rwa [← X.adm])
  have adm := X.adm
  have inj := X.pre.p.injective
  have f := fun i t w (p : Payer X (d i) t w) =>
    And.intro (lt _ _ _ (trace.2.1 i) p) (And.intro (p.1.stored r) (original X r p.1.1))
  have mem (j) : Z.member (d j) := by
    obtain ⟨_,_,q⟩ := s.1 j
    exact (q.1.stored r).1
  have same : Z.name t = Z.name (d A₀.zero) := (pay.1.stored r).2.2.1
  have anti := s.2
  have tag := trace.2.2
  let nums := X.h
  letI := numOrder H₀
  letI := numBot (H := H₀) nums
  have best : Best Z F cost.rank (Z.name (d ⊥)) v := by
    rw [← (show Z.name t = Z.name (d ⊥) from same)];exact b
  have cand : Z.candidate F (Z.name (d ⊥)) d :=
    ⟨by rw [adm];exact trace.1,fun j => ⟨mem j,tag j _⟩,fun {_ _} l => anti _ _ l⟩
  have cap := bound best cost.sizeFirst cand
  refine ⟨v,best,cap,?_⟩
  intro j x u p
  obtain ⟨key,⟨_,_,name,size⟩,e,i,eq,old,live⟩ := f j x u p
  have named : Z.name x = Z.name (d ⊥) := name.trans (tag _ _)
  have valid : Z.candidate F (Z.name (d ⊥)) e := named ▸ live
  have diff : e i ≠ v i := by
    rw [eq]; intro q
    rw [q] at key size
    exact size.not_ge (cap j i key)
  obtain ⟨k,kb,pre,rev⟩ := diverges best first valid diff
  refine ⟨key,size,e,i,eq,old,live,k,kb,pre,rev,or_iff_not_imp_right.mpr ?_⟩
  intro bad
  have rank := old.min k (v k) (not_not.mp bad) (fun l h => by rw [pre l h];exact best.valid.2.2 h)
  exact rank.lt_of_ne fun e => rev.ne (congrArg cost.rank (inj e).symm)
end
end R5WCrossJoin
