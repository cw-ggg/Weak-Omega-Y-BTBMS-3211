import R5GlobalAtom

/-!
`cpp/src/arithmetic.cpp` 按 1、空根切分。对于已配对的主项，分别刻画两侧
拼接后的原生标准性。这里只对每个分块用到保秩，不预设整项保序或满射。
-/
set_option maxHeartbeats 1100000
namespace R5ZCheck.Chunks
open R5Series.Figure (Data raw)
open R5Translator (EqualRank)
open R5Global
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Forest)
open scoped Ordinal

/-- 右折叠与依次拼接相同。每次 `join` 将尾表中所有父号平移首块外列数。 -/
def assemble (ps : List Data) := ps.foldr join ([],.empty)

def ValidY (s : List ℕ) : Prop := ∃ y : GeneratedExpr, y.val.val = s

def ValidB (f : Forest) : Prop := ∃ b : Cut, b.val.val = f

def Descending (ps : List Data) := ps.Pairwise fun p q => q.1 ≤ p.1

instance (ps : List Data) : Decidable (Descending ps) := by unfold Descending; infer_instance

variable {p q : Data} {ps : List Data} {w : List ℕ} {f : Forest}

theorem pieces (h : ∀ a ∈ p :: ps, Head a) : Head p ∧ ∀ a ∈ ps, Head a :=
  ⟨h p (.head _),fun a m => h a (.tail _ m)⟩

theorem leading (h : Head p) : ∃ s, p.1 = 1 :: s := by
  have e := h.atom.1
  obtain ⟨v,_,rfl,_⟩ := h
  exact first_one (s:=v) e

theorem weak_start (h : ∀ a ∈ ps, Head a) : (assemble ps).1 < [2] := by
  cases ps with
  | nil => exact List.Lex.nil
  | cons p ps =>
    obtain ⟨s,e⟩ := leading (pieces h).1
    change p.1 ++ (assemble ps).1 < [2]
    rw [e];exact List.Lex.rel (by decide)

theorem ordinary_start (h : ∀ a ∈ ps, Head a) :
    (assemble ps).2 = .empty ∨ ∃ cs, (assemble ps).2.cols = [] :: cs := by
  cases ps with
  | nil => exact .inl rfl
  | cons p ps =>
    right
    obtain ⟨_,b,rfl,r⟩ := (pieces h).1
    obtain ⟨_,u⟩ := r.ordinary
    obtain ⟨_,e⟩ := u.head
    rw [R5PointAnchor.code,R4Validity.columns] at e
    change ∃ cs, b.val.val.cols ++ _ = [] :: cs
    cases t : b.val.val.cols with
    | nil => rw [t] at e;contradiction
    | cons c l =>
      rw [t,List.map_cons] at e
      rw [(R4Validity.col_nil _).mp (List.cons.inj e).1];exact ⟨_,rfl⟩

theorem compare (hp : Head p) (hq : Head q) (hw : w < [2]) :
    q.1 ++ w < p.1 ++ [2] ↔ q.1 ≤ p.1 := by
  have pa := hp.atom
  have qa := hq.atom
  obtain ⟨s,b,rfl,r⟩ := hp
  obtain ⟨t,c,rfl,u⟩ := hq
  change t.val.val ++ w < s.val.val ++ [2] ↔ t.val.val ≤ s.val.val
  have m := List.Lex.append_left (· < ·) hw t.val.val
  rcases lt_trichotomy (rho s) (rho t) with v|v|v
  · have a := mt (r.less t).mpr (not_lt_of_ge (cap_le pa qa v))
    refine iff_of_false (fun h => a ?_) ((R5Global.less _ _).mp v).not_ge
    exact (le_of_not_gt (List.prefix_append _ _).le).trans_lt h
  · obtain rfl := (Ordinal.typein_inj OmegaY.PTO.Before).mp v
    exact iff_of_true m le_rfl
  have a := le_of_not_gt (mt (u.less s).mpr (not_lt_of_ge (cap_le qa pa v)))
  exact iff_of_true (lt_of_lt_of_le m (a.trans (le_of_not_gt (List.prefix_append _ _).le)))
    ((R5Global.less _ _).mp v).le

/-- Y 端已经属于生成域时，首块后的整个余词也属于生成域。 -/
theorem splitY (hp : Head p) (hw : w < [2]) (v : ValidY (p.1 ++ w)) :
    ValidY w ∧ w < p.1 ++ [2] := by
  obtain ⟨y,hy⟩ := v
  obtain ⟨s,_,rfl,r⟩ := hp
  obtain ⟨_,u⟩ := r.weak
  change y.val.val = s.val.val ++ w at hy
  have a : rho s ≤ rho y := by
    rw [R5Global.le,hy];exact le_of_not_gt (List.prefix_append _ _).le
  have b : rho y < rho s * ω := by rw [r.less,hy];exact List.Lex.append_left _ hw _
  obtain ⟨t,eq,c,_⟩ := u.interval a b
  have z := List.append_cancel_left (eq.symm.trans hy)
  exact ⟨⟨t,z⟩,z ▸ (r.less t).mp c⟩

/-- BT 端只给标准性。用真实普通表上的区间与去平移运算还原余项。 -/
theorem splitB (hp : Head p) (hf : f = .empty ∨ ∃ cs, f.cols = [] :: cs)
    (v : ValidB (plus p.2 f)) : ∃ w, EqualRank w f ∧ w < p.1 ++ [2] := by
  rcases hf with rfl|⟨cs,h⟩
  · refine ⟨[],R5Global.empty,?_⟩
    cases p.1 <;> exact List.Lex.nil
  obtain ⟨s,b,rfl,r⟩ := hp
  obtain ⟨x,hx⟩ := v
  obtain ⟨_,u⟩ := r.weak
  obtain ⟨z,j⟩ := r.ordinary
  change x.val.val = plus b.val.val f at hx
  have e : ∃ ds, (R5PointAnchor.code x).columns =
      (R5PointAnchor.code b).columns ++ .nil :: ds := by
    rw [R5PointAnchor.code,hx,enc_plus,R5PointAnchor.plus,R5PointAnchor.join,
      TBMS.Native.Expr.columns_append,R5PointAnchor.Move.cols,R4Validity.columns f,h,
      List.map_cons,List.map_cons]
    exact ⟨_,rfl⟩
  obtain ⟨ds,hds⟩ := e
  obtain ⟨a,d⟩ := Ordinary.boundary j hds
  obtain ⟨y,rfl⟩ := R5WEquality.iso.surjective x
  have same := R5HighIntegrate.rank R5WEquality.iso y
  rw [same,← r.eq] at a
  rw [same,j.rank,← r.eq] at d
  obtain ⟨t,eq,c,_⟩ := u.interval a.le d
  have g := r.add (R5HighIntegrate.rank R5WEquality.iso t).symm c
  have gy : EqualRank y.val.val (plus b.val.val f) := ⟨_,_,rfl,hx,same.symm⟩
  have v := congrArg (suffix b.val.val.cols.length) ((gy.identify g).mp eq)
  rw [suffix_plus,suffix_plus] at v
  exact ⟨t.val.val,⟨_,_,rfl,v.symm,(R5HighIntegrate.rank R5WEquality.iso t).symm⟩,(r.less t).mp c⟩

theorem descend (hp : Head p) (h : ∀ a ∈ ps, Head a) (t : Descending ps) :
    Descending (p :: ps) ↔ (assemble ps).1 < p.1 ++ [2] := by
  unfold Descending at t
  rw [Descending,List.pairwise_cons, and_iff_left t]
  cases ps with
  | nil =>
    exact iff_of_true (by simp) (by cases p.1 <;> exact List.Lex.nil)
  | cons q ps =>
    obtain ⟨hq,hs⟩ := pieces h
    change _ ↔ q.1 ++ (assemble ps).1 < p.1 ++ [2]
    rw [compare hp hq (weak_start hs)]
    refine ⟨fun g => g _ (.head _),fun g u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl|m
    · exact g
    exact ((List.pairwise_cons.mp t).1 u m).trans g

/-- 每块为等秩主项时，任何一侧标准，当且仅当两项等秩，当且仅当块非增。 -/
theorem exact_domain (h : ∀ a ∈ ps, Head a) :
    (Descending ps → EqualRank (assemble ps).1 (assemble ps).2) ∧
    (ValidY (assemble ps).1 ∨ ValidB (assemble ps).2 → Descending ps) := by
  induction ps with
  | nil => exact ⟨fun _ => R5Global.empty,fun _ => .nil⟩
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := pieces h
    obtain ⟨f,g⟩ := ih hs
    constructor
    · intro d
      have t : Descending ps := (List.pairwise_cons.mp d).2
      exact Head.join (q:=assemble ps) hp (f t) ((descend hp hs t).mp d)
    rintro (v|v)
    · obtain ⟨u,l⟩ := splitY hp (weak_start hs) v
      exact (descend hp hs (g (.inl u))).mpr l
    obtain ⟨w,k,l⟩ := splitB hp (ordinary_start hs) v
    have t : Descending ps := by
      obtain ⟨_,a,_,b,_⟩ := k
      exact g (.inr ⟨a,b⟩)
    have j := ((f t).identify k).mpr rfl
    exact (descend hp hs t).mpr (j.symm ▸ l)

theorem y_iff (h : ∀ a ∈ ps, Head a) : ValidY (assemble ps).1 ↔ Descending ps := by
  refine ⟨fun v => (exact_domain h).2 (.inl v), fun d => ?_⟩
  obtain ⟨a,_,e,_,_⟩ := (exact_domain h).1 d
  exact ⟨a,e⟩

theorem b_iff (h : ∀ a ∈ ps, Head a) : ValidB (assemble ps).2 ↔ Descending ps := by
  refine ⟨fun v => (exact_domain h).2 (.inr v), fun d => ?_⟩
  obtain ⟨_,a,_,e,_⟩ := (exact_domain h).1 d
  exact ⟨a,e⟩

theorem rank_iff (h : ∀ a ∈ ps, Head a) :
    EqualRank (assemble ps).1 (assemble ps).2 ↔ Descending ps := by
  refine ⟨?_,(exact_domain h).1⟩
  rintro ⟨a,_,e,_,_⟩
  exact (y_iff h).mp ⟨a,e⟩

end R5ZCheck.Chunks
