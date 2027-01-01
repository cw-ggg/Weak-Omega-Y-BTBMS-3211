import R5ZCheckCrossCases

/-! 两边分别从原始标准性消去首项，辨别高位种子串中一切逆序。 -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace R5ZCheckCross
open R5Global R5Series.Figure R5Translator
open R5TriProbe (R)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open BTBMS (Forest Tree Column)
open R5Global (Head stamp stamp_head)
variable {p q : R5Series.Figure.Data} {s : List ℕ} {x : Forest}

def ValidY (s : List ℕ) := ∃ y : GeneratedExpr, y.val.val = s
def ValidB (x : Forest) := ∃ z : Cut, z.val.val = x

theorem cancelY (a : Head p) (d : s < [2]) (v : ValidY (p.1 ++ s)) :
    ValidY s ∧ s < p.1 ++ [2] := by
  obtain ⟨y,b,rfl,r⟩ := a
  obtain ⟨z,e⟩ := v
  change z.val.val = y.val.val ++ s at e
  have l : rho y ≤ rho z := by rw [R5Global.le,e];exact le_of_not_gt (List.prefix_append _ _).le
  have u : rho z < rho y * Ordinal.omega0 := by rw [r.less,e];exact List.Lex.append_left _ d _
  obtain ⟨_,o⟩ := r.weak
  obtain ⟨t,f,g,_⟩ := o.interval l u
  obtain rfl := List.append_cancel_left (f.symm.trans e)
  exact ⟨⟨_,rfl⟩,(r.less _).mp g⟩

theorem between {t : List Column} (c : List Column) :
    Tree.cmpCols compare c (c ++ [] :: t) = .lt ∧
    Tree.cmpCols compare (c ++ [] :: t) (c ++ [[(0,.empty)]]) = .lt := by
  induction c with
  | nil => exact ⟨rfl,rfl⟩
  | cons z c ih => simp only [List.cons_append,Tree.cmpCols,Tree.cmpCol_self];exact ih

theorem cmpLt {a b : Forest} (h : Tree.cmpCols compare a.cols b.cols = .lt) : a < b := by
  cases a;cases b;exact h

theorem cancelB (a : Head p) (d : ∃ cs, x.cols = [] :: cs) (v : ValidB (plus p.2 x)) :
    ∃ t, EqualRank t x ∧ t < p.1 ++ [2] := by
  obtain ⟨y,b,rfl,r⟩ := a
  obtain ⟨z,e⟩ := v
  have eq : ∃ cs, z.val.val.cols = b.val.val.cols ++ [] :: cs := by
    obtain ⟨cs,h⟩ := d
    cases x with
    | node c =>
      change c = [] :: cs at h
      subst c
      rw [e];exact ⟨_,rfl⟩
  obtain ⟨cs,h⟩ := eq
  have k := between (t:=cs) b.val.val.cols
  rw [← h] at k
  have l : R b < R z := (R5TriProbe.compare _ _).mpr (cmpLt k.1)
  obtain ⟨w,dw⟩ := r.weak
  obtain ⟨t,tw⟩ := r.ordinary
  have fe : t.val.val = (cap (raw y b)).2 := by
    obtain ⟨v,u,f,g,m⟩ := cap_rank (p:=raw y b) ⟨_,_,rfl,r⟩
    have q : v = w := Subtype.ext (Subtype.ext (f.trans dw.raw.symm))
    subst v
    have n : R t = R u := by rw [tw.rank,← r.eq,← dw.rank,m]
    exact (congrArg (fun j : Cut => j.val.val) (Gate.Anchor.eq_rank n)).trans g
  have u : R z < R t := (R5TriProbe.compare _ _).mpr (by rw [fe];apply cmpLt;exact k.2)
  let v := R5WEquality.iso.symm z
  have m : rho v = R z := by rw [← R5HighIntegrate.rank R5WEquality.iso v];simp [v]
  obtain ⟨j,_,g,o⟩ := dw.interval (y:=v) (by rw [m,r.eq];exact l.le) (by rw [m,r.eq,← tw.rank];exact u)
  have m' : rho j = R (R5WEquality.iso j) := (R5HighIntegrate.rank _ _).symm
  obtain ⟨w',f,f'⟩ := tw.add (c:=R5WEquality.iso j) (by rw [← m',tw.rank,← r.eq];exact g)
  have z' : z = w' := Gate.Anchor.eq_rank (by rw [← m,o,r.eq,m',f'])
  have b' : (R5WEquality.iso j).val.val = x := by
    have h' := congrArg (suffix b.val.val.cols.length) (f.symm.trans (z' ▸ e : w'.val.val = plus b.val.val x))
    rw [suffix_plus,suffix_plus] at h';exact h'
  exact ⟨_,⟨_,_,rfl,b',m'⟩,(r.less _).mp g⟩

/-- 以 0 代表首枚高位种子 [1,4]。 -/
def chain (ks : List ℕ) : Data := ks.foldr (fun k p => join (stamp k) p) ([],.empty)

def Sorted (ks : List ℕ) := ks.Pairwise (· ≥ ·)

theorem compareChain (k : ℕ) (ks : List ℕ) (a : Sorted ks) :
    (chain ks).1 < (stamp k).1 ++ [2] ↔ Sorted (k::ks) := by
  unfold Sorted at *
  rw [List.pairwise_cons,and_iff_left a]
  cases ks with
  | nil => exact iff_of_true .nil (by simp)
  | cons j ks =>
    change 1 :: (j+4) :: (chain ks).1 < [1,k+4,2] ↔ _
    constructor
    · intro h
      have l : j ≤ k := le_of_not_gt fun v => h.not_gt (.cons (.rel (by omega)))
      intro i hi
      rcases List.mem_cons.mp hi with rfl | b
      · exact l
      exact le_trans ((List.pairwise_cons.mp a).1 i b) l
    intro b
    rcases (show j ≤ k from b j List.mem_cons_self).eq_or_lt with rfl|l
    · apply List.Lex.cons;apply List.Lex.cons
      cases ks with
      | nil => exact .nil
      | cons => exact .rel (by decide : 1 < 2)
    exact .cons (.rel (by omega))

theorem successChain {ks : List ℕ} (a : Sorted ks) : Cases.Good (chain ks) := by
  induction ks with
  | nil => exact Cases.blank
  | cons k ks ih =>
    have r : Sorted ks := (List.pairwise_cons.mp a).2
    exact Cases.add (Cases.seedAt k) (ih r) (stamp_head k).atom ((compareChain k ks r).mpr a)

theorem validY_chain (ks : List ℕ) : ValidY (chain ks).1 ↔ Sorted ks := by
  refine ⟨?_,fun a => ?_⟩
  · induction ks with
    | nil => exact fun _ => .nil
    | cons k ks ih =>
      intro h
      have b : (chain ks).1 < [2] := by cases ks with
        | nil => exact .nil
        | cons => exact .rel (by decide : 1 < 2)
      obtain ⟨u,l⟩ := cancelY (stamp_head k) b h
      exact (compareChain k ks (ih u)).mp l
  obtain ⟨y,_,e,_⟩ := (Cases.proved (successChain a)).2.2
  exact ⟨y,e⟩

theorem validB_chain (ks : List ℕ) : ValidB (chain ks).2 ↔ Sorted ks := by
  refine ⟨?_,fun a => ?_⟩
  · induction ks with
    | nil => exact fun _ => .nil
    | cons k ks ih =>
      cases ks with
      | nil => exact fun _ => List.pairwise_singleton _ _
      | cons j ks =>
        intro v
        have d : ∃ cs, (chain (j::ks)).2.cols = [] :: cs := ⟨_,rfl⟩
        obtain ⟨w,e,l⟩ := cancelB (stamp_head k) d v
        have a : Sorted (j::ks) := by
          obtain ⟨_,t,_,f,_⟩ := e
          exact ih ⟨t,f⟩
        have eq := (e.identify (Cases.proved (successChain a)).2.2).mpr rfl
        rw [eq] at l;exact (compareChain k (j::ks) a).mp l
  obtain ⟨_,z,_,e,_⟩ := (Cases.proved (successChain a)).2.2
  exact ⟨z,e⟩

theorem ceiling : R5WReselectReview.point.val =
    .node [[],[(0,.node [[(1,.empty),(1,.empty)],[(2,.empty)]])]] := by
  apply R4Validity.enc_injective
  rw [R5WReselectReview.point_code];simp only [R4Validity.enc_node,List.map_cons,List.map_nil,R4Validity.col,R4Validity.cell,R4Validity.enc_empty];rfl

theorem under_ceiling (ks : List ℕ) : (chain ks).2 < R5WReselectReview.point.val := by
  rw [ceiling]
  cases ks with
  | nil => rfl
  | cons k ks => cases k <;> rfl

theorem std_chain (ks : List ℕ) : BTBMS.IsStd (chain ks).2 ↔ Sorted ks := by
  rw [← validB_chain]
  exact ⟨fun h => ⟨⟨⟨_,h⟩,under_ceiling ks⟩,rfl⟩,fun ⟨z,e⟩ => e ▸ z.val.property⟩

theorem exact_chain (ks : List ℕ) : Succeeds unified (chain ks) ↔ Sorted ks := by
  refine ⟨fun h => ?_,fun a => Cases.proved (successChain a)⟩
  obtain ⟨y,_,e,_⟩ := h.2.2
  exact (validY_chain ks).mp ⟨y,e⟩

end R5ZCheckCross
