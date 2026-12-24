import R5KRankExit

/-! The sending edge is already present in the one-empty-query history. -/
set_option autoImplicit false
namespace R5WBodies
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest R5KRank

def out (E : Forest) (t : ColAddr) := resp E (actualKeys E) t one
def paid (E : Forest) (t : ColAddr) := blockKey E t (cursor (actualKeys E t) one)

structure Child where
  E : Forest
  std : IsStd E
  t : ColAddr
  r : Nat
  first : (parents E t)[0]? = some r

namespace Child
variable (X : Child)

def edge : Exit := ⟨X.E,std_inL X.std,X.t,mem_colAddrs_of_parents X.first,0,X.r,X.first⟩

theorem split : out X.E X.t = some X.r ∨
    X.edge.query = one ∧ cursor (actualKeys X.E X.t) one = 1 ∧ out X.E X.t = X.edge.target := by
  obtain ⟨_,e⟩ := located X.first
  cases h : actualKeys X.E X.t with
  | nil => rw [h] at e; contradiction
  | cons k ks =>
    have le := first_cut X.first
    have q : X.edge.query = [k] := by
      change cutQuery (actualKeys X.E X.t) 1 = _
      rw [h,cutQuery,List.take_succ_cons,List.take_zero,nu_of_noninc (by simp [Noninc])]
    change one ≤ X.edge.query at le
    rw [q] at le
    rcases le.eq_or_lt with eq|lt
    · have cur : cursor (actualKeys X.E X.t) one = 1 := by
        rw [h,eq,cursor,if_neg (lt_irrefl _),if_pos rfl,cursor_nil_right]
      exact .inr ⟨q.trans eq.symm,by rw [← h]; exact cur,by rw [out,Scan.resp_eq_parents,cur]; rfl⟩
    have big : (↑(Tree.empty : Key) : WithTop Key) < k := by
      exact (List.cons_lt_cons_iff.mp lt).resolve_right fun u => List.not_lt_nil _ u.2
    left
    rw [out, Scan.resp_eq_parents,h,one,cursor,if_neg big.not_gt,if_neg big.ne',cursor_nil_right]
    exact X.first

theorem sender (drop : out X.E X.t ≠ some X.r) (live : ColAddr → Prop)
    (start : ∀ a, X.t.resolve 0 X.r = some a → live a)
    (step : ∀ a, live a → ∀ q, out X.E a = some q → ∀ b, a.resolve 0 q = some b → live b) :
    ∃ z, live z ∧ z ∈ X.E.colAddrs ∧ Under X.E z X.t ∧ out X.E z = out X.E X.t ∧
      paid X.E X.t < paid X.E z ∧ weight X.E X.t < weight X.E z := by
  obtain ⟨query,cur,tgt⟩ := (split X).resolve_left drop
  let F := edge X
  have reply {x a} (res : X.t.resolve 0 x = some a) : F.reply x = out X.E a := by
    change respEdge X.E (actualKeys X.E) X.t X.edge.query x = _
    rw [query,respEdge,res,Option.bind_some]; rfl
  have walk (x) (path : F.reaches F.m x)
      (active : ∀ a, X.t.resolve 0 x = some a → live a)
      (low : ∀ q, F.target = some q → q < x ∧ F.reaches x q) :
      ∃ z, live z ∧ z ∈ X.E.colAddrs ∧ Under X.E z X.t ∧ out X.E z = out X.E X.t ∧
        paid X.E X.t < paid X.E z ∧ weight X.E X.t < weight X.E z := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      obtain ⟨a,res,mem,under,small⟩ := actual_sender F (F.nest path)
      by_cases hit : F.reply x = F.target
      · refine ⟨a,active a res,mem,under,(reply res).symm.trans (hit.trans tgt.symm),?_,small⟩
        rw [paid,paid,cur,← query]
        exact same_exit F X.std path hit res
      cases next : F.reply x with
      | none =>
        cases eq : F.target with
        | none => exact (hit (next.trans eq.symm)).elim
        | some q =>
          obtain ⟨lt,p⟩ := low q eq
          rcases Relation.ReflTransGen.cases_head p with rfl | ⟨y,e,_⟩
          · exact (lt_irrefl _ lt).elim
          have h : F.reply x = some y := (edge_iff ..).mp e
          rw [next] at h; contradiction
      | some y =>
        have e : Edge F.E (actualKeys F.E) F.c F.query x y := (edge_iff ..).mpr next
        have l := edge_lt F.src.1 e
        refine ih y l (path.tail e) ?_ (F.follow next hit low)
        intro b hb
        apply step a (active _ res) y ((reply res).symm.trans next) b
        rw [ColAddr.resolve_of_resolve_lt res l]; exact hb
  apply walk F.m .refl start
  intro q h
  exact ⟨(path_le F.src.1 (F.path h)).lt_of_ne (fun e => drop (tgt.trans (h.trans (congrArg some e)))),
    F.path h⟩

theorem shared {z c : ColAddr} {q i : Nat} (eq : out X.E z = out X.E X.t)
    (anc : Under X.E z X.t) (mem : c ∈ blockCols X.E X.t)
    (parent : (parents X.E c)[i]? = some q) (early : q < X.t.num 0)
    (keep : c = X.t → cursor (actualKeys X.E X.t) one ≤ i) :
    Old X.E z q := by
  have src := std_inL X.std
  obtain ⟨p,h,path⟩ := support src mem parent early keep
  have atZ : resp X.E (actualKeys X.E) z one = some p := eq.trans h
  have lt := parent_lt_num src.1 (show (parents X.E z)[cursor (actualKeys X.E z) one]? = some p by
    rw [← Scan.resp_eq_parents]; exact atZ)
  refine ⟨_,atZ,?_⟩
  rcases anc.visible with same|vis
  · rwa [← same]
  have res := (ColAddr.resolve_spec 0 X.t z (z.num 0)).mpr ⟨vis,rfl⟩
  exact (path_congr_stack src.1 (fun _ hy => ColAddr.resolve_of_resolve_lt res hy) lt).mpr path
end Child
end R5WBodies
