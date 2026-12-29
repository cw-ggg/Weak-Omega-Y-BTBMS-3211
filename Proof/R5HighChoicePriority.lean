import R5HighChoiceTie
import R5HighActiveLoad

/-! 冻结地址取实际记录，非法对象的地址回落到零。逐项实现跨层字典序。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5HighChoice
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef OneY.PairPTO.ACA Second
open R5HighAux.Old R5HighBody R5WDescent R5WPool R5HighUp R5HighRoot R5WFreeze R5WCrossSize
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n r : ℕ} {z : Obj B} {J : Oracle K r B} {v : Env B}
local infixr:67 " ::: " => Hist.cons
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (R : RawModel (Tests B.V)) (names : BareRun.Named B.H)

def loaded (x i : ℕ) : Code K r := .ex (R5HighActive.load (x+1) (i+1) 0)

include names in
theorem loaded_eval (x i : ℕ) {u : Num B.V} (l : v i = num B u) :
    (loaded x i).eval J v ↔ ∃ g, Load R B.H (v x) u g := by
  rw [loaded,ex_eval]
  exact exists_congr fun _ => R5HighActive.load_eval R names _ _ _ (u:=u) l

def location (x i : ℕ) : Code K r := alt (loaded x i)
  (.both (someNum (loaded (x+1) 0)).neg (test (Raw.PR.zero.eq Raw.PR.id.left) i i))

include names in
theorem location_eval (x i : ℕ) {u : Num B.V} (l : v i = num B u) :
    (location x i).eval J v ↔ R5WFreeze.address R B.H (v x) = u := by
  have no : (someNum (loaded (x+1) 0) : Code K r).neg.eval J v ↔
      ¬∃ s g, Load R B.H (v x) s g := not_congr ((someNum_eval _).trans
        (exists_congr fun s => loaded_eval R names _ _ (u:=s) rfl))
  rw [location,alt_eval,loaded_eval R names x i l,R5HighBody.both_eval,no,
    test_eval R names _ i i l l,R.left_pair]
  by_cases h : ∃ s g, Load R B.H (v x) s g
  · rw [or_iff_left (fun t => t.1 h)]
    refine ⟨fun ⟨_,a⟩ => address_eq R a,?_⟩
    rintro rfl
    rw [R5WFreeze.address,dif_pos h]
    exact h.choose_spec
  rw [R5WFreeze.address,dif_neg h,or_iff_right (fun t => h ⟨_,t⟩),and_iff_right h]

def priority : Code K r := someNum (someNum (.both (location 2 1) (.both (location 3 0)
  (alt (test ((weight_pr.comp Raw.PR.id.left).lt (weight_pr.comp Raw.PR.id.right)) 1 0)
    (.both (test ((weight_pr.comp Raw.PR.id.left).eq (weight_pr.comp Raw.PR.id.right)) 1 0)
      (second 2 3))))))

variable {e : Entry B.H K n z}

theorem priority_eval (h : Normal (B:=B) e) (x y : Obj B) :
    priority.eval J (x ::: y ::: v) ↔ e.X.inputs.p.rank x ≤ e.X.inputs.p.rank y := by
  let t (i j) := num B j ::: num B i ::: x ::: y ::: v
  have c (i j) {P : Raw.Pred} (w : Raw.PRPred P) := test_eval (J:=J) (v:=t i j)
    e.R e.X.names w 1 0 (u:=i) (w:=j) rfl rfl
  have a (i j) := location_eval (J:=J) (v:=t i j) e.R e.X.names 2 1 (u:=i) rfl
  have b (i j) := location_eval (J:=J) (v:=t i j) e.R e.X.names 3 0 (u:=j) rfl
  unfold t at a b c
  simp only [priority,someNum_eval,R5HighBody.both_eval,a,b,alt_eval,c,second_eval h,
    Hist.cons,e.R.left_pair,e.R.right_pair]
  have s := cast_order e.R e.X.names
  change _ ↔ (R5WCrossSize.rank e.R e.X.names e.X.r).rank x ≤
    (R5WCrossSize.rank e.R e.X.names e.X.r).rank y
  simp only [Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,R5WCrossSize.rank,s.lt_iff_lt,s.injective.eq_iff]
  constructor
  · rintro ⟨_,_,rfl,rfl,hxy⟩
    exact hxy
  exact fun t => ⟨_,_,rfl,rfl,t⟩

end
end R5HighChoice
