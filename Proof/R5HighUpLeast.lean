import R5HighUpWindow

/-! 同一个按名查询程序同时生成最小坏名测试、正名查询和任意名查询。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighUp.Selection
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighAux.Old R5HighBody R5HighRoot R5HighCuts R5WChoose R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}
  {L S : Type} [LinearOrder L] {I : Inputs B.H} {F : Fibre B.H L S} {a : Label B.H}
local infixr:67 " ::: " => Hist.cons

def label (B : Base) (a : Label B.H) := ordObj B (R5WChoose.tag a)

theorem label_def : Def (Set.range slot) (fun B v => ∃ a, label B a = v 0) := by
  have h : Def (Set.range slot) (fun B v => ∃ a : O B.H, obj B.H (next B.H a) = v 0) := by
    refine Def.exOrd ?_
    intro Y Δ π m a w
    exact (next_graph (v:=a) w.graph).eq (m (slot_term 0)).graph
  refine (((zero_graph _).eq (slot_term 0).graph).or h).congr ?_
  intro B v
  constructor
  · rintro (l|⟨u,l⟩)
    · exact ⟨⊥,l⟩
    exact ⟨↑u,l⟩
  rintro ⟨a,l⟩
  cases a with
  | none => exact .inl l
  | some u => exact .inr ⟨u,l⟩

def someLabel (p : Code K r) := qSome label label_def p

theorem someLabel_eval (p : Code K r) :
    (someLabel p).eval J v ↔ ∃ a, p.eval J (label B a ::: v) := qSome_eval _ _

def least (p : Search K r) := Code.both (Code.ex p.bad) (someLabel
  (.both (belongs 0 1) (reindex (.ex p.bad) (0 ::: (fun i => i+2))))).neg

abbrev Uniform (p : Search K r) (J : Oracle K r B) (v : Env B)
    (I : Inputs B.H) (F : Fibre B.H L S) := ∀ a, p.Valid J (label B a ::: v) I F a

variable {p : Search K r} (h : Uniform p J v I F)
include h

theorem least_eval (a : Label B.H) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) I.h
    (least p).eval J (label B a ::: v) ↔ F.leastBad I.D a := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  have low (b : Label B.H) :
      (belongs 0 1).eval J (label B b ::: label B a ::: v) ↔ b < a := by
    rw [belongs_eval]
    exact (strict_tag B.H).lt_iff_lt
  have test (b : Label B.H) :
      (reindex (.ex p.bad) (0 ::: (fun i => i+2))).eval J (label B b ::: label B a ::: v) ↔
      ∃ y, F.bad I.D b y := by
    refine Iff.trans (use_eval _ _ (w:=label B b ::: v) ?_) (exists_congr fun x => Search.bad_eval (h b) x)
    funext j; cases j <;> rfl
  rw [least,R5HighBody.both_eval,ex_eval]
  refine and_congr (exists_congr fun x => Search.bad_eval (h a) x) ?_
  have neg (q : Code K r) : q.neg.eval J (label B a ::: v) ↔ ¬q.eval J (label B a ::: v) := Iff.rfl
  rw [neg,someLabel_eval]
  simp only [R5HighBody.both_eval,low,test]
  exact ⟨fun m b x e => le_of_not_gt fun l => m ⟨b,l,x,e⟩,
    fun m ⟨b,l,x,e⟩ => (m b x e).not_gt l⟩

omit h in
def select (p : Search K r) (q : Code K r) := someLabel (.both
  (reindex (least p) (0 ::: (fun i => i+2))) (reindex q (1 ::: 0 ::: (fun i => i+2))))

theorem select_eval (q : Code K r) (x : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) I.h
    (select p q).eval J (x ::: v) ↔ ∃ a, F.leastBad I.D a ∧ q.eval J (x ::: label B a ::: v) := by
  rw [select,someLabel_eval]
  simp only [R5HighBody.both_eval]
  refine exists_congr fun a => and_congr ((use_eval _ _ ?_).trans (least_eval h a)) (use_eval _ _ ?_)
  · funext i; cases i <;> rfl
  funext i; rcases i with _|_|i <;> rfl

theorem only {q : Code K r} (x : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) I.h
    F.leastBad I.D a → ((select p q).eval J (x ::: v) ↔ q.eval J (x ::: label B a ::: v)) := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  intro l
  rw [select_eval h]
  constructor
  · rintro ⟨b,t,e⟩
    obtain ⟨y,g⟩ := l.1
    obtain ⟨w,k⟩ := t.1
    obtain rfl : b = a := le_antisymm (t.2 _ _ g) (l.2 _ _ k)
    exact e
  exact fun e => ⟨a,l,e⟩

theorem seed (x : Obj B) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) I.h
    ((∃ b w, F.candidate I.D b w) → F.leastBad I.D a) →
    ((select p p.hit).eval J (x ::: v) ↔ I.hit F a x) := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  intro low
  by_cases b : ∃ b w, F.candidate I.D b w
  · exact (only h x (low b)).trans (Search.hit_eval (h a) x)
  rw [select_eval h]
  refine iff_of_false ?_ ?_
  · rintro ⟨u,⟨⟨_,w,l,_⟩,_⟩,_⟩
    exact b ⟨u,w,l⟩
  intro t
  obtain ⟨w,l,_⟩ := hit_bad I.h I.p F a x I.D t
  exact b ⟨a,w,l⟩

omit h in
def initial (p : Search K r) : Search K r :=
  ⟨reindex (select p p.member) (0 ::: (fun i => i+2)),p.less,p.priority⟩

theorem initial_eval :
    letI := numOrder B.H
    letI := numBot (H:=B.H) I.h
    F.leastBad I.D a → (initial p).Valid J (label B ⊥ ::: v) I F a := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  intro l
  refine ⟨fun x => ?_,(h ⊥).less,(h ⊥).priority⟩
  simp only [initial]
  refine Iff.trans (use_eval _ _ ?_) ((only h x l).trans ((h a).member x))
  funext i; cases i <;> rfl

omit h in
def upName (q : Code K r) (d : ℕ) := Code.ex (.both
  (pureCode K r (Def.succ (slot_term (d+1)) (slot_term 0))).choose
  (reindex q (fun i => if i = d then 0 else i+1)))

omit h in
theorem upName_eval (q : Code K r) (d : ℕ) (b : O B.H) (x : v d = ordObj B b)
    {w : Env B} (e : (label B ↑b ::: v) ∘ (fun i => if i = d then 0 else i+1) = w) :
    (upName q d).eval J v ↔ q.eval J w := by
  rw [upName,ex_eval]
  simp only [R5HighBody.both_eval,(pureCode K r (Def.succ (slot_term (d+1))
    (slot_term 0))).choose_spec]
  simp only [slot,Hist.cons,x]
  have f (y : Obj B) : Check.Succ (part B.V) (ordObj B b) y ↔ label B ↑b = y :=
    ⟨fun t => Image.ext B.H.model fun u => (HeadClock.succ B.H b u).trans (t u).symm,
      fun t => t ▸ HeadClock.succ B.H b⟩
  simp only [f,exists_eq_left']
  exact use_eval _ _ e

omit h in
def positive (p : Search K r) : Search K r :=
  ⟨upName p.member 1,upName p.less 2,upName p.priority 2⟩

theorem positive_eval (b : O B.H) :
    (positive p).Valid J (ordObj B b ::: v) I F ↑b := by
  constructor
  · intro x
    refine (upName_eval _ 1 b rfl ?_).trans ((h ↑b).member x)
    funext i; rcases i with _|_|i <;> rfl
  · intro x y
    refine (upName_eval _ 2 b rfl ?_).trans ((h ↑b).less x y)
    funext i; rcases i with _|_|_|i <;> rfl
  intro x y
  refine (upName_eval _ 2 b rfl ?_).trans ((h ↑b).priority x y)
  funext i; rcases i with _|_|_|i <;> rfl

end
end R5HighUp.Selection
