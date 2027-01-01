import R5ZFrontBookFits

/-! 共用任意充足深度的比较书。合并后不需再核两份原机字典之间的键序。 -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZFrontBook
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J Cut)
open R5ZTipOrder (Book All Same forestLT)
open R5ZTipStruct (Tip)
open R5ZTipDepth (Machine limit Port forward backward)
open R5ZTipDescent (Entry)
open R5ZTipExtend (Frames weak_frames regular_frames)
open R5ZFrontTipRoom (Parent first)
open Frontier (Trace Trees Paired First Compared)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {a : Tip X → ℕ} {b : Tip Z → ℕ}
  {R : LiftRun X} {S : LiftRun Z} {P : Machine X Z} {Q : Machine Z X} {F : Face X} {D : Face Z}
  {h : Option X} {k : Option Z} {x u : X} {y v : Z} {l t : Trees X} {r s : Trees Z}
  {U : X → Prop} {V : Z → Prop}

theorem compared (setup : Setup A B a b R S P) (left : Frames A F) (right : Frames B D)
    (seg : Segment F D (J F h) (J D k) (limit R S P))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P))
    (px : Parent F h x) (pu : Parent F h u) (ex : Entry F P x) (eu : Entry F P u)
    (tx : Trace R S P x v l r) (tu : Trace R S P u y t s)
    (rx : Reads A x l) (ru : Reads A u t)
    (cx : Checked A B a b R S P x l) (cu : Checked A B a b R S P u t)
    (src : Same (· < ·) (forestLT A.side) x u l t)
    (dst : Same (· < ·) (forestLT B.side) v y r s) : Compared x u v y l t r s := by
  have e := extract setup right px seg ex tx rx
  have d := extract setup right pu seg eu tu ru
  obtain ⟨I,K,p,q⟩ := Stock.same e.good d.good
  exact ⟨I.book,K.book,_,_,src,dst,R5ZTipExtend.preserves seg,
    e.moved left right px seg nat ex p cx,d.moved left right pu seg nat eu q cu⟩

theorem earlier (setup : Setup A B a b R S P) (left : Frames A F) (right : Frames B D)
    (pair : Paired R S F D P Q U V) (i : First (R.Level F 0) U u)
    (seg : Segment F D (J F (some u)) (J D k) (limit R S P))
    (nat : NaturalOn F A.N D B.N (J F (some u)) (limit R S P))
    (eu : Entry F P u) (tu : Trace R S P u y t s) (ru : Reads A u t)
    (cu : Checked A B a b R S P u t) (old : U x) (tx : Trace R S P x v l r)
    (ex : Entry F P x) (rx : Reads A x l) (cx : Checked A B a b R S P x l)
    (src : Same (· < ·) (forestLT A.side) x u l t)
    (dst : Same (· < ·) (forestLT B.side) v y r s) : Compared x u v y l t r s := by
  have px : Parent F (some u) x := ⟨(pair.left.mem old).fin,fun _ j =>
    (i.above pair.left old).le.trans (le_of_eq (Option.some.inj j))⟩
  exact compared setup left right seg nat px (first i) ex eu tx tu rx ru cx cu src dst

theorem mixed (setup : Setup A B a b R S P) (rev : Setup B A b a S R Q)
    (left : Frames A F) (right : Frames B D)
    (pair : Frontier.Pair F D F.Fin D.Fin (limit R S P) (limit S R Q) (J F h) (J D k))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P))
    (back : NaturalOn D B.N F A.N (J D k) (limit S R Q))
    (px : Parent F h x) (py : Parent D k y) (ex : Entry F P x) (ey : Entry D Q y)
    (tx : Trace R S P x v l r) (ty : Trace S R Q y u s t)
    (rx : Reads A x l) (ry : Reads B y s)
    (cx : Checked A B a b R S P x l) (cy : Checked B A b a S R Q y s) :
    Same (forestLT A.side) (forestLT B.side) l t r s := by
  have e := extract setup right px pair.send ex tx rx
  have d := extract rev left py pair.back ey ty ry
  obtain ⟨I,K,p,q⟩ := Stock.mixed e.good d.good
  obtain ⟨_,_,_,_,a₁,b₁,c₁⟩ := e.moved left right px pair.send nat ex p cx
  obtain ⟨_,_,_,_,a₂,b₂,c₂⟩ := d.moved right left py pair.back back ey q cy
  exact R5ZFrontTipRoom.opposite (A:=I.book) (B:=K.book) pair a₁ a₂ b₁ b₂ c₁ c₂

open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
noncomputable def weak (p : Port Word) := R5ZTipOrder.weak [] (by simp [All]) p.depth
noncomputable def regular (q : Port Forest) := R5ZTipOrder.regular [] (by simp [All]) q.depth

theorem setupY (p : Port Word) (q : Port Forest) :
    Setup (weak p) (regular q) p.key q.key yRun bRun (forward p q) := ⟨rfl,rfl,rfl,rfl⟩
theorem setupB (q : Port Forest) (p : Port Word) :
    Setup (regular q) (weak p) q.key p.key bRun yRun (backward q p) := ⟨rfl,rfl,rfl,rfl⟩

section
variable {p : Port Word} {q : Port Forest} {U : Word → Prop} {V : Forest → Prop}
  {x u : Word} {y v : Forest} {l t : Trees Word} {r s : Trees Forest}

theorem native (a : Paired yRun bRun yFace bFace (forward p q) (backward q p) U V)
    (i : First (yRun.Level yFace 0) U x) (j : First (bRun.Level bFace 0) V y)
    (ex : Entry yFace (forward p q) x) (ey : Entry bFace (backward q p) y)
    (tx : Trace yRun bRun (forward p q) x v l r) (ty : Trace bRun yRun (backward q p) y u s t)
    (rx : Reads (weak p) x l) (ry : Reads (regular q) y s)
    (cx : Checked (weak p) (regular q) p.key q.key yRun bRun (forward p q) x l)
    (cy : Checked (regular q) (weak p) q.key p.key bRun yRun (backward q p) y s)
    (src : Same (· < ·) (forestLT R5ZTipOrder.Y.weak) x u l t)
    (dst : Same (· < ·) (forestLT R5ZTipOrder.ordinary) v y r s) : Same (· < ·) (· < ·) x u v y := by
  have c : Cut yRun yFace U (some x) := i
  have d : Cut bRun bFace V (some y) := j
  obtain ⟨pair,_,_,nat,back⟩ := R5ZFrontLevel.native a c d (Frontier.testsY c d) (Frontier.testsB c d)
  have g := mixed (setupY p q) (setupB q p) (weak_frames _ _ _) (regular_frames _ _ _)
    pair nat back (first i) (first j) ex ey tx ty rx ry cx cy
  exact ⟨src.1.trans (g.1.trans dst.1.symm),src.2.trans (g.2.trans dst.2.symm)⟩
end

/-- 完全在读树上核对每个低区，同一低区内同名次的头相同即可。 -/
noncomputable def DistinctGrade (X : Type) : Rule X := fun _ _ w =>
  R5ZTipCompress.Separate Tip.k (R5ZTipStruct.collect w)

theorem gradeNotes (A : Book X) (B : Book Z) (f : X → Option Z) (m n : ℕ) :
    let t := notes A B Tip.k Tip.k f m n
    let ok := fun e : Row X × Row Z => R5ZTipCompress.Separate Tip.k e.1.1
    (∀ x, ReadTip A (DistinctGrade X) x → All ok (t.tip x)) ∧
    (∀ x, ReadTree A (DistinctGrade X) x → All ok (t.tree x)) ∧
    (∀ x, ReadPacket A (DistinctGrade X) x → All ok (t.packet x)) := by
  induction n with
  | zero => refine ⟨?_,?_,?_⟩ <;> intro _ _ _ j <;> contradiction
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro x h e i
      cases h with
      | dual => contradiction
      | odd fees high =>
        rcases List.mem_append.mp i with j|j
        · obtain ⟨_,g,t⟩ := List.mem_flatMap.mp j
          exact c _ (fees _ g) _ t
        obtain ⟨_,g,t⟩ := List.mem_flatMap.mp j
        exact b _ (high _ g) _ t
      | @even j x w h atoms =>
        rw [notes,note] at i
        simp only [Option.bind_eq_bind,Option.pure_def] at i
        cases r : (R5ZFrontTipRoom.code A Tip.k).compressTip m j x w with
        | none => simp [r] at i
        | some p =>
          obtain ⟨u,as⟩ := p
          have sub := R5ZTipDepth.nested A.C A.side.F Tip.k A.fuel r
          simp only [r,Option.bind_some] at i
          generalize R5ZTipStruct.batch _ as = out at i
          cases out with
          | none => contradiction
          | some pair =>
            obtain ⟨log,bs⟩ := pair
            simp only [Option.bind_some] at i
            cases s : f u with
            | none => simp [s] at i
            | some z =>
              simp only [s,Option.bind_some] at i
              generalize (R5ZFrontTipRoom.code B Tip.k).expandTip m j z bs = out at i
              cases out with
              | none => contradiction
              | some pair =>
                obtain ⟨y,d⟩ := pair
                simp only [Option.bind_some,Option.getD_some,List.mem_append,List.mem_singleton] at i
                rcases i with i|rfl
                · obtain ⟨_,g,t⟩ := List.mem_flatMap.mp i
                  exact a _ (atoms _ (sub g)) _ t
                exact h
    · rintro _ ⟨i,j⟩ e g
      exact (List.mem_append.mp g).elim (a _ i e) (c _ j e)
    rintro _ ⟨i,_⟩ e g
    obtain ⟨_,j,t⟩ := List.mem_flatMap.mp g
    exact b _ (i _ j) _ t

theorem Evidence.fromRead (e : Evidence A B a b R S P x l r)
    (p : a = Tip.k) (q : b = Tip.k) (g : All (ReadTree A (DistinctGrade X)) l) :
    Checked A B a b R S P x l := by
  subst a b
  apply e.byGrade.mpr
  intro _ i
  obtain ⟨_,h,t⟩ := List.mem_flatMap.mp i
  exact (gradeNotes A B (limit R S P) (R5ZTipStruct.fresh (A.code.headLeaves x))
    (P.fuel x l)).2.1 _ (g _ h) _ t

/-- 只看两边来源树的局部同号条件。无需输入比较书、预算界或目标表条件。 -/
theorem nativeGrade {p : Port Word} {q : Port Forest} {U : Word → Prop} {V : Forest → Prop}
    {x u : Word} {y v : Forest} {l t : Trees Word} {r s : Trees Forest}
    (ka : p.key = Tip.k) (kb : q.key = Tip.k)
    (a : Paired yRun bRun yFace bFace (forward p q) (backward q p) U V)
    (i : First (yRun.Level yFace 0) U x) (j : First (bRun.Level bFace 0) V y)
    (ex : Entry yFace (forward p q) x) (ey : Entry bFace (backward q p) y)
    (tx : Trace yRun bRun (forward p q) x v l r) (ty : Trace bRun yRun (backward q p) y u s t)
    (rx : Reads (weak p) x l) (ry : Reads (regular q) y s)
    (cx : All (ReadTree (weak p) (DistinctGrade Word)) l)
    (cy : All (ReadTree (regular q) (DistinctGrade Forest)) s)
    (src : Same (· < ·) (forestLT R5ZTipOrder.Y.weak) x u l t)
    (dst : Same (· < ·) (forestLT R5ZTipOrder.ordinary) v y r s) : Same (· < ·) (· < ·) x u v y := by
  have c : Cut yRun yFace U (some x) := i
  have d : Cut bRun bFace V (some y) := j
  obtain ⟨pair,_⟩ := R5ZFrontLevel.native a c d (Frontier.testsY c d) (Frontier.testsB c d)
  have e := extract (setupY p q) (regular_frames _ _ _) (first i) pair.send ex tx rx
  have g := extract (setupB q p) (weak_frames _ _ _) (first j) pair.back ey ty ry
  exact native a i j ex ey tx ty rx ry (e.fromRead ka kb cx) (g.fromRead kb ka cy) src dst
end R5ZFrontBook
