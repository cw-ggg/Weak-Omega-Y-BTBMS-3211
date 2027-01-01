import R5ZFeeReal
/-! 旧价借用。只对完全同列者查真实私片，先用两列截点排除晚侧先饱和。 -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {f d j x i m : ℕ} {H h g : Addr} {S T : List Word} {U V X : Word}

/-- 以本组第一正次作为副列根的末行。本名正次没有继承组顶。 -/
def raisedOne (m : ℕ) (h : Addr) := if h.q < m then initial h m else
  match h with
  | .sky => .sky
  | .tip P _ _ => P.tip m 1

def mirror (f m : ℕ) (h : Addr) : Symbol := [entry f ground,entry m (raisedOne m h)]

/-- 第二列的虚拟下界。实记录不可能在两个父上都严格记录同一最低行。 -/
def limit (f m : ℕ) (h : Addr) : Word :=
  [mirror f m h,[entry (f+1) ground,entry m ground]]

theorem mirror_move (p : A h m f) (d : ℕ) :
    (mirror f m h).map (moved f d) = mirror (f+d) m h := by
  have t := Table.lt p
  have z := early_map (d:=d) p t
  have g : ground.map (push f d) = ground := by
    rw [ground,Addr.map_tip,push_left (by omega : 0 < f)];rfl
  have y : (raisedOne m h).map (push f d) = raisedOne m h := by
    rw [raisedOne.eq_def];split
    · rw [initial];split
      · exact z
      rw [Addr.map_tip,z,push_left t]
    cases h with
    | sky => rfl
    | tip P i k =>
      rw [Addr.map_tip] at z
      rw [Addr.map_tip,push_left t,(Addr.tip.inj z).1]
  simp only [mirror,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,g,y,push_left t,push_at]

theorem limit_move (p : A h m f) (d : ℕ) : moveWord f d (limit f m h) = limit (f+d) m h := by
  have t := Table.lt p
  have g : ground.map (push f d) = ground := by
    rw [ground,Addr.map_tip,push_left (by omega : 0 < f)];rfl
  rw [moveWord,limit,List.map_cons,mirror_move p]
  simp only [limit,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,g,push_left t,
    push_right (Nat.le_succ f),Nat.add_right_comm f 1 d]

theorem mirror_parse (a : after A f < limit f m h) :
    ∃ S X, after A f = splice (mirror f m h) S X ∧ Spread (mirror f m h) S X := by
  refine parse ?_
  intro b Z e
  rw [e,limit,List.cons_lt_cons_iff] at a
  exact a.elim le_of_lt (fun z => z.1.le)

def mirrors (A : Table) (f m : ℕ) (h : Addr) : List Word := by
  classical
  exact if a : after A f < limit f m h then (mirror_parse a).choose else []

theorem mirrors_spec (a : after A f < limit f m h) :
    ∃ X, after A f = splice (mirror f m h) (mirrors A f m h) X ∧ Spread (mirror f m h) (mirrors A f m h) X := by
  rw [mirrors,dif_pos a];exact (mirror_parse a).choose_spec

theorem twin_return (o : A.Ordered) (w : A h m f) (e : col A f = col A (f+d)) (t : 0 < d)
    (k : (f+d) < A.n) (n : ∀ j, ¬ A.Over f d j) (a : after A f < limit f m h) :
    after A (f+d) < limit (f+d) m h ∧
    mirrors A (f+d) m h ≤ (mirrors A f m h).map (moveWord f d) := by
  have r : A.Return f (f+d) := by
    intro h i _;rw [e]
  have b := (anchor o r t k).mp n
  have l : StrictMono (moveWord f d) := map_strict (map_strict (moved_strict f d))
  have y : after A (f+d) < limit (f+d) m h := (b.trans (l a)).trans_eq (limit_move w d)
  obtain ⟨X,j,u⟩ := mirrors_spec a
  obtain ⟨Y,v,q⟩ := mirrors_spec y
  have s := u.move f d
  rw [mirror_move w] at s
  have g : forecast A f d = splice (mirror (f+d) m h) ((mirrors A f m h).map (moveWord f d)) (moveWord f d X) := by
    rw [forecast,j]
    change (unroll _ _ ++ X).map _ = _
    rw [List.map_append]
    change moveWord f d (unroll (mirror f m h) _) ++ _ = _
    rw [unroll_map,mirror_move w];rfl
  rw [g,v] at b
  exact ⟨y,((q.unpack s).mp b).elim le_of_lt (fun t => t.1.le)⟩
end
end R5Z.Fee
