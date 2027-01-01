import R5ZRaiseTagsBTBook
set_option maxHeartbeats 2200000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (packet tree book packets raiseHead)
open R5Z.Cantor (Named B Codec)
open R5Z.Cantor.Codec (forests forest_ready)
open R5Z.Cantor.Queries (Tagged)
open R5ZHeadWF (bFace)
variable {b : Book} {cs : List Column} {d e h x y : Forest} {w : Layer}
open R5ZBTMaterial (Proper High unport value_eq)
open R5Series.Figure.Gate (stripPort)
variable {p r : ℕ} {c : Column}

theorem first {e : ℕ × Forest} (u : R5ZBTMaterial.Good (e::c)) : 1 ≤ e.1 := by
  rcases u with u|⟨q,h,z⟩
  · exact u _ (.head _)
  rw [(List.cons.inj z).1];exact h

theorem down_split (_q : 1 ≤ p) (g : ∀ c ∈ cs, R5ZBTMaterial.Good c) :
    segment p.pred (cs.map (Tree.mapCol Nat.pred)) = (segment p cs).map (Tree.mapCol Nat.pred) ∧
    (cs.map (Tree.mapCol Nat.pred)).dropWhile (stays p.pred) =
      (cs.dropWhile (stays p)).map (Tree.mapCol Nat.pred) := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a cs ih =>
    have e : stays p.pred (Tree.mapCol Nat.pred a) = stays p a := by
      cases a with
      | nil => rfl
      | cons b a =>
        have h := first (g _ (.head _))
        change decide (p.pred ≤ b.1.pred) = decide (p ≤ b.1)
        simp;omega
    unfold segment at *
    obtain ⟨i,j⟩ := ih (List.forall_mem_cons.mp g).2
    simp only [List.map_cons,List.takeWhile_cons,List.dropWhile_cons,e]
    split <;> simp only [i,j,List.map_cons,List.map_nil,and_self]

theorem down_strip (_q : 1 ≤ p) (g : R5ZBTMaterial.Good c) :
    stripPort p.pred (Tree.mapCol Nat.pred c) = Tree.mapCol Nat.pred (stripPort p c) := by
  cases u : port c with
  | none =>
    have k := R5ZRaiseDescBT.mappedPort Nat.pred u
    rw [stripPort,stripPort,if_neg (fun t => by rw [port_iff.mpr t] at k;contradiction),
      if_neg (fun t => by rw [port_iff.mpr t] at u;contradiction)]
  | some j =>
    obtain rfl := port_iff.mp u
    have z : 1 ≤ j := first g
    rw [show Tree.mapCol Nat.pred (bare j) = bare j.pred from rfl]
    simp [stripPort,bare,show j-1 = p-1 ↔ j = p by omega]
    split <;> rfl

theorem down_value (q : 1 ≤ p) (g : ∀ c ∈ cs, R5ZBTMaterial.Good c) (r : ℕ) :
    value r p.pred (cs.map (Tree.mapCol Nat.pred)) = value (r+1) p cs := by
  have k : unport p.pred (cs.map (Tree.mapCol Nat.pred)) = Tree.map Nat.pred (unport p cs) := by
    rw [unport,unport,(down_split q g).1,Tree.map,treeMapCols_eq_map,List.map_map,List.map_map]
    congr 1;apply List.map_congr_left
    intro a m;exact down_strip q (g a ((List.takeWhile_prefix _).subset m))
  rw [value_eq,value_eq,k,treeMap_map,show (·-r) ∘ Nat.pred = (·-(r+1)) by funext i;simp;omega]

theorem down_scan (r : ℕ) (a : ∀ c ∈ cs, R5ZBTMaterial.Good c ∧ ∀ e ∈ c, Proper e.2) :
    scan r (cs.map (Tree.mapCol Nat.pred)) = scan (r+1) cs := by
  induction cs using (measure mass).wf.induction generalizing r with
  | h cs ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      obtain ⟨⟨g,k⟩,t⟩ := List.forall_mem_cons.mp a
      rw [List.map_cons,unfold_scan,R5ZBTZone.step,unfold_scan (r+1) (c::cs),R5ZBTZone.step]
      cases u : port c with
      | none =>
        rw [R5ZRaiseDescBT.mappedPort _ u]
        dsimp only
        rw [ih cs (rest_lt _ _) _ t,treeMapCol_eq_map,List.flatMap_map]
        congr 1;apply Named.flat_same
        intro e m;dsimp only
        rw [ker_map_cols]
        exact ih _ (inner_lt m cs) _ (fun _ z => ⟨(k e m).outer z,fun _ j => (k e m).inner z j⟩)
      | some p =>
        obtain rfl := port_iff.mp u
        have q : 1 ≤ p := first g
        have v := fun c l => (t c l).1
        obtain ⟨i,j⟩ := down_split q v
        have lt : mass (cs.dropWhile (stays p)) < mass (bare p::cs) := by
          have := rest_lt (bare p) cs;have := segment_mass p cs;omega
        rw [show port (Tree.mapCol Nat.pred (bare p)) = some p.pred from rfl]
        dsimp only
        rw [down_value q v,i,j,List.length_map,ih _ lt _ (fun _ m => t _ ((List.dropWhile_suffix _).subset m)),
          show r+1+(segment p cs).length+1 = r+1+1+(segment p cs).length by omega]

theorem cap (a : Supplied (lift y)) : names (lift y) = scan 1 y.cols.tail := by
  obtain ⟨p,_,_,h⟩ := R5ZPaste.supplied_iff.mp a
  have k := R5ZBTMaterial.proper_tail p h
  have e := down_scan (cs:=(lift y).cols.tail) 1 (fun _ m => ⟨k.outer m,fun _ j => k.inner m j⟩)
  rw [lift,Tree.cols,List.tail_cons,← ker_map_cols,uncap,Tree.cols] at e
  rw [names_eq (d:=lift y) (cs:=(capBT (.node y.cols.tail)).cols) rfl];exact e.symm
end R5ZRaiseTagsBT
