import R5TriGeomSeam
import IBLPShift.Ranks

/-! The cut is an actual nonempty descent even when the retained prefix is the
whole output. Transport uses the original chain before the preparatory reads. -/
namespace R5TriGeom
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext YNext.Tower
variable {X Y Z : Diagram} {r s : Line} {k : Block} {x y v b n : ℕ} {f g : Sizes} {τ : Warp}

structure Drop (X Y : Diagram) : Prop where
  path : Path X Y
  valid : Path IBLP.D Y
  descent : Descent Y X
  strict : R Y < R X

theorem drop_prefix (p : Path IBLP.D X) (q : Path X k.X) (h : AtBlock k)
    (sub : Y <+: out k) : Drop X Y := by
  have step : Child (out k) k.X :=
    ⟨List.ne_nil_of_length_pos h.ne, k.m+2, (expand_op h.pos k.m).symm⟩
  have cut : Descent (out k) X := by
    rcases pathCases q with e|d
    · rw [e];exact .single step
    exact (Relation.TransGen.single step).trans d
  have full := q.trans (h.reaches.trans (Path.ofPrefix sub))
  have down : Descent Y X := by
    rcases pathCases (Path.ofPrefix sub) with e|d
    · rw [←e];exact cut
    exact d.trans cut
  exact ⟨full,p.trans full,down,des_lt (sound030.ofPath p) down⟩

theorem after_seek (p : OK X r) (q : Seek X r s) (pos : 0<s.pivot) :
    AtBlock (firstBlock X s) ∧ out (firstBlock X s)=op (X++[s]) 2 ∧
    ∀ Y, Y <+: out (firstBlock X s) → Drop (X++[r]) Y := by
  have h := AtBlock.first (p.read q.reads) (by rw [lastLine];exact pos)
  exact ⟨h,(expand_op h.pos 0).symm,fun _ sub => drop_prefix p q.reads h sub⟩

def trim (k : Block) (v : ℕ) := (out k).take (k.φ v)

theorem trim_length (h : AtBlock k) (lo : k.P≤v) (hi : v<k.X.length) :
    (trim k v).length=k.φ v := by
  rw [trim,List.length_take,min_eq_left (h.in_φ lo hi)]

theorem keep_family (h : AtBlock k) (lo : k.P≤x) (lt : x<v) (hi : v<k.X.length)
    {j : ℕ} (w : j≤(k.pad x).length) :
    k.φ x+j < (trim k v).length ∧
    line (trim k v) (k.φ x+j)=line (out k) (k.φ x+j) := by
  have e : k.φ x+j < (trim k v).length := by
    rw [trim_length h (lo.trans lt.le) hi]
    exact Exact.blocks_ordered h lo lt w
  exact ⟨e,(lineInitial (Y:=out k) (List.take_prefix _ _) e.le
    (lt_of_lt_of_le (h.pos_φ lo) (Nat.le_add_right _ _))).symm⟩

theorem carry (h : AtBlock (firstBlock X s)) (lo : (firstBlock X s).P≤y)
    (high : y≤v) (endAt : v≤X.length) (a : Under (X++[r]) x y) :
    let k := firstBlock X s
    Under (trim k v) (k.φ x) (k.φ y) ∧ (x<y → k.φ x<k.φ y) := by
  let k := firstBlock X s
  have hi : v<k.X.length := by
    change v<(X++[s]).length
    rw [List.length_append,List.length_singleton]
    exact Nat.lt_succ_of_le endAt
  have d := (a.trim (List.prefix_append X [r]) (high.trans endAt)).extend (List.prefix_append X [s])
  have g : CanSend k.C y := fun _ e => (lo.not_gt e).elim
  refine ⟨(Exact.transport h d (high.trans_lt hi) g).trim (List.take_prefix _ _) ?_,
    h.toSetUp.strict (Exact.can h d g) g⟩
  change k.φ y≤(trim k v).length
  rw [trim_length h (lo.trans high) hi]
  rcases high.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (Exact.blocks_ordered h lo lt (Nat.zero_le _)).le

namespace Cut
variable (c : Cut X s f g τ b n)
local notation "K" => firstBlock X s
local notation "J" => joint X s f g τ b
local notation "W" => flatAfter τ b
include c

theorem realize (p : OK X r) (q : Seek X r s) (lo : f n≤v) (hi : v≤X.length) :
    Drop (X++[r]) (trim K v) ∧ (trim K v).length=(K).φ v ∧
    Track (trim K v) J (W n) ∧
    (∀ x, Under X x (g 0) → Under (trim K v) x (J (W n))) ∧
    (Under X (f n) v → Under (trim K v) (J (W n)) ((K).φ v)) := by
  have low := (c.high c.before le_rfl).1
  have endAt : v<(K).X.length := by
    change v<(X++[s]).length
    rw [List.length_append,List.length_singleton];exact Nat.lt_succ_of_le hi
  have len := trim_length c.stage (low.trans lo) endAt
  have bound : J (W n)≤(trim K v).length := by
    rw [len,c.mark]
    rcases lo.eq_or_lt with rfl|e
    · exact le_rfl
    exact (Exact.blocks_ordered c.stage low e (Nat.zero_le _)).le
  have sub : trim K v <+: out K := List.take_prefix _ _
  refine ⟨drop_prefix p q.reads c.stage sub,len,c.stretch.data.trim sub bound,?_,?_⟩
  · intro x hx
    have a := c.stretch.data.between (i:=0) (Nat.zero_le _) le_rfl
    have z : J 0=g 0 := if_pos (Nat.zero_le _)
    rw [z] at a
    exact ((hx.extend c.retained).trans a).trim sub bound
  intro tail
  rw [c.mark]
  exact (carry c.stage (low.trans lo) le_rfl hi (tail.extend (List.prefix_append X [r]))).1

end Cut
end R5TriGeom
