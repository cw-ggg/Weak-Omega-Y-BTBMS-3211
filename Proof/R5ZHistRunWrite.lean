import R5ZHistRunRead
/-! 整棵平手才删冠。剩余低段仅以尚存外号和自身内部号写回。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z i : ℕ} {A B P R : Stack} {a b c : Column} {D V G F : Forest} {s : List Key}

structure Patch where
  fee : List Key
  before : Forest
  kept : Stack
  rest : Stack
  read : Forest
  new : Forest
  trial : Forest
  suffix : Forest

namespace Patch
variable (t : Patch)

def child (x : ℕ) : Stack :=
  let y := x+1+t.kept.length
  top y t.fee t.rest ++ (PhysBT.body y (bottom y t.fee t.rest)).cols

def cut (x : ℕ) (b : Column) :=
  if (shift (x+1) t.kept.length t.trial).cols = t.child x then
    t.kept ++ crown x b t.fee t.kept :: t.child x
  else t.kept

def result (x : ℕ) := forest (t.new.cols ++ (shift (x+1) t.new.cols.length t.suffix).cols)

theorem starts (x : ℕ) : t.new.cols <+: (t.result x).cols := List.prefix_append _ _

end Patch

/-- 写回时校验实际 `cover` 和 `introduce`。`tail` 精确标示被删除的原段及仍能使用的名字。 -/
structure Write (A : Stack) (b : Column) (t : Patch) : Prop where
  read : Draw A.length b t.fee t.before t.kept t.rest t.read
  close : Closes (A ++ [b]) (project A.length t.read) t.new
  growth : forest t.kept < t.new
  cover : ∃ g : Protect.Port, g.x = A.length ∧ g.s = t.fee ∧
    Protect.Protected g (A ++ [b]) t.new (forest t.kept)
  introduce : Introduce A b t.fee t.new t.trial
  tail : t.before.cols = t.cut A.length b ++ (shift (A.length+1) (t.cut A.length b).length t.suffix).cols

variable {t : Patch}

theorem Write.key (k : Write A b t) : Early A.length t.fee ∧ Noninc t.fee ∧ two < t.fee := by
  obtain ⟨g,h,u,_⟩ := k.cover
  rw [← h,← u];exact ⟨g.early,g.sorted,g.high⟩

theorem Write.changed (k : Write A b t) :
    Change A b t.fee t.kept t.read t.before t.new (t.result A.length) :=
  ⟨k.key.1,k.key.2.2,k.read.openGate.1,k.read.earlier,k.read.selection,k.close,k.growth,t.starts _⟩

theorem Write.present (k : Write A b t) : t.new.cols ≠ [] := by
  intro e
  have v : t.new = Tree.empty := cols_inj e
  exact k.growth.not_ge (v.le.trans (empty_le_D3 _))

theorem Write.seal (k : Write A b t) (s0 : Sound (A ++ [b]))
    (old : Sealed (A ++ [b]) t.before) (form : Formed t.before)
    (weak : Weak A.length (receive A b t.fee).length t.read) : Sealed (A ++ [b]) (t.result A.length) := by
  have m := k.read.seal_projection s0 k.key.1 k.key.2.1 k.key.2.2 old form weak k.close
  have y : t.before = forest (t.cut A.length b ++
      (shift (A.length+1) (t.cut A.length b).length t.suffix).cols) := cols_inj k.tail
  rw [y] at old
  have g (P : Stack) := gap_insert s0 (by simp) P
  simp only [List.length_append,List.length_singleton] at g
  have eq (F : Forest) : forest F.cols = F := by cases F;rfl
  have h := seal_drop old
  rw [eq] at h
  have f := (g _).seal.mp h
  apply seal_join
  · rw [eq];exact m
  rw [eq];exact (g _).seal.mpr f

theorem row_at (ord : Rows z D) (e : D.cols = P ++ c::R) :
    Earlier (z+P.length) c ∧ Noninc (tokens (priceRow (z+P.length) c)) := by
  rw [show D = forest (P ++ c::R) from cols_inj e] at ord
  exact ord _ _ _ (here _ _ _ _)

theorem Write.before_band (k : Write A b t) (old : Rows (A.length+1) t.before) :
    Band A.length t.fee t.kept := by
  intro P c R e
  have u := k.read.layout
  rw [e,List.append_assoc,List.cons_append] at u
  exact high_iff.mpr ⟨(row_at old u).2,k.read.earlier P c R e⟩

theorem Write.read_band (k : Write A b t) (old : Rows (A.length+1) t.before) :
    Band (A.length+1+t.kept.length) t.fee (shift (A.length+1) t.kept.length t.read).cols := by
  intro P c R e
  have h := k.read.layout
  have r := divide (A.length+1+t.kept.length) t.fee t.rest
  rw [← k.read.high,e,List.append_assoc,List.cons_append] at r
  rw [← r,← List.singleton_append,← List.append_assoc,← List.append_assoc] at h
  have u := (row_at old h).2
  simp only [List.length_append,List.length_singleton,← Nat.add_assoc] at u
  exact high_iff.mpr ⟨u,k.read.selection.run _ _ _ e⟩

theorem Write.pull (k : Write A b t) (ear : Earlier A.length b)
    (n : Noninc (tokens (priceRow A.length b))) (form : Formed t.before)
    (old : Rows (A.length+1) t.before) (out : Rows (A.length+1) t.new) :
    Pull A b t.fee t.before (t.result A.length) := by
  have high := high_result k.key.1 (k.read.formed form) (k.read_band old) k.close out
  obtain ⟨Y,g⟩ := k.read.selection.tree
  rw [List.append_assoc,List.append_assoc,List.singleton_append] at g
  have eq (F : Forest) : forest F.cols = F := by cases F;rfl
  refine ⟨ear,n,k.key.1,k.key.2.1,k.key.2.2,k.read.openGate.1,
    t.kept,t.read.cols,t.new.cols,Y,_,?_,rfl,k.before_band old,rows_band out high,?_,?_,?_⟩
  · rw [eq,g,eq]
  · intro a R e
    have y := k.read.layout
    rw [e,List.cons_append] at y
    exact (row_at (P := []) old y).1
  · rw [eq,eq];exact k.close
  rw [eq];exact k.growth

end R5Z.HistRun
