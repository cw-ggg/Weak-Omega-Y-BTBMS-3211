import R5ZSupportYTrace
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {bs cs : Blocks}

theorem image : Check bs ↔ ∃! s, Epsilon s ∧ Entry s bs := checked.trans entry_image

theorem checked_restore : Check bs ∧ RestoreY bs s ↔ Leaf bs s := by
  rw [checked,leaf_inverse]
  exact ⟨fun ⟨a,p⟩ => (actual_iff a).mp p,fun ⟨e,b⟩ => ⟨(entry_spec e b).2.2.2,entry_actual e b⟩⟩

theorem used_entry (b : Used bs t) : Epsilon (normal t) ∧ ∀ cs, Letters t cs ↔ Entry (normal t) cs := by
  obtain ⟨_,_,_,_,_,_,_,o⟩ := b
  obtain ⟨u,k,_⟩ := o.bound
  have h := (direct_strong u.image).mpr (open_normal u k)
  refine ⟨u.image,fun cs => ⟨fun y => ⟨_,h,(direct_letters u).mpr y⟩,?_⟩⟩
  rintro ⟨_,z,l⟩
  obtain rfl := (strong_total u.image).unique (open_normal u k) ((direct_strong u.image).mp z)
  exact (direct_letters u).mp l

theorem leaf_strict (e : Epsilon s) (f : Entry s bs) (b : Used bs t) :
    Epsilon (normal t) ∧ rank (normal t) < rank s ∧
    ∀ cs, Entry (normal t) cs → Before cs bs := by
  obtain ⟨g,h⟩ := used_entry b
  have z : ∀ cs, Entry (normal t) cs → Before cs bs := fun _ a => necessary (entry_spec e f).2.2.2 b ((h _).mpr a)
  obtain ⟨_,k,_⟩ := entry_total g
  exact ⟨g,(entry_rank g e k f).mpr (z _ k),z⟩

open R5Z.Cantor.Weak (thinLog occurrence)

theorem log_strict {f : Word → Word} (hp : R5Z.Cantor.Weak.Primitive f) (e : Epsilon s)
    (h : Entry s bs) (w : d ∈ bs) (z : (m,v) ∈ scan d) (r : t.val = 1 :: 2 :: unbias m v)
    (q : Relative t) (y : u.val ∈ R5Z.Cantor.leaves (thinLog f t.val).term) :
    Epsilon u ∧ rank u < rank s ∧ ∀ cs, Entry u cs → Before cs bs := by
  have a : R5Z.Thin.Shape t := by
    refine .inr ⟨⟨_,r⟩,?_⟩
    rw [r,List.tail_cons]
    have b := scan_zone z
    obtain ⟨_,_,_,_,_,k⟩ := b
    intro g
    obtain ⟨i,p,b⟩ := List.mem_map.mp ((List.mem_cons.mp g).resolve_left (by decide : ¬1=2))
    have := k i p;omega
  obtain ⟨t',o,b⟩ := (occurrence hp a q).mp y
  rw [hp o.bound.1 o.bound.2.1] at b
  obtain rfl := Subtype.ext (a1:=u) b.symm
  exact leaf_strict e h ⟨_,w,_,_,z,_,r,o⟩
end R5Z.Letter.SupportY
